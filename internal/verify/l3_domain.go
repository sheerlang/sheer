package verify

import (
	"context"
	"fmt"
	"math"
	"math/big"
	"slices"
	"strconv"
	"strings"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/interp"
	"github.com/sheerlang/sheer/internal/sir"
)

// L3Options configures the Pure-Go L3 bounded explicit-state model checker.
type L3Options struct {
	MaxStates                int
	MaxDepth                 int
	MaxDomainPerParam        int
	MaxCombinationsPerAction int
	StepLimitPerTransition   int64
}

// DefaultL3Options returns the canonical default L3 exploration bounds.
func DefaultL3Options() L3Options {
	return L3Options{
		MaxStates:                10000,
		MaxDepth:                 32,
		MaxDomainPerParam:        64,
		MaxCombinationsPerAction: 1024,
		StepLimitPerTransition:   100000,
	}
}

func normalizeL3Options(opts L3Options) L3Options {
	def := DefaultL3Options()
	if opts.MaxStates <= 0 {
		opts.MaxStates = def.MaxStates
	}
	if opts.MaxDepth <= 0 {
		opts.MaxDepth = def.MaxDepth
	}
	if opts.MaxDomainPerParam <= 0 {
		opts.MaxDomainPerParam = def.MaxDomainPerParam
	}
	if opts.MaxCombinationsPerAction <= 0 {
		opts.MaxCombinationsPerAction = def.MaxCombinationsPerAction
	}
	if opts.StepLimitPerTransition <= 0 {
		opts.StepLimitPerTransition = def.StepLimitPerTransition
	}
	return opts
}

type domainStatus uint8

const (
	domainExact domainStatus = iota
	domainBoundCap
	domainUnbounded
	domainCancelled
	domainStepLimit
	domainTrap
)

type valueDomain struct {
	status domainStatus
	values []interp.Value
	detail string
	trap   *interp.TrapError
}

type tupleDomain struct {
	status domainStatus
	tuples [][]interp.Value
	detail string
	trap   *interp.TrapError
}

// intRange represents a closed integer interval [lo, hi] with optional excluded points.
type intRange struct {
	hasLo    bool
	lo       int64
	hasHi    bool
	hi       int64
	excluded []int64
}

func (r *intRange) tightenLo(v int64) {
	if !r.hasLo || v > r.lo {
		r.lo = v
		r.hasLo = true
	}
}

func (r *intRange) tightenHi(v int64) {
	if !r.hasHi || v < r.hi {
		r.hi = v
		r.hasHi = true
	}
}

func (r *intRange) exclude(v int64) {
	if !slices.Contains(r.excluded, v) {
		r.excluded = append(r.excluded, v)
	}
}

func (r *intRange) intersect(other intRange) {
	if other.hasLo {
		r.tightenLo(other.lo)
	}
	if other.hasHi {
		r.tightenHi(other.hi)
	}
	for _, ex := range other.excluded {
		r.exclude(ex)
	}
}

func (r *intRange) isBounded() bool {
	return r.hasLo && r.hasHi
}

// intDomain represents a union of closed integer ranges (or a single range).
type intDomain struct {
	bounded bool
	ranges  []intRange
}

func unboundedIntDomain() intDomain {
	return intDomain{bounded: false}
}

func singleIntRangeDomain(r intRange) intDomain {
	return intDomain{bounded: r.isBounded(), ranges: []intRange{r}}
}

func intersectIntDomains(a, b intDomain) intDomain {
	if !a.bounded && len(a.ranges) == 0 {
		return b
	}
	if !b.bounded && len(b.ranges) == 0 {
		return a
	}
	var out []intRange
	allBounded := true
	for _, ra := range a.ranges {
		for _, rb := range b.ranges {
			merged := ra
			merged.excluded = append([]int64(nil), ra.excluded...)
			merged.intersect(rb)
			if !merged.isBounded() {
				allBounded = false
			}
			out = append(out, merged)
		}
	}
	if len(out) == 0 {
		return unboundedIntDomain()
	}
	return intDomain{bounded: allBounded, ranges: out}
}

func unionIntDomains(a, b intDomain) intDomain {
	if !a.bounded || !b.bounded {
		return unboundedIntDomain()
	}
	out := make([]intRange, 0, len(a.ranges)+len(b.ranges))
	out = append(out, a.ranges...)
	out = append(out, b.ranges...)
	return intDomain{bounded: true, ranges: out}
}

// materializeIntDomain converts a bounded intDomain into sorted, deduplicated int64 values
// clamped to [minAllowed, maxAllowed]. If the exact cardinality exceeds maxCap, it returns
// deterministic boundary-preserving samples of size maxCap and sets capped = true.
func materializeIntDomain(dom intDomain, minAllowed, maxAllowed int64, maxCap int) (vals []int64, capped bool, ok bool) {
	if !dom.bounded {
		return nil, false, false
	}

	type seg struct {
		lo, hi int64
	}
	var segs []seg
	var allExcluded []int64
	for _, r := range dom.ranges {
		if !r.isBounded() {
			return nil, false, false
		}
		lo := r.lo
		hi := r.hi
		if lo < minAllowed {
			lo = minAllowed
		}
		if hi > maxAllowed {
			hi = maxAllowed
		}
		if lo > hi {
			continue
		}
		segs = append(segs, seg{lo: lo, hi: hi})
		for _, ex := range r.excluded {
			if ex >= lo && ex <= hi {
				allExcluded = append(allExcluded, ex)
			}
		}
	}

	if len(segs) == 0 {
		return nil, false, true
	}

	// Sort and merge overlapping/adjacent segments (handling exclusions per-range first when
	// multiple ranges exist so an exclusion in one OR branch does not delete a point in another).
	if len(dom.ranges) == 1 {
		s := segs[0]
		excl := dedupSortInt64(allExcluded)
		count := rangeCountBig(s.lo, s.hi, excl)
		capBig := big.NewInt(int64(maxCap))
		if count.Cmp(capBig) <= 0 {
			out := make([]int64, 0, int(count.Int64()))
			for cur := s.lo; ; cur++ {
				if !slices.Contains(excl, cur) {
					out = append(out, cur)
				}
				if cur == s.hi {
					break
				}
			}
			return out, false, true
		}
		// Boundary-preserving deterministic sample: first half from lo, second half from hi.
		half := maxCap / 2
		if half == 0 {
			half = 1
		}
		tailNeed := maxCap - half
		var out []int64
		for cur := s.lo; len(out) < half; cur++ {
			if !slices.Contains(excl, cur) {
				out = append(out, cur)
			}
			if cur == s.hi {
				break
			}
		}
		var tail []int64
		for cur := s.hi; len(tail) < tailNeed; cur-- {
			if !slices.Contains(excl, cur) && !slices.Contains(out, cur) {
				tail = append(tail, cur)
			}
			if cur == s.lo {
				break
			}
		}
		slices.Reverse(tail)
		out = append(out, tail...)
		return dedupSortInt64(out), true, true
	}

	// Multi-range union (from `||`): collect points up to maxCap + 1 to detect cap honestly.
	var collected []int64
	seen := make(map[int64]bool)
	hitCap := false
	for _, r := range dom.ranges {
		lo := r.lo
		hi := r.hi
		if lo < minAllowed {
			lo = minAllowed
		}
		if hi > maxAllowed {
			hi = maxAllowed
		}
		if lo > hi {
			continue
		}
		excl := dedupSortInt64(r.excluded)
		// If this single range alone exceeds maxCap, sample its endpoints and flag cap.
		if rangeCountBig(lo, hi, excl).Cmp(big.NewInt(int64(maxCap))) > 0 {
			hitCap = true
			half := maxCap / 2
			if half == 0 {
				half = 1
			}
			taken := 0
			for cur := lo; taken < half; cur++ {
				if !slices.Contains(excl, cur) && !seen[cur] {
					seen[cur] = true
					collected = append(collected, cur)
					taken++
				}
				if cur == hi {
					break
				}
			}
			takenTail := 0
			for cur := hi; takenTail < maxCap-half; cur-- {
				if !slices.Contains(excl, cur) && !seen[cur] {
					seen[cur] = true
					collected = append(collected, cur)
					takenTail++
				}
				if cur == lo {
					break
				}
			}
			continue
		}
		for cur := lo; ; cur++ {
			if !slices.Contains(excl, cur) && !seen[cur] {
				seen[cur] = true
				collected = append(collected, cur)
			}
			if cur == hi {
				break
			}
		}
	}

	slices.Sort(collected)
	if len(collected) > maxCap {
		hitCap = true
		half := maxCap / 2
		if half == 0 {
			half = 1
		}
		tailNeed := maxCap - half
		sampled := make([]int64, 0, maxCap)
		sampled = append(sampled, collected[:half]...)
		sampled = append(sampled, collected[len(collected)-tailNeed:]...)
		return dedupSortInt64(sampled), true, true
	}
	return collected, hitCap, true
}

func rangeCountBig(lo, hi int64, excl []int64) *big.Int {
	if lo > hi {
		return big.NewInt(0)
	}
	diff := new(big.Int).Sub(big.NewInt(hi), big.NewInt(lo))
	diff.Add(diff, big.NewInt(1))
	var exclIn int64
	for _, ex := range excl {
		if ex >= lo && ex <= hi {
			exclIn++
		}
	}
	diff.Sub(diff, big.NewInt(exclIn))
	if diff.Sign() < 0 {
		return big.NewInt(0)
	}
	return diff
}

func dedupSortInt64(in []int64) []int64 {
	if len(in) <= 1 {
		return in
	}
	cp := make([]int64, len(in))
	copy(cp, in)
	slices.Sort(cp)
	return slices.Compact(cp)
}

// extractIntDomain extracts finite integer bounds for targetName from conjunctive boolean clauses.
func extractIntDomain(targetName string, clauses []cst.Expr, env map[string]int64) intDomain {
	acc := intDomain{bounded: false, ranges: []intRange{{}}}
	for _, c := range clauses {
		if c == nil {
			continue
		}
		d := extractIntDomainExpr(targetName, c, env)
		acc = intersectIntDomains(acc, d)
	}
	return acc
}

func extractIntDomainExpr(targetName string, e cst.Expr, env map[string]int64) intDomain {
	if e == nil {
		return intDomain{bounded: false, ranges: []intRange{{}}}
	}
	switch n := e.(type) {
	case *cst.ParenExpr:
		return extractIntDomainExpr(targetName, n.Inner, env)
	case *cst.UnaryExpr:
		if n.Op == cst.TokBang {
			return extractNegatedIntDomainExpr(targetName, n.Operand, env)
		}
		return intDomain{bounded: false, ranges: []intRange{{}}}
	case *cst.BinaryExpr:
		switch n.Op {
		case cst.TokAnd:
			l := extractIntDomainExpr(targetName, n.Left, env)
			r := extractIntDomainExpr(targetName, n.Right, env)
			return intersectIntDomains(l, r)
		case cst.TokOr:
			l := extractIntDomainExpr(targetName, n.Left, env)
			r := extractIntDomainExpr(targetName, n.Right, env)
			return unionIntDomains(l, r)
		case cst.TokEq, cst.TokNeq, cst.TokLt, cst.TokLe, cst.TokGt, cst.TokGe:
			if r, ok := extractComparisonRange(targetName, n.Op, n.Left, n.Right, env); ok {
				return singleIntRangeDomain(r)
			}
			return intDomain{bounded: false, ranges: []intRange{{}}}
		}
	}
	return intDomain{bounded: false, ranges: []intRange{{}}}
}

func extractNegatedIntDomainExpr(targetName string, e cst.Expr, env map[string]int64) intDomain {
	if e == nil {
		return intDomain{bounded: false, ranges: []intRange{{}}}
	}
	switch n := e.(type) {
	case *cst.ParenExpr:
		return extractNegatedIntDomainExpr(targetName, n.Inner, env)
	case *cst.UnaryExpr:
		if n.Op == cst.TokBang {
			return extractIntDomainExpr(targetName, n.Operand, env)
		}
	case *cst.BinaryExpr:
		switch n.Op {
		case cst.TokOr:
			// !(a || b) == (!a && !b)
			l := extractNegatedIntDomainExpr(targetName, n.Left, env)
			r := extractNegatedIntDomainExpr(targetName, n.Right, env)
			return intersectIntDomains(l, r)
		case cst.TokAnd:
			// !(a && b) == (!a || !b)
			l := extractNegatedIntDomainExpr(targetName, n.Left, env)
			r := extractNegatedIntDomainExpr(targetName, n.Right, env)
			return unionIntDomains(l, r)
		case cst.TokEq:
			if r, ok := extractComparisonRange(targetName, cst.TokNeq, n.Left, n.Right, env); ok {
				return singleIntRangeDomain(r)
			}
		case cst.TokNeq:
			if r, ok := extractComparisonRange(targetName, cst.TokEq, n.Left, n.Right, env); ok {
				return singleIntRangeDomain(r)
			}
		case cst.TokLt:
			if r, ok := extractComparisonRange(targetName, cst.TokGe, n.Left, n.Right, env); ok {
				return singleIntRangeDomain(r)
			}
		case cst.TokLe:
			if r, ok := extractComparisonRange(targetName, cst.TokGt, n.Left, n.Right, env); ok {
				return singleIntRangeDomain(r)
			}
		case cst.TokGt:
			if r, ok := extractComparisonRange(targetName, cst.TokLe, n.Left, n.Right, env); ok {
				return singleIntRangeDomain(r)
			}
		case cst.TokGe:
			if r, ok := extractComparisonRange(targetName, cst.TokLt, n.Left, n.Right, env); ok {
				return singleIntRangeDomain(r)
			}
		}
	}
	return intDomain{bounded: false, ranges: []intRange{{}}}
}

// matchLinearTarget matches expressions of the form `target`, `target + k`, `target - k`,
// `k + target`, or `-target`, returning (sign in {-1, +1}, offset k, matched).
func matchLinearTarget(targetName string, e cst.Expr, env map[string]int64) (sign int64, offset int64, ok bool) {
	if e == nil {
		return 0, 0, false
	}
	switch n := e.(type) {
	case *cst.ParenExpr:
		return matchLinearTarget(targetName, n.Inner, env)
	case *cst.IdentExpr:
		if n.Name == targetName {
			return 1, 0, true
		}
	case *cst.CallExpr:
		// Match `target.value()` when targetName ends with ".value()" or equals receiver.
		if len(n.Args) == 0 {
			if fe, isField := n.Callee.(*cst.FieldExpr); isField && fe.Field == "value" {
				if id, isId := unwrapParenExpr(fe.X).(*cst.IdentExpr); isId {
					if id.Name+".value()" == targetName {
						return 1, 0, true
					}
				}
			}
		}
	case *cst.FieldExpr:
		// Match `target.field` when targetName is "param.field".
		if id, isId := unwrapParenExpr(n.X).(*cst.IdentExpr); isId {
			if id.Name+"."+n.Field == targetName {
				return 1, 0, true
			}
		}
	case *cst.UnaryExpr:
		if n.Op == cst.TokMinus {
			s, off, matched := matchLinearTarget(targetName, n.Operand, env)
			if matched && off != math.MinInt64 {
				return -s, -off, true
			}
		}
	case *cst.BinaryExpr:
		switch n.Op {
		case cst.TokPlus:
			if s, off, matched := matchLinearTarget(targetName, n.Left, env); matched {
				if c, cOk := evalConstInt(n.Right, env); cOk {
					if sum, sumOk := checkedAddInt64(off, c); sumOk {
						return s, sum, true
					}
				}
			}
			if s, off, matched := matchLinearTarget(targetName, n.Right, env); matched {
				if c, cOk := evalConstInt(n.Left, env); cOk {
					if sum, sumOk := checkedAddInt64(off, c); sumOk {
						return s, sum, true
					}
				}
			}
		case cst.TokMinus:
			if s, off, matched := matchLinearTarget(targetName, n.Left, env); matched {
				if c, cOk := evalConstInt(n.Right, env); cOk {
					if diff, diffOk := checkedSubInt64(off, c); diffOk {
						return s, diff, true
					}
				}
			}
		}
	}
	return 0, 0, false
}

func extractComparisonRange(targetName string, op cst.TokenKind, lhs, rhs cst.Expr, env map[string]int64) (intRange, bool) {
	if sign, off, matched := matchLinearTarget(targetName, lhs, env); matched {
		if c, ok := evalConstInt(rhs, env); ok {
			return buildLinearRange(sign, off, op, c)
		}
	}
	if sign, off, matched := matchLinearTarget(targetName, rhs, env); matched {
		if c, ok := evalConstInt(lhs, env); ok {
			return buildLinearRange(sign, off, flipComparisonOp(op), c)
		}
	}
	return intRange{}, false
}

func buildLinearRange(sign, off int64, op cst.TokenKind, rhs int64) (intRange, bool) {
	// sign*x + off op rhs  ==>  sign*x op (rhs - off)
	bound, ok := checkedSubInt64(rhs, off)
	if !ok {
		return intRange{}, false
	}
	if sign == -1 {
		if bound == math.MinInt64 {
			return intRange{}, false
		}
		bound = -bound
		op = flipComparisonOp(op)
	}
	var r intRange
	switch op {
	case cst.TokEq:
		r.tightenLo(bound)
		r.tightenHi(bound)
	case cst.TokNeq:
		r.exclude(bound)
	case cst.TokGe:
		r.tightenLo(bound)
	case cst.TokGt:
		if bound == math.MaxInt64 {
			// Impossible: x > MaxInt64
			r.tightenLo(1)
			r.tightenHi(0)
			return r, true
		}
		r.tightenLo(bound + 1)
	case cst.TokLe:
		r.tightenHi(bound)
	case cst.TokLt:
		if bound == math.MinInt64 {
			// Impossible: x < MinInt64
			r.tightenLo(1)
			r.tightenHi(0)
			return r, true
		}
		r.tightenHi(bound - 1)
	default:
		return intRange{}, false
	}
	return r, true
}

func flipComparisonOp(op cst.TokenKind) cst.TokenKind {
	switch op {
	case cst.TokLt:
		return cst.TokGt
	case cst.TokLe:
		return cst.TokGe
	case cst.TokGt:
		return cst.TokLt
	case cst.TokGe:
		return cst.TokLe
	default:
		return op
	}
}

func unwrapParenExpr(e cst.Expr) cst.Expr {
	for {
		p, ok := e.(*cst.ParenExpr)
		if !ok || p == nil {
			return e
		}
		e = p.Inner
	}
}

func checkedAddInt64(a, b int64) (int64, bool) {
	sum := new(big.Int).Add(big.NewInt(a), big.NewInt(b))
	if !sum.IsInt64() {
		return 0, false
	}
	return sum.Int64(), true
}

func checkedSubInt64(a, b int64) (int64, bool) {
	diff := new(big.Int).Sub(big.NewInt(a), big.NewInt(b))
	if !diff.IsInt64() {
		return 0, false
	}
	return diff.Int64(), true
}

// evalConstInt folds constant integer expressions using known integer bindings in env.
func evalConstInt(e cst.Expr, env map[string]int64) (int64, bool) {
	v, ok := evalConstBigInt(e, env, 0)
	if !ok || !v.IsInt64() {
		return 0, false
	}
	return v.Int64(), true
}

func evalConstBigInt(e cst.Expr, env map[string]int64, depth int) (*big.Int, bool) {
	if e == nil || depth > 32 {
		return nil, false
	}
	switch n := e.(type) {
	case *cst.ParenExpr:
		return evalConstBigInt(n.Inner, env, depth+1)
	case *cst.IntLit:
		v, ok := cst.ParseIntLitValue(n.Raw, false)
		if !ok {
			return nil, false
		}
		return v, true
	case *cst.IdentExpr:
		if env != nil {
			if val, ok := env[n.Name]; ok {
				return big.NewInt(val), true
			}
		}
		return nil, false
	case *cst.FieldExpr:
		if _, isSelf := unwrapParenExpr(n.X).(*cst.SelfExpr); isSelf && env != nil {
			if val, ok := env["self."+n.Field]; ok {
				return big.NewInt(val), true
			}
			if val, ok := env[n.Field]; ok {
				return big.NewInt(val), true
			}
		}
		if id, isId := unwrapParenExpr(n.X).(*cst.IdentExpr); isId && env != nil {
			if val, ok := env[id.Name+"."+n.Field]; ok {
				return big.NewInt(val), true
			}
		}
		return nil, false
	case *cst.CallExpr:
		if len(n.Args) == 0 {
			if fe, isField := n.Callee.(*cst.FieldExpr); isField && fe.Field == "value" {
				if id, isId := unwrapParenExpr(fe.X).(*cst.IdentExpr); isId && env != nil {
					if val, ok := env[id.Name+".value()"]; ok {
						return big.NewInt(val), true
					}
					if val, ok := env[id.Name]; ok {
						return big.NewInt(val), true
					}
				}
			}
		}
		return nil, false
	case *cst.UnaryExpr:
		if n.Op == cst.TokMinus {
			op, ok := evalConstBigInt(n.Operand, env, depth+1)
			if !ok {
				return nil, false
			}
			return new(big.Int).Neg(op), true
		}
		return nil, false
	case *cst.BinaryExpr:
		l, lok := evalConstBigInt(n.Left, env, depth+1)
		if !lok {
			return nil, false
		}
		r, rok := evalConstBigInt(n.Right, env, depth+1)
		if !rok {
			return nil, false
		}
		switch n.Op {
		case cst.TokPlus:
			return new(big.Int).Add(l, r), true
		case cst.TokMinus:
			return new(big.Int).Sub(l, r), true
		case cst.TokStar:
			return new(big.Int).Mul(l, r), true
		case cst.TokSlash:
			if r.Sign() == 0 {
				return nil, false
			}
			return new(big.Int).Quo(l, r), true
		case cst.TokPercent:
			if r.Sign() == 0 {
				return nil, false
			}
			return new(big.Int).Rem(l, r), true
		}
	}
	return nil, false
}

// extractStringLiterals extracts a finite set of allowed String literals from `p == "a" || p == "b"` clauses.
func extractStringLiterals(targetName string, clauses []cst.Expr) ([]string, bool) {
	var acc []string
	hasAcc := false
	for _, c := range clauses {
		if c == nil {
			continue
		}
		vals, ok := extractStringLiteralsExpr(targetName, c)
		if !ok {
			continue
		}
		if !hasAcc {
			acc = vals
			hasAcc = true
		} else {
			var inter []string
			for _, v := range acc {
				if slices.Contains(vals, v) {
					inter = append(inter, v)
				}
			}
			acc = inter
		}
	}
	if !hasAcc {
		return nil, false
	}
	slices.Sort(acc)
	return slices.Compact(acc), true
}

func extractStringLiteralsExpr(targetName string, e cst.Expr) ([]string, bool) {
	if e == nil {
		return nil, false
	}
	switch n := e.(type) {
	case *cst.ParenExpr:
		return extractStringLiteralsExpr(targetName, n.Inner)
	case *cst.BinaryExpr:
		switch n.Op {
		case cst.TokAnd:
			l, lok := extractStringLiteralsExpr(targetName, n.Left)
			r, rok := extractStringLiteralsExpr(targetName, n.Right)
			if lok && rok {
				var inter []string
				for _, v := range l {
					if slices.Contains(r, v) {
						inter = append(inter, v)
					}
				}
				return inter, true
			}
			if lok {
				return l, true
			}
			if rok {
				return r, true
			}
		case cst.TokOr:
			l, lok := extractStringLiteralsExpr(targetName, n.Left)
			r, rok := extractStringLiteralsExpr(targetName, n.Right)
			if lok && rok {
				out := append([]string(nil), l...)
				out = append(out, r...)
				return out, true
			}
		case cst.TokEq:
			if id, isId := unwrapParenExpr(n.Left).(*cst.IdentExpr); isId && id.Name == targetName {
				if s, ok := parseSimpleStringLit(n.Right); ok {
					return []string{s}, true
				}
			}
			if id, isId := unwrapParenExpr(n.Right).(*cst.IdentExpr); isId && id.Name == targetName {
				if s, ok := parseSimpleStringLit(n.Left); ok {
					return []string{s}, true
				}
			}
		}
	}
	return nil, false
}

func parseSimpleStringLit(e cst.Expr) (string, bool) {
	sl, ok := unwrapParenExpr(e).(*cst.StringLit)
	if !ok || sl == nil || sl.Multiline || strings.Contains(sl.Raw, "${") {
		return "", false
	}
	if len(sl.Raw) < 2 || sl.Raw[0] != '"' || sl.Raw[len(sl.Raw)-1] != '"' {
		return "", false
	}
	return cst.DecodeStringContent(sl.Raw[1 : len(sl.Raw)-1])
}

// extractFloatLiterals extracts a finite set of allowed Float64 literals from `p == 0.0 || p == -0.0`.
func extractFloatLiterals(targetName string, clauses []cst.Expr) ([]float64, bool) {
	var acc []float64
	hasAcc := false
	for _, c := range clauses {
		if c == nil {
			continue
		}
		vals, ok := extractFloatLiteralsExpr(targetName, c)
		if !ok {
			continue
		}
		if !hasAcc {
			acc = vals
			hasAcc = true
		} else {
			var inter []float64
			for _, v := range acc {
				for _, w := range vals {
					if math.Float64bits(v) == math.Float64bits(w) {
						inter = append(inter, v)
						break
					}
				}
			}
			acc = inter
		}
	}
	if !hasAcc {
		return nil, false
	}
	return dedupFloats(acc), true
}

func extractFloatLiteralsExpr(targetName string, e cst.Expr) ([]float64, bool) {
	if e == nil {
		return nil, false
	}
	switch n := e.(type) {
	case *cst.ParenExpr:
		return extractFloatLiteralsExpr(targetName, n.Inner)
	case *cst.BinaryExpr:
		switch n.Op {
		case cst.TokAnd:
			l, lok := extractFloatLiteralsExpr(targetName, n.Left)
			r, rok := extractFloatLiteralsExpr(targetName, n.Right)
			if lok && rok {
				var inter []float64
				for _, v := range l {
					for _, w := range r {
						if math.Float64bits(v) == math.Float64bits(w) {
							inter = append(inter, v)
							break
						}
					}
				}
				return inter, true
			}
			if lok {
				return l, true
			}
			if rok {
				return r, true
			}
		case cst.TokOr:
			l, lok := extractFloatLiteralsExpr(targetName, n.Left)
			r, rok := extractFloatLiteralsExpr(targetName, n.Right)
			if lok && rok {
				out := append([]float64(nil), l...)
				out = append(out, r...)
				return out, true
			}
		case cst.TokEq:
			if id, isId := unwrapParenExpr(n.Left).(*cst.IdentExpr); isId && id.Name == targetName {
				if f, ok := parseSimpleFloatLit(n.Right); ok {
					return []float64{f}, true
				}
			}
			if id, isId := unwrapParenExpr(n.Right).(*cst.IdentExpr); isId && id.Name == targetName {
				if f, ok := parseSimpleFloatLit(n.Left); ok {
					return []float64{f}, true
				}
			}
		}
	}
	return nil, false
}

func parseSimpleFloatLit(e cst.Expr) (float64, bool) {
	e = unwrapParenExpr(e)
	neg := false
	if ue, ok := e.(*cst.UnaryExpr); ok && ue.Op == cst.TokMinus {
		neg = true
		e = unwrapParenExpr(ue.Operand)
	}
	fl, ok := e.(*cst.FloatLit)
	if !ok || fl == nil {
		return 0, false
	}
	raw := strings.ReplaceAll(fl.Raw, "_", "")
	f, err := strconv.ParseFloat(raw, 64)
	if err != nil {
		return 0, false
	}
	if neg {
		f = -f
	}
	return f, true
}

func dedupFloats(in []float64) []float64 {
	var out []float64
	seen := make(map[uint64]bool)
	for _, f := range in {
		bits := math.Float64bits(f)
		if !seen[bits] {
			seen[bits] = true
			out = append(out, f)
		}
	}
	return out
}

// buildModuleConstIntEnv collects integer module constants in deterministic ConstOrder.
func buildModuleConstIntEnv(prog *sir.Program, modPath string) map[string]int64 {
	env := make(map[string]int64)
	if prog == nil {
		return env
	}
	mod := prog.CanonicalModule(modPath)
	if mod == nil || mod.File == nil {
		return env
	}
	constAST := make(map[string]*cst.ConstDecl)
	for _, decl := range mod.File.Decls {
		if cd, ok := decl.(*cst.ConstDecl); ok && cd != nil {
			constAST[cd.Name] = cd
		}
	}
	for _, cname := range mod.ConstOrder {
		cd := constAST[cname]
		if cd == nil || cd.Value == nil {
			continue
		}
		if v, ok := evalConstInt(cd.Value, env); ok {
			env[cname] = v
		}
	}
	return env
}

func lookupTypeWrapperAST(prog *sir.Program, modPath, name string) *cst.TypeDecl {
	if prog == nil {
		return nil
	}
	mod := prog.CanonicalModule(modPath)
	if mod == nil || mod.File == nil {
		return nil
	}
	for _, decl := range mod.File.Decls {
		if td, ok := decl.(*cst.TypeDecl); ok && td != nil && td.Name == name {
			return td
		}
	}
	return nil
}

func substSIRTypeParams(t sir.Type, params []*sir.TypeParamInfo, args []sir.Type) sir.Type {
	if t == nil || len(params) == 0 || len(args) == 0 {
		return t
	}
	t = sir.Prune(t)
	switch v := t.(type) {
	case *sir.TypeParamType:
		argIdx := 0
		for _, p := range params {
			if p == nil || p.IsEffectRow {
				continue
			}
			if p.Name == v.Name && argIdx < len(args) {
				return args[argIdx]
			}
			argIdx++
		}
		return v
	case *sir.NamedType:
		if len(v.Args) == 0 {
			return v
		}
		newArgs := make([]sir.Type, len(v.Args))
		changed := false
		for i, a := range v.Args {
			sub := substSIRTypeParams(a, params, args)
			newArgs[i] = sub
			if sub != a {
				changed = true
			}
		}
		if !changed {
			return v
		}
		return &sir.NamedType{Module: v.Module, Name: v.Name, Kind: v.Kind, Args: newArgs}
	default:
		return t
	}
}

// deriveTypeDomain derives a deterministic finite set of interp.Values for type t.
func deriveTypeDomain(
	ctx context.Context,
	prog *sir.Program,
	rt *interp.Runtime,
	t sir.Type,
	targetName string,
	clauses []cst.Expr,
	intEnv map[string]int64,
	opts L3Options,
	visited map[string]bool,
	depth int,
) valueDomain {
	if ctx != nil && ctx.Err() != nil {
		return valueDomain{status: domainCancelled, detail: ctx.Err().Error()}
	}
	if t == nil || depth > 8 {
		return valueDomain{status: domainUnbounded, detail: "unsupported or deeply recursive type"}
	}
	t = sir.Prune(t)

	switch v := t.(type) {
	case *sir.PrimType:
		switch v.Kind {
		case sir.PrimUnit:
			return valueDomain{status: domainExact, values: []interp.Value{interp.UnitValue}}
		case sir.PrimBool:
			return valueDomain{status: domainExact, values: []interp.Value{interp.FalseValue, interp.TrueValue}}
		case sir.PrimInt32:
			if targetName == "" {
				return valueDomain{status: domainUnbounded, detail: "unconstrained Int32 domain"}
			}
			idom := extractIntDomain(targetName, clauses, intEnv)
			nums, capped, ok := materializeIntDomain(idom, math.MinInt32, math.MaxInt32, opts.MaxDomainPerParam)
			if !ok {
				return valueDomain{status: domainUnbounded, detail: fmt.Sprintf("unconstrained Int32 parameter `%s`", targetName)}
			}
			vals := make([]interp.Value, len(nums))
			for i, n := range nums {
				vals[i] = interp.Int32Val(int32(n))
			}
			st := domainExact
			detail := ""
			if capped {
				st = domainBoundCap
				detail = fmt.Sprintf("Int32 domain for `%s` exceeds MaxDomainPerParam (%d)", targetName, opts.MaxDomainPerParam)
			}
			return valueDomain{status: st, values: vals, detail: detail}
		case sir.PrimInt64:
			if targetName == "" {
				return valueDomain{status: domainUnbounded, detail: "unconstrained Int64 domain"}
			}
			idom := extractIntDomain(targetName, clauses, intEnv)
			nums, capped, ok := materializeIntDomain(idom, math.MinInt64, math.MaxInt64, opts.MaxDomainPerParam)
			if !ok {
				return valueDomain{status: domainUnbounded, detail: fmt.Sprintf("unconstrained Int64 parameter `%s`", targetName)}
			}
			vals := make([]interp.Value, len(nums))
			for i, n := range nums {
				vals[i] = interp.Int64Val(n)
			}
			st := domainExact
			detail := ""
			if capped {
				st = domainBoundCap
				detail = fmt.Sprintf("Int64 domain for `%s` exceeds MaxDomainPerParam (%d)", targetName, opts.MaxDomainPerParam)
			}
			return valueDomain{status: st, values: vals, detail: detail}
		case sir.PrimString:
			if targetName != "" {
				if strs, ok := extractStringLiterals(targetName, clauses); ok {
					capped := false
					if len(strs) > opts.MaxDomainPerParam {
						strs = strs[:opts.MaxDomainPerParam]
						capped = true
					}
					vals := make([]interp.Value, len(strs))
					for i, s := range strs {
						vals[i] = interp.StringVal(s)
					}
					if capped {
						return valueDomain{
							status: domainBoundCap,
							values: vals,
							detail: fmt.Sprintf("String domain for `%s` exceeds MaxDomainPerParam (%d)", targetName, opts.MaxDomainPerParam),
						}
					}
					return valueDomain{status: domainExact, values: vals}
				}
			}
			return valueDomain{status: domainUnbounded, detail: fmt.Sprintf("unbounded String parameter `%s`", targetName)}
		case sir.PrimFloat64:
			if targetName != "" {
				if flts, ok := extractFloatLiterals(targetName, clauses); ok {
					capped := false
					if len(flts) > opts.MaxDomainPerParam {
						flts = flts[:opts.MaxDomainPerParam]
						capped = true
					}
					vals := make([]interp.Value, len(flts))
					for i, f := range flts {
						vals[i] = interp.Float64Val(f)
					}
					if capped {
						return valueDomain{
							status: domainBoundCap,
							values: vals,
							detail: fmt.Sprintf("Float64 domain for `%s` exceeds MaxDomainPerParam (%d)", targetName, opts.MaxDomainPerParam),
						}
					}
					return valueDomain{status: domainExact, values: vals}
				}
			}
			return valueDomain{status: domainUnbounded, detail: fmt.Sprintf("unbounded Float64 parameter `%s`", targetName)}
		case sir.PrimBytes:
			return valueDomain{status: domainUnbounded, detail: fmt.Sprintf("unbounded Bytes parameter `%s`", targetName)}
		default:
			return valueDomain{status: domainUnbounded, detail: fmt.Sprintf("unbounded primitive type `%s`", v.String())}
		}

	case *sir.NamedType:
		if inner, isOpt := sir.IsOptionType(v); isOpt {
			innerDom := deriveTypeDomain(ctx, prog, rt, inner, "", nil, intEnv, opts, visited, depth+1)
			if innerDom.status != domainExact && innerDom.status != domainBoundCap {
				return innerDom
			}
			vals := make([]interp.Value, 0, 1+len(innerDom.values))
			vals = append(vals, interp.NewNone())
			hitCap := innerDom.status == domainBoundCap
			detail := innerDom.detail
			for _, iv := range innerDom.values {
				if len(vals) >= opts.MaxDomainPerParam {
					hitCap = true
					detail = fmt.Sprintf("Option domain exceeds MaxDomainPerParam (%d)", opts.MaxDomainPerParam)
					break
				}
				vals = append(vals, interp.NewSome(iv))
			}
			st := domainExact
			if hitCap {
				st = domainBoundCap
			}
			return valueDomain{status: st, values: vals, detail: detail}
		}

		if okT, errT, isRes := sir.IsResultType(v); isRes {
			okDom := deriveTypeDomain(ctx, prog, rt, okT, "", nil, intEnv, opts, visited, depth+1)
			if okDom.status != domainExact && okDom.status != domainBoundCap {
				return okDom
			}
			errDom := deriveTypeDomain(ctx, prog, rt, errT, "", nil, intEnv, opts, visited, depth+1)
			if errDom.status != domainExact && errDom.status != domainBoundCap {
				return errDom
			}
			vals := make([]interp.Value, 0, len(okDom.values)+len(errDom.values))
			hitCap := okDom.status == domainBoundCap || errDom.status == domainBoundCap
			detail := okDom.detail
			if detail == "" {
				detail = errDom.detail
			}
			for _, ov := range okDom.values {
				if len(vals) >= opts.MaxDomainPerParam {
					hitCap = true
					detail = fmt.Sprintf("Result domain exceeds MaxDomainPerParam (%d)", opts.MaxDomainPerParam)
					break
				}
				vals = append(vals, interp.NewOk(ov))
			}
			for _, ev := range errDom.values {
				if len(vals) >= opts.MaxDomainPerParam {
					hitCap = true
					detail = fmt.Sprintf("Result domain exceeds MaxDomainPerParam (%d)", opts.MaxDomainPerParam)
					break
				}
				vals = append(vals, interp.NewErr(ev))
			}
			st := domainExact
			if hitCap {
				st = domainBoundCap
			}
			return valueDomain{status: st, values: vals, detail: detail}
		}

		if v.Module == "" && (v.Name == "List" || v.Name == "Map" || v.Name == "Set" || v.Name == "Range" || v.Name == "Task") {
			return valueDomain{status: domainUnbounded, detail: fmt.Sprintf("unbounded collection/builtin type `%s`", v.String())}
		}

		td := prog.LookupType(v.Module, v.Name)
		if td == nil {
			return valueDomain{status: domainUnbounded, detail: fmt.Sprintf("unknown type `%s`", v.String())}
		}
		typeKey := v.String()
		if visited[typeKey] {
			return valueDomain{status: domainUnbounded, detail: fmt.Sprintf("recursive type `%s` has unbounded domain", v.String())}
		}
		visited[typeKey] = true
		defer delete(visited, typeKey)

		switch td.Kind {
		case sir.SymTypeWrapper:
			innerType := substSIRTypeParams(td.InnerType, td.TypeParams, v.Args)
			typeAST := lookupTypeWrapperAST(prog, td.Module, td.Name)
			wrapperEnv := buildModuleConstIntEnv(prog, td.Module)
			var innerClauses []cst.Expr
			if typeAST != nil && typeAST.Where != nil {
				innerClauses = append(innerClauses, typeAST.Where)
			}
			// Derive inner domain from `where` constraints on `value`.
			innerDom := deriveTypeDomain(ctx, prog, rt, innerType, "value", innerClauses, wrapperEnv, opts, visited, depth+1)
			// If `where` did not bound `value` (e.g. wrapper without bounds), fall back to outer `param.value()` constraints.
			if innerDom.status == domainUnbounded && targetName != "" && len(clauses) > 0 {
				innerDom = deriveTypeDomain(ctx, prog, rt, innerType, targetName+".value()", clauses, intEnv, opts, visited, depth+1)
			}
			if innerDom.status != domainExact && innerDom.status != domainBoundCap {
				return innerDom
			}
			var vals []interp.Value
			for _, iv := range innerDom.values {
				if ctx != nil && ctx.Err() != nil {
					return valueDomain{status: domainCancelled, detail: ctx.Err().Error()}
				}
				resVal, trap := rt.EvalTypeFrom(ctx, td.Module, td.Name, v.Args, iv)
				if trap != nil {
					if trap.Code == interp.TrapCancelled {
						return valueDomain{status: domainCancelled, detail: trap.Message}
					}
					if trap.Code == interp.TrapStepLimit {
						return valueDomain{status: domainStepLimit, detail: trap.Error()}
					}
					return valueDomain{status: domainTrap, detail: trap.Error(), trap: trap}
				}
				if ev, ok := resVal.(*interp.EnumVal); ok && ev.Variant == "Ok" && len(ev.Payload) == 1 {
					vals = append(vals, ev.Payload[0])
				}
			}
			return valueDomain{status: innerDom.status, values: vals, detail: innerDom.detail}

		case sir.SymEnum:
			var vals []interp.Value
			hitCap := false
			detail := ""
			for _, vr := range td.Variants {
				if vr == nil {
					continue
				}
				if len(vr.Payload) == 0 {
					if len(vals) >= opts.MaxDomainPerParam {
						hitCap = true
						detail = fmt.Sprintf("enum `%s` domain exceeds MaxDomainPerParam (%d)", td.Name, opts.MaxDomainPerParam)
						break
					}
					vals = append(vals, &interp.EnumVal{
						Module:   td.Module,
						EnumName: td.Name,
						TypeArgs: v.Args,
						Variant:  vr.Name,
					})
					continue
				}
				payloadDoms := make([][]interp.Value, len(vr.Payload))
				for i, pt := range vr.Payload {
					subT := substSIRTypeParams(pt, td.TypeParams, v.Args)
					pd := deriveTypeDomain(ctx, prog, rt, subT, "", nil, intEnv, opts, visited, depth+1)
					if pd.status != domainExact && pd.status != domainBoundCap {
						return pd
					}
					if pd.status == domainBoundCap {
						hitCap = true
						if detail == "" {
							detail = pd.detail
						}
					}
					payloadDoms[i] = pd.values
				}
				combos, capped := cartesianValues(payloadDoms, opts.MaxDomainPerParam-len(vals))
				if capped {
					hitCap = true
					detail = fmt.Sprintf("enum `%s` domain exceeds MaxDomainPerParam (%d)", td.Name, opts.MaxDomainPerParam)
				}
				for _, pl := range combos {
					vals = append(vals, &interp.EnumVal{
						Module:   td.Module,
						EnumName: td.Name,
						TypeArgs: v.Args,
						Variant:  vr.Name,
						Payload:  pl,
					})
				}
				if len(vals) >= opts.MaxDomainPerParam && capped {
					break
				}
			}
			st := domainExact
			if hitCap {
				st = domainBoundCap
			}
			return valueDomain{status: st, values: vals, detail: detail}

		case sir.SymStruct:
			fieldDoms := make([][]interp.Value, len(td.Fields))
			hitCap := false
			detail := ""
			for i, f := range td.Fields {
				subT := substSIRTypeParams(f.Type, td.TypeParams, v.Args)
				fieldTarget := ""
				if targetName != "" {
					fieldTarget = targetName + "." + f.Name
				}
				fd := deriveTypeDomain(ctx, prog, rt, subT, fieldTarget, clauses, intEnv, opts, visited, depth+1)
				if fd.status != domainExact && fd.status != domainBoundCap {
					return fd
				}
				if fd.status == domainBoundCap {
					hitCap = true
					if detail == "" {
						detail = fd.detail
					}
				}
				fieldDoms[i] = fd.values
			}
			combos, capped := cartesianValues(fieldDoms, opts.MaxDomainPerParam)
			if capped {
				hitCap = true
				detail = fmt.Sprintf("struct `%s` domain exceeds MaxDomainPerParam (%d)", td.Name, opts.MaxDomainPerParam)
			}
			vals := make([]interp.Value, len(combos))
			for i, combo := range combos {
				fields := make([]interp.NamedField, len(td.Fields))
				for j, f := range td.Fields {
					fields[j] = interp.NamedField{Name: f.Name, Val: combo[j]}
				}
				vals[i] = &interp.StructVal{
					Module:   td.Module,
					Name:     td.Name,
					TypeArgs: v.Args,
					Fields:   fields,
				}
			}
			st := domainExact
			if hitCap {
				st = domainBoundCap
			}
			return valueDomain{status: st, values: vals, detail: detail}

		default:
			return valueDomain{status: domainUnbounded, detail: fmt.Sprintf("unbounded nominal type `%s`", v.String())}
		}

	default:
		return valueDomain{status: domainUnbounded, detail: fmt.Sprintf("unbounded type `%s`", t.String())}
	}
}

func cartesianValues(parts [][]interp.Value, maxOut int) ([][]interp.Value, bool) {
	if maxOut <= 0 {
		if len(parts) == 0 {
			return nil, true
		}
		for _, p := range parts {
			if len(p) == 0 {
				return nil, false
			}
		}
		return nil, true
	}
	if len(parts) == 0 {
		return [][]interp.Value{{}}, false
	}
	for _, p := range parts {
		if len(p) == 0 {
			return nil, false
		}
	}
	var out [][]interp.Value
	capped := false
	cur := make([]interp.Value, len(parts))
	var rec func(idx int)
	rec = func(idx int) {
		if capped {
			return
		}
		if idx == len(parts) {
			if len(out) >= maxOut {
				capped = true
				return
			}
			row := make([]interp.Value, len(cur))
			copy(row, cur)
			out = append(out, row)
			return
		}
		for _, v := range parts[idx] {
			cur[idx] = v
			rec(idx + 1)
			if capped {
				return
			}
		}
	}
	rec(0)
	return out, capped
}

// bindValueToIntEnv adds any integer binding (direct or wrapped/struct fields) of val to env.
func bindValueToIntEnv(env map[string]int64, name string, val interp.Value) {
	switch v := val.(type) {
	case interp.Int32Val:
		env[name] = int64(v)
	case interp.Int64Val:
		env[name] = int64(v)
	case *interp.WrappedVal:
		if v != nil {
			switch iv := v.Inner.(type) {
			case interp.Int32Val:
				env[name+".value()"] = int64(iv)
				env[name] = int64(iv)
			case interp.Int64Val:
				env[name+".value()"] = int64(iv)
				env[name] = int64(iv)
			}
		}
	case *interp.StructVal:
		if v != nil {
			for _, f := range v.Fields {
				bindValueToIntEnv(env, name+"."+f.Name, f.Val)
			}
		}
	}
}

// enumerateParamDomains derives deterministic dependent parameter tuples for params under clauses.
func enumerateParamDomains(
	ctx context.Context,
	prog *sir.Program,
	rt *interp.Runtime,
	params []*sir.ParamInfo,
	clauses []cst.Expr,
	baseIntEnv map[string]int64,
	opts L3Options,
) tupleDomain {
	if len(params) == 0 {
		return tupleDomain{status: domainExact, tuples: [][]interp.Value{{}}}
	}

	var tuples [][]interp.Value
	hitCap := false
	capDetail := ""
	curArgs := make([]interp.Value, len(params))

	// Clone baseIntEnv via deterministic copy helper (we never iterate baseIntEnv directly;
	// callers build a fresh env slice/map for us). Here we maintain a scoped stack of keys to undo.
	env := baseIntEnv
	if env == nil {
		env = make(map[string]int64)
	}

	var termStatus domainStatus = domainExact
	var termDetail string
	var termTrap *interp.TrapError

	var rec func(idx int)
	rec = func(idx int) {
		if termStatus != domainExact {
			return
		}
		if ctx != nil && ctx.Err() != nil {
			termStatus = domainCancelled
			termDetail = ctx.Err().Error()
			return
		}
		if idx == len(params) {
			if len(tuples) >= opts.MaxCombinationsPerAction {
				hitCap = true
				capDetail = fmt.Sprintf("action parameter combinations exceed MaxCombinationsPerAction (%d)", opts.MaxCombinationsPerAction)
				return
			}
			row := make([]interp.Value, len(curArgs))
			for i, a := range curArgs {
				if a != nil {
					row[i] = a.Clone()
				}
			}
			tuples = append(tuples, row)
			return
		}

		p := params[idx]
		visited := make(map[string]bool)
		dom := deriveTypeDomain(ctx, prog, rt, p.Type, p.Name, clauses, env, opts, visited, 0)
		switch dom.status {
		case domainCancelled, domainStepLimit, domainTrap, domainUnbounded:
			termStatus = dom.status
			termDetail = dom.detail
			termTrap = dom.trap
			return
		case domainBoundCap:
			hitCap = true
			if capDetail == "" {
				capDetail = dom.detail
			}
		}

		for _, val := range dom.values {
			if termStatus != domainExact {
				return
			}
			if len(tuples) >= opts.MaxCombinationsPerAction {
				hitCap = true
				capDetail = fmt.Sprintf("action parameter combinations exceed MaxCombinationsPerAction (%d)", opts.MaxCombinationsPerAction)
				return
			}
			curArgs[idx] = val
			// Save previous int bindings if shadowed, bind, recurse, restore.
			prevDirect, hadDirect := env[p.Name]
			prevValCall, hadValCall := env[p.Name+".value()"]
			bindValueToIntEnv(env, p.Name, val)
			rec(idx + 1)
			if hadDirect {
				env[p.Name] = prevDirect
			} else {
				delete(env, p.Name)
			}
			if hadValCall {
				env[p.Name+".value()"] = prevValCall
			} else {
				delete(env, p.Name+".value()")
			}
		}
	}

	rec(0)

	if termStatus != domainExact {
		return tupleDomain{status: termStatus, detail: termDetail, trap: termTrap}
	}
	st := domainExact
	if hitCap {
		st = domainBoundCap
	}
	return tupleDomain{status: st, tuples: tuples, detail: capDetail}
}
