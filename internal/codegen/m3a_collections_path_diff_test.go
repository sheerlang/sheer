package codegen_test

import (
	"fmt"
	"path"
	"slices"
	"strings"
	"testing"
)

func sheerInt32ListLit(xs []int32) string {
	if len(xs) == 0 {
		return "[]"
	}
	parts := make([]string, len(xs))
	for i, v := range xs {
		parts[i] = fmt.Sprintf("%d", v)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func sheerInt64ListLit(xs []int64) string {
	if len(xs) == 0 {
		return "[]"
	}
	parts := make([]string, len(xs))
	for i, v := range xs {
		parts[i] = fmt.Sprintf("%d", v)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func sheerStringListLit(xs []string) string {
	if len(xs) == 0 {
		return "[]"
	}
	parts := make([]string, len(xs))
	for i, v := range xs {
		parts[i] = sheerStringLit(v)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func TestM3A_CollectionsPath_DequeAndMVSDiff(t *testing.T) {
	src := `module app.m3a_collections_deque_test

import std.collections.{Pair, Deque}

@test
fn testDequeEmptySingleAndClear() {
    let mut d: Deque<Int32> = Deque.new()
    assert d.len() == 0
    assert d.isEmpty()
    assert d.peekFront() == None
    assert d.peekBack() == None
    let p0 = d.popFront()
    let p1 = d.popBack()
    assert p0 == None
    assert p1 == None
    let emptyWant: List<Int32> = []
    assert d.toList() == emptyWant

    d.pushBack(42)
    assert d.len() == 1
    assert !d.isEmpty()
    assert d.peekFront() == Some(42)
    assert d.peekBack() == Some(42)
    assert d.toList() == [42]
    let p2 = d.popFront()
    assert p2 == Some(42)
    assert d.isEmpty()
    let p3 = d.popBack()
    assert p3 == None

    d.pushFront(99)
    assert d.len() == 1
    assert d.peekFront() == Some(99)
    assert d.peekBack() == Some(99)
    let p4 = d.popBack()
    assert p4 == Some(99)
    assert d.isEmpty()

    d.pushBack(1)
    d.pushFront(0)
    d.pushBack(2)
    assert d.len() == 3
    d.clear()
    assert d.len() == 0
    assert d.isEmpty()
    assert d.peekFront() == None
    assert d.peekBack() == None
    assert d.toList() == emptyWant
}

@test
fn testDequeRebalancingFromListAndMVS() {
    let mut d: Deque<Int32> = Deque.fromList([10, 20, 30, 40])
    assert d.len() == 4
    assert !d.isEmpty()
    assert d.peekFront() == Some(10)
    assert d.peekBack() == Some(40)
    assert d.toList() == [10, 20, 30, 40]

    let pf1 = d.popFront()
    assert pf1 == Some(10)
    assert d.peekFront() == Some(20)
    assert d.peekBack() == Some(40)
    assert d.toList() == [20, 30, 40]

    let pb1 = d.popBack()
    assert pb1 == Some(40)
    assert d.peekFront() == Some(20)
    assert d.peekBack() == Some(30)
    assert d.toList() == [20, 30]

    d.pushFront(15)
    d.pushBack(35)
    assert d.len() == 4
    assert d.toList() == [15, 20, 30, 35]

    let snap = d
    let pb2 = d.popBack()
    let pb3 = d.popBack()
    let pb4 = d.popBack()
    let pb5 = d.popBack()
    let pb6 = d.popBack()
    assert pb2 == Some(35)
    assert pb3 == Some(30)
    assert pb4 == Some(20)
    assert pb5 == Some(15)
    assert pb6 == None
    assert d.isEmpty()

    assert snap.len() == 4
    assert snap.toList() == [15, 20, 30, 35]
    assert snap.peekFront() == Some(15)
    assert snap.peekBack() == Some(35)

    let mut q: Deque<String> = Deque.new()
    q.pushFront("b")
    q.pushFront("a")
    assert q.peekFront() == Some("a")
    assert q.peekBack() == Some("b")
    let qb1 = q.popBack()
    assert qb1 == Some("b")
    q.pushBack("c")
    q.pushFront("z")
    assert q.toList() == ["z", "a", "c"]
    let qf1 = q.popFront()
    let qf2 = q.popFront()
    let qf3 = q.popFront()
    let qf4 = q.popFront()
    assert qf1 == Some("z")
    assert qf2 == Some("a")
    assert qf3 == Some("c")
    assert qf4 == None
}

@test
fn testDequeLargeAlternatingSequence() {
    let mut d: Deque<Pair<Int32, Int32>> = Deque.new()
    let mut i: Int32 = 0
    while i < 50 {
        d.pushBack(Pair { first: i, second: i * 10 })
        i += 1
    }
    assert d.len() == 50
    let mut j: Int32 = 0
    while j < 25 {
        let popped = d.popFront()
        assert popped == Some(Pair { first: j, second: j * 10 })
        j += 1
    }
    assert d.len() == 25
    let mut k: Int32 = 50
    while k < 75 {
        d.pushBack(Pair { first: k, second: k * 10 })
        k += 1
    }
    let mut m: Int32 = 24
    while m >= 0 {
        d.pushFront(Pair { first: m, second: m * 10 })
        m -= 1
    }
    assert d.len() == 75
    let allItems = d.toList()
    assert allItems.len() == 75
    let mut idx: Int32 = 0
    while idx < 75 {
        assert allItems[idx] == Pair { first: idx, second: idx * 10 }
        idx += 1
    }
    let mut backIdx: Int32 = 74
    while backIdx >= 0 {
        let popped = d.popBack()
        assert popped == Some(Pair { first: backIdx, second: backIdx * 10 })
        backIdx -= 1
    }
    assert d.isEmpty()
}
`
	prog := checkSingleTestProg(t, src, "domain", true)
	assertDiffTestProgram(t, prog, nil)
}

func TestM3A_CollectionsPath_SlicesOracleDiff(t *testing.T) {
	var sb strings.Builder
	sb.WriteString(`module app.m3a_collections_slices_oracle_test

import std.collections.{
    Pair, SearchResult,
    reverse, sort, sortInt32, sortInt64, sortString, sortBy, isSorted,
    binarySearch, binarySearchInt32, binarySearchInt64, binarySearchString, binarySearchBy,
    dedup, dedupConsecutive, dedupBy,
    chunk, zip, map, filter, fold, any, all
}

@test
fn testSortReverseIsSortedAndCompactInt32Oracle() {
`)

	int32Cases := [][]int32{
		{},
		{42},
		{2, 1},
		{1, 2},
		{3, 1, 2},
		{5, 4, 3, 2, 1},
		{1, 2, 3, 4, 5},
		{7, 3, 7, 1, 3, 7, 1},
		{13, -5, 0, 99, -100, 7, 7, 2, 8, -1, 4, 0, 12},
		{
			33, 12, 5, 19, 1, 27, 8, 14, 30, 3, 22,
			9, 17, 25, 0, 31, 6, 15, 29, 2, 20, 11,
			24, 4, 18, 28, 7, 16, 26, 10, 21, 13, 23,
		},
		{-2147483648, 2147483647, 0, -1, 1, -2147483648, 2147483647},
		{5, 5, 5, 5, 5},
	}

	for idx, xs := range int32Cases {
		sorted := slices.Clone(xs)
		slices.Sort(sorted)

		rev := slices.Clone(xs)
		slices.Reverse(rev)

		comp := slices.Compact(slices.Clone(xs))
		isOrd := slices.IsSorted(xs)

		fmt.Fprintf(&sb, "    let xs%d: List<Int32> = %s\n", idx, sheerInt32ListLit(xs))
		fmt.Fprintf(&sb, "    let wantSort%d: List<Int32> = %s\n", idx, sheerInt32ListLit(sorted))
		fmt.Fprintf(&sb, "    let wantRev%d: List<Int32> = %s\n", idx, sheerInt32ListLit(rev))
		fmt.Fprintf(&sb, "    let wantComp%d: List<Int32> = %s\n", idx, sheerInt32ListLit(comp))
		fmt.Fprintf(&sb, "    assert isSorted(xs%d) == %v\n", idx, isOrd)
		fmt.Fprintf(&sb, "    assert sort(xs%d) == wantSort%d\n", idx, idx)
		fmt.Fprintf(&sb, "    assert sortInt32(xs%d) == wantSort%d\n", idx, idx)
		fmt.Fprintf(&sb, "    assert isSorted(wantSort%d)\n", idx)
		fmt.Fprintf(&sb, "    assert reverse(xs%d) == wantRev%d\n", idx, idx)
		fmt.Fprintf(&sb, "    assert dedupConsecutive(xs%d) == wantComp%d\n", idx, idx)
	}

	sb.WriteString(`}

@test
fn testSortAndBinarySearchInt64AndStringOracle() {
`)

	int64Cases := [][]int64{
		{},
		{1000000000000},
		{9000000000000, -9000000000000, 0, 42, -9000000000000, 42, 7},
		{-9223372036854775808, 9223372036854775807, -1, 0, 1},
	}
	for idx, xs := range int64Cases {
		sorted := slices.Clone(xs)
		slices.Sort(sorted)
		fmt.Fprintf(&sb, "    let l64_%d: List<Int64> = %s\n", idx, sheerInt64ListLit(xs))
		fmt.Fprintf(&sb, "    let s64_%d: List<Int64> = %s\n", idx, sheerInt64ListLit(sorted))
		fmt.Fprintf(&sb, "    assert sortInt64(l64_%d) == s64_%d\n", idx, idx)
		fmt.Fprintf(&sb, "    assert sort(l64_%d) == s64_%d\n", idx, idx)
	}

	strCases := [][]string{
		{},
		{"only"},
		{"pear", "apple", "fig", "apple", "banana", "cherry", "date"},
		{"z", "a", "m", "aa", "ab", "a", ""},
	}
	for idx, xs := range strCases {
		sorted := slices.Clone(xs)
		slices.Sort(sorted)
		fmt.Fprintf(&sb, "    let ls_%d: List<String> = %s\n", idx, sheerStringListLit(xs))
		fmt.Fprintf(&sb, "    let ss_%d: List<String> = %s\n", idx, sheerStringListLit(sorted))
		fmt.Fprintf(&sb, "    assert sortString(ls_%d) == ss_%d\n", idx, idx)
		fmt.Fprintf(&sb, "    assert sort(ls_%d) == ss_%d\n", idx, idx)
	}

	// Exhaustive binarySearch oracle tests against slices.BinarySearch (including leftmost duplicates!)
	bsInt32Lists := [][]int32{
		{},
		{10},
		{1, 2, 2, 2, 3, 5, 5, 9},
		{-10, -10, 0, 4, 4, 4, 4, 100},
	}
	bsInt32Targets := []int32{-100, -10, -1, 0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 100, 101}
	for li, lst := range bsInt32Lists {
		fmt.Fprintf(&sb, "    let bs32_%d: List<Int32> = %s\n", li, sheerInt32ListLit(lst))
		for _, target := range bsInt32Targets {
			pos, found := slices.BinarySearch(lst, target)
			want := fmt.Sprintf("SearchResult.NotFound(%d)", pos)
			if found {
				want = fmt.Sprintf("SearchResult.Found(%d)", pos)
			}
			fmt.Fprintf(&sb, "    assert binarySearch(sorted: bs32_%d, target: %d) == %s\n", li, target, want)
			fmt.Fprintf(&sb, "    assert binarySearchInt32(sorted: bs32_%d, target: %d) == %s\n", li, target, want)
		}
	}

	bsInt64 := []int64{-5000000000, 0, 0, 7, 9000000000}
	fmt.Fprintf(&sb, "    let bs64: List<Int64> = %s\n", sheerInt64ListLit(bsInt64))
	for _, target := range []int64{-9000000000, -5000000000, -1, 0, 5, 7, 9000000000, 9000000001} {
		pos, found := slices.BinarySearch(bsInt64, target)
		want := fmt.Sprintf("SearchResult.NotFound(%d)", pos)
		if found {
			want = fmt.Sprintf("SearchResult.Found(%d)", pos)
		}
		fmt.Fprintf(&sb, "    assert binarySearchInt64(sorted: bs64, target: %d) == %s\n", target, want)
	}

	bsStr := []string{"", "alpha", "beta", "beta", "beta", "delta", "omega"}
	fmt.Fprintf(&sb, "    let bsStr: List<String> = %s\n", sheerStringListLit(bsStr))
	for _, target := range []string{"", "a", "alpha", "beta", "charlie", "delta", "omega", "zzz"} {
		pos, found := slices.BinarySearch(bsStr, target)
		want := fmt.Sprintf("SearchResult.NotFound(%d)", pos)
		if found {
			want = fmt.Sprintf("SearchResult.Found(%d)", pos)
		}
		fmt.Fprintf(&sb, "    assert binarySearchString(sorted: bsStr, target: %s) == %s\n", sheerStringLit(target), want)
	}

	sb.WriteString(`}

@test
fn testSortByStabilityAndBinarySearchBy() {
    let pairs: List<Pair<Int32, Int32>> = [
        Pair { first: 3, second: 0 },
        Pair { first: 1, second: 1 },
        Pair { first: 2, second: 2 },
        Pair { first: 1, second: 3 },
        Pair { first: 3, second: 4 },
        Pair { first: 2, second: 5 },
        Pair { first: 1, second: 6 },
        Pair { first: 0, second: 7 },
        Pair { first: 2, second: 8 },
        Pair { first: 3, second: 9 },
        Pair { first: 0, second: 10 },
        Pair { first: 1, second: 11 },
        Pair { first: 2, second: 12 },
    ]
    let sortedPairs = sortBy(items: pairs, cmp: (a, b) => a.first - b.first)
    assert sortedPairs == [
        Pair { first: 0, second: 7 },
        Pair { first: 0, second: 10 },
        Pair { first: 1, second: 1 },
        Pair { first: 1, second: 3 },
        Pair { first: 1, second: 6 },
        Pair { first: 1, second: 11 },
        Pair { first: 2, second: 2 },
        Pair { first: 2, second: 5 },
        Pair { first: 2, second: 8 },
        Pair { first: 2, second: 12 },
        Pair { first: 3, second: 0 },
        Pair { first: 3, second: 4 },
        Pair { first: 3, second: 9 },
    ]

    let mut bigPairs: List<Pair<Int32, Int32>> = List.new()
    let mut i: Int32 = 0
    while i < 33 {
        bigPairs.push(Pair { first: (33 - i) % 5, second: i })
        i += 1
    }
    let bigSorted = sortBy(items: bigPairs, cmp: (a, b) => a.first - b.first)
    assert bigSorted.len() == 33
    let mut k: Int32 = 1
    while k < 33 {
        let prev = bigSorted[k - 1]
        let cur = bigSorted[k]
        assert prev.first <= cur.first
        if prev.first == cur.first {
            assert prev.second < cur.second
        }
        k += 1
    }

    assert binarySearchBy(sorted: sortedPairs, cmp: (p) => p.first - 1) == SearchResult.Found(2)
    assert binarySearchBy(sorted: sortedPairs, cmp: (p) => p.first - 2) == SearchResult.Found(6)
    assert binarySearchBy(sorted: sortedPairs, cmp: (p) => p.first - 3) == SearchResult.Found(10)
    assert binarySearchBy(sorted: sortedPairs, cmp: (p) => p.first - 4) == SearchResult.NotFound(13)
    assert binarySearchBy(sorted: sortedPairs, cmp: (p) => p.first - (-1)) == SearchResult.NotFound(0)
}

@test
fn testDedupChunkZipAndHigherOrderPure() {
    let emptyInt: List<Int32> = []
    let dedupIn: List<Int32> = [3, 1, 2, 1, 3, 4, 2, 5, 4]
    assert dedup(emptyInt) == emptyInt
    assert dedup(dedupIn) == [3, 1, 2, 4, 5]
    assert dedup(["b", "a", "b", "c", "a"]) == ["b", "a", "c"]

    let consecIn: List<Int32> = [1, 1, 2, 2, 2, 1, 1, 3]
    assert dedupConsecutive(emptyInt) == emptyInt
    assert dedupConsecutive(consecIn) == [1, 2, 1, 3]

    let modPairs: List<Pair<Int32, String>> = [
        Pair { first: 1, second: "first-1" },
        Pair { first: 2, second: "first-2" },
        Pair { first: 1, second: "dup-1" },
        Pair { first: 3, second: "first-3" },
        Pair { first: 2, second: "dup-2" },
    ]
    let modDedup = dedupBy(items: modPairs, eq: (a, b) => a.first == b.first)
    assert modDedup == [
        Pair { first: 1, second: "first-1" },
        Pair { first: 2, second: "first-2" },
        Pair { first: 3, second: "first-3" },
    ]

    let emptyChunks: List<List<Int32>> = []
    let ch5: List<Int32> = [1, 2, 3, 4, 5]
    let ch4: List<Int32> = [1, 2, 3, 4]
    let ch3: List<Int32> = [1, 2, 3]
    assert chunk(items: emptyInt, size: 3) == emptyChunks
    assert chunk(items: ch5, size: 2) == [[1, 2], [3, 4], [5]]
    assert chunk(items: ch4, size: 2) == [[1, 2], [3, 4]]
    assert chunk(items: ch3, size: 1) == [[1], [2], [3]]
    assert chunk(items: ch3, size: 10) == [[1, 2, 3]]

    let emptyPairs: List<Pair<Int32, String>> = []
    let emptyStr: List<String> = []
    let zLeft2: List<Int32> = [1, 2]
    let zLeft3: List<Int32> = [1, 2, 3]
    let zLeft10: List<Int32> = [10, 20]
    assert zip(left: emptyInt, right: ["a"]) == emptyPairs
    assert zip(left: zLeft2, right: emptyStr) == emptyPairs
    assert zip(left: zLeft3, right: ["a", "b"]) == [
        Pair { first: 1, second: "a" },
        Pair { first: 2, second: "b" },
    ]
    assert zip(left: zLeft10, right: ["x", "y", "z"]) == [
        Pair { first: 10, second: "x" },
        Pair { first: 20, second: "y" },
    ]

    let mapIn: List<Int32> = [1, 2, 3, 4]
    assert map(items: mapIn, f: (x) => x * 10) == [10, 20, 30, 40]
    assert map(items: emptyInt, f: (x) => x + 1) == emptyInt

    let filtIn: List<Int32> = [1, 2, 3, 4, 5, 6]
    assert filter(items: filtIn, pred: (x) => x % 2 == 0) == [2, 4, 6]
    assert filter(items: emptyInt, pred: (x) => x > 0) == emptyInt

    let foldInit10: Int32 = 10
    let foldInit7: Int32 = 7
    assert fold(items: mapIn, init: foldInit10, f: (acc, x) => acc + x) == 20
    assert fold(items: emptyInt, init: foldInit7, f: (acc, x) => acc + x) == 7

    let anyYes: List<Int32> = [1, 3, 4, 7]
    let anyNo: List<Int32> = [1, 3, 5, 7]
    assert any(items: anyYes, pred: (x) => x % 2 == 0)
    assert !any(items: anyNo, pred: (x) => x % 2 == 0)
    assert !any(items: emptyInt, pred: (x) => x > 0)

    let allYes: List<Int32> = [2, 4, 6]
    let allNo: List<Int32> = [2, 3, 6]
    assert all(items: allYes, pred: (x) => x % 2 == 0)
    assert !all(items: allNo, pred: (x) => x % 2 == 0)
    assert all(items: emptyInt, pred: (x) => x > 0)
}
`)

	prog := checkSingleTestProg(t, sb.String(), "domain", true)
	assertDiffTestProgram(t, prog, nil)
}

func TestM3A_CollectionsPath_EffectfulHigherOrderDiff(t *testing.T) {
	src := `module app.m3a_collections_effectful_test

import std.collections.{
    SearchResult,
    sortBy, binarySearchBy, dedupBy, map, filter, fold, any, all
}

actor Counter(start: Int32) {
    state count: Int32 = start

    @exclusive
    pub fn bump(self) -> Int32 {
        self.count = self.count + 1
        return self.count
    }

    @exclusive
    pub fn value(self) -> Int32 {
        return self.count
    }
}

@test
fn testEffectfulHigherOrderCollections() {
    let ctr = Counter(0)

    let sorted = sortBy(items: [4, 1, 3, 2], cmp: (a, b) => {
        let _ = ctr.bump()
        a - b
    })
    assert sorted == [1, 2, 3, 4]
    assert ctr.value() > 0

    let beforeBs = ctr.value()
    let bsRes = binarySearchBy(sorted: sorted, cmp: (x) => {
        let _ = ctr.bump()
        x - 3
    })
    assert bsRes == SearchResult.Found(2)
    assert ctr.value() > beforeBs

    let beforeDedup = ctr.value()
    let ded = dedupBy(items: [1, 2, 1, 3, 2], eq: (a, b) => {
        let _ = ctr.bump()
        a == b
    })
    assert ded == [1, 2, 3]
    assert ctr.value() > beforeDedup

    let stepCtr = Counter(0)
    let mapped = map(items: [10, 20, 30], f: (x) => x + stepCtr.bump())
    assert mapped == [11, 22, 33]
    assert stepCtr.value() == 3

    let filtCtr = Counter(0)
    let filtered = filter(items: [1, 2, 3, 4, 5], pred: (x) => {
        let _ = filtCtr.bump()
        x > 2
    })
    assert filtered == [3, 4, 5]
    assert filtCtr.value() == 5

    let foldCtr = Counter(0)
    let total = fold(items: [10, 20, 30], init: 0, f: (acc, x) => acc + x + foldCtr.bump())
    assert total == 66
    assert foldCtr.value() == 3

    let anyCtr = Counter(0)
    assert any(items: [1, 2, 3, 4], pred: (x) => {
        let _ = anyCtr.bump()
        x == 2
    })
    assert anyCtr.value() == 2

    let allCtr = Counter(0)
    assert !all(items: [2, 4, 5, 6], pred: (x) => {
        let _ = allCtr.bump()
        x % 2 == 0
    })
    assert allCtr.value() == 3
}
`
	prog := checkSingleTestProg(t, src, "service", true)
	assertDiffTestProgram(t, prog, nil)
}

func TestM3A_CollectionsPath_StdPathOracleDiff(t *testing.T) {
	var sb strings.Builder
	sb.WriteString(`module app.m3a_std_path_oracle_test

import std.path.{
    normalizeSlashes, isAbs, clean, join, joinAll,
    dir, base, ext, stem, splitSegments, hasTraversal
}

@test
fn testPathCleanDirBaseExtIsAbsGoOracle() {
`)

	pathVectors := []string{
		"",
		".",
		"..",
		"...",
		"/",
		"//",
		"///",
		"/.",
		"/..",
		"/../..",
		"/a",
		"/a/",
		"/a/b",
		"/a/b/",
		"/a/b/../c",
		"/a/b/../../..",
		"/a//b///c/./d/..",
		"a",
		"a/",
		"a/b",
		"a/b/",
		"a/./b/",
		"./a/b",
		"a/..",
		"a/../..",
		"a/b/../../..",
		"../../a/b",
		"../a/../b",
		"//a//b//",
		".bashrc",
		".tar.gz",
		"a.tar.gz",
		"a.b/c",
		"a.",
		"a.txt",
		"a.txt/",
		"/dir/sub/file.min.js",
		"dir/.hidden",
		"日本語/ファイル.txt",
		"café/../naïve/./doc.md",
	}

	for _, p := range pathVectors {
		pLit := sheerStringLit(p)
		fmt.Fprintf(&sb, "    assert isAbs(%s) == %v\n", pLit, path.IsAbs(p))
		fmt.Fprintf(&sb, "    assert clean(%s) == %s\n", pLit, sheerStringLit(path.Clean(p)))
		fmt.Fprintf(&sb, "    assert dir(%s) == %s\n", pLit, sheerStringLit(path.Dir(p)))
		fmt.Fprintf(&sb, "    assert base(%s) == %s\n", pLit, sheerStringLit(path.Base(p)))
		fmt.Fprintf(&sb, "    assert ext(%s) == %s\n", pLit, sheerStringLit(path.Ext(p)))
	}

	sb.WriteString(`}

@test
fn testPathJoinAndJoinAllGoOracle() {
`)

	joinPairs := [][2]string{
		{"", ""},
		{"", "a"},
		{"a", ""},
		{"/", ""},
		{"", "/"},
		{"/", "a"},
		{"a", "/b"},
		{"/a", "/b"},
		{"a/b", "c/d"},
		{"a/b/", "/c/d/"},
		{"a/b", "../c"},
		{"/a/b", "../../.."},
		{"..", "a"},
		{"a", "../.."},
		{".", "."},
		{"日本語", "ファイル.txt"},
	}
	for _, pair := range joinPairs {
		want := path.Join(pair[0], pair[1])
		fmt.Fprintf(&sb, "    assert join(a: %s, b: %s) == %s\n",
			sheerStringLit(pair[0]), sheerStringLit(pair[1]), sheerStringLit(want))
	}

	joinAllCases := [][]string{
		{},
		{""},
		{"", "", ""},
		{"a"},
		{"", "a", ""},
		{"a", "", "b"},
		{"/", "a", "b", "../c"},
		{"a", "b", "c", "..", "..", "d"},
		{"..", "..", "x", "y/"},
		{"/root", "", "sub/", "/leaf.txt"},
	}
	for idx, parts := range joinAllCases {
		want := path.Join(parts...)
		fmt.Fprintf(&sb, "    let jp%d: List<String> = %s\n", idx, sheerStringListLit(parts))
		fmt.Fprintf(&sb, "    assert joinAll(jp%d) == %s\n", idx, sheerStringLit(want))
	}

	sb.WriteString(`}

@test
fn testPathNormalizeSlashesStemSplitSegmentsAndTraversal() {
    assert normalizeSlashes("") == ""
    assert normalizeSlashes("a/b/c") == "a/b/c"
    assert normalizeSlashes("a\\b\\c") == "a/b/c"
    assert normalizeSlashes("C:\\Users\\alice\\日本語\\file.txt") == "C:/Users/alice/日本語/file.txt"
    assert normalizeSlashes("\\\\server\\share\\dir") == "//server/share/dir"

    assert stem("") == "."
    assert stem(".") == "."
    assert stem("..") == ".."
    assert stem("/") == "/"
    assert stem("///") == "/"
    assert stem("foo") == "foo"
    assert stem("foo.txt") == "foo"
    assert stem("a.tar.gz") == "a.tar"
    assert stem(".bashrc") == ".bashrc"
    assert stem(".tar.gz") == ".tar"
    assert stem("foo.") == "foo"
    assert stem("/dir/sub/foo.txt/") == "foo"
    assert stem("a.b/c") == "c"
    assert stem("日本語/ドキュメント.md") == "ドキュメント"

    let emptySegs: List<String> = []
    assert splitSegments("") == emptySegs
    assert splitSegments("/") == emptySegs
    assert splitSegments("///") == emptySegs
    assert splitSegments("a") == ["a"]
    assert splitSegments("/a//b/c/") == ["a", "b", "c"]
    assert splitSegments("a/./b/../c") == ["a", ".", "b", "..", "c"]
    assert splitSegments("/日本語//café/") == ["日本語", "café"]

    assert hasTraversal("..")
    assert hasTraversal("../a")
    assert hasTraversal("a/..")
    assert hasTraversal("a/../b")
    assert hasTraversal("/../etc/passwd")
    assert hasTraversal("a\\..\\b")
    assert hasTraversal("..\\secret")
    assert !hasTraversal("")
    assert !hasTraversal(".")
    assert !hasTraversal("a/b")
    assert !hasTraversal("a..b")
    assert !hasTraversal("..hidden")
    assert !hasTraversal("hidden..")
    assert !hasTraversal("a/b..c/d")
    assert !hasTraversal("a\\b\\c")
}
`)

	prog := checkSingleTestProg(t, sb.String(), "domain", true)
	assertDiffTestProgram(t, prog, nil)
}
