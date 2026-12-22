package codegen_test

import (
	"strings"
	"testing"
)

func TestM3A_Wave0_GenericBoxedValueMethodsDiff(t *testing.T) {
	src := `module app.m3a_wave0_boxed_test

pub struct Boxed<T> {
    items: List<T>,
}

pub fn Boxed.new<T>() -> Boxed<T> {
    let empty: List<T> = List.new()
    return Boxed { items: empty }
}

pub fn pushItem<T>(mut self: Boxed<T>, item: T) {
    self.items.push(item)
}

pub fn popItem<T>(mut self: Boxed<T>) -> Option<T> {
    return self.items.pop()
}

pub fn count<T>(self: Boxed<T>) -> Int64 {
    return Int64.fromInt32(self.items.len())
}

@test
fn testBoxedInt32AndMVSIsolation() {
    let mut b: Boxed<Int32> = Boxed.new()
    assert b.count() == 0
    let p0 = b.popItem()
    assert p0 == None

    b.pushItem(10)
    b.pushItem(20)
    b.pushItem(30)
    assert b.count() == 3

    let snap = b
    b.pushItem(40)
    assert b.count() == 4
    assert snap.count() == 3
    assert b != snap

    let p1 = b.popItem()
    assert p1 == Some(40)
    assert b.count() == 3
    assert b == snap

    let p2 = b.popItem()
    let p3 = b.popItem()
    let p4 = b.popItem()
    let p5 = b.popItem()
    assert p2 == Some(30)
    assert p3 == Some(20)
    assert p4 == Some(10)
    assert p5 == None
    assert b.count() == 0

    assert snap.count() == 3
    let mut snapCopy = snap
    let s1 = snapCopy.popItem()
    let s2 = snapCopy.popItem()
    let s3 = snapCopy.popItem()
    let s4 = snapCopy.popItem()
    assert s1 == Some(30)
    assert s2 == Some(20)
    assert s3 == Some(10)
    assert s4 == None
    assert snap.count() == 3
}

@test
fn testBoxedStringAndMVSIsolation() {
    let mut b: Boxed<String> = Boxed.new()
    assert b.count() == 0
    let p0 = b.popItem()
    assert p0 == None

    b.pushItem("alpha")
    b.pushItem("beta")
    assert b.count() == 2

    let snap = b
    b.pushItem("gamma")
    assert b.count() == 3
    assert snap.count() == 2
    assert b != snap

    let p1 = b.popItem()
    assert p1 == Some("gamma")
    assert b == snap
    let p2 = b.popItem()
    let p3 = b.popItem()
    let p4 = b.popItem()
    assert p2 == Some("beta")
    assert p3 == Some("alpha")
    assert p4 == None
    assert b.count() == 0

    assert snap.count() == 2
    let mut snapCopy = snap
    let s1 = snapCopy.popItem()
    let s2 = snapCopy.popItem()
    let s3 = snapCopy.popItem()
    assert s1 == Some("beta")
    assert s2 == Some("alpha")
    assert s3 == None
    assert snap.count() == 2
}
`
	prog := checkSingleTestProg(t, src, "domain", true)
	assertDiffTestProgram(t, prog, nil)
}

func TestM3A_Wave0_HigherOrderEffectRowMapWithDiff(t *testing.T) {
	src := `module app.m3a_wave0_mapwith_test

import std.time.clock.{Clock}

pub fn mapWith<A, B, effects E>(
    items: List<A>,
    f: fn(A) -> B effects { E },
) -> List<B>
    effects { E }
{
    let mut out: List<B> = List.withCapacity(items.len())
    for item in items {
        out.push(f(item))
    }
    return out
}

struct FixedClock {
    nowMs: Int64,
}

impl Clock for FixedClock {
    fn nowMillis(self) -> Int64 {
        return self.nowMs
    }
}

actor StepClock(startMs: Int64, stepMs: Int64) {
    state current: Int64 = startMs

    @exclusive
    pub fn tick(self) -> Int64 {
        let v = self.current
        self.current = self.current + stepMs
        return v
    }
}

struct StatefulClock {
    clk: StepClock,
}

impl Clock for StatefulClock effects { stateful } {
    fn nowMillis(self) -> Int64 effects { stateful } {
        return self.clk.tick()
    }
}

@test
fn testMapWithPureClosures() {
    let nums: List<Int32> = [1, 2, 3, 4]
    let doubled = mapWith(items: nums, f: (x) => x * 2)
    assert doubled == [2, 4, 6, 8]

    let labels = mapWith(items: nums, f: (x) => "item:${x}")
    assert labels == ["item:1", "item:2", "item:3", "item:4"]

    let empty: List<Int32> = []
    let emptyOut = mapWith(items: empty, f: (x) => x + 1)
    let wantEmpty: List<Int32> = []
    assert emptyOut == wantEmpty
    assert emptyOut.isEmpty()
    assert emptyOut.len() == 0
}

@test
fn testMapWithEffectfulClockClosures() {
    with { Clock: FixedClock { nowMs: 1700000000000 } } {
        let offsets: List<Int64> = [10, 20, 30]
        let stamps = mapWith(items: offsets, f: (d) => Clock.nowMillis() + d)
        assert stamps == [1700000000010, 1700000000020, 1700000000030]
    }

    let stepClk = StepClock(startMs: 100, stepMs: 5)
    with { Clock: StatefulClock { clk: stepClk } } {
        let tags = ["a", "b", "c"]
        let stamped = mapWith(items: tags, f: (tag) => {
            let ts = Clock.nowMillis()
            "${tag}@${ts}"
        })
        assert stamped == ["a@100", "b@105", "c@110"]
    }
}
`
	prog := checkSingleTestProg(t, src, "service", true)
	assertDiffTestProgram(t, prog, nil)
}

func TestM3A_Wave0_GenericOrdAndEqInterpolationDiff(t *testing.T) {
	src := `module app.m3a_wave0_ord_eq_test

pub struct Version {
    pub major: Int32,
    pub minor: Int32,
    pub label: String,
}

pub enum Priority {
    Low,
    Medium(Int32),
    High(String),
}

pub fn minOrd<T: Ord>(a: T, b: T) -> T {
    if a <= b {
        return a
    }
    return b
}

pub fn maxOrd<T: Ord>(a: T, b: T) -> T {
    if a >= b {
        return a
    }
    return b
}

pub fn ordFlags<T: Ord>(a: T, b: T) -> List<Bool> {
    return [a < b, a <= b, a > b, a >= b]
}

pub fn fmtEq<T: Eq>(actual: T, expected: T) -> Result<Unit, String> {
    if actual != expected {
        return Err("expected ` + "`" + `${expected}` + "`" + `, got ` + "`" + `${actual}` + "`" + `")
    }
    return Ok(())
}

@test
fn testMinOrdAndAllOrderingOperators() {
    assert minOrd(a: 3, b: 9) == 3
    assert minOrd(a: 9, b: 3) == 3
    assert minOrd(a: -5, b: -5) == -5
    assert maxOrd(a: -5, b: 2) == 2
    assert ordFlags(a: 3, b: 9) == [true, true, false, false]
    assert ordFlags(a: 9, b: 3) == [false, false, true, true]
    assert ordFlags(a: 5, b: 5) == [false, true, false, true]

    assert minOrd(a: "apple", b: "banana") == "apple"
    assert minOrd(a: "zebra", b: "ant") == "ant"
    assert minOrd(a: "same", b: "same") == "same"
    assert maxOrd(a: "apple", b: "banana") == "banana"
    assert ordFlags(a: "apple", b: "banana") == [true, true, false, false]
    assert ordFlags(a: "banana", b: "apple") == [false, false, true, true]
    assert ordFlags(a: "same", b: "same") == [false, true, false, true]

    let v1 = Version { major: 1, minor: 2, label: "alpha" }
    let v2 = Version { major: 1, minor: 2, label: "beta" }
    let v3 = Version { major: 2, minor: 0, label: "alpha" }
    assert minOrd(a: v1, b: v2) == v1
    assert minOrd(a: v3, b: v2) == v2
    assert minOrd(a: v1, b: v1) == v1
    assert maxOrd(a: v1, b: v3) == v3
    assert ordFlags(a: v1, b: v2) == [true, true, false, false]
    assert ordFlags(a: v3, b: v2) == [false, false, true, true]
    assert ordFlags(a: v2, b: v2) == [false, true, false, true]

    let pLow = Priority.Low
    let pMed1 = Priority.Medium(1)
    let pMed2 = Priority.Medium(2)
    let pHighA = Priority.High("a")
    let pHighB = Priority.High("b")
    assert minOrd(a: pLow, b: pMed1) == pLow
    assert minOrd(a: pMed2, b: pMed1) == pMed1
    assert minOrd(a: pHighB, b: pHighA) == pHighA
    assert maxOrd(a: pLow, b: pHighB) == pHighB
    assert ordFlags(a: pLow, b: pMed1) == [true, true, false, false]
    assert ordFlags(a: pMed2, b: pMed1) == [false, false, true, true]
    assert ordFlags(a: pHighA, b: pHighA) == [false, true, false, true]
}

@test
fn testFmtEqInterpolationParity() {
    assert fmtEq(actual: 42, expected: 42) == Ok(())
    assert fmtEq(actual: 7, expected: 42) == Err("expected ` + "`" + `42` + "`" + `, got ` + "`" + `7` + "`" + `")

    assert fmtEq(actual: "ok", expected: "ok") == Ok(())
    assert fmtEq(actual: "got-val", expected: "want-val") == Err("expected ` + "`" + `want-val` + "`" + `, got ` + "`" + `got-val` + "`" + `")

    let v1 = Version { major: 1, minor: 0, label: "a" }
    let v2 = Version { major: 1, minor: 1, label: "b" }
    assert fmtEq(actual: v1, expected: v1) == Ok(())
    match fmtEq(actual: v1, expected: v2) {
        Ok(_) => {
            assert false
        }
        Err(msg) => {
            assert msg.startsWith("expected ` + "`" + `")
            assert msg.contains("` + "`" + `, got ` + "`" + `")
        }
    }

    let p1 = Priority.Medium(10)
    let p2 = Priority.High("urgent")
    assert fmtEq(actual: p1, expected: p1) == Ok(())
    match fmtEq(actual: p1, expected: p2) {
        Ok(_) => {
            assert false
        }
        Err(msg) => {
            assert msg.startsWith("expected ` + "`" + `")
            assert msg.contains("` + "`" + `, got ` + "`" + `")
        }
    }
}
`
	prog := checkSingleTestProg(t, src, "domain", true)
	assertDiffTestProgram(t, prog, nil)
}

func TestM3A_Wave0_CombinedMainParity(t *testing.T) {
	src := `module app.main

import std.os.io.{Stdio}
import std.time.clock.{Clock}

pub struct Boxed<T> {
    items: List<T>,
}

pub fn Boxed.new<T>() -> Boxed<T> {
    let empty: List<T> = List.new()
    return Boxed { items: empty }
}

pub fn pushItem<T>(mut self: Boxed<T>, item: T) {
    self.items.push(item)
}

pub fn popItem<T>(mut self: Boxed<T>) -> Option<T> {
    return self.items.pop()
}

pub fn count<T>(self: Boxed<T>) -> Int64 {
    return Int64.fromInt32(self.items.len())
}

pub fn mapWith<A, B, effects E>(
    items: List<A>,
    f: fn(A) -> B effects { E },
) -> List<B>
    effects { E }
{
    let mut out: List<B> = List.withCapacity(items.len())
    for item in items {
        out.push(f(item))
    }
    return out
}

pub struct Tag {
    pub rank: Int32,
    pub name: String,
}

pub enum Level {
    Info,
    Warn(Int32),
}

pub fn minOrd<T: Ord>(a: T, b: T) -> T {
    if a <= b {
        return a
    }
    return b
}

pub fn fmtEq<T: Eq>(actual: T, expected: T) -> Result<Unit, String> {
    if actual != expected {
        return Err("expected ` + "`" + `${expected}` + "`" + `, got ` + "`" + `${actual}` + "`" + `")
    }
    return Ok(())
}

struct ConstClock {
    ms: Int64,
}

impl Clock for ConstClock {
    fn nowMillis(self) -> Int64 {
        return self.ms
    }
}

pub fn main()
    effects { Stdio }
{
    let mut bi: Boxed<Int32> = Boxed.new()
    bi.pushItem(1)
    bi.pushItem(2)
    let snapI = bi
    bi.pushItem(3)
    let popI = bi.popItem()
    let ci = bi.count()
    let si = snapI.count()
    Stdio.println("boxI:ci=${ci},si=${si},pop=${popI}")

    let mut bs: Boxed<String> = Boxed.new()
    bs.pushItem("x")
    let snapS = bs
    bs.pushItem("y")
    let popS = bs.popItem()
    let cs = bs.count()
    let ss = snapS.count()
    Stdio.println("boxS:cs=${cs},ss=${ss},pop=${popS}")

    let pureMapped = mapWith(items: [2, 3], f: (n) => n * n)
    Stdio.println("pure=${pureMapped}")

    let logged = mapWith(items: ["one", "two"], f: (s) => {
        Stdio.println("visit:${s}")
        s.len()
    })
    Stdio.println("logged=${logged}")

    with { Clock: ConstClock { ms: 500 } } {
        let clocked = mapWith(items: [1, 2], f: (n) => {
            let t = Clock.nowMillis()
            let v = t + Int64.fromInt32(n)
            Stdio.println("tick:${v}")
            v
        })
        Stdio.println("clocked=${clocked}")
    }

    let mi = minOrd(a: 8, b: 3)
    let ms = minOrd(a: "pear", b: "fig")
    let mt = minOrd(a: Tag { rank: 2, name: "b" }, b: Tag { rank: 1, name: "z" })
    let ml = minOrd(a: Level.Warn(5), b: Level.Info)
    Stdio.println("min:${mi}|${ms}|${mt}|${ml}")

    let eqInt = fmtEq(actual: 1, expected: 2)
    let eqStr = fmtEq(actual: "bad", expected: "good")
    let eqTag = fmtEq(actual: Tag { rank: 1, name: "a" }, expected: Tag { rank: 2, name: "b" })
    let eqLvl = fmtEq(actual: Level.Info, expected: Level.Warn(9))
    Stdio.println("eqInt=${eqInt}")
    Stdio.println("eqStr=${eqStr}")
    Stdio.println("eqTag=${eqTag}")
    Stdio.println("eqLvl=${eqLvl}")
}
`
	prog := checkSingleTestProg(t, src, "service", false)
	stdout, stderr, exitCode := assertDiffMainProgram(t, prog, "app.main", nil, nil)
	if exitCode != 0 || stderr != "" {
		t.Fatalf("unexpected exit=%d stderr=%q stdout=%q", exitCode, stderr, stdout)
	}
	wantLines := []string{
		"boxI:ci=2,si=2,pop=Some(3)",
		"boxS:cs=1,ss=1,pop=Some(y)",
		"pure=[4, 9]",
		"visit:one",
		"visit:two",
		"logged=[3, 3]",
		"tick:501",
		"tick:502",
		"clocked=[501, 502]",
	}
	for _, want := range wantLines {
		if !strings.Contains(stdout, want) {
			t.Errorf("stdout missing expected line %q\nfull stdout:\n%s", want, stdout)
		}
	}
	if !strings.Contains(stdout, "expected `2`, got `1`") {
		t.Errorf("stdout missing formatted int mismatch:\n%s", stdout)
	}
	if !strings.Contains(stdout, "expected `good`, got `bad`") {
		t.Errorf("stdout missing formatted string mismatch:\n%s", stdout)
	}
}
