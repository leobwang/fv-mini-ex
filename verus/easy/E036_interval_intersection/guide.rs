/* Guide for E036 (Interval intersection).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or overflow check fails, the ✔/✘ tree under the error (--expand-errors)
    splits it into parts. Its ✘ marks are a hint, not a proof: a part marked ✘ may hold. Confirm
    with an `assert` probe.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/easy/E036_interval_intersection/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E036` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no intervals, no lo/hi).
Assumed: Verus basics (exec fn, requires/ensures, i64, spec fn, assert), and E002 (an `if`
expression, and what each branch knows).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A point of the plane with integer coordinates.
struct Point {
    x: i64,
    y: i64,
}

// A ray on the number line: every t with start <= t.
struct Ray {
    start: i64,
}

// A pair of numbers, as a set of (at most) two values.
struct Pair {
    a: i64,
    b: i64,
}

// ==== Part R ==================================================================================

// R1 · a spec method `spec fn m(&self, …) -> bool { body }` inside `impl S { … }` is a spec fn
// whose first argument is written in front: `p.m(…)` means body with `self` replaced by p. It is
// not recursive, so the verifier unfolds it wherever it appears (in requires, ensures, assert)
// and changes the CONTEXT: knowing `p.on_diagonal()` is knowing `p.x == p.y`.
impl Point {
    spec fn on_diagonal(&self) -> bool {
        self.x == self.y
    }
}

fn r1_spec_method(p: &Point) -> (d: i64)
    requires
        p.on_diagonal(),  // ◀ R1
        -1000 <= p.x <= 1000,
    ensures
        d == 2 * p.x,
{
    // ? assert(p.x == p.y);
    p.x + p.y
}

// R2 · an exec method `fn m(&self, o: &S) -> (r: S) requires … ensures …` takes its receiver by
// reference; inside, `self.f` and `o.f` read the fields. A caller writes `p.m(&q)` (the `&self`
// borrow is automatic) and changes its CONTEXT by the method's ensures only: the body is not
// looked at. Here the caller needs the ensures clause on r.y.
impl Point {
    fn shifted(&self, d: &Point) -> (r: Point)
        requires
            -1000 <= self.x <= 1000,
            -1000 <= self.y <= 1000,
            -1000 <= d.x <= 1000,
            -1000 <= d.y <= 1000,
        ensures
            r.x == self.x + d.x,
            r.y == self.y + d.y,  // ◀ R2
    {
        Point { x: self.x + d.x, y: self.y + d.y }
    }
}

fn r2_caller() {
    let p = Point { x: 3, y: 4 };
    let q = Point { x: 10, y: 20 };
    let r = p.shifted(&q);
    // ? assert(r.x == 13);
    assert(r.y == 24);
}

// R3 · a struct literal `S { f: e1, g: e2 }` builds a value of S, and changes the CONTEXT: the
// verifier knows each field of the new value, `p.f == e1` and `p.g == e2`, and nothing else is
// needed to reason about it. A later literal assigned to the same variable replaces every field.
fn r3_literal(a: i64, b: i64) -> (p: Point)
    ensures
        p.x == b,
        p.y == a,
{
    let mut p = Point { x: a, y: b };
    // ? assert(p.x == a && p.y == b);
    p = Point { x: p.y, y: p.x };  // ◀ R3
    p
}

// R4 · `ensures forall|t: int| A(t) <==> B(t)` changes the GOAL LIST: for an arbitrary t the
// verifier proves two implications, A(t) ==> B(t) and B(t) ==> A(t). The ✔/✘ tree under a
// failure shows them as two parts, but it may put ✘ on a direction (or a part) that holds: with the
// step off it marks old(self).reaches(t), which holds. To see which direction fails, probe each
// one with assert(forall|t: int| …) before returning r, as the two probes below do. Here r must
// reach exactly the points that self reaches, except self.start itself.
impl Ray {
    spec fn reaches(&self, t: int) -> bool {
        self.start <= t
    }

    fn open(&self) -> (r: Ray)
        requires
            self.start < 1000,
        ensures
            forall|t: int| r.reaches(t) <==> self.reaches(t) && t != self.start,
    {
        let mut r = Ray { start: self.start };
        // ? assert(forall|t: int| self.reaches(t) && t != self.start ==> r.reaches(t));
        // ? assert(forall|t: int| r.reaches(t) ==> self.reaches(t) && t != self.start);
        r = Ray { start: self.start + 1 };  // ◀ R4
        r
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4: put a pair in order. Its ensures uses two spec methods (R1): r is
// sorted, and r holds exactly the values self holds (a forall with <==>, R4). The method reads
// both fields of self (R2) and builds its result with a literal (R3).
impl Pair {
    spec fn sorted(&self) -> bool {
        self.a <= self.b
    }

    spec fn has(&self, v: int) -> bool {
        v == self.a || v == self.b
    }

    fn order(&self) -> (r: Pair)
        ensures
            r.sorted(),
            forall|v: int| r.has(v) <==> self.has(v),
    {
        let mut r = Pair { a: self.a, b: self.b };
        if self.a > self.b {
            r = Pair { a: self.b, b: self.a };  // ◀ W1
        }
        // ? r = Pair { a: self.a, b: self.a };
        r
    }
}

} // verus!
