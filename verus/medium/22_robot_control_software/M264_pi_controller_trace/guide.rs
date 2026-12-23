/* Guide for M264 (Fixed-point PI controller over a trace: saturation, slew and anti-windup).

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
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/22_robot_control_software/M264_pi_controller_trace/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M264` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on an object that is not the exercise's (a water tank with one valve).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, i16/i32, Vec and v@,
spec fn, proof fn, int arithmetic in spec code).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A water tank. Each tick a valve opening x (Q8.8: one unit is 1/0x100; negative drains) changes the
// level by gain * x, also in Q8.8. The level stays in 0 ..= 0x4000: water above that spills.
struct Tank {
    gain: i32,
    level: i32,
}

impl Tank {
    spec fn ok(self) -> bool {
        0 <= self.gain <= 0x400 && 0 <= self.level <= 0x4000
    }
}

// p / 0x100, rounded toward zero.
spec fn q8(p: int) -> int {
    if p < 0 { -(-p / 0x100) } else { p / 0x100 }
}

// The level one tick later. Opaque: only its name is known until a proof reveals the body.
#[verifier::opaque]
spec fn after(gain: i32, level: int, x: i16) -> int {
    let l = level + q8(gain * x);
    if l < 0 { 0 } else if l > 0x4000 { 0x4000 } else { l }
}

// The level after the first k openings in xs, starting from tank t.
spec fn level_at(t: Tank, xs: Seq<i16>, k: int) -> int
    decreases k,
{
    if k <= 0 { t.level as int } else { after(t.gain, level_at(t, xs, k - 1), xs[k - 1]) }
}

// ==== Part R ==================================================================================

// R1 · `assert(lo <= a * b <= hi) by (nonlinear_arith) requires …;` changes the CONTEXT. The solver
// does not multiply bounds, so an exec product of two variables has an OVERFLOW goal it cannot
// prove. This assert proves the two-sided bound first, from the listed facts and the type range of
// b. A caller sees only the `ensures`, so the bound goes there too if the caller adds to the result.
fn r1_product(a: i32, b: i16) -> (r: i64)
    requires
        0 <= a <= 0x400,
    ensures
        r == a * b,
        -0x200_0000 <= r <= 0x200_0000,  // ◀ R1
{
    // ? let bad = a as i64 * b as i64;
    // ? assert(a * b <= 0x200_0000);
    assert(-0x200_0000 <= a * b <= 0x200_0000) by (nonlinear_arith) requires 0 <= a <= 0x400;  // ◀ R1
    a as i64 * b as i64
}

fn r1_use(a: i32, b: i16) -> (s: i64)
    requires
        0 <= a <= 0x400,
    ensures
        s == 5 + a * b,
{
    5 + r1_product(a, b)
}

// R2 · exec `/` on a signed integer rounds toward zero; `/` in spec code rounds down (floor).
// A spec fn with a case split on the sign says "toward zero", and the exec quotient equals it
// with no proof step. `>> 8` on a signed value has no arithmetic meaning for the verifier.
fn r2_rescale(p: i64) -> (r: i64)
    ensures
        r == q8(p as int),
{
    // ? assert(-3i64 / 2i64 == -2);
    let r = p / 0x100;
    // ? assert(r == p as int / 0x100);
    // ? let s = p >> 8; assert(s == p as int / 0x100);
    r
}

// R3 · `reveal(f);` changes the CONTEXT: the body of an opaque spec fn becomes known, from this
// line on for the rest of the function. A `proof { … }` or plain `{ … }` block around it does not end
// it; an `assert(…) by { … }` does. After an `if` the body is known only when every branch revealed
// it. A later loop body needs its own reveal, except under #[verifier::loop_isolation(false)].
// Without it, f(…) is a name with no properties.
proof fn r3_reveal(gain: i32, level: int, x: i16)
    ensures
        0 <= after(gain, level, x) <= 0x4000,
{
    // ? assert(after(gain, level, x) >= 0);
    reveal(after);  // ◀ R3
}

// R4 · `&mut self` changes the GOAL LIST: each `ensures` clause about `final(self)` (the struct at
// the return) is a goal, with `old(self)` for the struct at the start. A caller knows only those
// clauses about the new struct, so "this field is unchanged" must be a clause too.
impl Tank {
    fn r4_spill(&mut self, d: i32) -> (l: i32)
        requires
            old(self).ok(),
            0 <= d <= old(self).level,
        ensures
            l == final(self).level,
            final(self).level == old(self).level - d,
            final(self).gain == old(self).gain,  // ◀ R4
    {
        self.level = self.level - d;  // ◀ R4
        self.level
    }

    fn r4_twice(&mut self)
        requires
            old(self).ok(),
            old(self).level >= 2,
        ensures
            final(self).level == old(self).level - 2,
            final(self).gain == old(self).gain,
    {
        let a = self.r4_spill(1);
        let b = self.r4_spill(1);
        // ? assert(a == old(self).level - 1 && b == a - 1);
    }
}

// R5 · a lemma about the SPEC gives facts about the exec code. The result of an exact exec fn
// (`ensures r == after(…)`) has every property the spec fn has: prove the property once, in a
// proof fn, and call it (`proof { … }` in exec code) at the arguments in use.
proof fn r5_opening_fills(gain: i32, level: int, x: i16)
    requires
        0 <= gain,
        x >= 0,
        level <= 0x4000,  // ◀ R5
    ensures
        after(gain, level, x) >= level,
{
    assert(gain * x >= 0) by (nonlinear_arith) requires 0 <= gain, x >= 0;
    reveal(after);
}

fn r5_use(t: &Tank, x: i16, l: i32)
    requires
        t.ok(),
        x >= 0,
        l == after(t.gain, t.level as int, x),
{
    // ? assert(l >= t.level);
    proof { r5_opening_fills(t.gain, t.level as int, x); }  // ◀ R5
    assert(l >= t.level);
}

// R6 · a fact about NEIGHBOURING entries of a Vec built by push: `forall|j, k| … k == j + 1 …` with
// the two reads as trigger changes the GOAL LIST. A push adds one new pair, (w[i - 1], w[i]), so the
// verifier also needs to know how the LAST entry is related to the value pushed.
fn r6_neighbours(v: &Vec<u8>) -> (w: Vec<u64>)
    requires
        v.len() <= 1000,
    ensures
        forall|j: int, k: int| 0 <= j && k == j + 1 && k < w.len() ==> #[trigger] w[k] - #[trigger] w[j] <= 0xFF,
{
    let mut w: Vec<u64> = Vec::new();
    let mut top: u64 = 0;
    for i in 0..v.len()
        invariant
            v.len() <= 1000,
            top <= 0xFF * i,
            i > 0 ==> w@.last() == top,  // ◀ R6
            w.len() == i,
            forall|j: int, k: int| 0 <= j && k == j + 1 && k < i ==> #[trigger] w[k] - #[trigger] w[j] <= 0xFF,  // ◀ R6
    {
        top = top + v[i] as u64;
        w.push(top);
    }
    w
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4: one tick of the tank, exactly the opaque spec fn `after`.
// W2 · W1 in a loop: the level after a whole trace of openings, tied to the recursive `level_at`.
//   invariant: the tank is valid, its gain has not changed, and its level is the spec's level after
//   i ticks. `level_at(t, xs, i + 1)` unfolds one step by itself, so no assert is needed.
impl Tank {
    fn w1_tick(&mut self, x: i16)
        requires
            old(self).ok(),
        ensures
            final(self).level == after(old(self).gain, old(self).level as int, x),
            final(self).gain == old(self).gain,
            final(self).ok(),
    {
        proof { reveal(after); }  // ◀ W1
        let l = self.level as i64 + r1_product(self.gain, x) / 0x100;
        // ? assert(l as i16 == l);
        self.level = if l < 0 { 0 } else if l > 0x4000 { 0x4000 } else { l as i32 };
    }

    fn w2_trace(&mut self, xs: &Vec<i16>)
        requires
            old(self).ok(),
        ensures
            final(self).level == level_at(*old(self), xs@, xs.len() as int),
    {
        for i in 0..xs.len()
            invariant
                self.ok(),  // ◀ W2
                self.gain == old(self).gain,  // ◀ W2
                self.level == level_at(*old(self), xs@, i as int),  // ◀ W2
        {
            self.w1_tick(xs[i]);
            // ? assert(self.level == level_at(*old(self), xs@, i + 1));
            // ? assert(self.level == level_at(*self, xs@, i + 1));
        }
    }
}

} // verus!
