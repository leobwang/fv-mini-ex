/* Guide for H147 (tf2 lookup in a static transform tree).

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
  - From a terminal: `tools/check-file verus/hard/22_robot_control_software/H147_tf2_static_lookup/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H147` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on an object that is not the exercise's (tolls added up along a road).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, Vec and v@,
spec fn, proof fn, structs, int arithmetic in spec code).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A slide places a ruler along a line: it may flip the ruler, then shifts it by off. S1 is the
// spec version, Slide the machine version. place(s, x) is where the ruler's mark x ends up.
// chain(a, b) does b first, then a.
struct S1 { flip: bool, off: int }

struct Slide { flip: bool, off: i32 }

impl Slide {
    spec fn view(&self) -> S1 { S1 { flip: self.flip, off: self.off as int } }
}

spec fn place(s: S1, x: int) -> int {
    if s.flip { -x + s.off } else { x + s.off }
}

spec fn chain(a: S1, b: S1) -> S1 {
    S1 { flip: a.flip != b.flip, off: place(a, b.off) }
}

// Towns 0, 1, 2, … on a road network: up[i] is the next town on the way from i to town 0, always
// one with a smaller number. Leaving town i costs fee[i].
spec fn downhill(up: Seq<usize>) -> bool {
    forall|i: int| 0 < i < up.len() ==> #[trigger] up[i] < i
}

// how many roads from i to town 0
spec fn hops(up: Seq<usize>, i: int) -> int
    decreases i,
{
    if 0 < i < up.len() && up[i] < i { hops(up, up[i] as int) + 1 } else { 0 }
}

// the fees paid from i to town 0
spec fn toll(up: Seq<usize>, fee: Seq<u16>, i: int) -> int
    decreases i,
{
    if 0 < i < up.len() && up[i] < i { toll(up, fee, up[i] as int) + fee[i] } else { 0 }
}

// the same trip with a purse x that grows on the way
spec fn purse(up: Seq<usize>, fee: Seq<u16>, i: int, x: int) -> int
    decreases i,
{
    if 0 < i < up.len() && up[i] < i { purse(up, fee, up[i] as int, x + fee[i]) } else { x }
}

// ==== Part R ==================================================================================

// R1 · a contract on `r@`, the spec version of an exec struct, changes the GOAL: `r@ == S1 { … }` is
// one goal per field. The verifier unfolds `view` by itself, so `s@.off` and `s.off` are the same
// number. Only the exec arithmetic needs help: a bound.
fn r1_nudge(s: &Slide) -> (r: Slide)
    requires
        s.off <= 1000,  // ◀ R1
    ensures
        r@ == (S1 { flip: s@.flip, off: s@.off + 1 }),
{
    // ? assert(s@.off == s.off);
    // ? if s.flip { return Slide { flip: false, off: s.off + 1 }; }
    Slide { flip: s.flip, off: s.off + 1 }
}

// R2 · exec code for a spec fn with cases changes the GOAL LIST: exec code cannot call a spec fn, so
// it repeats the cases with an `if`, and each branch is checked under its own condition. A branch
// that negates a field adds an overflow goal for the `-`, and the final `+` adds another.
fn r2_chain(a: &Slide, b: &Slide) -> (r: Slide)
    requires
        -1000 <= a.off <= 1000,
        -1000 <= b.off <= 1000,  // ◀ R2
    ensures
        r@ == chain(a@, b@),
{
    let x = if a.flip { -b.off } else { b.off };
    // ? let x = b.off;
    Slide { flip: a.flip != b.flip, off: x + a.off }
}

// R3 · laws of small non-recursive spec fns are already in the CONTEXT: every call is unfolded, and
// what remains is linear arithmetic with cases. No lemma is needed for "one after the other" or
// for regrouping. A law that is false stays unproved: order matters.
proof fn r3_laws(a: S1, b: S1, c: S1, x: int) {
    // ? assert(place(chain(a, b), x) == place(a, place(b, x)));
    // ? assert(chain(chain(a, b), c) == chain(a, chain(b, c)));
    // ? assert(chain(a, b) == chain(b, a));
}

// R4 · a call of a recursive spec fn is unfolded one level, and only as far as its `if` is decided.
// The model fact "the next town has a smaller number" changes the CONTEXT: it settles the test
// that keeps the recursion going.
proof fn r4_unfold(up: Seq<usize>, i: int)
    requires
        downhill(up),  // ◀ R4
        0 < i < up.len(),
    ensures
        hops(up, i) == hops(up, up[i] as int) + 1,
{
}

// R5 · a walk along `up`. The invariant changes the GOAL LIST: "the answer for the start is the
// answer for the current town, combined with what the walk has collected". One pass moves one level
// of the recursion from the first part into the second. At town 0 the first part is 0.
fn r5_hops(up: &Vec<usize>, i: usize) -> (n: usize)
    requires
        downhill(up@),
        i < up.len(),
    ensures
        n == hops(up@, i as int),
{
    let mut n: usize = 0;
    let mut cur = i;
    while cur != 0
        invariant
            downhill(up@),  // ◀ R5
            cur <= i < up.len(),  // ◀ R5
            hops(up@, i as int) == hops(up@, cur as int) + n,  // ◀ R5
            n + cur <= i,  // ◀ R5
        decreases cur,
    {
        n = n + 1;
        cur = up[cur];
        // ? assert(n == hops(up@, i as int));
    }
    n
}

// R6 · a bound that grows with the number of steps changes the GOAL LIST: `t <= K * n` is kept by a
// step that adds at most K. It is worth something only with a limit on n, and here the town
// numbers give one: each step lowers cur by at least 1. n is only for the proof, so it is ghost.
fn r6_bound(up: &Vec<usize>, fee: &Vec<u16>, i: usize) -> (t: u32)
    requires
        downhill(up@),
        i < up.len() <= 1000,
        fee.len() == up.len(),
    ensures
        t <= 0xFFFF * 1000,
{
    let mut t: u32 = 0;
    let mut cur = i;
    let ghost mut n: int = 0;
    while cur != 0
        invariant
            downhill(up@),
            cur <= i < up.len() <= 1000,
            fee.len() == up.len(),
            n + cur <= i,  // ◀ R6
            t <= 0xFFFF * n,  // ◀ R6
        decreases cur,
    {
        t = t + fee[cur] as u32;
        cur = up[cur];
        proof { n = n + 1; }
    }
    t
}

// R7 · induction along `up` where a second argument changes. The recursive call changes the
// CONTEXT: it gives the statement for the next town, and it must be made with the x that the
// unfolded `purse` has there, not with this x.
proof fn r7_purse(up: Seq<usize>, fee: Seq<u16>, i: int, x: int)
    requires
        downhill(up),
        0 <= i < up.len(),
    ensures
        purse(up, fee, i, x) == toll(up, fee, i) + x,
    decreases i,
{
    if i > 0 {
        // ? assert(purse(up, fee, up[i] as int, x + fee[i]) == toll(up, fee, up[i] as int) + x + fee[i]);
        r7_purse(up, fee, up[i] as int, x + fee[i]);  // ◀ R7
    }
}

// R8 · a `forall` in `requires` is used only at values for which its trigger term appears. Naming the
// term at a value you choose changes the CONTEXT: the fact at that value becomes known. Two slides
// that place every mark alike are equal, and two marks are enough: 0 shows off, 1 shows flip.
proof fn r8_two_marks(a: S1, b: S1)
    requires
        forall|x: int| #[trigger] place(a, x) == place(b, x),
    ensures
        a == b,
{
    assert(place(a, 0) == place(b, 0));  // ◀ R8
    // ? assert(a.off == b.off);
    // ? assert(a.flip == b.flip);
    assert(place(a, 1) == place(b, 1));  // ◀ R8
}

// ==== Part W ==================================================================================

// W1 · R4 + R5 + R6: the fees from town i to town 0, added up on a walk.
//   invariant: the model restated and the range of cur (R5), "the start's toll is cur's toll plus
//   what was paid" (R5), and a bound per step for the next `+` (R6).
fn w1_toll(up: &Vec<usize>, fee: &Vec<u16>, i: usize) -> (t: u32)
    requires
        downhill(up@),
        i < up.len() <= 1000,
        fee.len() == up.len(),
    ensures
        t == toll(up@, fee@, i as int),
{
    let mut t: u32 = 0;
    let mut cur = i;
    let ghost mut n: int = 0;
    while cur != 0
        invariant
            downhill(up@),
            cur <= i < up.len() <= 1000,
            fee.len() == up.len(),
            toll(up@, fee@, i as int) == toll(up@, fee@, cur as int) + t,  // ◀ W1
            n + cur <= i,  // ◀ W1
            t <= 0xFFFF * n,  // ◀ W1
        decreases cur,
    {
        // ? assert(toll(up@, fee@, cur as int) == toll(up@, fee@, up[cur as int] as int) + fee[cur as int]);
        t = t + fee[cur] as u32;
        cur = up[cur];
        proof { n = n + 1; }
    }
    // ? assert(toll(up@, fee@, cur as int) == 0);
    t
}

} // verus!
