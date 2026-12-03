/* Guide for M037 (Prefix sums).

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
  - From a terminal: `tools/check-file verus/medium/03_vec_and_slice_algorithms/M037_prefix_sums/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M037` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no sums, no prefix Vec).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, u32/u64, Vec and v@,
spec fn, proof fn).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// count(s) = how many elements of s are even. Like most recursive spec fns on sequences it peels
// off the LAST element: count(s) is defined from count(s.drop_last()).
pub open spec fn count(s: Seq<u32>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { count(s.drop_last()) + if s.last() % 2 == 0 { 1nat } else { 0nat } }
}

// ==== Part R ==================================================================================

// R1 · `Vec::new()` and `w.push(x)` change the CONTEXT: after `push`, w@ is the old w@ with x
// appended, so w.len() grew by one, w[old length] == x, and every earlier entry is unchanged.
fn r1_push() -> (w: Vec<u64>)
    ensures
        w.len() == 2,
        w[0] == 5,
        w[1] == 9,
{
    let mut w: Vec<u64> = Vec::new();
    w.push(5);
    w.push(9);  // ◀ R1
    // ? assert(w@ =~= seq![5u64, 9u64]);
    w
}

// R2 · `for i in lo..hi` with `invariant J` changes the GOAL LIST. The verifier knows lo <= i < hi
// in the body by itself, and proves three things: J at i = lo, J kept by one pass of the body
// (from i to i + 1), and the code after the loop from J at i = hi. Without J it forgets everything
// the loop changed. (`i` exists only inside the loop.)
fn r2_for(n: u32) -> (c: u32)
    ensures
        c == n,
{
    let mut c: u32 = 0;
    for i in 0..n
        invariant
            c == i,  // ◀ R2
    {
        // ? assert(i < n);
        c = c + 1;
    }
    c
}

// R3 · inside a loop, the function's `requires` are NOT known (loop isolation): the body and the
// invariant see only the invariant and the loop's own facts. A precondition the loop needs is
// restated in the invariant; it then also holds trivially at the start.
fn r3_restate(n: u32) -> (c: u32)
    requires
        n <= 1000,
    ensures
        c == n * 1000,
{
    let mut c: u32 = 0;
    for i in 0..n
        invariant
            n <= 1000,  // ◀ R3
            c == i * 1000,
    {
        c = c + 1000;
    }
    c
}

// R4 · exec arithmetic adds an OVERFLOW obligation to the GOAL LIST: `x + y` on u32 must stay below
// 2^32. Widening first, `x as u64 + y as u64`, cannot overflow: each side is below 2^32. In spec
// code (ensures, invariant, assert) arithmetic is on int and never overflows.
fn r4_widen(x: u32, y: u32) -> (z: u64)
    ensures
        z == x + y,
{
    // ? let bad: u32 = x + y;
    x as u64 + y as u64
}

// R5 · a running total needs a BOUND in the invariant, or its next `+` may overflow. A bound of
// the form `t <= i * K` (a variable times a literal) is linear, so the verifier proves it without
// help: from t <= i * 255 and v[i] <= 255 it gets t + v[i] <= (i + 1) * 255.
fn r5_bound(v: &Vec<u8>) -> (t: u64)
    requires
        v.len() <= 1000,
    ensures
        t <= v.len() * 255,
{
    let mut t: u64 = 0;
    for i in 0..v.len()
        invariant
            v.len() <= 1000,
            t <= i * 255,  // ◀ R5
    {
        t = t + v[i] as u64;
    }
    t
}

// R6 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` changes the CONTEXT. To
// unfold count(s.subrange(0, k + 1)) one element, the verifier needs "the longer prefix without
// its last element is the shorter prefix". It does not see that by itself: `=~=` makes it compare
// the two sequences element by element (extensionality), and afterwards the unfolding works.
proof fn r6_unfold(s: Seq<u32>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        count(s.subrange(0, k + 1)) == count(s.subrange(0, k)) + if s[k] % 2 == 0 { 1nat } else { 0nat },
{
    assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));  // ◀ R6
}

// R7 · a loop that builds a Vec with push keeps the invariant "every entry pushed so far is right",
// `forall|k: int| 0 <= k < i ==> w[k] == F(k)`, together with the length `w.len() == i`: the length
// says where the next push lands, and push leaves earlier entries unchanged (R1).
fn r7_build(n: u32) -> (w: Vec<u64>)
    ensures
        w.len() == n,
        forall|k: int| 0 <= k < n ==> w[k] == 3 * k,
{
    let mut w: Vec<u64> = Vec::new();
    for i in 0..n
        invariant
            w.len() == i,  // ◀ R7
            forall|k: int| 0 <= k < i ==> w[k] == 3 * k,  // ◀ R7
    {
        w.push(3 * (i as u64));
        // ? assert(w[i as int] == 3 * i);
    }
    w
}

// ==== Part W ==================================================================================

// W1 · R2 + R5 + R6: count the even elements of a Vec with a running count c.
//   invariant: c counts the scanned part (R2) and c <= i bounds it for the `+ 1` (R5);
//   in the body: unfold count one element (R6); after the loop: the scanned part is all of v.
fn w1_count_evens(v: &Vec<u32>) -> (c: usize)
    ensures
        c == count(v@),
{
    let mut c: usize = 0;
    for i in 0..v.len()
        invariant
            c == count(v@.subrange(0, i as int)),  // ◀ W1
            c <= i,  // ◀ W1
    {
        assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));  // ◀ W1
        if v[i] % 2 == 0 {
            c = c + 1;
        }
    }
    // ? assert(c == count(v@));
    assert(v@.subrange(0, v.len() as int) =~= v@);  // ◀ W1
    c
}

// W2 · R1 + R4 + R7: a new Vec w with w[k] == v[k] + 1, widened to u64 so `+ 1` cannot overflow.
fn w2_shift(v: &Vec<u32>) -> (w: Vec<u64>)
    ensures
        w.len() == v.len(),
        forall|k: int| 0 <= k < v.len() ==> w[k] == v[k] + 1,
{
    let mut w: Vec<u64> = Vec::new();
    for i in 0..v.len()
        invariant
            w.len() == i,
            forall|k: int| 0 <= k < i ==> w[k] == v[k] + 1,  // ◀ W2
    {
        w.push(v[i] as u64 + 1);
    }
    w
}

} // verus!
