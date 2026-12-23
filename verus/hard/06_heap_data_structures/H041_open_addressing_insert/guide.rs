/* Guide for H041 (Open-addressing hash map insert).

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
  - From a terminal: `tools/check-file verus/hard/06_heap_data_structures/H041_open_addressing_insert/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H041` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, copy your problem.rs (or solution.rs), edit the copy and run
    `tools/check-file <copy>`. Plain `./check verus H041` prints the last 25 lines and
    only the message and location of each earlier error; `./check -v verus H041` prints the whole
    output.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a coat-check carousel, no map).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and loop isolation,
u32/u64/usize, Vec and v@, Option and `match`, spec fn, proof fn, `&mut` with old/final, a forall
fact fires only at its trigger, `assert forall … implies … by`, `choose`, Vec::set, tuples), and
M085's lookup loop: R4 and R5 review its naming assert and its wrap-around walk invariant.
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_mod_add_multiples_vanish, lemma_small_mod};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A coat-check carousel: n hooks in a ring, numbered 0 .. n - 1. turn(h, s, n) is the hook that
// stands s places clockwise from hook h: after n - 1 it wraps back to 0.
spec fn turn(h: int, s: int, n: int) -> int {
    (h + s) % n
}

// c[i] is None (an empty hook) or Some(x) (the coat with ticket x). hung(c, i, x): hook i holds
// coat x. no_twice(c): no coat hangs on two hooks. on_rack(c, x): some hook holds coat x.
spec fn hung(c: Seq<Option<u32>>, i: int, x: u32) -> bool {
    c[i] is Some && c[i].unwrap() == x
}

spec fn no_twice(c: Seq<Option<u32>>) -> bool {
    forall|i1: int, i2: int, x: u32|
        0 <= i1 < c.len() && 0 <= i2 < c.len() && #[trigger] hung(c, i1, x)
            && #[trigger] hung(c, i2, x) ==> i1 == i2
}

spec fn on_rack(c: Seq<Option<u32>>, x: u32) -> bool {
    exists|i: int| 0 <= i < c.len() && #[trigger] hung(c, i, x)
}

// A carousel with a ghost record of whose coats were taken in.
struct Rack {
    hooks: Vec<Option<u32>>,
    owners: Ghost<Set<u32>>,
}

// ==== Part R ==================================================================================

// R1 · `lemma_small_mod(x, n)` (vstd::arithmetic::div_mod) changes the CONTEXT: for 0 <= x < n
// it adds x % n == x. With a variable n the verifier knows only the bounds 0 <= x % n < n, not
// the value. Both arguments are nat: cast with `as nat` (the requires x < n, 0 < n is a goal).
proof fn r1_small(h: int, s: int, n: int)
    requires
        0 <= h,
        0 <= s,
        h + s < n,
    ensures
        turn(h, s, n) == h + s,
{
    // ? assert(0 <= (h + s) % n < n);
    lemma_small_mod((h + s) as nat, n as nat);  // ◀ R1
}

// R2 · `lemma_mod_add_multiples_vanish(b, n)` changes the CONTEXT: for 0 < n it adds
// (n + b) % n == b % n, so a full extra turn changes nothing. The solver does not drop the n by
// itself. It does not care whether the sum is written n + b or b + n.
proof fn r2_full_turn(h: int, s: int, n: int)
    requires
        0 < n,
    ensures
        turn(h, s + n, n) == turn(h, s, n),
{
    lemma_mod_add_multiples_vanish(h + s, n);  // ◀ R2
}

// R3 · a GOAL `exists|s| 0 <= s < n && turn(h, s, n) == j` is proved only when a term turn(h, w, n)
// with the right w is already in the context: the verifier does not search for the witness.
// `assert(turn(h, 2, n) == h + 2);` puts it there (and proves it, here with R1).
proof fn r3_witness(h: int, n: int)
    requires
        0 <= h,
        h + 2 < n,
    ensures
        exists|s: int| 0 <= s < n && #[trigger] turn(h, s, n) == h + 2,
{
    lemma_small_mod((h + 2) as nat, n as nat);
    assert(turn(h, 2, n) == h + 2);  // ◀ R3
}

// R4 · `assert(j == turn(h, s, n));` in exec code changes the CONTEXT. j = (h + s) % n computes
// the same number as turn(h, s, n), but a forall whose trigger is c@[turn(h, t, n)] fires only
// at a turn(…) term, and the exec expression is not one. The assert puts the term in the
// context, equal to j, so the forall fires at s and tells what c@[j] is.
fn r4_name(c: &Vec<Option<u32>>, h: usize, s: usize) -> (r: bool)
    requires
        0 < c.len() < 1000,
        h < c.len(),
        s < c.len(),
        forall|t: int| 0 <= t < c.len() ==> (#[trigger] c@[turn(h as int, t, c.len() as int)]) is Some,
    ensures
        r,
{
    let j = (h + s) % c.len();
    // ? assert(c@[j as int] is Some);
    assert(j == turn(h as int, s as int, c.len() as int));  // ◀ R4
    match c[j] {
        Some(_) => true,
        None => false,
    }
}

// R5 · a walk round the ring keeps the GOAL LIST's invariant about the part walked so far:
// `forall|t: int| 0 <= t < s ==> P(c@[turn(h, t, n)])`, the hooks at turns 0 .. s - 1 from h. A
// return inside the loop needs no invariant on that path; after the loop the invariant at s == n
// covers the whole ring.
fn r5_all_full(c: &Vec<Option<u32>>, h: usize) -> (r: bool)
    requires
        0 < c.len() < 1000,
        h < c.len(),
    ensures
        r ==> forall|t: int|
            0 <= t < c.len() ==> (#[trigger] c@[turn(h as int, t, c.len() as int)]) is Some,
{
    let n = c.len();
    let mut s: usize = 0;
    while s < n
        invariant
            n == c.len(),
            0 < n < 1000,
            h < n,
            s <= n,
            forall|t: int| 0 <= t < s ==> (#[trigger] c@[turn(h as int, t, n as int)]) is Some,  // ◀ R5
        decreases n - s,
    {
        let j = (h + s) % n;
        assert(j == turn(h as int, s as int, n as int));
        match c[j] {
            None => {
                return false;
            },
            Some(_) => {},
        }
        // ? assert(c@[turn(h as int, s as int, n as int)] is Some);
        s = s + 1;
    }
    true
}

// R6 · `r.owners = Ghost(r.owners@.insert(x));` changes the CONTEXT: a Ghost field is spec-only
// state carried in an exec struct, and after the assignment r.owners@ is the new set. It costs
// nothing at run time and is the only way that field changes.
fn r6_note(r: &mut Rack, x: u32)
    ensures
        final(r).owners@ == old(r).owners@.insert(x),
        final(r).hooks@ == old(r).hooks@,
{
    r.owners = Ghost(r.owners@.insert(x));  // ◀ R6
}

// R7 · after `c.set(j, e)` the verifier knows c@ == c0.update(j, e), but a forall built from
// hung (no_twice) needs hung terms of the new sequence to fire on. A frame assert, "hung is
// unchanged at every other hook", `assert(forall|i, y| … && i != j ==> #[trigger] hung(c@, i, y)
// == hung(c0, i, y));`, supplies them. It changes the CONTEXT: every hung fact about the old
// sequence now carries over, and the invariant is re-checked by itself.
fn r7_hang(c: &mut Vec<Option<u32>>, j: usize, x: u32)
    requires
        j < old(c).len(),
        old(c)@[j as int] is None,
        no_twice(old(c)@),
        forall|i: int| 0 <= i < old(c).len() ==> !#[trigger] hung(old(c)@, i, x),
    ensures
        no_twice(final(c)@),
{
    let ghost c0 = c@;
    c.set(j, Some(x));
    // ? assert(hung(c@, j as int, x));
    assert(forall|i: int, y: u32| 0 <= i < c0.len() && i != j ==> #[trigger] hung(c@, i, y) == hung(c0, i, y));  // ◀ R7
}

// R8 · `let i = choose|i: int| 0 <= i < c.len() && hung(c, i, y);` takes the witness out of an
// exists in the CONTEXT (on_rack(c, y)). To prove an exists about another sequence, assert the
// fact at that witness (R3): coat y still hangs on hook i after hook j (empty) is filled.
proof fn r8_still_there(c: Seq<Option<u32>>, j: int, x: u32, y: u32)
    requires
        0 <= j < c.len(),
        c[j] is None,
        on_rack(c, y),
    ensures
        on_rack(c.update(j, Some(x)), y),
{
    let i = choose|i: int| 0 <= i < c.len() && hung(c, i, y);
    // ? assert(i != j);
    assert(hung(c.update(j, Some(x)), i, y));  // ◀ R8
}

// ==== Part W ==================================================================================

// W1 · R1 + R3: every hook at or after h is some turn from h, with fewer than n turns. The number
// of turns is j - h, and R1 shows that turn lands on j (no wrap). The hooks before h need a wrap
// round the ring as well (R2).
proof fn w1_reach_ahead(h: int, j: int, n: int)
    requires
        0 <= h <= j < n,
    ensures
        exists|s: int| 0 <= s < n && #[trigger] turn(h, s, n) == j,
{
    lemma_small_mod(j as nat, n as nat);  // ◀ W1
    assert(turn(h, j - h, n) == j);  // ◀ W1
}

// W2 · R6 + R7 on a struct: hang coat x on the empty hook j, record its owner in the ghost set,
// and keep no_twice. Both writes come first, then the frame assert about the new hooks.
fn w2_hang(r: &mut Rack, j: usize, x: u32)
    requires
        j < old(r).hooks.len(),
        old(r).hooks@[j as int] is None,
        no_twice(old(r).hooks@),
        forall|i: int| 0 <= i < old(r).hooks.len() ==> !#[trigger] hung(old(r).hooks@, i, x),
    ensures
        no_twice(final(r).hooks@),
        final(r).owners@ == old(r).owners@.insert(x),
{
    let ghost c0 = r.hooks@;
    r.hooks.set(j, Some(x));
    r.owners = Ghost(r.owners@.insert(x));  // ◀ W2
    assert(forall|i: int, y: u32| 0 <= i < c0.len() && i != j ==> #[trigger] hung(r.hooks@, i, y) == hung(c0, i, y));  // ◀ W2
}

} // verus!
