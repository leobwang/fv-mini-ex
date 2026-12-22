/* Guide for E103 (Ghost view: agree, then update).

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
  - From a terminal: `tools/check-file verus/easy/E103_ghost_var_agree_update/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E103` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on an object that is not the exercise's (a queue length, read only).
Assumed: Verus basics (exec fn, requires/ensures, tuples, `if`, &mut parameters with old(..) and
final(..)), E071 (tracked values) and E073 (the ghost variable pair: id, @, agree, update).
*/
use vstd::prelude::*;
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None of its own: every entry works on the two halves of a ghost variable, an authority a
// (GhostVarAuth<int>) and a fragment f (GhostVar<int>), next to a u32 n that a@ describes.

// ==== Part R ==================================================================================

// R1 · `let (n, Tracked(mut a)) = p;` changes the CONTEXT: it takes an owned pair p apart. n is an
// ordinary u32; a is a proof-only variable that this function now owns, so a `proof { }` block can
// update it. What was known about p.0 and p.1@ is known about n and a. `(e, Tracked(a))` builds a
// pair again and gives a away. Here the pair comes back holding 7, and the update keeps a@ in step.
fn r1_take_apart(
    p: (u32, Tracked<GhostVarAuth<int>>),
    Tracked(f): Tracked<&mut GhostVar<int>>,
) -> (q: (u32, Tracked<GhostVarAuth<int>>))
    requires
        p.1@.id() == old(f).id(),
        p.1@@ == p.0,
    ensures
        q.1@.id() == p.1@.id(),
        q.1@@ == q.0,
{
    let (n, Tracked(mut a)) = p;
    // ? assert(a@ == n && a.id() == p.1@.id());
    proof { a.update(f, 7); }  // ◀ R1
    (7, Tracked(a))
}

// R2 · `proof { a.agree(f); }` in an exec fn changes the CONTEXT: a@ == f@ becomes known. A test on
// n then answers a question about f@, which exec code cannot read. The test alone says something
// about n and a@ only.
fn r2_agree_then_test(
    n: u32,
    Tracked(a): Tracked<&GhostVarAuth<int>>,
    Tracked(f): Tracked<&GhostVar<int>>,
) -> (b: bool)
    requires
        a.id() == f.id(),
        a@ == n,
    ensures
        b == (f@ > 100),
{
    // ? assert(f@ == n);
    proof { a.agree(f); }  // ◀ R2
    // ? assert(f@ >= 0);
    n > 100
}

// R3 · `a.update(f, x);` in ONE branch changes the CONTEXT of that branch only: there f@ == x, and
// the old values are known to be equal. In the other branch f is untouched, and nothing about
// a@ == f@ is known. An `if` in the ensures describes both paths; each path proves its own case.
fn r3_update_in_one_branch(
    reset: bool,
    Tracked(a): Tracked<&mut GhostVarAuth<int>>,
    Tracked(f): Tracked<&mut GhostVar<int>>,
)
    requires
        old(a).id() == old(f).id(),
    ensures
        final(f)@ == if reset { 0 } else { old(f)@ },
{
    if reset {
        proof { a.update(f, 0); }  // ◀ R3
        // ? assert(old(a)@ == old(f)@);
    } else {
        // ? assert(a@ == f@);
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: a lock payload holds a queue's length and its authority; f is a read-only fragment.
// Report whether the queue is empty, and give the payload back as it was.
fn w1_is_empty(
    p: (u32, Tracked<GhostVarAuth<int>>),
    Tracked(f): Tracked<&GhostVar<int>>,
) -> (r: (bool, (u32, Tracked<GhostVarAuth<int>>)))
    requires
        p.1@.id() == f.id(),
        p.1@@ == p.0,
    ensures
        r.0 == (f@ == 0),
        r.1 == p,
{
    let (len, Tracked(a)) = p;
    proof { a.agree(f); }  // ◀ W1
    (len == 0, (len, Tracked(a)))
}

} // verus!
