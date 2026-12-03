/* Guide for E073 (Ghost variable pair).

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
  - From a terminal: `tools/check-file verus/easy/E073_ghost_variable_pair/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E073` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (two ghost variables at once).
Assumed: Verus basics (proof fn, requires/ensures, &mut parameters with old(..) and final(..)),
E040 (Ghost<T>) and E071 (tracked parameters and `let tracked`).
*/
use vstd::prelude::*;
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None of its own: every entry works on GhostVarAuth<int> / GhostVar<int> values, named a and f
// (and b, g for a second ghost variable).

// ==== Part R ==================================================================================

// R1 · `GhostVarAuth::<T>::new(v)` changes the CONTEXT: it returns a tracked pair (auth, frag), the
// two halves of one fresh ghost variable, with auth.id() == frag.id(), auth@ == v and frag@ == v.
// The id is what ties the halves together; two halves from different calls of new have ids the
// verifier knows nothing about. Here a first pair (value 0) is replaced by a second (value v).
proof fn r1_new(v: int) -> (tracked r: (GhostVarAuth<int>, GhostVar<int>))
    ensures
        r.0.id() == r.1.id(),
        r.0@ == v,
        r.1@ == v,
{
    let tracked p = GhostVarAuth::<int>::new(0);
    // ? assert(p.0.id() == p.1.id() && p.0@ == 0 && p.1@ == 0);
    let tracked p = GhostVarAuth::<int>::new(v);  // ◀ R1
    // ? let tracked p = (p.0, GhostVarAuth::<int>::new(v).1);
    p
}

// R2 · `a.agree(f);` changes the CONTEXT: it requires a.id() == f.id() (a goal at the call) and then
// adds a@ == f@. Both halves stay where they are (shared borrows): agree only reads. Without it,
// what is known about f@ says nothing about a@.
proof fn r2_agree(tracked a: &GhostVarAuth<int>, tracked f: &GhostVar<int>, tracked g: &GhostVar<int>)
    requires
        a.id() == f.id(),
        f@ == 10,
    ensures
        2 * a@ == 20,
{
    // ? assert(a@ == 10);
    a.agree(f);  // ◀ R2
    // ? a.agree(g);
}

// R3 · `a.update(f, x);` changes the CONTEXT: it requires old ids equal and then gives, at once,
// a@ == x and f@ == x with both ids unchanged. Its ensures ALSO say that the values before the
// call were equal: old(a)@ == old(f)@. Only update changes the value, and it needs both halves
// (two &mut borrows), so neither half can change the value alone.
proof fn r3_update(tracked a: &mut GhostVarAuth<int>, tracked f: &mut GhostVar<int>)
    requires
        old(a).id() == old(f).id(),
    ensures
        final(a).id() == old(a).id(),
        final(f).id() == old(f).id(),
        final(a)@ == 0,
        final(f)@ == 0,
{
    // ? assert(a@ == f@);
    a.update(f, 0);  // ◀ R3
    // ? assert(old(a)@ == old(f)@);
}

// ==== Part W ==================================================================================

// W1 · R2 + R3: copy one ghost variable (a, f: read only) into another (b, g). agree turns what
// the fragment f says into a fact about a; update writes f@ into both halves of the second one.
// Here agree IS needed: nothing is written to a or f, so no update reports their agreement.
proof fn w1_copy(
    tracked a: &GhostVarAuth<int>,
    tracked f: &GhostVar<int>,
    tracked b: &mut GhostVarAuth<int>,
    tracked g: &mut GhostVar<int>,
)
    requires
        a.id() == f.id(),
        old(b).id() == old(g).id(),
    ensures
        final(b)@ == a@,
        final(b).id() == old(b).id(),
{
    a.agree(f);  // ◀ W1
    b.update(g, f@);  // ◀ W1
}

} // verus!
