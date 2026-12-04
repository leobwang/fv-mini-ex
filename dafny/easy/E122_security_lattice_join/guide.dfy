/* Guide for E122 (Join in a diamond security lattice).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E122_security_lattice_join/guide.dfy` verifies
    the file as it stands; `tools/guide_sync.py -v dafny E122` runs every experiment and prints
    what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (a meet, not a join).
Assumed: Dafny basics (datatypes, functions and predicates, `if-then-else` expressions, lemmas
with `requires`/`ensures`).
*/
module E122Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Grant: what a sandboxed tool may touch. NoGrant (nothing), exactly one device (Net, Disk or
  // Gpu), or AllGrant (every device).
  datatype Grant = NoGrant | Net | Disk | Gpu | AllGrant

  // Sub(x, y): grant x is contained in grant y. NoGrant is in every grant, every grant is in
  // AllGrant, and each grant is in itself. Nothing else: the three devices are pairwise
  // incomparable (neither is in the other), so the grants are not a chain.
  predicate Sub(x: Grant, y: Grant) { x == NoGrant || y == AllGrant || x == y }

  // ==== Part R ===============================================================================

  // R1 · a `predicate` over a datatype with finitely many values changes the CONTEXT: wherever
  // Sub(x, y) appears, its body is known. On constructor values the verifier computes it; on a
  // variable x it tries every constructor by itself, so a fact that holds for all five grants
  // needs no case split from you. The lemma says: the only grant below both Net and Disk is
  // NoGrant. Two incomparable grants have just one common lower bound.
  lemma R1_below_both(x: Grant)
    requires Sub(x, Net) && Sub(x, Disk)  // ◀ R1
    ensures x == NoGrant
  {
  }

  lemma R1_probe(x: Grant) {
    // ? assert Sub(Net, AllGrant);
    // ? assert Sub(Net, Disk) || Sub(Disk, Net);
    // ? assert Sub(NoGrant, x) && Sub(x, x) && Sub(x, AllGrant);
  }

  // R2 · a lemma as the specification of a function changes the GOAL LIST. The function has no
  // `ensures`; a separate lemma with an empty body states what it must satisfy, for every
  // argument. The verifier proves the lemma by unfolding the function and the predicate at the
  // lemma's arguments and trying every constructor. If the function is wrong, the error is on
  // the lemma's `ensures` (related location: the part of Sub's body that fails), never inside
  // the function. R2_Min(x, y): the smaller of two grants, as on a chain.
  function R2_Min(x: Grant, y: Grant): Grant {
    if Sub(x, y) then x else              // ◀ R2
    y
  }

  lemma R2_MinIsLower(x: Grant, y: Grant)
    requires Sub(x, y) || Sub(y, x)       // ◀ R2
    ensures Sub(R2_Min(x, y), x) && Sub(R2_Min(x, y), y)
  {
  }

  // R3 · an `assert` at constructor arguments changes the CONTEXT: the verifier computes the
  // function there, so a probe at one concrete case shows which case breaks a lemma. Without
  // R2's requires, R2_MinIsLower fails; the probes find the case: Net and Disk are incomparable,
  // and R2_Min(Net, Disk) is Disk, which is not in Net.
  lemma R3_find() {
    // ? assert R2_Min(Net, Disk) == Disk;
    // ? assert Sub(R2_Min(Net, Disk), Net);
    // ? assert Sub(R2_Min(Net, AllGrant), Net);
  }

  // R4 · a "greatest" clause `Sub(z, x) && Sub(z, y) ==> Sub(z, F(x, y))` changes the GOAL: it
  // must hold for EVERY z, so F(x, y) must be at least as big as each common lower bound. A
  // bound alone is easy: NoGrant is below everything. The greatest clause rules it out: z = Net
  // is below Net and Net, but not below NoGrant. With the clause the bound is unique: R4_unique
  // says a greatest lower bound m of x and y, where x is in y, can only be x itself.
  lemma R4_floor(x: Grant, y: Grant, z: Grant) {
    // ? assert Sub(NoGrant, x) && Sub(NoGrant, y);
    // ? assert Sub(z, x) && Sub(z, y) ==> Sub(z, NoGrant);
  }

  lemma R4_unique(m: Grant, x: Grant, y: Grant)
    requires Sub(x, y)
    requires Sub(m, x) && Sub(m, y)
    requires forall z :: Sub(z, x) && Sub(z, y) ==> Sub(z, m)  // ◀ R4
    ensures m == x
  {
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R4: the meet of two grants, the greatest grant contained in both (the grant
  // a tool keeps when two policies must both allow it). The comparable cases first (R2's chain
  // rule, in both orders); what is left are two different devices, whose only common lower
  // bound is NoGrant (R1). The lemma is the specification (R2), with a greatest clause (R4).
  // The probes are two wrong shortcuts: give NoGrant whenever x and y differ (a lower bound,
  // not the greatest), or keep x when they are incomparable (not a lower bound).
  function W1_Meet(x: Grant, y: Grant): Grant {
    // ? if x != y then NoGrant else
    // ? if !Sub(x, y) && !Sub(y, x) then x else
    if Sub(x, y) then x else              // ◀ W1
    if Sub(y, x) then y else              // ◀ W1
    NoGrant
  }

  lemma W1_MeetIsGreatestLower(x: Grant, y: Grant, z: Grant)
    ensures Sub(W1_Meet(x, y), x) && Sub(W1_Meet(x, y), y)
    ensures Sub(z, x) && Sub(z, y) ==> Sub(z, W1_Meet(x, y))
  {
  }
}
