/* Guide for E046 (Ghost predicate vs compiled code).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E046_ghost_predicate_even/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E046` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (multiples of 3, not evenness).
Assumed: Dafny basics (methods, `requires`/`ensures`, `if`, lemmas, `exists`, `%` and `/`).
Not shown as probes: code that breaks the ghost/compiled rule is a RESOLUTION error, and a
resolution error stops Dafny from verifying anything in the file. Those lines are quoted in the
comments below (and in cheatsheet.md, with the exact message); paste one in to see it, then remove it.
*/
module E046Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Mult3(n): n is a multiple of 3. The body quantifies over every int k, which no program can
  // run, so it must be `ghost`: without the keyword Dafny rejects it ("quantifiers in non-ghost
  // contexts must be compilable").
  ghost predicate Mult3(n: int) { exists k :: n == 3 * k }

  // ==== Part R ===============================================================================

  // R1 · `ghost predicate P(x) { … }` and compiled code. A ghost predicate exists only for the
  // verifier. It may appear in specification contexts: `requires`, `ensures`, `assert`, `invariant`,
  // lemmas, `ghost var`, and an `if` whose branches are ghost too. Compiled code (what runs) may
  // not call it: `r := Mult3(n);` is the resolution error "a call to a ghost predicate is allowed
  // only in specification contexts". So the compiled code computes a test it CAN run (here
  // `n % 3 == 0`), and the `ensures` (GOAL LIST) ties that test to the ghost predicate. The verifier
  // unfolds Mult3 to its `exists` wherever it is mentioned.
  method R1_ghost(n: int) returns (r: bool)
    ensures Mult3(n) ==> r
  {
    r := false;
    // ? assert Mult3(n) ==> r;
    r := n % 3 == 0;              // ◀ R1
    // ? ghost var g := Mult3(n);
    // ? if Mult3(n) { assert r; }
    // ? assert r ==> Mult3(n);
  }

  // R2 · a witness for an `exists` goal. To prove `exists k :: P(k)` the verifier needs a term t
  // with P(t) in front of it; it does not invent one (here t = n / 3). `assert P(t);` changes the
  // GOAL into P(t), and afterwards the CONTEXT holds P(t), from which the `exists` follows.
  lemma R2_witness(n: int)
    requires n % 3 == 0
    ensures Mult3(n)
  {
    // ? assert Mult3(n);
    assert n == 3 * (n / 3);      // ◀ R2
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: the other direction, with a lemma call as the ghost step. A lemma call inside a
  // compiled method is ghost code: the compiler erases it, the verifier uses its `ensures`.
  // `var c := Mult3(n);` is accepted (Dafny makes c ghost by itself), but then `r := c;` is the
  // resolution error "ghost variables such as c are allowed only in specification contexts".
  method W1_lemma_call(n: int) returns (r: bool)
    ensures r ==> Mult3(n)
  {
    r := n % 3 == 0;
    if r { R2_witness(n); }       // ◀ W1
    // ? var c := Mult3(n);
  }
}
