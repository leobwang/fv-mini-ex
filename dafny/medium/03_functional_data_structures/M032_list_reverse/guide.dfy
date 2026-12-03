/* Guide for M032 (List reverse involution).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/03_functional_data_structures/M032_list_reverse/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M032` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no lists, no Append, no Rev).
Assumed: Dafny basics (datatypes, `match`, recursive functions, lemmas, `requires`/`ensures`).
*/
module M032Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Peano naturals: Z is zero and S(n) is n + 1, so S(S(Z)) is 2. A datatype with one recursive
  // constructor, like a list whose elements carry no data.
  datatype Nat = Z | S(pred: Nat)

  // Add(a, b) = a + b, recursing on the FIRST argument: Add(S(p), b) unfolds to S(Add(p, b)).
  function Add(a: Nat, b: Nat): Nat {
    match a
    case Z => b
    case S(p) => S(Add(p, b))
  }

  // Dbl(n) = 2 * n: each S becomes two.
  function Dbl(n: Nat): Nat {
    match n
    case Z => Z
    case S(p) => S(S(Dbl(p)))
  }

  // A helper lemma with an EMPTY body: there is no {:induction false} here, so Dafny proves it by
  // automatic induction on n. Your own helper lemmas may do the same.
  lemma AddZ(n: Nat)
    ensures Add(n, Z) == n
  {
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive lemma call on a sub-term changes the CONTEXT: in the case `S(p)` of a
  // `match`, the call `R1_AddS(p, b);` puts the lemma's own ensures at p into the context (the
  // induction hypothesis). p is a sub-term of a, so the call terminates (structural induction).
  // Unfolding Add one level is free; the fact about Add(p, …) is not. `{:induction false}` turns
  // off Dafny's automatic induction, which would otherwise supply this call by itself (see the two
  // probes after the lemma).
  lemma {:induction false} R1_AddS(a: Nat, b: Nat)
    ensures Add(a, S(b)) == S(Add(a, b))
  {
    match a
    case Z =>
    case S(p) =>
      // ? assert Add(a, S(b)) == S(Add(p, S(b)));
      // ? assert Add(p, S(b)) == S(Add(p, b));
      R1_AddS(p, b);      // ◀ R1
  }

  // ? lemma R1_Auto(a: Nat, b: Nat) ensures Add(a, S(b)) == S(Add(a, b)) { }
  // ? lemma {:induction false} R1_NoAuto(a: Nat, b: Nat) ensures Add(a, S(b)) == S(Add(a, b)) { }

  // R2 · a helper lemma called at the arguments the goal needs, `L(x, Z);`, changes the CONTEXT:
  // L's ensures with those arguments substituted become known. Pick the arguments by looking at
  // the term you are stuck on: here Add(a, S(Z)) is R1's left side with b = Z, and the Add(a, Z)
  // that appears then is AddZ at a. (The lemma is {:induction false} so that automatic induction
  // does not prove it without the calls.)
  lemma {:induction false} R2_AddOne(a: Nat)
    ensures Add(a, S(Z)) == S(a)
  {
    R1_AddS(a, Z);        // ◀ R2
    // ? assert Add(a, S(Z)) == S(Add(a, Z));
    // ? assert Add(a, Z) == a;
    AddZ(a);              // ◀ R2
  }

  // R3 · `calc { e0; { hint } e1; … }` changes the GOAL: the equation e0 == en becomes a chain of
  // steps, each proved on its own, with its hint (a lemma call) available only for that step.
  // A step that is mere unfolding needs no hint. When you do not know which helper a proof needs,
  // write the chain first: the step the verifier rejects is the helper's statement.
  // ({:induction false} again: with automatic induction the step would be proved without its hint.)
  lemma {:induction false} R3_Calc(a: Nat, b: Nat)
    ensures Add(a, S(b)) == Add(S(a), b)
  {
    calc {
      Add(a, S(b));
      { R1_AddS(a, b); }  // ◀ R3
      S(Add(a, b));
      Add(S(a), b);
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: Add is commutative. Induction on a (R1); each case is stuck on a term about
  // the OTHER argument b, and a helper lemma at b supplies it (R2):
  //   a = Z:    Add(Z, b) is b, but Add(b, Z) needs AddZ at b;
  //   a = S(p): Add(S(p), b) unfolds to S(Add(p, b)); the induction hypothesis turns that into
  //             S(Add(b, p)), and R1_AddS at (b, p) says that is Add(b, S(p)).
  lemma {:induction false} W1_AddComm(a: Nat, b: Nat)
    ensures Add(a, b) == Add(b, a)
  {
    match a
    case Z =>
      AddZ(b);            // ◀ W1
    case S(p) =>
      W1_AddComm(p, b);   // ◀ W1
      // ? assert Add(a, b) == S(Add(b, p));
      // ? assert Add(a, b) == Add(b, a);
      R1_AddS(b, p);      // ◀ W1
  }

  // W2 · R1 + R2 + R3: Dbl(n) == Add(n, n), written as a calc chain. The unfolding steps are
  // free; the induction hypothesis (R1) and R1_AddS at (p, p) (R2) are the two hints.
  lemma {:induction false} W2_DblAdd(n: Nat)
    ensures Dbl(n) == Add(n, n)
  {
    match n
    case Z =>
    case S(p) =>
      calc {
        Dbl(S(p));
        S(S(Dbl(p)));
        { W2_DblAdd(p); }   // ◀ W2
        S(S(Add(p, p)));
        { R1_AddS(p, p); }  // ◀ W2
        S(Add(p, S(p)));
        Add(S(p), S(p));
      }
  }
}
