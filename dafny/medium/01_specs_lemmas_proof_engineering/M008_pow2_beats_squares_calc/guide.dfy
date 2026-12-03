/* Guide for M008 (Calc chain with inequalities).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/01_specs_lemmas_proof_engineering/M008_pow2_beats_squares_calc/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M008` runs every experiment and prints what it says.
    To try a variant without touching the exercise (a SKELETON checkpoint, say), copy problem.dfy
    or guide.dfy anywhere and run `tools/guide_sync.py --verify <copy>.dfy`: it verifies that one
    file as it stands. (tools/check-file accepts only the four files of a problem folder.)
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Pow2, no 2^n against n^2).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, `if`), induction by a recursive
lemma call (M002), `{:induction false}`, and `calc` chains of `==` steps with hints (E018).
*/
module M008Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Tri(n)  = 0 + 1 + ... + n, the n-th triangular number (Tri(3) = 6).
  // Pow3(n) = 3^n.
  // The lemmas below carry {:induction false}, so only the facts you supply are available.
  function Tri(n: nat): nat { if n == 0 then 0 else n + Tri(n - 1) }
  function Pow3(n: nat): nat { if n == 0 then 1 else 3 * Pow3(n - 1) }

  // ==== Part R ===============================================================================

  // R1 · induction from a nonzero base, `requires n >= b` with the call `L(n - 1)` guarded by
  // `n > b`, changes the CONTEXT: in the step case the lemma at n - 1 is known (the induction
  // hypothesis). The guard matters: the call must meet the lemma's own requires (n - 1 >= b). The
  // base case n == b needs no code here: the verifier works out Tri at 3 by itself. The last probe
  // guards the call by n > 0 instead, so at n = 3 it calls the lemma at 2.
  lemma {:induction false} R1_TriAbove(n: nat)
    requires n >= 3
    ensures Tri(n) >= 2 * n
  {
    if n > 3 {
      // ? assert Tri(n - 1) >= 2 * (n - 1);
      R1_TriAbove(n - 1);       // ◀ R1
      // ? assert Tri(n - 1) >= 2 * n - 2;
    }
  }

  // ? lemma {:induction false} R1_Bad(n: nat) requires n >= 3 ensures Tri(n) >= 2 * n { if n > 0 { R1_Bad(n - 1); } }

  // R2 · `calc { e0; == e1; >= { L(x); } e2; > e3; }` with mixed relations changes the GOAL: the
  // inequality e0 > e3 becomes a chain of steps, each proved on its own, each with its own hint.
  // The chain proves e0 R e3 where R is the strongest relation along it: all steps == or >= give
  // >=, and one > step makes the whole chain >. All steps must point the same way (== with >= and
  // >, or == with <= and <). The operator and its hint may stand on separate lines, as here.
  lemma {:induction false} R2_TriPast(n: nat)
    requires n >= 4
    ensures Tri(n) > 2 * n + 1
  {
    // ? assert Tri(n) > 2 * n + 1;
    calc {
      Tri(n);
      == n + Tri(n - 1);
      >=
        { R1_TriAbove(n - 1); }   // ◀ R2
        n + 2 * (n - 1);
      == 3 * n - 2;
      > 2 * n + 1;
    }
    // ? assert Tri(n - 1) + 2 >= 2 * n;
  }

  // R3 · a nonlinear fact in a lemma over plain variables, `lemma L(x: nat) ensures x * x >= x {}`,
  // changes the CONTEXT where it is called: `L(F(n));` adds F(n) * F(n) >= F(n). A product of two
  // unknowns is nonlinear arithmetic, which the solver handles by search. Next to the facts about a
  // recursive function (here Pow3) the search can blow up: "Verification out of resource" means
  // it gave up, not that the fact is false. Over a plain variable the same fact verifies with an
  // empty body: a lemma's body is proved with only its own requires in context. The inline
  // assert (the probe) is proved in the crowded context at its line, and here it runs out too.
  lemma R3_SqGe(x: nat)
    ensures x * x >= x
  {}

  lemma {:induction false} R3_PowSq(n: nat)
    ensures Pow3(n) * Pow3(n) >= Pow3(n)
  {
    // ? assert Pow3(n) * Pow3(n) >= Pow3(n);
    R3_SqGe(Pow3(n));    // ◀ R3
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: Pow3(n) >= 2 * (n * n) for n >= 2 (at n = 1 it fails: 3 < 4).
  //   base 2: the call at n - 1 is guarded by n > 2                                  (R1);
  //   the step as a calc of == and >= steps from Pow3(n) down to 2 * (n * n)         (R2);
  //   the induction hypothesis as a statement before the calc: its fact holds in every step;
  //   one step needs (n - 1) * (n - 1) >= 2 * (n - 1), a product of unknowns: its hint is a
  //   variables-only lemma, W1_MulMono (a >= b gives a * c >= b * c), at (n - 1, 2, n - 1) (R3).
  //   The probes write that fact as an inline assert instead. Right after the hypothesis it runs
  //   out of resource. Before the hypothesis it verifies: no Pow3 fact is in context yet. Which
  //   side of a statement a fact sits on is easy to break; the helper works on either side.
  lemma W1_MulMono(a: nat, b: nat, c: nat)
    requires a >= b
    ensures a * c >= b * c
  {}

  lemma {:induction false} W1_Pow3Above(n: nat)
    requires n >= 2
    ensures Pow3(n) >= 2 * (n * n)
  {
    if n > 2 {
      // ? assert 2 * (n - 1) <= (n - 1) * (n - 1);
      W1_Pow3Above(n - 1);                       // ◀ W1
      // ? assert (n - 1) * (n - 1) >= 2 * (n - 1);
      calc {
        Pow3(n);
        == 3 * Pow3(n - 1);
        >= 3 * (2 * ((n - 1) * (n - 1)));
        == 2 * ((n - 1) * (n - 1)) + 4 * ((n - 1) * (n - 1));
        >=
          { W1_MulMono(n - 1, 2, n - 1); }       // ◀ W1
          2 * ((n - 1) * (n - 1)) + 4 * (2 * (n - 1));
        >= 2 * (n * n);
      }
    }
  }
}
