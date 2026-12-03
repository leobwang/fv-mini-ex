/* Guide for H006 (Fast-doubling Fibonacci: isolating nonlinear steps).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/01_specs_lemmas_proof_engineering/H006_fast_doubling_fibonacci/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H006` runs every experiment and prints what it says.
    To try a variant without touching the exercise (a SKELETON checkpoint, say), copy problem.dfy
    or guide.dfy anywhere and run `tools/guide_sync.py --verify <copy>.dfy`: it verifies that one
    file as it stands. (tools/check-file accepts only the four files of a problem folder.)
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Fibonacci numbers, no
  addition law, no pairs of consecutive values).
Assumed: Dafny basics (functions, lemmas, methods, `requires`/`ensures`, `if` statements, lemma
calls), induction by a recursive lemma call under `{:induction false}`, a call guarded so that
its argument stays a nat (H003, H004), and a nonlinear fact moved into a lemma over plain
variables (M008 R3; R1 below reviews it).
*/
module H006Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Pow2(n) = 2^n, as in E076. Tri(n) = 0 + 1 + … + n, the n-th triangular number. Both grow with
  // n, and the products Pow2(n) * Tri(n) are what the entries reason about.
  function Pow2(n: nat): nat { if n == 0 then 1 else 2 * Pow2(n - 1) }

  function Tri(n: nat): nat { if n == 0 then 0 else Tri(n - 1) + n }

  // ==== Part R ===============================================================================

  // R1 · a helper lemma over plain variables changes the CONTEXT. A product of two unknowns
  // (nonlinear arithmetic) is hard for the verifier, and harder still when the unknowns are
  // function values that it keeps unfolding at the same time: it tries for a while and answers
  // "Verification out of resource", which means it gave up, not that the claim is false.
  // R1_MulMono states the product fact over plain ints, with no Pow2 or Tri in it; there it
  // verifies with an empty body. Calling it at the function values makes its ensures known
  // there, so nothing nonlinear is left to search for. Its requires are cheap: Pow2 and Tri
  // unfold one level by themselves (first probe). The second probe asks for the goal before the
  // call: out of resource.
  lemma R1_MulMono(a: int, b: int, c: int, d: int)
    requires 0 <= a <= c && 0 <= b <= d
    ensures a * b <= c * d
  {
  }

  lemma R1_Grow(n: nat)
    ensures Pow2(n) * Tri(n) <= Pow2(n + 1) * Tri(n + 1)
  {
    // ? assert Pow2(n) <= Pow2(n + 1) && Tri(n) <= Tri(n + 1);
    // ? assert Pow2(n) * Tri(n) <= Pow2(n + 1) * Tri(n + 1);
    R1_MulMono(Pow2(n), Tri(n), Pow2(n + 1), Tri(n + 1));   // ◀ R1
  }

  // R2 · `{:isolate_assertions}` changes the GOAL LIST: every assertion, and the ensures, becomes a
  // proof of its own with its own resource budget. Without it, an out-of-resource error points
  // only at the lemma's name (R1); with it, the error points at the one assertion or ensures that
  // ran out. Use it to find the costly step: here the probes show that raising the first factor
  // (Pow2(n) to Pow2(n + 1)) is cheap and raising the second factor (Tri(n) to Tri(n + 1)) is not.
  // The attribute may sit on its own line between `lemma` and the name.
  lemma
    {:isolate_assertions}
    R2_Where(n: nat)
    ensures Pow2(n) * Tri(n) <= Pow2(n + 1) * Tri(n + 1)
  {
    // ? assert Tri(n) <= Tri(n + 1);
    // ? assert Pow2(n) * Tri(n) <= Pow2(n) * Tri(n + 1);
    // ? assert Pow2(n) * Tri(n + 1) <= Pow2(n + 1) * Tri(n + 1);
    R1_MulMono(Pow2(n), Tri(n), Pow2(n + 1), Tri(n + 1));   // ◀ R2
  }

  // R3 · a general lemma at chosen arguments changes the CONTEXT. R3_Add is proved once, for every
  // m and n. A special case is a call at the arguments that make its ensures say what you need:
  // at (k, k), Pow2(m + n) becomes Pow2(k + k). Choose the arguments so that the instance speaks
  // about the same terms as your goal.
  lemma {:induction false} R3_Add(m: nat, n: nat)
    ensures Pow2(m + n) == Pow2(m) * Pow2(n)
  {
    if n > 0 {
      R3_Add(m, n - 1);
    }
  }

  lemma R3_Twice(k: nat)
    ensures Pow2(k + k) == Pow2(k) * Pow2(k)
  {
    // ? assert Pow2(k + k) == Pow2(k) * Pow2(k);
    R3_Add(k, k);                 // ◀ R3
    // ? assert Pow2(k) * Pow2(k) == Pow2(k + k);
  }

  // R4 · a method that calls itself at n / 2 changes the CONTEXT: after `var q := R4_FastPow(n / 2);`
  // its ensures at n / 2 is known (q == Pow2(n / 2)), and so is n == 2 * (n / 2) + n % 2. How
  // Pow2(n) relates to q * q is not known: a lemma call at n / 2, between the recursive call and
  // the code that uses q, supplies it (here R3_Twice). The measure `decreases n` drops because
  // n / 2 < n for n > 0, which the verifier sees by itself. This is fast exponentiation: about
  // log2(n) calls instead of n.
  method R4_FastPow(n: nat) returns (p: nat)
    ensures p == Pow2(n)
    decreases n
  {
    if n == 0 {
      p := 1;
    } else {
      var q := R4_FastPow(n / 2);
      // ? assert q == Pow2(n / 2);
      // ? assert n == 2 * (n / 2) + n % 2;
      // ? assert Pow2(n / 2 + n / 2) == q * q;
      R3_Twice(n / 2);            // ◀ R4
      // ? assert q * q == Pow2(n / 2 + n / 2);
      if n % 2 == 0 {
        p := q * q;
      } else {
        p := 2 * (q * q);
      }
    }
  }

  // ==== Part W ===============================================================================

  // W1 · induction + R1: Pow2(m) * Tri(m) <= Pow2(n) * Tri(n) for m <= n.
  //   the induction hypothesis at n - 1, a recursive call (guarded by m < n, so n - 1 >= m);
  //   one step up, from n - 1 to n, is the nonlinear fact: the helper R1_MulMono at the function
  //   values, as in R1                                                                       (R1).
  // Without the hypothesis the goal is simply unknown; without the helper the verifier runs out
  // of resources, even though every fact it needs is known.
  lemma {:induction false} W1_Mono(m: nat, n: nat)
    requires m <= n
    ensures Pow2(m) * Tri(m) <= Pow2(n) * Tri(n)
  {
    if m < n {
      W1_Mono(m, n - 1);                                       // ◀ W1
      R1_MulMono(Pow2(n - 1), Tri(n - 1), Pow2(n), Tri(n));   // ◀ W1
    }
  }
}
