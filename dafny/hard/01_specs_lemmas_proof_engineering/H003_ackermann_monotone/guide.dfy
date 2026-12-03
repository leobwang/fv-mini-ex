/* Guide for H003 (Ackermann is monotone in both arguments).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/01_specs_lemmas_proof_engineering/H003_ackermann_monotone/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H003` runs every experiment and prints what it says.
    To try a variant without touching the exercise (a SKELETON checkpoint, say), copy problem.dfy
    or guide.dfy anywhere and run `tools/guide_sync.py --verify <copy>.dfy`: it verifies that one
    file as it stands. (tools/check-file accepts only the four files of a problem folder.)
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Ack, no Step or Diag).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, `if` statements, lemma calls),
induction by a recursive lemma call with `{:induction false}` (M005), a lemma call at a computed
argument (M005), and `decreases` on a lemma whose induction goes up (M006).
*/
module H003Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Pow2(n) = 2^n.
  // Jump(m, n) = n + 2^m, written as a NESTED recursion on m: Jump(m, n) applies Jump(m - 1, ·)
  // twice. Its recursive case calls Jump(m - 1, ·) at the VALUE of an inner call, as Ack does.
  // Dafny accepts it with its default measure (m, n): m drops at both calls.
  function Pow2(n: nat): nat { if n == 0 then 1 else 2 * Pow2(n - 1) }

  function Jump(m: nat, n: nat): nat { if m == 0 then n + 1 else Jump(m - 1, Jump(m - 1, n)) }

  // ==== Part R ===============================================================================

  // R1 · a recursive lemma call at a COMPUTED argument, under the lemma's DEFAULT measure, changes
  // the CONTEXT: the lemma's ensures at that value become known. A lemma with no decreases clause
  // is measured by its parameters in order, compared lexicographically: here (m, n). The call at
  // (m - 1, Jump(m - 1, n)) terminates because m drops, however big the second argument is.
  // Unfolded once, Jump(m, n) is Jump(m - 1, v) with v = Jump(m - 1, n): the call at n gives
  // n < v, the call at v gives v < Jump(m, n). The first probe after the lemma swaps the
  // parameters: the default measure becomes (n, m), and the call at a bigger n is rejected. The
  // second one shows why the exercise uses {:induction false}: with automatic induction on, Dafny
  // silently supplies BOTH calls, and the lemma verifies with an empty body.
  lemma {:induction false} R1_JumpAbove(m: nat, n: nat)
    ensures n < Jump(m, n)
  {
    if m > 0 {
      // ? assert Jump(m, n) == Jump(m - 1, Jump(m - 1, n));
      // ? assert n < Jump(m - 1, n);
      R1_JumpAbove(m - 1, n);                   // ◀ R1
      R1_JumpAbove(m - 1, Jump(m - 1, n));      // ◀ R1
      // ? assert n < Jump(m - 1, n) < Jump(m, n);
    }
  }

  // ? lemma {:induction false} R1_Bad(n: nat, m: nat) ensures n < Jump(m, n) { if m > 0 { R1_Bad(n, m - 1); R1_Bad(Jump(m - 1, n), m - 1); } }
  // ? lemma R1_Auto(m: nat, n: nat) ensures n < Jump(m, n) { }

  // R2 · `decreases b - a` on a lemma whose induction goes UP, from a towards b, changes the GOAL
  // LIST: the recursive call at a + 1 must make b - a smaller (it does, by 1), and b - a must be
  // >= 0 (it is, from `requires a <= b`). The default measure (a, b) fails, because a goes up.
  // One step of the chain, Pow2(a) <= Pow2(a + 1), the verifier sees by unfolding Pow2(a + 1);
  // the rest of the chain, from a + 1 to b, is the recursive call.
  lemma {:induction false} R2_PowMono(a: nat, b: nat)
    requires a <= b
    ensures Pow2(a) <= Pow2(b)
    decreases b - a           // ◀ R2
  {
    if a < b {
      // ? assert Pow2(a) <= Pow2(a + 1);
      R2_PowMono(a + 1, b);   // ◀ R2
    }
  }

  // R3 · a call to a lemma with a `requires` changes the GOAL LIST: the requires, at the call's
  // arguments, is a goal at the call ("a precondition for this call could not be proved"), and
  // only then do the ensures become known. When the requires is itself a lemma's conclusion, call
  // that lemma first: here R2_PowMono(n, Jump(m, n)) needs n <= Jump(m, n), which R1 gives.
  lemma {:induction false} R3_PowJump(m: nat, n: nat)
    ensures Pow2(n) <= Pow2(Jump(m, n))
  {
    // ? assert n <= Jump(m, n);
    R1_JumpAbove(m, n);              // ◀ R3
    R2_PowMono(n, Jump(m, n));       // ◀ R3
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3: Jump is monotone in its second argument, by induction on m.
  //   Unfolded once, Jump(m, a) is Jump(m - 1, Jump(m - 1, a)), and the same for b.
  //   the induction hypothesis at the same a, b: Jump(m - 1, a) <= Jump(m - 1, b)        (R1);
  //   the induction hypothesis at the two computed VALUES Jump(m - 1, a), Jump(m - 1, b):
  //   its requires is exactly what the first call gave                             (R1, R3).
  lemma {:induction false} W1_JumpMonoN(m: nat, a: nat, b: nat)
    requires a <= b
    ensures Jump(m, a) <= Jump(m, b)
  {
    if m > 0 {
      W1_JumpMonoN(m - 1, a, b);                            // ◀ W1
      W1_JumpMonoN(m - 1, Jump(m - 1, a), Jump(m - 1, b));  // ◀ W1
    }
  }

  // W2 · R2 + R3 + W1: Jump is monotone in its first argument, by induction UP from a to b.
  //   measure: b - a, as in R2                                                            (R2);
  //   one step, Jump(a, n) <= Jump(a + 1, n): Jump(a + 1, n) is Jump(a, Jump(a, n)), so it is
  //   W1 at the pair (n, Jump(a, n)), whose requires n <= Jump(a, n) is R1's conclusion  (R3);
  //   the rest of the chain, from a + 1 to b, is the recursive call.
  lemma {:induction false} W2_JumpMonoM(a: nat, b: nat, n: nat)
    requires a <= b
    ensures Jump(a, n) <= Jump(b, n)
    decreases b - a                       // ◀ W2
  {
    if a < b {
      // ? assert Jump(a, n) <= Jump(a + 1, n);
      R1_JumpAbove(a, n);                 // ◀ W2
      W1_JumpMonoN(a, n, Jump(a, n));     // ◀ W2
      // ? assert Jump(a + 1, n) >= Jump(a, n);
      W2_JumpMonoM(a + 1, b, n);          // ◀ W2
    }
  }
}
