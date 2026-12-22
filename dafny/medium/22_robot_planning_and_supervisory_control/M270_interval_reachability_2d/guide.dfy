/* Guide for M270 (Interval reachability for a 2-D integer linear plant).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/22_robot_planning_and_supervisory_control/M270_interval_reachability_2d/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M270` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (magnitude bounds |x| <= h on a
one-dimensional plant, not intervals and boxes on a two-dimensional one).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes, sequences, recursive functions,
`forall` in specs).
*/
module M270Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Abs(x): the magnitude |x|. Like the exercise's Scale it splits into two cases.
  // AbsMulLe: if |x| <= h then |c * x| <= |c| * h. One product: the verifier proves it as it
  // stands, as it proves the exercise's ScaleSound.
  // Total(ins, n): the sum of the first n entries of ins (front-recursive on n).
  // Gain(a, x0, ins, n): a one-dimensional plant x' = a * x + ins[k], after n inputs from x0.
  // Env(a, h0, m, n): its magnitude envelope: h' = |a| * h + m, after n ticks from h0.
  function Abs(x: int): int { if x >= 0 then x else -x }

  lemma AbsMulLe(c: int, x: int, h: int)
    requires Abs(x) <= h
    ensures Abs(c * x) <= Abs(c) * h
  {
  }

  function Total(ins: seq<int>, n: nat): int
    requires n <= |ins|
  {
    if n == 0 then 0 else Total(ins, n - 1) + ins[n - 1]
  }

  function Gain(a: int, x0: int, ins: seq<int>, n: nat): int
    requires n <= |ins|
  {
    if n == 0 then x0 else a * Gain(a, x0, ins, n - 1) + ins[n - 1]
  }

  function Env(a: int, h0: int, m: int, n: nat): int
  {
    if n == 0 then h0 else Abs(a) * Env(a, h0, m, n - 1) + m
  }

  // ==== Part R ===============================================================================

  // R1 · a lemma call `L(e1, …, ek);` changes the GOAL LIST and the CONTEXT: L's requires at
  // e1 … ek become goals right there, and L's ensures at e1 … ek become known after it. It is
  // how a proof reuses a fact at the exact terms it needs. Here each product alone is easy (the
  // probe), but the sum of two, each Abs a case split, runs out of resources unless every
  // product's bound is supplied by a call.
  lemma R1_twoTerms(c1: int, c2: int, x1: int, x2: int, h1: int, h2: int)
    requires Abs(x1) <= h1 && Abs(x2) <= h2
    ensures Abs(c1 * x1 + c2 * x2) <= Abs(c1) * h1 + Abs(c2) * h2
  {
    // ? assert Abs(c1 * x1) <= Abs(c1) * h1;
    AbsMulLe(c1, x1, h1);   // ◀ R1
    AbsMulLe(c2, x2, h2);   // ◀ R1
  }

  // R2 · `{:induction false}` plus a recursive call `L(…, n - 1);` changes the CONTEXT: the
  // call is the induction hypothesis, L's ensures at n - 1. A front-recursive function such as
  // Total(ins, n) unfolds to Total(ins, n - 1) + ins[n - 1], so the hypothesis at n - 1 is
  // exactly what the step from n - 1 to n needs. With {:induction false} the verifier does not
  // supply the hypothesis itself; the `if n > 0` keeps n - 1 a nat.
  lemma {:induction false} R2_nonneg(ins: seq<int>, n: nat)
    requires n <= |ins|
    requires forall k :: 0 <= k < |ins| ==> ins[k] >= 0
    ensures Total(ins, n) >= 0
  {
    if n > 0 {
      // ? assert Total(ins, n - 1) >= 0;
      R2_nonneg(ins, n - 1);   // ◀ R2
    }
  }

  // R3 · a forall statement `forall n | R(n) ensures Q(n) { body }` changes the CONTEXT: after
  // it, `forall n :: R(n) ==> Q(n)` is known. Its goal is Q(n) for an arbitrary n with R(n),
  // and the body proves it, typically by calling a lemma at that n. A lemma call proves one
  // instance; the forall statement turns "a lemma for every n" into one quantified fact.
  lemma R3_allPrefixes(ins: seq<int>)
    requires forall k :: 0 <= k < |ins| ==> ins[k] >= 0
    ensures forall n :: 0 <= n <= |ins| ==> Total(ins, n) >= 0
  {
    forall n | 0 <= n <= |ins|
      ensures Total(ins, n) >= 0
    {
      R2_nonneg(ins, n);   // ◀ R3
    }
    // ? assert Total(ins, |ins|) >= 0;
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R1: the plant stays inside its envelope after any n inputs of magnitude at most m.
  //   if n > 0: the induction hypothesis at n - 1 (R2), then the one-product lemma at the state
  //   and envelope after n - 1 ticks (R1); its requires is exactly the hypothesis.
  lemma {:induction false} W1_envelope(a: int, x0: int, h0: int, m: int, ins: seq<int>, n: nat)
    requires Abs(x0) <= h0
    requires forall k :: 0 <= k < |ins| ==> Abs(ins[k]) <= m
    requires n <= |ins|
    ensures Abs(Gain(a, x0, ins, n)) <= Env(a, h0, m, n)
  {
    if n > 0 {
      W1_envelope(a, x0, h0, m, ins, n - 1);                         // ◀ W1
      AbsMulLe(a, Gain(a, x0, ins, n - 1), Env(a, h0, m, n - 1));   // ◀ W1
    }
  }
}
