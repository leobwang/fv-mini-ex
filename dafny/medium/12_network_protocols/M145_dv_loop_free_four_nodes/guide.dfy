/* Guide for M145 (Distance-vector routing stays loop-free (4 nodes)).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is not
    an `assert` shows a broken alternative on purpose.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/12_network_protocols/M145_dv_loop_free_four_nodes/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M145` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no routers, no next hops).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, recursive functions, `if`, integer division,
`forall`).
*/
module M145Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Halve(x, k) is x halved k times (integer division), one halving after another: x itself for
  // k = 0, otherwise k - 1 more halvings of x / 2. For x >= 0 the value never goes up, and from
  // x >= 1 it goes strictly down, until it reaches 0, where it stays (0 / 2 == 0).
  ghost function Halve(x: int, k: nat): int
    decreases k
  {
    if k == 0 then x else Halve(x / 2, k - 1)
  }

  // Rise(x, k) is x counted up k times: the first argument grows at every step.
  ghost function Rise(x: int, k: nat): int
    decreases k
  {
    if k == 0 then x else Rise(x + 1, k - 1)
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive lemma call at the next point `R1_le(x / 2, k - 1);` changes the CONTEXT: the
  // lemma's `ensures` there, Halve(x / 2, k - 1) <= x / 2, becomes known (the induction hypothesis,
  // at a different first argument). With one unfolding, Halve(x, k) == Halve(x / 2, k - 1), and
  // x / 2 <= x, Dafny gets the goal. The statement is a bound that holds at every start x >= 0,
  // 0 included, which is what lets the hypothesis be used wherever the walk goes.
  lemma {:induction false} R1_le(x: int, k: nat)
    requires x >= 0
    ensures Halve(x, k) <= x
    decreases k
  {
    if k > 0 {
      // ? assert Halve(x / 2, k - 1) <= x / 2;
      R1_le(x / 2, k - 1);   // ◀ R1
    }
  }

  // R2 · the bound used one step ahead `R1_le(x / 2, k - 1);` changes the CONTEXT: it gives
  // Halve(x, k) == Halve(x / 2, k - 1) <= x / 2, and x / 2 < x when x >= 1, so the claim turns
  // strict. The strict claim cannot call itself (the probe): one step on, x / 2 may be 0 and k - 1
  // may be 0, so its own `requires` fail there.
  lemma R2_drop(x: int, k: nat)
    requires x >= 1 && k >= 1
    ensures Halve(x, k) < x
  {
    // ? R2_drop(x / 2, k - 1);
    R1_le(x / 2, k - 1);   // ◀ R2
  }

  // R3 · `decreases k` changes the GOAL LIST. With no `decreases`, the measure is the parameters
  // in order, (x, k), and x comes first: the call passes x + 1 for x, which is larger. `decreases k`
  // says the number of steps left gets smaller, which it does.
  lemma {:induction false} R3_rise(x: int, k: nat)
    ensures Rise(x, k) == x + k
    decreases k   // ◀ R3
  {
    if k > 0 {
      R3_rise(x + 1, k - 1);
    }
  }

  // R4 · `forall x, k | R(x, k) ensures Q(x, k) { … }` changes the CONTEXT: the body proves
  // Q(x, k) for arbitrary x and k with R(x, k) (its `ensures` is the body's goal), and afterwards
  // `forall x, k :: R(x, k) ==> Q(x, k)` is known. Here the body's call gives a fact about
  // x / 2 and k - 1, not Q itself, so the `ensures` names what to conclude.
  lemma R4_all()
    ensures forall x: int, k: nat :: x >= 1 && k >= 1 ==> Halve(x, k) < x
  {
    forall x: int, k: nat | x >= 1 && k >= 1
      ensures Halve(x, k) < x
    {
      R1_le(x / 2, k - 1);   // ◀ R4
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3 + R2 + R4: doubling with a cap. Dbl(x, k) doubles x k times, but never past 64
  // (Cap). From 0 <= y <= 64 the value never goes down (W1_ge, by induction R1 on the measure j, R3: the
  // first argument grows); from 1 <= x < 64 it goes strictly up, so it never comes back to x
  // (W1_never: the bound one step ahead, R2, for every x and k at once, R4). At 64 it stays.
  ghost function Cap(x: int): int
  {
    if x < 64 then x else 64
  }

  ghost function Dbl(x: int, k: nat): int
    decreases k
  {
    if k == 0 then x else Dbl(Cap(2 * x), k - 1)
  }

  lemma {:induction false} W1_ge(y: int, j: nat)
    requires 0 <= y <= 64
    ensures Dbl(y, j) >= y
    decreases j                          // ◀ W1
  {
    if j > 0 {
      W1_ge(Cap(2 * y), j - 1);          // ◀ W1
    }
  }

  lemma W1_never()
    ensures forall x: int, k: nat :: 1 <= x < 64 && k >= 1 ==> Dbl(x, k) != x
  {
    forall x: int, k: nat | 1 <= x < 64 && k >= 1
      ensures Dbl(x, k) != x
    {
      W1_ge(Cap(2 * x), k - 1);          // ◀ W1
    }
  }
}
