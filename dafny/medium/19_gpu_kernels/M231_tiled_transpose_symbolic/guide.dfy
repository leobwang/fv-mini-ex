/* Guide for M231 (Tiled shared-memory transpose for any multiple-of-32 size).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/19_gpu_kernels/M231_tiled_transpose_symbolic/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M231` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined on a parking garage (no tiles, no threads, no transpose).
Assumed: Dafny basics (lemmas with `requires`/`ensures`, `if`, tuples, sets and set
comprehensions, `forall` statements, helper lemmas called from a proof).
*/
module M231Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A parking garage has F floors of S spots each, S a symbolic number. Spot k (0 <= k < S) on
  // floor f gets the ticket number Spot(S, f, k) = f * S + k: floor 0 has tickets 0 .. S - 1,
  // floor 1 the next S, and so on. Spot is opaque, as the exercise's index function is.
  opaque function Spot(S: int, f: int, k: int): int { f * S + k }

  // The guide's monotonicity helper: multiplying by n >= 0 keeps the order.
  lemma MulLe(a: int, b: int, n: int)
    requires a <= b && n >= 0
    ensures a * n <= b * n
  {
  }

  // Spots are painted in bays of BAY = 4: spot k is position j of bay b when k = b * BAY + j.
  // A floor has B bays, so S = BAY * B. Valet(B, F) records, for every floor f, bay b and
  // position j, the pair (ticket of that spot, j).
  const BAY: int := 4

  function Park(B: int, f: int, b: int, j: int): int { Spot(BAY * B, f, b * BAY + j) }

  ghost function Valet(B: int, F: int): set<(int, int)> {
    set f, b, j | 0 <= f < F && 0 <= b < B && 0 <= j < BAY :: (Park(B, f, b, j), j)
  }

  // ==== Part R ===============================================================================

  // R1 · `reveal Spot();` changes the CONTEXT. An `opaque function` is a black box: the
  // verifier knows its signature and nothing about its body, not even on literals. After
  // `reveal Spot();` the body is known on every path below it, so Spot(S, f, k) == f * S + k.
  // That a product of two nonnegative numbers is nonnegative it then knows by itself.
  lemma R1_reveal(S: int, f: int, k: int)
    requires 0 <= f && 0 <= k < S
    ensures 0 <= Spot(S, f, k)
  {
    // ? assert Spot(S, 0, 3) == 3;
    reveal Spot();                                // ◀ R1
    // ? assert Spot(S, f, k) == f * S + k;
  }

  // R2 · a call `MulLe(a, b, n);` of a small nonlinear helper changes the CONTEXT: its ensures
  // a * n <= b * n is known at these a, b, n. With S symbolic, f * S is a product of two
  // variables (nonlinear arithmetic), and the verifier does not compare f * S with F * S by
  // itself. Proved alone, in a lemma with nothing else in it, the order fact is easy for it
  // (MulLe has an empty body); called here at a = f + 1, it closes the goal.
  lemma R2_mono(S: int, f: int, F: int)
    requires 0 <= f < F && S >= 0
    ensures f * S + S <= F * S
  {
    // ? assert (f + 1) * S == f * S + S;
    MulLe(f + 1, F, S);                           // ◀ R2
  }

  // R3 · linear facts about a CONSTANT size change nothing you must prove. With BAY = 4 a
  // literal, b * BAY + j is linear, and the verifier knows by itself that the bay and position
  // of a spot are unique (0 <= j < BAY), that k / BAY and k % BAY are in range, and that they
  // recombine to k. The same uniqueness with the symbolic S is nonlinear and unknown. No step:
  // probes only.
  lemma R3_constant(S: int, b: int, j: int, b2: int, j2: int, k: int)
    requires 0 <= j < BAY && 0 <= j2 < BAY && 0 <= k < 10 * BAY
  {
    // ? assert b * BAY + j == b2 * BAY + j2 ==> b == b2 && j == j2;
    // ? assert 0 <= k / BAY < 10 && 0 <= k % BAY < BAY;
    // ? assert k / BAY * BAY + k % BAY == k;
    // ? assert 0 <= j < S && 0 <= j2 < S && b * S + j == b2 * S + j2 ==> b == b2;
  }

  // R4 · `assert Park(B, f, b, j) == v;` (naming a witness through the comprehension's own
  // function) changes the CONTEXT. A pair (v, w) is in `set f, b, j | R(f, b, j) :: (Park(B, f,
  // b, j), j)` exactly when ONE triple with R gives both v == Park(B, f, b, j) and w == j. The
  // verifier never searches for the triple: it tries only terms Park(_, _, _, _) already in the
  // proof. Here the triple for spot k is (f, k / BAY, k % BAY) (R3), and Park of it equals
  // Spot(BAY * B, f, k) WITHOUT a reveal: the arguments b * BAY + j and k are equal, and an
  // opaque function gives equal results on equal arguments.
  lemma R4_witness(B: int, F: int, f: int, k: int)
    requires 0 <= f < F && 0 <= k < BAY * B
    ensures (Spot(BAY * B, f, k), k % BAY) in Valet(B, F)
  {
    // ? assert Spot(BAY * B, f, k / BAY * BAY + k % BAY) == Spot(BAY * B, f, k);
    // ? assert (Spot(BAY * B, f, k), 0) in Valet(B, F);
    assert Park(B, f, k / BAY, k % BAY) == Spot(BAY * B, f, k);   // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: every ticket of an F-floor garage is below F * S. Reveal Spot, then the
  // monotonicity helper at the next floor: f * S + k < (f + 1) * S <= F * S.
  lemma W1_ticket_bound(S: int, F: int, f: int, k: int)
    requires 0 <= f < F && 0 <= k < S
    ensures Spot(S, f, k) < F * S
  {
    reveal Spot();                                // ◀ W1
    MulLe(f + 1, F, S);                           // ◀ W1
  }

  // W2 · R1 + R2: a spot on a higher floor has a larger ticket. The floors differ by
  // f - g >= 1, so the tickets differ by at least (f - g) * S >= 1 * S, which beats the
  // difference of the positions (less than S). The helper is called at a = 1, on the floor
  // difference.
  lemma W2_higher_floor(S: int, g: int, m: int, f: int, k: int)
    requires g < f && 0 <= m < S && 0 <= k < S
    ensures Spot(S, g, m) < Spot(S, f, k)
  {
    reveal Spot();                                // ◀ W2
    MulLe(1, f - g, S);                           // ◀ W2
  }

  // W3 · R4 for every spot: a forall statement over the pairs (f, k) runs R4's step for an
  // arbitrary pair, and afterwards every spot of every floor is known to be in Valet.
  lemma W3_valet_covers(B: int, F: int)
    ensures forall f, k :: 0 <= f < F && 0 <= k < BAY * B ==>
              (Spot(BAY * B, f, k), k % BAY) in Valet(B, F)
  {
    forall f, k | 0 <= f < F && 0 <= k < BAY * B
      ensures (Spot(BAY * B, f, k), k % BAY) in Valet(B, F)
    {
      assert Park(B, f, k / BAY, k % BAY) == Spot(BAY * B, f, k);   // ◀ W3
    }
  }
}
