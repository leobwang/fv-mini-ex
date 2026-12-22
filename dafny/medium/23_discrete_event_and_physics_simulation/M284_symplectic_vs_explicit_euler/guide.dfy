/* Guide for M284 (Semi-implicit Euler keeps a shadow energy; explicit Euler blows up).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/23_discrete_event_and_physics_simulation/M284_symplectic_vs_explicit_euler/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M284` runs every experiment and
    prints what it says (it needs all four files of the folder: if you moved solution.dfy away to
    avoid spoilers, put it back first).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (spots on grid paper).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes, recursion).
*/
module M284Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A spot on grid paper: column a, row b.
  datatype Spot = Spot(a: int, b: int)

  // Its squared distance from Spot(0, 0), and a linear reading of it.
  ghost function Len2(p: Spot): int { p.a * p.a + p.b * p.b }

  ghost function Lean(p: Spot): int { p.a + 2 * p.b }

  // A hop goes one column to the right, and up or down by a rule that depends on the column. HopN
  // makes n hops; it takes the first one at the front. Gap: how far p lies above the curve b = a*a.
  function Hop(p: Spot): Spot { Spot(p.a + 1, p.b + 2 * p.a + 1) }

  function HopN(p: Spot, n: nat): Spot
    decreases n
  {
    if n == 0 then p else HopN(Hop(p), n - 1)
  }

  ghost function Gap(p: Spot): int { p.b - p.a * p.a }

  // Mix moves the spot, and MixN does it n times. Sum adds the two numbers.
  function Mix(p: Spot): Spot { Spot(p.a + 2 * p.b, 2 * p.a + p.b) }

  function MixN(p: Spot, n: nat): Spot
    decreases n
  {
    if n == 0 then p else MixN(Mix(p), n - 1)
  }

  ghost function Sum(p: Spot): int { p.a + p.b }

  // Cost(c, d, p): the squared length with a weight on each direction.
  ghost function Cost(c: int, d: int, p: Spot): int { c * p.a * p.a + d * p.b * p.b }

  // Tri(n) = 1 + 2 + ... + n, and Triple(n) = 3 * 3 * ... * 3 (n factors).
  ghost function Tri(n: nat): int { if n == 0 then 0 else Tri(n - 1) + n }

  ghost function Triple(n: nat): int { if n == 0 then 1 else 3 * Triple(n - 1) }

  // Lower bounds for both. The empty bodies are enough: automatic induction.
  lemma TriBig(n: nat)
    ensures Tri(n) >= n
  {
  }

  lemma TripleBig(n: nat)
    ensures Triple(n) > n
  {
  }

  // ==== Part R ===============================================================================

  // R1 · induction along a run. The recursive call changes the CONTEXT: the lemma's ensures for the
  // rest of the run, (Hop(p), n - 1), becomes known: the induction hypothesis. The rest of the run
  // starts at the state after one hop, not at p, because HopN takes its first hop at the front.
  // `decreases n` changes the GOAL LIST: the call must make the measure smaller, and the default
  // measure starts with p, of which Hop(p) is not a part. That one hop keeps the gap is an
  // identity between polynomials, (b + 2*a + 1) - (a + 1)*(a + 1) = b - a*a, which the verifier
  // proves by itself.
  // ({:induction false} turns off Dafny's automatic induction, which would make the call for us.)
  lemma {:induction false} R1_hop(p: Spot, n: nat)
    ensures Gap(HopN(p, n)) == Gap(p)
    decreases n                                                // ◀ R1
  {
    // ? assert Gap(Hop(p)) == Gap(p);
    // ? assert n > 0 ==> HopN(p, n) == HopN(Hop(p), n - 1);
    // ? assert n > 0 ==> Gap(HopN(Hop(p), n - 1)) == Gap(Hop(p));
    if n > 0 { R1_hop(Hop(p), n - 1); }                        // ◀ R1
  }

  // R2 · `var d := …; assert d * d >= 0;` for the right d changes the CONTEXT. The goal is an
  // inequality between two quadratics. On paper: right side minus left side is
  //   5*(a*a + b*b) - (a + 2*b)*(a + 2*b) = 4*a*a - 4*a*b + b*b = (2*a - b)*(2*a - b),
  // a square, so it is >= 0. The verifier can multiply out, but it does not guess which square to
  // look at. The assert is trivially true; its use is that it names the square. Give the number
  // under the square its own name d: written out as a product, it may be multiplied out again, and
  // then the verifier may no longer see a square.
  lemma R2_square(p: Spot)
    ensures Lean(p) * Lean(p) <= 5 * Len2(p)
  {
    // ? assert 5 * Len2(p) - Lean(p) * Lean(p) == 4 * p.a * p.a - 4 * p.a * p.b + p.b * p.b;
    // ? assert 5 * Len2(p) - Lean(p) * Lean(p) >= 0;
    var d := 2 * p.a - p.b; assert d * d >= 0;                 // ◀ R2
  }

  // R3 · a number that depends on a bound, as the witness of an `exists`, changes the CONTEXT. "Tri
  // exceeds every bound" is an exists for every B. Compute a witness n from B; `n: nat` adds the
  // goal n >= 0, so treat a negative B apart. Tri(n) for this n does not unfold to a number: a
  // lemma with a simple lower bound, Tri(n) >= n, says that it is large enough.
  lemma R3_beyond(B: int)
    ensures exists n: nat :: Tri(n) > B
  {
    var n: nat := if B < 0 then 1 else B + 1;
    // ? assert n > B;
    // ? assert Tri(n) > B;
    TriBig(n);                                                 // ◀ R3
  }

  // R4 · a sign fact about one factor changes the CONTEXT. The product m * e is at least m only if
  // e >= 1 (and m >= 0). Here e is a weighted sum of squares: it is >= 1 because p is not
  // Spot(0, 0) and both weights are >= 1. The verifier proves that when asked, but it does not
  // find it in the middle of a proof about a product. The assert makes it a separate, small goal.
  lemma R4_factor(n: nat, B: int, c: int, d: int, p: Spot)
    requires c >= 1 && d >= 1 && p != Spot(0, 0)
    requires n >= B >= 0
    ensures Triple(n) * Cost(c, d, p) > B
  {
    TripleBig(n);
    // ? assert Triple(n) > B;
    assert Cost(c, d, p) >= 1;                                 // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: a bound for every spot of a run: it lies on or above a slanted line, whatever the
  // slope m. R1_hop turns the gap at the end into the gap at the start. What is left is an
  // inequality about the last spot q alone, 4*q.a*q.a >= 4*m*q.a - m*m, and the difference of its
  // sides is a square (R2).
  lemma W1_above(p: Spot, n: nat, m: int)
    ensures 4 * HopN(p, n).b >= 4 * Gap(p) + 4 * m * HopN(p, n).a - m * m
  {
    R1_hop(p, n);                                              // ◀ W1
    var q := HopN(p, n);
    // ? assert Gap(q) == Gap(p);
    var d := 2 * q.a - m; assert d * d >= 0;                   // ◀ W1
  }

  // W2 · R1 with a factor: a quantity that every step multiplies by 3. The induction is R1's; the
  // factors collect in Triple(n), which unfolds once by itself.
  lemma {:induction false} W2_law(p: Spot, n: nat)
    ensures Sum(MixN(p, n)) == Triple(n) * Sum(p)
    decreases n
  {
    // ? assert Sum(Mix(p)) == 3 * Sum(p);
    if n > 0 { W2_law(Mix(p), n - 1); }                        // ◀ W2
  }

  // W3 · R3 + W2: from a positive sum, that quantity exceeds every bound. Choose the number of
  // steps from B (R3), get the exact value from the law (W2), and the size of the factor from
  // TripleBig.
  lemma W3_beyond(p: Spot, B: int)
    requires Sum(p) >= 1
    ensures exists n: nat :: Sum(MixN(p, n)) > B
  {
    var n: nat := if B < 0 then 0 else B;
    W2_law(p, n);                                              // ◀ W3
    TripleBig(n);                                              // ◀ W3
    // ? assert Sum(MixN(p, n)) >= Triple(n);
  }
}
