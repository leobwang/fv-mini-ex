/* Guide for M224 (Bitonic compare-exchange partners via xor).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/19_gpu_kernels/M224_bitonic_partner_race_free/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M224` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined on a "swap with your mate" step of 90 workers (no Partner, no BLOCK).
Assumed: Dafny basics (lemmas with `requires`/`ensures`, datatypes, sets, `forall` in specs).
*/
module M224Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // N = 90 workers. An Op is (who, cell, store): which worker, which cell, a store or a load.
  // Two Ops Clash when different workers touch the same cell and at least one stores; a set of
  // Ops is Clean when no two of them clash.
  const N: int := 90

  datatype Op = Op(who: int, cell: int, store: bool)

  predicate Clash(x: Op, y: Op) { x.who != y.who && x.cell == y.cell && (x.store || y.store) }

  ghost predicate Clean(ops: set<Op>) { forall x, y :: x in ops && y in ops ==> !Clash(x, y) }

  // Byte(n) is the 8-bit pattern of an int n in 0 .. 255, Num(x) the int of a pattern x. Both
  // are opaque. Under a mask m, worker t's mate is Mate(t, m) = Num(Byte(t) ^ m): t with the
  // bits of m flipped, anywhere in 0 .. 255. In MateStep(m), worker t is active when its mate
  // is above it, and then stores into its own cell Me(t) = t and into its mate's cell.
  opaque function Byte(n: int): bv8
    requires 0 <= n < 256
  {
    n as bv8
  }

  opaque function Num(x: bv8): int
  {
    x as int
  }

  function Me(t: int): int { t }

  function Mate(t: int, m: bv8): int
    requires 0 <= t < 256
  {
    Num(Byte(t) ^ m)
  }

  ghost function MateStep(m: bv8): set<Op>
  {
    (set t | 0 <= t < N && Mate(t, m) > t :: Op(t, Me(t), true))
    + (set t | 0 <= t < N && Mate(t, m) > t :: Op(t, Mate(t, m), true))
  }

  // HalfStep: worker t (0 <= t < 45) stores into cells Dbl(t) = 2t and DblUp(t) = 2t + 1.
  // Stored(ops, c): some Op of ops stores into cell c.
  function Dbl(t: int): int { 2 * t }
  function DblUp(t: int): int { 2 * t + 1 }

  ghost function HalfStep(): set<Op>
  {
    (set t | 0 <= t < N / 2 :: Op(t, Dbl(t), true))
    + (set t | 0 <= t < N / 2 :: Op(t, DblUp(t), true))
  }

  ghost predicate Stored(ops: set<Op>, c: int) { exists w :: Op(w, c, true) in ops }

  // ==== Part R ===============================================================================

  // R1 · `reveal Byte(), Num();` changes the CONTEXT. An opaque conversion is a black box: the
  // verifier knows its signature and nothing about its body, not even Num(5) == 5. After the
  // reveal it knows both bodies on every path below. Going from bv8 to int and back is then
  // automatic: Num(x) is in 0 .. 255, and Byte of it is x again.
  lemma R1_back(x: bv8)
    ensures 0 <= Num(x) < 256 && Byte(Num(x)) == x
  {
    // ? assert Num(5) == 5;
    reveal Byte(), Num();                         // ◀ R1
    // ? assert Num(200) == 200;
  }

  // R2 · `assert n % 256 == n;` changes the CONTEXT. `n as bv8` keeps n modulo 256, so going
  // from int to bv8 and back gives n % 256. The verifier knows that, but it does not see by
  // itself that n % 256 is n when 0 <= n < 256, and it searches until it runs out of resource.
  // The assert hands it that fact, and the round trip follows at once.
  lemma R2_round_trip(n: int)
    requires 0 <= n < 256
    ensures Num(Byte(n)) == n
  {
    reveal Byte(), Num();
    assert n % 256 == n;                          // ◀ R2
  }

  // R3 · facts about bv8 values are decided bit by bit, so they need no step: xor twice with
  // the same mask is the identity, and two values below 128 (top bit clear) xor to a value
  // below 128. What is false fails: x ^ m != x needs m != 0. No step: every probe is either
  // known or unknown.
  lemma R3_bits(x: bv8, m: bv8)
    requires x < 128 && m < 128
  {
    // ? assert (x ^ m) ^ m == x;
    // ? assert x ^ m < 128;
    // ? assert x ^ m != x;
  }

  // R4 · lemma calls with the conversions kept opaque change the CONTEXT. Mate(Mate(t, m), m)
  // == t needs both crossings: int to bv8 and back at t (R2), and bv8 to int and back at
  // Byte(t) ^ m (R1). Called as lemmas, they are two equations about the opaque Byte and Num,
  // and with the xor fact of R3 the rest is rewriting. Revealing Byte and Num here instead
  // makes the verifier mix int and bit-vector arithmetic: the probe runs out of resource.
  lemma R4_mate_twice(t: int, m: bv8)
    requires 0 <= t < 256 && m != 0
    ensures 0 <= Mate(t, m) < 256
    ensures Mate(Mate(t, m), m) == t
    ensures Mate(t, m) != t
  {
    // ? reveal Byte(), Num();
    R2_round_trip(t);                             // ◀ R4
    R1_back(Byte(t) ^ m);                         // ◀ R4
  }

  // R5 · `forall t | P(t) ensures Q(t) { L(t); }` changes the CONTEXT. A lemma call gives its
  // fact for ONE worker. The forall statement proves Q for an arbitrary t (the body runs once,
  // on a fresh t), and afterwards `forall t :: P(t) ==> Q(t)` is known, at every term
  // Mate(_, m) that comes up later. The statement can also range over several variables, such as
  // two arbitrary Ops of a set (W1).
  lemma R5_lift(m: bv8)
    requires m != 0
    ensures forall t :: 0 <= t < N ==> 0 <= Mate(t, m) < 256 && Mate(Mate(t, m), m) == t
  {
    forall t | 0 <= t < N ensures 0 <= Mate(t, m) < 256 && Mate(Mate(t, m), m) == t { R4_mate_twice(t, m); }   // ◀ R5
  }

  // R6 · `assert F(t) in (set k | R(k) :: F(k));` before an `exists w :: … in …` goal changes the
  // CONTEXT. The verifier never invents a witness. Asserting membership at a concrete t puts
  // that element into the proof, and the exists follows. It proves the membership only when the
  // element is written as the comprehension writes it, F(t): Op(3, DblUp(3), true), not
  // Op(3, 7, true). With two comprehension parts, a case split picks the part.
  lemma R6_witness()
    ensures forall c :: 0 <= c < N ==> Stored(HalfStep(), c)
  {
    // ? assert Op(3, 7, true) in HalfStep();
    // ? assert Op(3, DblUp(3), true) in HalfStep();
    forall c | 0 <= c < N ensures Stored(HalfStep(), c) {
      if c % 2 == 0 {
        assert Op(c / 2, Dbl(c / 2), true) in HalfStep();     // ◀ R6
      } else {
        assert Op(c / 2, DblUp(c / 2), true) in HalfStep();   // ◀ R6
      }
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R4 + R5: MateStep(m) is Clean. Two different workers clash only if two mate cells are
  // equal, or an own cell is another active worker's mate cell. So take two arbitrary Ops (R5)
  // and state "Mate is its own inverse" (R4) for the worker of each. The verifier rules out both
  // cases by itself: equal mate cells give equal workers (apply Mate to both), and
  // t == Mate(u, m) gives Mate(t, m) == u < t, so t is not active.
  lemma W1_mate_step_clean(m: bv8)
    requires m != 0
    ensures Clean(MateStep(m))
  {
    forall x, y | x in MateStep(m) && y in MateStep(m)
      ensures !Clash(x, y)
    {
      R4_mate_twice(x.who, m);   // ◀ W1
      R4_mate_twice(y.who, m);   // ◀ W1
    }
  }
}
