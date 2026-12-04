/* Guide for H068 (Verifying a machine-code loop).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/10_computer_architecture/H068_machine_code_sum_loop/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H068` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (Odd, the sum of
the first n odd numbers, and an 8-bit machine with 4 registers).
Part W: entries combined: a bound on Odd, and a straight-line program on that machine proved by
assertions per pc. No loop and no triangular numbers: the loop is the exercise.
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes, `match`, maps).
*/
module H068Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Odd(n) = 1 + 3 + … + (2n - 1), the sum of the first n odd numbers.
  ghost function Odd(n: nat): nat { if n == 0 then 0 else 2 * n - 1 + Odd(n - 1) }

  // A byte machine, narrower than the exercise's RV32 core: 4 registers g[0..3], all writable
  // (no hardwired zero), the pc counts instructions (+1 per step, not +4), and every value is
  // clipped to a byte by Clip(v) = v % 256. Clip is opaque, like the exercise's Wrap.
  opaque function Clip(v: int): int { v % 256 }

  type G = r: nat | r < 4

  // Li(rd, imm): load imm into rd.  AddR(rd, rs): rd := rd + rs.
  datatype Op = Li(rd: G, imm: int) | AddR(rd: G, rs: G)

  datatype M = M(pc: int, g: seq<int>)

  function Exec(m: M, o: Op): M
    requires |m.g| == 4
  {
    match o
    case Li(rd, imm) => M(Clip(m.pc + 1), m.g[rd := Clip(imm)])
    case AddR(rd, rs) => M(Clip(m.pc + 1), m.g[rd := Clip(m.g[rd] + m.g[rs])])
  }

  // Go runs up to n instructions of code and stops early at a pc that holds none.
  function Go(m: M, code: map<int, Op>, n: nat): M
    requires |m.g| == 4
    decreases n
  {
    if n == 0 || m.pc !in code then m else Go(Exec(m, code[m.pc]), code, n - 1)
  }

  // Dbl doubles the input a in g[2] into g[1]:  0: g1 := 0   1: g1 := g1 + g2   2: g1 := g1 + g2
  // and exits at pc 3, where no instruction is.
  const Dbl: map<int, Op> := map[0 := Li(1, 0), 1 := AddR(1, 2), 2 := AddR(1, 2)]

  // At(a, m): the assertion attached to each pc of Dbl, for the input a.
  ghost predicate At(a: nat, m: M) {
    && |m.g| == 4
    && a <= 100
    && m.g[2] == a
    && match m.pc
       case 0 => true
       case 1 => m.g[1] == 0
       case 2 => m.g[1] == a
       case 3 => m.g[1] == 2 * a
       case _ => false
  }

  // ==== Part R ===============================================================================

  // R1 · `reveal Clip();` changes the CONTEXT: Clip's body becomes known from that line on, in
  // this lemma only. Before it the verifier knows nothing about Clip(v), not even for a byte v.
  // Callers of R1_ClipId learn its ensures, never the body.
  lemma R1_ClipId(v: int)
    requires 0 <= v < 256
    ensures Clip(v) == v
  {
    // ? assert Clip(v) == v;
    reveal Clip();                                    // ◀ R1
  }

  // R2 · `{:induction false}` and a recursive call change the CONTEXT: the lemma's own ensures at
  // n - 1 is known only after the call (the induction hypothesis). Then Odd(n) unfolds one level
  // by itself, and the step from (n - 1) * (n - 1) to n * n is arithmetic the verifier does.
  lemma {:induction false} R2_OddSquare(n: nat)
    ensures Odd(n) == n * n
  {
    if n > 0 {
      // ? assert Odd(n - 1) == (n - 1) * (n - 1);
      R2_OddSquare(n - 1);                            // ◀ R2
    }
  }

  // R3 · induction on the LARGER argument. Odd(n) <= Odd(m) for n <= m: step m down to n. The
  // call at (n, m - 1) is smaller in Dafny's default order (the parameters in order: n stays,
  // m goes down), and it is again a recursive call that supplies the hypothesis.
  lemma {:induction false} R3_OddMono(n: nat, m: nat)
    requires n <= m
    ensures Odd(n) <= Odd(m)
  {
    if n < m {
      R3_OddMono(n, m - 1);                           // ◀ R3
    }
  }

  // R4 · a lemma call at a LITERAL changes the CONTEXT by a plain number. Dafny unfolds Odd(255)
  // only a few levels by itself, so the value of Odd(255) is unknown; R2's lemma at 255 gives
  // Odd(255) == 255 * 255, which the verifier computes.
  lemma R4_Odd255()
    ensures Odd(255) == 65025
  {
    // ? assert Odd(255) == 65025;
    R2_OddSquare(255);                                // ◀ R4
  }

  // R5 · a ghost predicate by `match m.pc` attaches one assertion to each pc (At, above). Where
  // At(a, m) is known together with the pc, the verifier knows that pc's assertion; with
  // `case _ => false`, At also says the pc is one of those listed. The probes ask.
  lemma R5_AtFacts(a: nat, m: M)
    requires At(a, m)
  {
    // ? assert m.pc == 2 ==> m.g[1] == a;
    // ? assert m.pc == 3 ==> m.g[1] == 2 * a;
    // ? assert 0 <= m.pc <= 3;
    // ? assert m.pc in Dbl;
  }

  // R6 · a lemma call `R1_ClipId(e);` changes the CONTEXT by Clip(e) == e at that e, and nowhere
  // else. Exec unfolds on a known instruction to terms Clip(m.pc + 1) and Clip(sum): each needs its
  // own call, and the call's requires (e is a byte) is a goal at the call.
  lemma R6_OneAdd(m: M)
    requires |m.g| == 4 && m.pc == 7 && 0 <= m.g[1] < 100 && 0 <= m.g[2] < 100
    ensures Exec(m, AddR(1, 2)).pc == 8
    ensures Exec(m, AddR(1, 2)).g[1] == m.g[1] + m.g[2]
  {
    R1_ClipId(m.pc + 1);                              // ◀ R6
    R1_ClipId(m.g[1] + m.g[2]);                       // ◀ R6
    // ? R1_ClipId(m.g[1] + m.g[2] + 200);
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R4: a 16-bit bound for Odd, with no product in sight. Odd(n) <= Odd(255) by
  // monotonicity (R3), and Odd(255) is a plain number by R4. The closed form at n (R2) is a
  // separate fact; a lemma that needs both calls both.
  lemma {:induction false} W1_OddBound(n: nat)
    requires n <= 255
    ensures Odd(n) < 65536
  {
    R4_Odd255();                                      // ◀ W1
    // ? assert Odd(n) <= Odd(255);
    R3_OddMono(n, 255);                               // ◀ W1
  }

  // W2 · R1 + R5 + R6: one instruction of Dbl takes the assertion at its pc to the assertion at
  // the next pc. `match m.pc` gives one case per pc of Dbl; in each, m.pc is a number, so Dbl[m.pc]
  // is a known instruction and Exec unfolds to its arm. Then one R1_ClipId call per Clip term:
  // the new pc first (every instruction here goes to pc + 1), then the value written. The
  // requires of each call comes from At at that pc: that is what At's bound a <= 100 is for.
  lemma W2_StepAt(a: nat, m: M)
    requires |m.g| == 4 && At(a, m) && m.pc in Dbl
    ensures At(a, Exec(m, Dbl[m.pc]))
  {
    R1_ClipId(m.pc + 1);                              // ◀ W2
    match m.pc
    case 0 =>
      R1_ClipId(0);                                   // ◀ W2
    case 1 =>
      R1_ClipId(m.g[1] + m.g[2]);                     // ◀ W2
    case 2 =>
      // ? R1_ClipId(2 * a);
      R1_ClipId(a + m.g[2]);                          // ◀ W2
  }

  // W3 · W2 + R2: a run of any length keeps At. Follow Go's own case split: when Go stops there
  // is nothing to do; otherwise one step (W2), then the recursive call on the next state with
  // n - 1. The recursive call's requires is At at the next state, which W2 just supplied.
  lemma {:induction false} W3_GoAt(a: nat, m: M, n: nat)
    requires |m.g| == 4 && At(a, m)
    ensures At(a, Go(m, Dbl, n))
    decreases n
  {
    if n > 0 && m.pc in Dbl {
      W2_StepAt(a, m);                                // ◀ W3
      W3_GoAt(a, Exec(m, Dbl[m.pc]), n - 1);          // ◀ W3
    }
  }

  // W4 · W3 + R5: partial correctness. Start at pc 0 with a in g[2], where At holds; after any
  // number of steps At still holds (W3), and if the run is at the exit pc 3, At's case 3 is the
  // answer. The ensures reads t.g[1] only after |t.g| == 4, so it is well-formed.
  lemma W4_Doubles(m0: M, a: nat, n: nat)
    requires |m0.g| == 4 && m0.pc == 0 && m0.g[2] == a && a <= 100
    ensures var t := Go(m0, Dbl, n); t.pc == 3 ==> |t.g| == 4 && t.g[1] == 2 * a
  {
    // ? assert |Go(m0, Dbl, n).g| == 4;
    W3_GoAt(a, m0, n);                                // ◀ W4
  }
}
