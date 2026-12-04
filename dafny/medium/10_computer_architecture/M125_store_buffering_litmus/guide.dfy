/* Guide for M125 (Store buffering: SC forbids, TSO allows).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see. A step can be a conjunct of a predicate: the error then
    appears at the lemma that uses the predicate.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/10_computer_architecture/M125_store_buffering_litmus/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M125` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (a one-thread
program, a counter, a box holding a queue).
Part W: entries combined, on objects that are not the exercise's (litmus test LB under SC, one
thread with a store buffer).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes and `match`, sequences).
*/
module M125Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // An Option type, defined by hand as in the exercise: Dafny's standard libraries are not
  // enabled under the checker. Some(v) is a result, None means "this step is disabled".
  datatype Option<T> = None | Some(value: T)

  // P: ONE thread running  a := 1; b := a.  pc counts the instructions run (2 = done).
  datatype P = P(a: int, b: int, pc: nat)

  function PStep(s: P): P
  {
    if s.pc == 0 then s.(a := 1, pc := 1)
    else if s.pc == 1 then s.(b := s.a, pc := 2)
    else s
  }

  // Apply(n, ops): start from n, then Inc adds 1 and Dbl doubles, in the order of ops.
  datatype Op = Inc | Dbl

  function Apply(n: int, ops: seq<Op>): int
    decreases |ops|
  {
    if |ops| == 0 then n else Apply(if ops[0] == Inc then n + 1 else 2 * n, ops[1..])
  }

  // A box holding a queue q (oldest first) and a number n. Push appends; Pop moves the oldest
  // element into n. Both return an Option, like a step that may be disabled.
  datatype Box = Box(q: seq<int>, n: int)

  function Push(b: Box, v: int): Option<Box>
  {
    Some(b.(q := b.q + [v]))
  }

  function Pop(b: Box): Option<Box>
  {
    if |b.q| == 0 then None else Some(b.(q := b.q[1..], n := b.q[0]))
  }

  // ==== Part R ===============================================================================

  // R1 · a conjunct that ties data to the pc changes the GOAL LIST: an invariant is checked by
  // three lemmas (start, step, safety), and a conjunct is one more fact each of them may assume
  // and must keep. The safety fact alone, pc == 2 ==> b == 1, is true on every run but not
  // inductive: R1_step fails on the state P(0, 0, 1), where the load of a would read 0. No run
  // reaches that state, because a := 1 ran before pc became 1. The step conjunct says so, and
  // the probe in R1_unreachable shows it is now excluded.
  ghost predicate PInv(s: P)
  {
    && (s.pc == 2 ==> s.b == 1)
    && (s.pc >= 1 ==> s.a == 1)   // ◀ R1
  }

  lemma R1_init()
    ensures PInv(P(0, 0, 0))
  {
  }

  lemma R1_step(s: P)
    requires PInv(s)
    ensures PInv(PStep(s))
  {
  }

  lemma R1_unreachable()
  {
    // ? assert !PInv(P(0, 0, 1));
  }

  // R2 · `assert P(t);` before an `exists x :: P(x)` goal changes the CONTEXT: the verifier never
  // invents a witness, it tries only terms already in the proof. Asserting the property at one
  // concrete trace puts that trace in, and the exists follows. On literal arguments Dafny
  // evaluates a recursive function such as Apply all the way, so the assert itself needs no help.
  lemma R2_witness()
    ensures exists ops: seq<Op> :: Apply(0, ops) == 6
  {
    // ? assert Apply(0, [Inc, Inc]) == 2;
    assert Apply(0, [Inc, Dbl, Inc, Dbl]) == 6;   // ◀ R2
  }

  // R3 · `assert [] + [7] == [7];` changes the CONTEXT. A sequence equation that is itself the
  // goal is proved element by element. Inside a constructor, as Some(Box([] + [7], 0)) ==
  // Some(Box([7], 0)), it is not: the verifier compares the constructor arguments as terms, and
  // [] + [7] and [7] are different terms to it. Asserting the sequence equation first makes it
  // compare the two element by element; afterwards they are interchangeable. The same holds for
  // a slice such as [7][1..] against [].
  lemma R3_push()
    ensures Push(Box([], 0), 7) == Some(Box([7], 0))
  {
    // ? assert Push(Box([], 0), 7).value.q == [7];
    assert [] + [7] == [7];   // ◀ R3
  }

  lemma R3_pop()
    ensures Pop(Box([7], 0)) == Some(Box([], 7))
  {
    assert [7][1..] == [];   // ◀ R3
  }

  // ==== Part W ===============================================================================

  // W1 · R1 on two threads: litmus test LB (load buffering), the mirror image of the exercise's
  // test. Memory x, y start at 0. Thread A runs  r0 := x; y := 1  and thread B runs
  // r1 := y; x := 1  (loads first, then stores). The step's argument w says which thread runs
  // one instruction, so W1_step for every w covers every interleaving. Under SC the outcome
  // r0 == 1 && r1 == 1 is impossible: each load would have to see a store that comes after the
  // other load. The first conjunct is that safety fact; it is not inductive alone. The others
  // say what memory holds at each pc (written as an exact value: a load copies the value, so
  // "not 1" would not be enough), what a load of 1 tells about the other thread, and what B's
  // load read if A had not stored yet. Each one is needed: comment it out and W1_step fails.
  datatype Who = A | B

  datatype LB = LB(x: int, y: int, pcA: nat, pcB: nat, r0: int, r1: int)

  function LBStep(s: LB, w: Who): LB
  {
    match w
    case A =>
      if s.pcA == 0 then s.(r0 := s.x, pcA := 1)
      else if s.pcA == 1 then s.(y := 1, pcA := 2)
      else s
    case B =>
      if s.pcB == 0 then s.(r1 := s.y, pcB := 1)
      else if s.pcB == 1 then s.(x := 1, pcB := 2)
      else s
  }

  ghost predicate LBInv(s: LB)
  {
    && (s.pcA == 2 && s.pcB == 2 ==> !(s.r0 == 1 && s.r1 == 1))
    && s.x == (if s.pcB == 2 then 1 else 0)              // ◀ W1
    && s.y == (if s.pcA == 2 then 1 else 0)              // ◀ W1
    && (s.r0 == 1 ==> s.pcB == 2 && s.r1 == 0)           // ◀ W1
    && (s.pcB >= 1 && s.pcA <= 1 ==> s.r1 == 0)          // ◀ W1
  }

  lemma W1_init()
    ensures LBInv(LB(0, 0, 0, 0, 0, 0))
  {
  }

  lemma W1_step(s: LB, w: Who)
    requires LBInv(s)
    ensures LBInv(LBStep(s, w))
  {
  }

  // W2 · R2 + R3 on one thread with a store buffer. The thread runs  m := 1; r := m  on one
  // memory location m. A store goes into the buffer sb (oldest first); a load takes the youngest
  // buffered value (Fwd), else memory; GDrain writes the oldest buffered value to memory. The
  // outcome shown: the load reads 1 while memory still holds 0 (the store has not drained).
  // The states after each event are named and each step is asserted, so an error points at
  // one event. The first step appends to an empty buffer, so it needs R3's sequence equation;
  // the witness is R2's assert.
  datatype G = G(m: int, pc: nat, r: int, sb: seq<int>)

  datatype GEv = GExec | GDrain

  function Fwd(sb: seq<int>, m: int): int
  {
    if |sb| == 0 then m else sb[|sb| - 1]
  }

  function GStep(s: G, e: GEv): Option<G>
  {
    match e
    case GExec =>
      if s.pc == 0 then Some(s.(sb := s.sb + [1], pc := 1))
      else if s.pc == 1 then Some(s.(r := Fwd(s.sb, s.m), pc := 2))
      else None
    case GDrain =>
      if |s.sb| == 0 then None else Some(s.(m := s.sb[0], sb := s.sb[1..]))
  }

  function GRun(s: G, es: seq<GEv>): Option<G>
    decreases |es|
  {
    if |es| == 0 then Some(s)
    else match GStep(s, es[0])
      case None => None
      case Some(s1) => GRun(s1, es[1..])
  }

  ghost predicate ReadsOwn(es: seq<GEv>)
  {
    var o := GRun(G(0, 0, 0, []), es);
    o.Some? && o.value.pc == 2 && o.value.r == 1 && o.value.m == 0
  }

  lemma W2_forward()
    ensures exists es: seq<GEv> :: ReadsOwn(es)
  {
    var g1 := G(0, 1, 0, [1]);
    var g2 := G(0, 2, 1, [1]);
    assert [] + [1] == [1];                              // ◀ W2
    assert GStep(G(0, 0, 0, []), GExec) == Some(g1);
    // ? assert Fwd([1], 0) == 1;
    assert GStep(g1, GExec) == Some(g2);
    // ? assert GStep(g2, GExec) == None;
    assert ReadsOwn([GExec, GExec]);                     // ◀ W2
  }
}
