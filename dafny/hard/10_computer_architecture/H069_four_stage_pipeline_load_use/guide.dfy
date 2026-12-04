/* Guide for H069 (Four-stage pipeline with load-use stall).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see. Some steps are the first line of a two-line expression
    (`if … then … else` over two lines): commenting it out leaves the second line, a simpler
    function that still type-checks, and the lemmas that use it show what goes wrong.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/10_computer_architecture/H069_four_stage_pipeline_load_use/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H069` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined on a memory machine with ONE write latch and a "port busy" input (a
  write buffer in front of memory), not on the exercise's pipeline: no registers, no x0, no
  fetch latch, no loads.
Assumed: Dafny basics (functions, lemmas, datatypes, `match`), E105 (Rd, Wr, x0) and M121 (Option
latches, Burch-Dill flushing, the commuting diagram, a recursive call as the induction hypothesis).
*/
module H069Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Option<A>: a latch that is empty (None, a bubble) or holds one value (Some(v)).
  datatype Option<A> = None | Some(v: A)

  // Memory: a map from addresses to values; an address never written reads 0.
  function Get(mem: map<int, int>, addr: int): int { if addr in mem then mem[addr] else 0 }

  // A pending write Wt(a, v): "address a gets v", computed but not yet in memory.
  datatype Wt = Wt(a: int, v: int)

  // Put lands a pending write in memory, if there is one.
  function Put(m: map<int, int>, o: Option<Wt>): map<int, int> {
    match o
    case None => m
    case Some(t) => m[t.a := t.v]
  }

  // Commands of the memory machine: Set(a, v) writes v to a; Copy(dst, src) copies the value at
  // src to dst; Skip does nothing.
  datatype Cmd = Set(a: int, v: int) | Copy(dst: int, src: int) | Skip

  // The spec machine runs the commands cs in order, one per step; at i >= |cs| it halts.
  datatype Mem = Mem(i: nat, m: map<int, int>)

  function Do(c: Cmd, m: map<int, int>): map<int, int> {
    match c
    case Set(a, v) => m[a := v]
    case Copy(dst, src) => m[dst := Get(m, src)]
    case Skip => m
  }

  function MStep(cs: seq<Cmd>, s: Mem): Mem {
    if s.i < |cs| then Mem(s.i + 1, Do(cs[s.i], s.m)) else s
  }

  // n spec steps, the FIRST step innermost: step once, then run n - 1 more. (The exercise's runs
  // are the other way round: n - 1 steps, then the last one outermost.)
  function MRun(cs: seq<Cmd>, s: Mem, n: nat): Mem
    decreases n
  {
    if n == 0 then s else MRun(cs, MStep(cs, s), n - 1)
  }

  // The same machine with a write latch q between "compute the write" and "memory". One cycle,
  // BStep(cs, b, busy), works on the OLD b: the write in q lands in memory (Put). Then, unless the
  // memory port is busy this cycle (busy is an input: any value, every cycle), the next command
  // reads memory through Peek and puts its write into q. A busy cycle issues nothing: q empties
  // and i stays, so the spec machine sees no step (a stutter).
  datatype Buf = Buf(i: nat, m: map<int, int>, q: Option<Wt>)

  // The bypass: the value at a that the next command must see. b.m is one cycle behind while q
  // is full.
  function Peek(b: Buf, a: int): int {
    if b.q.Some? && b.q.v.a == a then b.q.v.v else          // ◀ W1
    Get(b.m, a)
  }

  function BStep(cs: seq<Cmd>, b: Buf, busy: bool): Buf {
    var m1 := Put(b.m, b.q);
    if busy || b.i >= |cs| then Buf(b.i, m1, None)
    else
      Buf(b.i + 1, m1,
          match cs[b.i]
          case Set(a, v) => Some(Wt(a, v))
          case Copy(dst, src) => Some(Wt(dst, Peek(b, src)))
          case Skip => None)
  }

  // One cycle per entry of bs (bs[0] first): bs[j] says whether the port is busy in cycle j.
  function BRun(cs: seq<Cmd>, b: Buf, bs: seq<bool>): Buf
    decreases |bs|
  {
    if |bs| == 0 then b else BRun(cs, BStep(cs, b, bs[0]), bs[1..])
  }

  // Burch-Dill abstraction: finish the write in flight, then read off i and the memory.
  function Abs(b: Buf): Mem { Mem(b.i, Put(b.m, b.q)) }

  // Newest(m, o, y, a): the value a will hold once two pending writes land, the older o first,
  // then the younger y.
  function Newest(m: map<int, int>, o: Option<Wt>, y: Option<Wt>, a: int): int {
    if y.Some? && y.v.a == a then y.v.v else                 // ◀ R1
    if o.Some? && o.v.a == a then o.v.v else
    Get(m, a)
  }

  // What the command in a latch c will write, if anything, reading its source from m.
  function Writes(c: Option<Cmd>, m: map<int, int>): Option<Wt> {
    match c
    case Some(Set(a, v)) => Some(Wt(a, v))
    case Some(Copy(dst, src)) => Some(Wt(dst, Get(m, src)))
    case _ => None
  }

  // ==== Part R ===============================================================================

  // R1 · an `if … then … else if … then … else …` chain changes the CONTEXT of each later arm:
  // an arm is reached only when every test above it failed, so the first test that holds wins.
  // Two writes in flight to the same address: the newer one must win, so it is tested FIRST.
  // The test below checks Newest against landing both writes, oldest first. The probe lands them
  // in the wrong order: it differs when both write a.
  lemma R1_newest(m: map<int, int>, o: Option<Wt>, y: Option<Wt>, a: int)
    ensures Newest(m, o, y, a) == Get(Put(Put(m, o), y), a)
  {
    // ? assert Newest(m, o, y, a) == Get(Put(Put(m, y), o), a);
  }

  // R2 · a nested pattern `case Some(Copy(dst, src)) =>` changes the CONTEXT: in that arm the
  // verifier knows c == Some(Copy(dst, src)), two constructors at once, and `case _ =>` collects
  // the rest. A function written by such a match unfolds to one arm once the verifier knows the
  // constructors; the requires below tells it.
  lemma R2_nested(c: Option<Cmd>, m: map<int, int>, dst: int, src: int)
    requires c == Some(Copy(dst, src))                       // ◀ R2
    ensures Writes(c, m) == Some(Wt(dst, Get(m, src)))
  {
    // ? assert c.v.Copy? && c.v.src == src;
  }

  // R3 · a `requires` that fixes the branch of an `if c then A else B` in an ensures changes the
  // CONTEXT: the lemma is that one case on its own. W1's ensures has two cases, a busy cycle (no
  // spec step: a stutter) and a normal one. Here: the busy case alone. Without the requires the
  // lemma claims the stutter for every cycle, which is false.
  lemma R3_busy(cs: seq<Cmd>, b: Buf, busy: bool)
    requires busy                                            // ◀ R3
    ensures Abs(BStep(cs, b, busy)) == Abs(b)
  {
    // ? assert BStep(cs, b, busy).q.None? && BStep(cs, b, busy).i == b.i;
  }

  // R4 · `assert P(t);` before an `exists k :: P(k)` goal changes the CONTEXT: it puts the term
  // P(t) into the proof, and the exists follows with t as the witness. The verifier never
  // invents a witness by itself: here it would need the term MRun(cs, s, 1).
  lemma R4_witness(cs: seq<Cmd>, s: Mem)
    ensures exists k: nat :: k <= 1 && MRun(cs, s, k) == MStep(cs, s)
  {
    assert MRun(cs, s, 1) == MStep(cs, s);                   // ◀ R4
  }

  // R5 · `var k :| P(k);` changes the CONTEXT: an exists that is known (a requires, or the
  // ensures of a lemma just called) gets a name k with P(k), and nothing else about k. With the
  // name you can write the new witness, here k + 1. The probe shows that the known exists alone
  // does not give the new one.
  lemma R5_pick(cs: seq<Cmd>, s: Mem, t: Mem, n: nat)
    requires exists k: nat :: k <= n && MRun(cs, MStep(cs, s), k) == t
    ensures exists k: nat :: k <= n + 1 && MRun(cs, s, k) == t
  {
    // ? assert exists j: nat :: j <= n + 1 && MRun(cs, s, j) == t;
    var k: nat :| k <= n && MRun(cs, MStep(cs, s), k) == t;
    assert MRun(cs, s, k + 1) == t;                          // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3: the commuting diagram of the write buffer, with a stutter. One cycle, seen
  // through Abs, is one spec step, or no step on a busy cycle. The body is empty: the verifier
  // unfolds BStep, Peek, Put, Abs and MStep. Turn off the bypass (the step in Peek: the command
  // reads memory one cycle old) and the test fails. The probe forgets the stutter.
  lemma W1_commute(cs: seq<Cmd>, b: Buf, busy: bool)
    ensures Abs(BStep(cs, b, busy)) == if busy then Abs(b) else MStep(cs, Abs(b))
  {
    // ? assert Abs(BStep(cs, b, busy)) == MStep(cs, Abs(b));
  }

  // W2 · R4 + R5: |bs| cycles do what k <= |bs| spec steps do, for some k: one step per cycle
  // that is not busy. Induction on bs: the runs put the FIRST cycle innermost, so the hypothesis
  // is about the state after one cycle, for the rest of bs (it needs `decreases |bs|`: b does
  // not get smaller). Name its k (R5); a busy cycle keeps k, a normal one needs the witness
  // k + 1 (R4). The empty run needs the witness 0.
  lemma {:induction false} W2_runs(cs: seq<Cmd>, b: Buf, bs: seq<bool>)
    ensures exists k: nat :: k <= |bs| && Abs(BRun(cs, b, bs)) == MRun(cs, Abs(b), k)
    decreases |bs|
  {
    if |bs| == 0 {
      assert Abs(BRun(cs, b, bs)) == MRun(cs, Abs(b), 0);    // ◀ W2
    } else {
      var b1 := BStep(cs, b, bs[0]);
      W2_runs(cs, b1, bs[1..]);
      var k: nat :| k <= |bs| - 1 && Abs(BRun(cs, b1, bs[1..])) == MRun(cs, Abs(b1), k);
      W1_commute(cs, b, bs[0]);                               // ◀ W2
      if !bs[0] {
        assert MRun(cs, Abs(b), k + 1) == MRun(cs, Abs(b1), k);   // ◀ W2
      }
    }
  }
}
