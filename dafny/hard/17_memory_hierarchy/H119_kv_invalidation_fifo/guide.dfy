/* Guide for H119 (Invalidation protocol over FIFO channels).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see. A step can be one line of a predicate: commenting it out
    removes that clause.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/17_memory_hierarchy/H119_kv_invalidation_fifo/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H119` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (conveyor belts and a packer,
no caches, no clients, no server).
Assumed: M202 (an inductive invariant over a set of messages, its lines found from the failing
step; a witness run with stepping stones, W2), M197's run lemma (an induction over a sequence
of ops for every related state), and Dafny basics (lemmas, datatypes and update `d.(f := v)`,
`match`, sets, sequences and slices).
*/
module H119Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A depot feeds NL = 3 conveyor belts (Lane: 0..2). A belt is a FIFO queue, oldest item first:
  // the depot puts items at the END (q + [x]) and the packer at the far end takes the FIRST
  // (q[0], leaving q[1..]). An item is a parcel Box(w) of weight w, or Stop, the end-of-shift
  // marker. A packer that has stopped sends back a Slip(k) (lane k's receipt); slips travel in a
  // set.
  const NL: int := 3
  type Lane = k: int | 0 <= k < NL
  datatype Item = Box(w: int) | Stop
  datatype Slip = Slip(k: Lane)

  // Stop is on the belt at most once, and only as its last item.
  ghost predicate StopLast(q: seq<Item>)
  {
    Stop in q ==> Stop !in q[..|q| - 1]
  }

  // Some belt is empty.
  ghost predicate SomeEmpty(belts: seq<seq<Item>>)
    requires |belts| == NL
  {
    exists k: Lane :: belts[k] == []
  }

  // One belt and its packer: shut once the packer has taken a Stop; late once it has taken a
  // Box after that (the thing that must never happen).
  datatype Packer = Packer(belt: seq<Item>, shut: bool, late: bool)
  datatype Act = Load(w: int) | Close | TakeBox | TakeStop

  // The depot loads and closes only while the packer is open and no Stop is on the belt. The
  // packer takes the FIRST item.
  ghost predicate CanDo(p: Packer, a: Act)
  {
    match a
    case Load(_) => !p.shut && Stop !in p.belt
    case Close => !p.shut && Stop !in p.belt
    case TakeBox => |p.belt| > 0 && p.belt[0].Box?
    case TakeStop => |p.belt| > 0 && p.belt[0].Stop?
  }

  ghost function Do(p: Packer, a: Act): Packer
    requires CanDo(p, a)
  {
    match a
    case Load(w) => p.(belt := p.belt + [Box(w)])
    case Close => p.(belt := p.belt + [Stop])
    case TakeBox => p.(belt := p.belt[1..], late := p.late || p.shut)
    case TakeStop => p.(belt := p.belt[1..], shut := true)
  }

  // A run of acts, and the packer at its end.
  ghost predicate Ok(p: Packer, acts: seq<Act>)
    decreases |acts|
  {
    acts == [] || (CanDo(p, acts[0]) && Ok(Do(p, acts[0]), acts[1..]))
  }

  ghost function End(p: Packer, acts: seq<Act>): Packer
    requires Ok(p, acts)
    decreases |acts|
  {
    if acts == [] then p else End(Do(p, acts[0]), acts[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · a binder typed by a subset type, `forall k: Lane :: … belts[k] …`, changes the GOAL:
  // k is known to lie in 0 .. NL - 1, so belts[k] is in range once |belts| == NL is known. An
  // untyped binder gets its type from its uses: an index makes it an int (index out of range),
  // and then a use in Slip(k) fails ("value does not satisfy the subset constraints of 'Lane'").
  ghost predicate AllMoving(belts: seq<seq<Item>>)
    requires |belts| == NL                                             // ◀ R1
  {
    forall k: Lane :: |belts[k]| > 0
  }

  lemma R1_lanes(belts: seq<seq<Item>>, back: set<Slip>)
    requires |belts| == NL && AllMoving(belts)
  {
    // ? assert |belts[2]| > 0;
    // ? assert forall k :: k >= 0 ==> |belts[k]| > 0;
    // ? assert forall k :: Slip(k) in back ==> |belts[k]| > 0;
    // ? assert forall k: Lane :: Slip(k) in back ==> |belts[k]| > 0;
  }

  // R2 · positions in a FIFO sequence change the CONTEXT with no step: after q + [x], x is the
  // last item and the old items keep their places; q[1..] drops the first item and shifts the
  // rest down by one; x in q and x !in q[..|q| - 1] say where x may be. So a position fact such
  // as StopLast survives taking the first item, and sending Stop onto a belt with no Stop, with
  // no step. Appending anything after a Stop breaks it (the last probe).
  lemma R2_positions(q: seq<Item>, w: int)
    requires |q| > 0
    requires StopLast(q)                                               // ◀ R2
    ensures StopLast(q[1..])
    ensures Stop !in q ==> StopLast(q + [Stop])
  {
    // ? assert (q + [Stop])[|q|] == Stop;
    // ? assert Stop in q ==> q[|q| - 1] == Stop;
    // ? assert q[0] == Stop ==> q == [Stop];
    // ? assert StopLast(q + [Box(w)]);
  }

  // R3 · `seq(n, i requires 0 <= i < n => e)` (a sequence comprehension) changes the CONTEXT:
  // its length is n and element i is e at i, for every i, with no step. The lambda body is
  // checked on its own, so an index belts[i] inside it needs the lambda's requires. It is how
  // one step sends a message to several queues at once.
  lemma R3_broadcast(belts: seq<seq<Item>>, S: set<Lane>)
    requires |belts| == NL
  {
    var t := seq(NL, i
                 requires 0 <= i < NL                                  // ◀ R3
                 => if i in S then belts[i] + [Stop] else belts[i]);
    // ? assert |t| == NL;
    // ? assert forall k: Lane :: k in S ==> t[k] == belts[k] + [Stop];
    // ? assert forall k: Lane :: k !in S ==> t[k] == belts[k];
  }

  // R4 · an invariant line about a POSITION in a queue changes the CONTEXT of the step lemma:
  // a TakeStop knows (from StopLast) that nothing is behind the Stop, so the belt is empty
  // afterwards. Each line here is kept only with the help of the one above it: without
  // StopLast, "shut means empty" breaks; without that, "never late" breaks. The error's related
  // location is the line that breaks, not the missing one. The step lemma's body is a `match`
  // with one EMPTY case per act: the verifier needs nothing in them, but an error is then
  // reported at the case of the act that breaks the line (an empty body reports it at `{`).
  ghost predicate PackOk(p: Packer)
  {
    && StopLast(p.belt)                                                // ◀ R4
    && (p.shut ==> p.belt == [])                                       // ◀ R4
    && !p.late
  }

  lemma R4_step(p: Packer, a: Act)
    requires PackOk(p) && CanDo(p, a)
    ensures PackOk(Do(p, a))
  {
    match a
    case Load(_) =>
    case Close =>
    case TakeBox =>
    case TakeStop =>
  }

  // R5 · a run lemma with {:induction false} and `decreases |acts|` changes the GOAL LIST: the
  // recursive call on the rest of the run is the induction hypothesis you write, and
  // decreases |acts| is its termination measure (the default measure starts with p, which a
  // step does not make smaller).
  lemma {:induction false} R5_run(p: Packer, acts: seq<Act>)
    requires PackOk(p) && Ok(p, acts)
    ensures PackOk(End(p, acts))
    decreases |acts|                                                   // ◀ R5
  {
    if acts != [] {
      R4_step(p, acts[0]);
      R5_run(Do(p, acts[0]), acts[1..]);                               // ◀ R5
    }
  }

  // R6 · a witness for an `exists` INSIDE a predicate changes the CONTEXT. SomeEmpty(t) is an
  // exists over lanes, and the verifier never invents the lane: assert the body at a concrete
  // lane, so the term t[k] is in the proof. Here t is a broadcast (R3), and lane k was empty
  // and not in S, so it is still empty.
  lemma R6_inner(belts: seq<seq<Item>>, S: set<Lane>, k: Lane)
    requires |belts| == NL && belts[k] == [] && k !in S
    ensures SomeEmpty(seq(NL, i requires 0 <= i < NL =>
                                if i in S then belts[i] + [Stop] else belts[i]))
  {
    var t := seq(NL, i requires 0 <= i < NL =>
                       if i in S then belts[i] + [Stop] else belts[i]);
    // ? assert SomeEmpty(t);
    assert t[k] == [];                                                 // ◀ R6
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3 + R2: a broadcast puts Stop at the end of every belt in S at once. StopLast
  // then holds on EVERY belt (a forall over Lane, R1), because a belt in S had no Stop before
  // (R2: sending Stop onto a belt with no Stop keeps it), and the other belts are unchanged.
  lemma W1_close_all(belts: seq<seq<Item>>, S: set<Lane>)
    requires |belts| == NL
    requires forall k: Lane :: StopLast(belts[k])
    requires forall k: Lane :: k in S ==> Stop !in belts[k]            // ◀ W1
    ensures var t := seq(NL, i requires 0 <= i < NL =>
                               if i in S then belts[i] + [Stop] else belts[i]);
            forall k: Lane :: StopLast(t[k])
  {
  }

  // W2 · R4 + R5: from an empty open belt, every run keeps PackOk, so the packer is never late.
  // The run lemma is stated for EVERY packer with PackOk (R5); the start is one of them.
  lemma W2_never_late(acts: seq<Act>)
    requires Ok(Packer([], false, false), acts)
    ensures !End(Packer([], false, false), acts).late
  {
    R5_run(Packer([], false, false), acts);                            // ◀ W2
  }
}
