// H120 | TLB shootdown on three cores | 45-90 min | learner-found inductive invariant, per-core sequence state, map injectivity, current-or-pending disjunction, two-step race, induction over a run, counterexample run, witness for a negated forall, milestones, memory hierarchy [R56]
// GOAL
//   Three cores (Core: an int c with 0 <= c < 3) share one page table pt, a map from virtual page
//   numbers (VPNs) to physical frame numbers (PFNs), both ints. Each core c caches translations in its
//   own TLB tlb[c] (translation lookaside buffer: a VPN-to-PFN map filled by the core's page
//   walker, the hardware that reads pt). free is the set of frames the allocator may hand out.
//   When the kernel unmaps a page, other cores may still hold the old translation, so the frame
//   must not be freed until each of them has flushed it: a TLB SHOOTDOWN. The initiating core
//   flushes its own TLB and sends an IPI (inter-processor interrupt) to the others; each runs a
//   handler that flushes the page and acknowledges. This is the scheme of Linux's
//   flush_tlb_mm_range on x86. Modeled subset (the frozen spec): one address space (no ASIDs),
//   single-page flushes, one shootdown at a time, no timing. Sys holds pt, free, tlb and walk
//   (three entries each; WF(s) says so), and sd. A page walk takes TWO steps, so it can race:
//   WalkStart(c, v) reads pt[v] into walk[c] = Some(Walk(v, pt[v])), and WalkFinish(c) installs
//   that pair in tlb[c]. sd is the shootdown in progress: None, or Some(Shootdown(v, p, pending)),
//   the unmapped VPN v, its old frame p, and the cores that have not acknowledged yet.
//   StartUnmap(c, v) removes v from pt, flushes v from tlb[c] and marks the two other cores
//   pending, and runs only when c has no walk in flight. Ack(c), the IPI handler, flushes sd's VPN from tlb[c] and leaves pending; it runs
//   only between instructions, so not while c has a walk in flight. Finish, once nobody is
//   pending, frees p. MapPage(v, p) maps an unmapped v to a free frame p and takes p from free.
//   Drop(c, v) is a silent TLB eviction. Enabled(s, op) says when op may run, Next(s, op) gives
//   the next state, and Boot(free) is the state at boot (everything empty, the frames in free).
//   Runs(s, ops): each op is enabled where it runs; After(s, ops): the state at the end.
//   RunsLocal and AfterLocal are the same for the buggy kernel NextLocal (part 2).
//   Safety(s): no TLB entry and no walk in flight maps a free frame (no use after free), and every
//   TLB entry is CURRENT (Current: it equals pt) or is the old pair of the shootdown in progress
//   on a core still pending (StaleOnPending).
//   1. RunsAreSafe: every state that a run from boot reaches is safe. Safety alone is not
//      inductive: you design the invariant Inv (outside the frozen spec; the stub's `true` is a
//      placeholder). The MILESTONEs are its obligations and the induction over a run. The
//      SKELETON names two of Inv's five lines; you find the other three from failing steps.
//      InvRun carries {:induction false}, which turns off Dafny's automatic induction, so its
//      induction hypothesis is a recursive call you write.
//   2. LocalUnmapIsUnsafe: NextLocal is a buggy kernel whose StartUnmap flushes only the
//      initiator's TLB and sends no IPIs (nobody is pending). Give a run of it from Boot({p})
//      that ends unsafe: a use after unmap.
//
// GUIDE
//   Entries R1–R6 and W1–W2: one per construct, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two lemmas below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
type Core = c: int | 0 <= c < 3

datatype Option<T> = None | Some(val: T)

// A walk in flight: the VPN it looked up and the frame it read from pt.
datatype Walk = Walk(v: int, p: int)

// The shootdown in progress: the unmapped VPN, its old frame, the cores yet to acknowledge.
datatype Shootdown = Shootdown(v: int, p: int, pending: set<Core>)

datatype Sys = Sys(pt: map<int, int>, free: set<int>, tlb: seq<map<int, int>>,
                   walk: seq<Option<Walk>>, sd: Option<Shootdown>)

datatype Op = WalkStart(c: Core, v: int) | WalkFinish(c: Core) | StartUnmap(c: Core, v: int)
            | Ack(c: Core) | Finish | MapPage(v: int, p: int) | Drop(c: Core, v: int)

// One TLB and one walk slot per core.
ghost predicate WF(s: Sys)
{
  |s.tlb| == 3 && |s.walk| == 3
}

function Boot(free: set<int>): Sys
{
  Sys(map[], free, [map[], map[], map[]], [None, None, None], None)
}

ghost predicate Enabled(s: Sys, op: Op)
  requires WF(s)
{
  match op
  case WalkStart(c, v) => s.walk[c] == None && v in s.pt
  case WalkFinish(c) => s.walk[c].Some?
  case StartUnmap(c, v) => s.sd == None && v in s.pt && s.walk[c] == None
  case Ack(c) => s.sd.Some? && c in s.sd.val.pending && s.walk[c] == None
  case Finish => s.sd.Some? && s.sd.val.pending == {}
  case MapPage(v, p) => v !in s.pt && p in s.free
  case Drop(c, v) => v in s.tlb[c]
}

ghost function Next(s: Sys, op: Op): (s': Sys)
  requires WF(s) && Enabled(s, op)
  ensures WF(s')
{
  match op
  case WalkStart(c, v) => s.(walk := s.walk[c := Some(Walk(v, s.pt[v]))])
  case WalkFinish(c) =>
    s.(tlb := s.tlb[c := s.tlb[c][s.walk[c].val.v := s.walk[c].val.p]], walk := s.walk[c := None])
  case StartUnmap(c, v) =>
    s.(pt := s.pt - {v}, tlb := s.tlb[c := s.tlb[c] - {v}],
       sd := Some(Shootdown(v, s.pt[v], {0, 1, 2} - {c})))
  case Ack(c) =>
    s.(tlb := s.tlb[c := s.tlb[c] - {s.sd.val.v}],
       sd := Some(s.sd.val.(pending := s.sd.val.pending - {c})))
  case Finish => s.(free := s.free + {s.sd.val.p}, sd := None)
  case MapPage(v, p) => s.(pt := s.pt[v := p], free := s.free - {p})
  case Drop(c, v) => s.(tlb := s.tlb[c := s.tlb[c] - {v}])
}

// The buggy kernel: StartUnmap flushes only the initiator and marks nobody pending.
ghost function NextLocal(s: Sys, op: Op): (s': Sys)
  requires WF(s) && Enabled(s, op)
  ensures WF(s')
{
  if op.StartUnmap? then Next(s, op).(sd := Some(Shootdown(op.v, s.pt[op.v], {})))
  else Next(s, op)
}

ghost predicate Runs(s: Sys, ops: seq<Op>)
  requires WF(s)
  decreases |ops|
{
  ops == [] || (Enabled(s, ops[0]) && Runs(Next(s, ops[0]), ops[1..]))
}

ghost function After(s: Sys, ops: seq<Op>): (s': Sys)
  requires WF(s) && Runs(s, ops)
  ensures WF(s')
  decreases |ops|
{
  if ops == [] then s else After(Next(s, ops[0]), ops[1..])
}

ghost predicate RunsLocal(s: Sys, ops: seq<Op>)
  requires WF(s)
  decreases |ops|
{
  ops == [] || (Enabled(s, ops[0]) && RunsLocal(NextLocal(s, ops[0]), ops[1..]))
}

ghost function AfterLocal(s: Sys, ops: seq<Op>): (s': Sys)
  requires WF(s) && RunsLocal(s, ops)
  ensures WF(s')
  decreases |ops|
{
  if ops == [] then s else AfterLocal(NextLocal(s, ops[0]), ops[1..])
}

// v -> p is the page table's translation.
ghost predicate Current(s: Sys, v: int, p: int)
{
  v in s.pt && s.pt[v] == p
}

// v -> p is the old translation of the shootdown in progress, and core c has not acknowledged.
ghost predicate StaleOnPending(s: Sys, c: Core, v: int, p: int)
{
  s.sd.Some? && c in s.sd.val.pending && v == s.sd.val.v && p == s.sd.val.p
}

ghost predicate Safety(s: Sys)
  requires WF(s)
{
  && (forall c: Core, v :: v in s.tlb[c] ==> s.tlb[c][v] !in s.free)
  && (forall c: Core :: s.walk[c].Some? ==> s.walk[c].val.p !in s.free)
  && (forall c: Core, v :: v in s.tlb[c] ==>
        Current(s, v, s.tlb[c][v]) || StaleOnPending(s, c, v, s.tlb[c][v]))
}
// END SPEC

/* SKELETON · RunsAreSafe
  Safety is not inductive. Design Inv and prove the milestones below RunsAreSafe first.
  1. Inv is yours: one conjunct per line, && first, so that an error's related location names
     the line that breaks. Its requires WF(s) makes s.tlb[c] and s.walk[c] safe for c: Core. The
     binder c needs its type, `forall c: Core :: …` (R1); a VPN binder guarded by `v in s.pt` or
     `v in s.tlb[c]` needs none. Find the lines by counterexamples to induction: run InvStep and
     InvSafe (empty bodies), read the related location, and ask which step breaks that line from
     a state your Inv allows but no run reaches. The solution has five lines:
       a. The TLB-entry promise that InvSafe asks for (two reasons to be fine).                R3
       b. The same promise for walks in flight. A walk is a TLB entry that has not landed
          yet: ask what WalkFinish installs, and where.                                   R1, R3
       c–e. Three more lines, yours to find. With a and b alone InvStep verifies, and InvSafe
          fails only on Safety's two free lines: a and b say which frame an entry maps (pt's,
          or the shootdown's), not that the frame is out of free. Say that, then follow the
          failing steps. The steps that move frames or VPNs are MapPage (takes a frame from
          free), Finish (puts the shootdown's frame back) and StartUnmap (removes ONE VPN from
          pt). One of the three needs two facts; the checkpoints below say which line
          breaks without each.                                                              R2
     W1 is the Ack step of line a, on the guide's objects.                                    W1
  2. InitInv, InvStep, InvSafe: with a good Inv, all three verify with EMPTY bodies (the steps'
     map, set and sequence updates are automatic). While Inv lacks a fact they fail, and the
     related location is the line that broke, not the missing one.
  3. InvRun: Inv at the end of every run from ANY state with Inv (stated from Boot only, the
     hypothesis would say nothing after the first step). {:induction false} and decreases |ops|
     are in its signature. Body: if ops != [], InvStep(s, ops[0]) (Inv at the next state, which
     the recursive call requires), then the recursive call on Next(s, ops[0]) and ops[1..].   R4
  4. RunsAreSafe: InvRun at Boot(free), then InvSafe at After(Boot(free), ops). Inv at boot
     needs no call (InitInv's empty body shows it is automatic); calling InitInv(free) first
     does no harm.                                                                            R4
  Checkpoints (each on the finished file with one step undone; Inv's lines in the order a–e).
  - The stub (Inv = true, empty bodies): in this part six errors, "a postcondition could not be
    proved on this return path", three at RunsAreSafe's opening brace and three at InvSafe's,
    one per line of Safety (the related locations).
  - Inv = lines a and b only: two errors, at InvSafe (related locations: Safety's first two
    lines); InvStep verifies.
  - Without line a: two such errors at InvSafe (related locations: Safety's first and third
    lines). Without line b: two, at InvStep (related location: line a) and at InvSafe (Safety's
    walk line). Without line c: four, two at InvStep (related locations: lines d and e) and two
    at InvSafe (Safety's first two lines). Without line d: three, at InvStep (line c) and two at
    InvSafe. Without line e: one, at InvStep, related location line d. Line d with only its
    fact about free: one, at InvStep (related location: line c). With only its fact about pt:
    three, at InvStep (related location: line d itself) and two at InvSafe.
  - Line a or b written with `forall c` (no type): three errors, "index out of range" on that
    line, then the postcondition errors of InitInv and InvStep with that line as the related
    location.
  - InvRun with an empty body: five postcondition errors at its opening brace, each with a line
    of Inv as the related location (lines b, c, d twice, e). Without the recursive call: five
    again, at "if ops != [] {" (lines a, b, c, d twice). Without decreases |ops|:
    "cannot prove termination; try supplying a decreases clause" at the recursive call. Without
    the InvStep call: it still verifies (the verifier reads Inv's body), but a weak Inv then
    also fails here.
  - RunsAreSafe without the InvRun call: five errors, "a precondition for this call could not
    be proved" at the InvSafe call (related locations: lines a, b, c, d, d; not e).
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma RunsAreSafe(free: set<int>, ops: seq<Op>)
  requires Runs(Boot(free), ops)
  ensures Safety(After(Boot(free), ops))
// END SPEC
{
  InitInv(free);
  InvRun(Boot(free), ops);
  InvSafe(After(Boot(free), ops));
}

// MILESTONE (optional: change or delete; InitInv, InvStep, InvSafe and InvRun use Inv)
// Inv: the inductive invariant you design (SKELETON step 1), and Inv at boot.
ghost predicate Inv(s: Sys)
  requires WF(s)
{
  // a. every TLB entry is current, or the old pair of the shootdown on a core still pending
  && (forall c: Core, v :: v in s.tlb[c] ==>
        Current(s, v, s.tlb[c][v]) || StaleOnPending(s, c, v, s.tlb[c][v]))
  // b. the same for the pair every walk in flight will install
  && (forall c: Core :: s.walk[c].Some? ==>
        Current(s, s.walk[c].val.v, s.walk[c].val.p)
        || StaleOnPending(s, c, s.walk[c].val.v, s.walk[c].val.p))
  // c. pt maps no free frame
  && (forall v :: v in s.pt ==> s.pt[v] !in s.free)
  // d. the shootdown's frame is not free and pt does not map it
  && (s.sd.Some? ==> s.sd.val.p !in s.free && forall v :: v in s.pt ==> s.pt[v] != s.sd.val.p)
  // e. pt is injective. WHY: StartUnmap removes one VPN; without e another may keep its frame
  && (forall v, w :: v in s.pt && w in s.pt && s.pt[v] == s.pt[w] ==> v == w)
}

lemma InitInv(free: set<int>)
  ensures Inv(Boot(free))
{
}

// MILESTONE (optional: change or delete)
lemma InvStep(s: Sys, op: Op)
  requires WF(s) && Inv(s) && Enabled(s, op)
  ensures Inv(Next(s, op))
{
}

// MILESTONE (optional: change or delete)
lemma InvSafe(s: Sys)
  requires WF(s) && Inv(s)
  ensures Safety(s)
{
}

// MILESTONE (optional: change or delete)
// Inv at the end of every run from a state with Inv.
lemma {:induction false} InvRun(s: Sys, ops: seq<Op>)
  requires WF(s) && Inv(s) && Runs(s, ops)
  ensures Inv(After(s, ops))
  decreases |ops|
{
  if ops != [] {
    InvStep(s, ops[0]);
    InvRun(Next(s, ops[0]), ops[1..]);
  }
}

/* SKELETON · LocalUnmapIsUnsafe
  1. The run, in the buggy kernel, from Boot({p}): map some VPN to p; let a core OTHER than the
     unmapping one walk it into its TLB (two steps); unmap it on another core and finish at once
     (nobody is pending). Five ops; name them: var ops := [ …, … ];                           R6
  2. Name the states: s0 := Boot({p}), then s1 … s5, each NextLocal of the one before at
     ops[0], …, ops[4].                                                                         R6
  3. Stepping stones from the end of the run back to its start: RunsLocal at each suffix (s4
     with ops[4..], …, s0 with ops), then AfterLocal at each suffix, equal to s5. Some turn out
     redundant; together they always verify.                                                R6, W2
  4. !Safety(s5) is an exists in disguise (some entry breaks a forall line), and the verifier
     never invents the entry. Assert it: the walking core's TLB holds the VPN, and the frame it
     maps is in s5.free.                                                                      R5, W2
  Checkpoints (each on the finished file with one step undone). The empty body (the stub): one
  error, "a postcondition could not be proved on this return path" at the opening brace
  (related location: the ensures). Without step 4: the same error. Without step 3, or with only
  its RunsLocal asserts: the same error. Step 3 with only RunsLocal(s0, ops) and
  AfterLocal(s0, ops) == s5: "assertion might not hold" on both (the first with related
  location RunsLocal's body). The walk on the unmapping core itself (core 0 walks, core 0
  unmaps): two errors, "assertion might not hold" on your step 4 assert. The run is legal but
  safe: StartUnmap waits for that core's walk to finish, and its own flush then removes the
  entry.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma LocalUnmapIsUnsafe(p: int)
  ensures exists ops :: RunsLocal(Boot({p}), ops) && !Safety(AfterLocal(Boot({p}), ops))
// END SPEC
{
  var ops := [MapPage(0, p), WalkStart(1, 0), WalkFinish(1), StartUnmap(0, 0), Finish];
  var s0 := Boot({p});
  var s1 := NextLocal(s0, ops[0]);
  var s2 := NextLocal(s1, ops[1]);
  var s3 := NextLocal(s2, ops[2]);
  var s4 := NextLocal(s3, ops[3]);
  var s5 := NextLocal(s4, ops[4]);
  assert RunsLocal(s4, ops[4..]);
  assert RunsLocal(s3, ops[3..]);
  assert RunsLocal(s2, ops[2..]);
  assert RunsLocal(s1, ops[1..]);
  assert RunsLocal(s0, ops);
  assert AfterLocal(s4, ops[4..]) == s5;
  assert AfterLocal(s3, ops[3..]) == s5;
  assert AfterLocal(s2, ops[2..]) == s5;
  assert AfterLocal(s1, ops[1..]) == s5;
  assert AfterLocal(s0, ops) == s5;
  // WHY: !Safety(s5) needs a concrete bad entry; the verifier never invents one
  assert 0 in s5.tlb[1] && s5.tlb[1][0] in s5.free;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start Inv from Safety's third line (R3) and follow the failing steps: WalkFinish turns a
    walk into a TLB entry, so walks need the same promise; MapPage and Finish move frames in
    and out of free, so say which frames are never free (pt's range, the shootdown's frame);
    StartUnmap needs the one fact about pt that R2 is about. InvRun is R4; the witness run is
    W2: stepping stones (R6) and the entry that breaks Safety (R5).
H2. Lines: every TLB entry is current or stale on a pending core; every walk's (v, p) likewise;
    no VPN of pt maps a free frame; while sd is Some, sd.p is not free and no VPN of pt maps
    it; and pt is injective (two VPNs never share a frame), so removing v leaves pt[v]
    unmapped. The run: MapPage(0, p), WalkStart(1, 0), WalkFinish(1), StartUnmap(0, 0),
    Finish; core 1 keeps 0 -> p while p is free.
H3. Inv: && (forall c: Core, v :: v in s.tlb[c] ==>
               Current(s, v, s.tlb[c][v]) || StaleOnPending(s, c, v, s.tlb[c][v]))
         && (forall c: Core :: s.walk[c].Some? ==>
               Current(s, s.walk[c].val.v, s.walk[c].val.p)
               || StaleOnPending(s, c, s.walk[c].val.v, s.walk[c].val.p))
         && (forall v :: v in s.pt ==> s.pt[v] !in s.free)
         && (s.sd.Some? ==> s.sd.val.p !in s.free && forall v :: v in s.pt ==> s.pt[v] != s.sd.val.p)
         && (forall v, w :: v in s.pt && w in s.pt && s.pt[v] == s.pt[w] ==> v == w)
    InvRun: if ops != [] { InvStep(s, ops[0]); InvRun(Next(s, ops[0]), ops[1..]); }
    RunsAreSafe: InvRun(Boot(free), ops); InvSafe(After(Boot(free), ops));
    Witness: assert RunsLocal(s3, ops[3..]); assert AfterLocal(s4, ops[4..]) == s5;
             assert 0 in s5.tlb[1] && s5.tlb[1][0] in s5.free;
*/
