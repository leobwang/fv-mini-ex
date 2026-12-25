// H130 | Race-free phases are order-independent (GPUVerify reduction) | 45-90 min | lemma, datatypes with function fields, set comprehension, {:induction false}, induction on prefixes, extensionality, explicit trigger, let-such-that, if with :|, forall statement, milestones, data races, GPUVerify, CUDA
// GOAL
//   GPUVerify's reduction theorem, in its one-thread-at-a-time form: a race-free barrier phase
//   gives the same memory in any order that runs its threads one after another. The topic's
//   barrier-phase problems (E131, M226-M228, M231, M232, M235, H131, H133, ...) run a phase
//   synchronously (every thread reads the memory as it was before the phase, all writes land
//   together), which is faithful only for race-free phases; this problem proves that for such
//   orders. CUDA subset: one interval between two __syncthreads(), shared memory only. Out of
//   scope: interleavings inside a thread (here a thread reads, computes and makes its write as
//   one step) and threads with several writes (every thread t < p.n writes exactly once,
//   inactive threads are left out through p.n). A Phase p has threads t = 0 .. p.n - 1;
//   thread t writes address p.W(t) of the memory m (a seq<int>) with the value p.F(t, m), and F
//   may look only at the addresses in p.R(t). WellFormed(p, size): every write and read address
//   lies in [0, size), and two memories that Agree on R(t) give the same F(t, _). GenericStep(p)
//   is the phase's set of Accesses in the topic's race model (M223), so RaceFree(GenericStep(p))
//   means: two different threads never write one address, and no thread writes an address
//   another thread reads (a thread may read its own write address). RunSeq(p, m, order) runs
//   the threads one at a time, order[0] first, each seeing the writes before it. RunSync(p, m)
//   is the synchronous result: address a gets F(t, m) from a thread t that writes a (chosen
//   with :|), or keeps m[a]. IsPerm(order, n): order lists 0 .. n - 1, each exactly once. Prove
//   OrderIndependent (any order gives RunSync's memory) and AnyTwoOrders. WellFormed's
//   read-only clause has an explicit {:trigger Agree(m1, m2, p.R(t))}: it is used only where
//   such an Agree term appears in the proof. The milestones Frame and Written carry
//   {:induction false}: Dafny's automatic induction would prove Frame with an empty body, so
//   the recursive calls are yours.
//
// GUIDE
//   Entries R1–R7 and W1: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemmas below have SKELETONs: the order in which those entries are used.

// BEGIN SPEC
// The race model (a GPUVerify subset): one Access per shared-memory read or write of a phase.
datatype Access = Access(tid: int, addr: int, write: bool)

predicate Conflict(a: Access, b: Access) {
  a.tid != b.tid && a.addr == b.addr && (a.write || b.write)
}

ghost predicate RaceFree(ph: set<Access>) {
  forall a, b :: a in ph && b in ph ==> !Conflict(a, b)
}

// Any barrier interval of a CUDA kernel, as GPUVerify models it:
//   int t = threadIdx.x;
//   if (t < n)                                   -> Phase.n
//     sdata[W(t)] = F(t, sdata);                 -> Phase.W (address), Phase.F (value)
//                                                -> Phase.R (the addresses F reads)
//   __syncthreads();
datatype Phase = Phase(n: nat, W: int -> int, R: int -> set<int>, F: (int, seq<int>) -> int)

ghost predicate Agree(m1: seq<int>, m2: seq<int>, A: set<int>) {
  forall a :: a in A && 0 <= a < |m1| && 0 <= a < |m2| ==> m1[a] == m2[a]
}

ghost predicate WellFormed(p: Phase, size: int) {
  (forall t :: 0 <= t < p.n ==> 0 <= p.W(t) < size)
  && (forall t, a :: 0 <= t < p.n && a in p.R(t) ==> 0 <= a < size)
  && (forall t, m1, m2 {:trigger Agree(m1, m2, p.R(t))} ::
        0 <= t < p.n && |m1| == size && |m2| == size && Agree(m1, m2, p.R(t))
        ==> p.F(t, m1) == p.F(t, m2))
}

// The accesses of the phase: thread t writes W(t) and reads every address in R(t).
ghost function GenericStep(p: Phase): set<Access> {
  (set t | 0 <= t < p.n :: Access(t, p.W(t), true))
  + (set t, a | 0 <= t < p.n && a in p.R(t) :: Access(t, a, false))
}

ghost predicate IsPerm(order: seq<int>, n: int) {
  |order| == n
  && (forall i :: 0 <= i < |order| ==> 0 <= order[i] < n)
  && (forall i, j :: 0 <= i < j < |order| ==> order[i] != order[j])
  && (forall t :: 0 <= t < n ==> t in order)
}

// One thread at a time: the last thread of the order runs on the memory the others left.
ghost function RunSeq(p: Phase, m: seq<int>, order: seq<int>): seq<int>
  requires forall i :: 0 <= i < |order| ==> 0 <= p.W(order[i]) < |m|
  ensures |RunSeq(p, m, order)| == |m|
  decreases |order|
{
  if |order| == 0 then m
  else
    var cur := RunSeq(p, m, order[..|order| - 1]);
    var t := order[|order| - 1];
    cur[p.W(t) := p.F(t, cur)]
}

// Synchronous semantics: every thread reads m, and all writes land together.
ghost function RunSync(p: Phase, m: seq<int>): seq<int> {
  seq(|m|, a requires 0 <= a < |m| =>
    if exists t :: 0 <= t < p.n && p.W(t) == a
    then (var t :| 0 <= t < p.n && p.W(t) == a; p.F(t, m))
    else m[a])
}
// END SPEC

/* SKELETON · OrderIndependent
  Prove the milestones first (after AnyTwoOrders; each optional: change or delete it). They
  follow the threads one at a time.
  1. RaceFacts: turn RaceFree(GenericStep(p)) into two facts about threads. A forall statement
     over two different threads t, u; in its body, name as members of GenericStep(p) the
     accesses that would conflict: t's write, u's write, and (only when p.W(t) is in p.R(u))
     u's read of p.W(t).                                                                  R1
  2. Frame: an address no thread of o writes keeps its value. Induction on o: one recursive
     call on o without its last thread.                                                   R2
  3. Written: after the first k threads of the order, each of them has written F(t, m), its
     value on the ORIGINAL memory. Induction on k: the recursive call at k - 1, RaceFacts,
     and the prefix step that lets RunSeq(p, m, order[..k]) unfold.               R2, R3, W1
     The new thread t = order[k - 1] computes F(t, cur) on the memory cur the others left.
     That equals F(t, m) because cur agrees with m on R(t): Frame at each address of R(t)
     (a forall statement; RaceFacts gives its requires), then name the agreement so that
     WellFormed's read-only clause fires.                                                 R4
     The earlier writes survive t's write by themselves (RaceFacts: t writes elsewhere).
  4. SyncAt: RunSync picks a writer of p.W(t) with :|. RaceFacts says t is the only one.  R5
  5. In OrderIndependent: Written at k = |order|, and the step that turns order[..|order|]
     into order (R3's idea). Then a forall statement over the addresses a of m, split on
     whether some thread writes a:                                                        R6
       some t writes a: say that t is in order, so that Written's fact about order[j]
         reaches t; then SyncAt.                                                          R7
       no thread writes a: Frame over the whole order.
     The equality of the two sequences then follows from the pointwise facts by itself.
  Checkpoints (try each on a copy of this file with `tools/check-file <copy>`). The stub (every
  body empty): seven errors in the file, "a postcondition could not be proved on this return
  path" once per ensures clause (RaceFacts has two), each with that clause as related location
  (for this lemma: RunSeq(p, m, order) == RunSync(p, m)). Step 1 without any one of its three
  membership asserts: "possible violation of postcondition of forall statement", at the ensures of
  RaceFacts' forall statement (twice without t's write). Step 2 without the recursive call: the
  postcondition error on Frame's ensures. Step 3 without the recursive call, the prefix step or
  the Agree assert: the postcondition error on Written's ensures; without the RaceFacts call: that
  error, plus "a precondition for this call could not be proved" at the Frame call (related
  location: Frame's requires that no thread of o writes a); without the Frame call inside the
  forall over R(t): "possible violation of postcondition of forall statement", at that forall.
  Step 4 without the RaceFacts call: the postcondition error on SyncAt's ensures. Step 5 without
  any one of its lines (Written, the order[..|order|] step, the `t in order` assert, SyncAt,
  Frame): one error, "possible violation of postcondition of forall statement", at the forall over
  a.
*/

// BEGIN SPEC
lemma OrderIndependent(p: Phase, m: seq<int>, order: seq<int>)
  requires WellFormed(p, |m|) && RaceFree(GenericStep(p)) && IsPerm(order, p.n)
  ensures RunSeq(p, m, order) == RunSync(p, m)
// END SPEC
{
  Written(p, m, order, |order|);
  assert order[..|order|] == order;
  forall a | 0 <= a < |m| ensures RunSeq(p, m, order)[a] == RunSync(p, m)[a] {
    if t :| 0 <= t < p.n && p.W(t) == a {
      assert t in order;
      SyncAt(p, m, t);
    } else {
      Frame(p, m, order, a);
    }
  }
}

/* SKELETON · AnyTwoOrders
  1. Both orders give RunSync's memory: OrderIndependent once for each.
  Checkpoints. With only one of the two calls: "a postcondition could not be proved on this
  return path" (related location: the ensures RunSeq(p, m, o1) == RunSeq(p, m, o2)).
*/

// BEGIN SPEC
lemma AnyTwoOrders(p: Phase, m: seq<int>, o1: seq<int>, o2: seq<int>)
  requires WellFormed(p, |m|) && RaceFree(GenericStep(p)) && IsPerm(o1, p.n) && IsPerm(o2, p.n)
  ensures RunSeq(p, m, o1) == RunSeq(p, m, o2)
// END SPEC
{
  OrderIndependent(p, m, o1);
  OrderIndependent(p, m, o2);
}

// MILESTONE (optional: change or delete)
// The race-freedom facts the proof uses, one pair of threads at a time.
lemma RaceFacts(p: Phase)
  requires RaceFree(GenericStep(p))
  ensures forall t, u :: 0 <= t < p.n && 0 <= u < p.n && t != u ==> p.W(t) != p.W(u)
  ensures forall t, u :: 0 <= t < p.n && 0 <= u < p.n && t != u ==> p.W(t) !in p.R(u)
{
  forall t, u | 0 <= t < p.n && 0 <= u < p.n && t != u
    ensures p.W(t) != p.W(u) && p.W(t) !in p.R(u)
  {
    assert Access(t, p.W(t), true) in GenericStep(p);
    assert Access(u, p.W(u), true) in GenericStep(p);
    if p.W(t) in p.R(u) {
      assert Access(u, p.W(t), false) in GenericStep(p);
    }
  }
}

// MILESTONE (optional: change or delete)
// An address that no thread of o writes keeps its value.
lemma {:induction false} Frame(p: Phase, m: seq<int>, o: seq<int>, a: int)
  requires forall i :: 0 <= i < |o| ==> 0 <= p.W(o[i]) < |m|
  requires 0 <= a < |m| && forall i :: 0 <= i < |o| ==> p.W(o[i]) != a
  ensures RunSeq(p, m, o)[a] == m[a]
  decreases |o|
{
  if |o| > 0 {
    Frame(p, m, o[..|o| - 1], a);
  }
}

// MILESTONE (optional: change or delete)
// After the first k threads of the order, each of them has written its value on the original
// memory m.
lemma {:induction false} Written(p: Phase, m: seq<int>, order: seq<int>, k: int)
  requires WellFormed(p, |m|) && RaceFree(GenericStep(p)) && IsPerm(order, p.n)
  requires 0 <= k <= |order|
  ensures forall j :: 0 <= j < k ==> RunSeq(p, m, order[..k])[p.W(order[j])] == p.F(order[j], m)
  decreases k
{
  if k > 0 {
    Written(p, m, order, k - 1);
    RaceFacts(p);
    var o := order[..k - 1];
    assert order[..k][..k - 1] == o;
    var t := order[k - 1];
    var cur := RunSeq(p, m, o);
    forall a | a in p.R(t) ensures cur[a] == m[a] {
      Frame(p, m, o, a);
    }
    // WHY: WellFormed's read-only clause fires only on a term Agree(_, _, p.R(t)). Without this
    // line F(t, cur) and F(t, m) stay unrelated, although cur and m agree on R(t).
    assert Agree(cur, m, p.R(t));
  }
}

// MILESTONE (optional: change or delete)
// At an address thread t writes, RunSync holds t's value: t is the only writer there.
lemma SyncAt(p: Phase, m: seq<int>, t: int)
  requires WellFormed(p, |m|) && RaceFree(GenericStep(p))
  requires 0 <= t < p.n
  ensures RunSync(p, m)[p.W(t)] == p.F(t, m)
{
  RaceFacts(p);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Run the threads one at a time and track two facts about the memory after k of them: an
    address none of them wrote still holds m's value (Frame), and each of them has written
    F(t, m), its value on the ORIGINAL memory (Written). Race freedom makes the second true:
    nobody before t wrote what t reads (R1, R2).
H2. Written by induction on k (R2, R3, as in W1). In the step, t's reads are untouched
    (RaceFacts + Frame at each address of R(t)), so F(t, cur) == F(t, m) once the Agree term
    is named (R4). At the end compare address by address with `if t :| … else …` (R6): SyncAt
    for an address some thread writes (R5, R7), Frame for the others.
H3. Written's step, with o := order[..k - 1], t := order[k - 1], cur := RunSeq(p, m, o):
      assert order[..k][..k - 1] == o;
      forall a | a in p.R(t) ensures cur[a] == m[a] { Frame(p, m, o, a); }
      assert Agree(cur, m, p.R(t));
    and the body of OrderIndependent's forall over a:
      if t :| 0 <= t < p.n && p.W(t) == a { assert t in order; SyncAt(p, m, t); }
      else { Frame(p, m, order, a); }
*/
