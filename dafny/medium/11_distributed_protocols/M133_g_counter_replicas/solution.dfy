// M133 | G-counter replicas never overcount | 10-15 min | state machine, set network, CRDT, inductive invariant, induction on sequences, case split on Next
// GOAL
//   A G-counter (grow-only counter, a CRDT: a replicated data type whose copies converge with no
//   coordination) on 3 replicas (ids 0, 1, 2). Replica i keeps a vector v[i] of 3 nats (type GC):
//   v[i][j] is how many increments replica i knows were made at replica j, and its value is
//   Sum(v[i]), the sum of the entries. The network net is the set of every message ever sent: a
//   send adds to it and a receive never removes, so messages may be lost (never received),
//   duplicated (received again) or reordered. Two ghost fields only observe the run: incs[j]
//   counts the Increment steps really taken at replica j (so Sum(incs) is the true total), and
//   answers records every value ever answered. Init: every vector and incs are [0, 0, 0], net
//   and answers are empty. Increment(i): replica i adds 1 to its own entry v[i][i], and incs[i]
//   goes up by 1. Send(i): it sends Snap(v[i]), a copy of its vector. Merge(i, m): for a
//   snapshot m in net it takes the entrywise max, v[i] := Join(v[i], m.vec); max is associative,
//   commutative and idempotent, so duplicated or reordered snapshots do no harm. Query(i): it
//   answers a client with Sum(v[i]). Next is one step of any kind.
//   Safety: no answer ever exceeds the true total Sum(incs).
//   The inductive invariant Inv is frozen: every vector and every snapshot in net is entrywise
//   at most incs (Le), and every answer is at most Sum(incs). InitInv (Init ==> Inv) and
//   InvSafe (Inv ==> Safety) are already proved: the verifier does them alone. Prove SumMono
//   (entrywise <= gives Sum <=, for sequences of any equal length) and InvStep (Inv before a Next
//   step ==> Inv after it). SumMono carries {:induction false}, because Dafny would otherwise
//   prove it alone by induction: here you write that induction (a helper lemma without the
//   attribute would hand it back to Dafny; don't).
//
// GUIDE
//   Entries R1–R2, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below with a hole has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const N := 3
type Node = i: int | 0 <= i < N
type GC = x: seq<nat> | |x| == N witness [0, 0, 0]

datatype Msg = Snap(vec: GC)

datatype State = State(v: seq<GC>, incs: GC, net: set<Msg>, answers: set<nat>)

ghost predicate WF(s: State)
{
  |s.v| == N
}

ghost predicate Init(s: State)
{
  && s.v == [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
  && s.incs == [0, 0, 0]
  && s.net == {}
  && s.answers == {}
}

function Max(a: nat, b: nat): nat
{
  if a >= b then a else b
}

function Join(a: GC, b: GC): GC
{
  [Max(a[0], b[0]), Max(a[1], b[1]), Max(a[2], b[2])]
}

function Sum(x: seq<nat>): nat
{
  if |x| == 0 then 0 else x[0] + Sum(x[1..])
}

ghost predicate Increment(s: State, s': State, i: Node)
{
  && WF(s)
  && s' == s.(v := s.v[i := s.v[i][i := s.v[i][i] + 1]], incs := s.incs[i := s.incs[i] + 1])
}

ghost predicate Send(s: State, s': State, i: Node)
{
  && WF(s)
  && s' == s.(net := s.net + {Snap(s.v[i])})
}

ghost predicate Merge(s: State, s': State, i: Node, m: Msg)
{
  && WF(s)
  && m in s.net
  && s' == s.(v := s.v[i := Join(s.v[i], m.vec)])
}

ghost predicate Query(s: State, s': State, i: Node)
{
  && WF(s)
  && s' == s.(answers := s.answers + {Sum(s.v[i])})
}

ghost predicate Next(s: State, s': State)
{
  || (exists i: Node :: Increment(s, s', i))
  || (exists i: Node :: Send(s, s', i))
  || (exists i: Node, m: Msg :: Merge(s, s', i, m))
  || (exists i: Node :: Query(s, s', i))
}

ghost predicate Safety(s: State)
{
  && WF(s)
  && forall r :: r in s.answers ==> r <= Sum(s.incs)
}

// a is entrywise at most b
ghost predicate Le(a: GC, b: GC)
{
  forall k: Node :: a[k] <= b[k]
}

ghost predicate Inv(s: State)
{
  && WF(s)
  // no replica knows more increments of any replica than were made
  && (forall i: Node :: Le(s.v[i], s.incs))
  // nor does any snapshot in the network
  && (forall m :: m in s.net ==> Le(m.vec, s.incs))
  // no answer so far exceeds the true total
  && (forall r :: r in s.answers ==> r <= Sum(s.incs))
}

lemma InitInv(s: State)
  requires Init(s)
  ensures Inv(s)
{
}

lemma InvSafe(s: State)
  requires Inv(s)
  ensures Safety(s)
{
}
// END SPEC

/* SKELETON · SumMono
  1. Induction on the length. If a is nonempty, Sum(a) unfolds to a[0] + Sum(a[1..]) by
     itself (and Sum(b) the same way). Call SumMono on the two tails: that call is the
     induction hypothesis, Sum(a[1..]) <= Sum(b[1..]). Its requires hold for the tails by
     themselves.                                                                              R1
  2. The empty case needs nothing: both sums are 0.
  Checkpoints. Empty body: "a postcondition could not be proved on this return path", one
  error, related location the ensures Sum(a) <= Sum(b). The call without the nonempty guard:
  "lower bound out of range", one error, at a[1..] in the call.
*/

// BEGIN SPEC
lemma {:induction false} SumMono(a: seq<nat>, b: seq<nat>)
  requires |a| == |b|
  requires forall k :: 0 <= k < |a| ==> a[k] <= b[k]
  ensures Sum(a) <= Sum(b)
// END SPEC
{
  if |a| > 0 {
    // WHY: with {:induction false} this call is the source of the induction hypothesis.
    SumMono(a[1..], b[1..]);
  }
}

/* SKELETON · InvStep
  1. Split Next into the kinds of step that need help, and name the step's replica with :|
     inside its branch:
       if exists i: Node :: Increment(s, s', i) { … }
       else if exists i: Node :: Query(s, s', i) { var i: Node :| …; … }
     Send and Merge need nothing: the verifier proves Inv(s') for them alone (they leave incs
     unchanged, and the max of two values at most incs[k] is at most incs[k]).               W1
  2. Increment branch: every old answer r has r <= Sum(s.incs), and Inv(s') needs
     r <= Sum(s'.incs). incs only grew, entrywise. One SumMono call carries the
     old bound to the new one.                                                                R2
  3. Query(i) branch: the new answer is Sum(s.v[i]), and Inv gives Le(s.v[i], s.incs).
     incs does not change. One SumMono call.                                              R2, W1
  Checkpoints. Without step 2's call: "a postcondition could not be proved on this return
  path", one error, reported at the if line, related location the "no answer so far exceeds
  the true total" conjunct of Inv. Without step 3's call: the same error and related location,
  reported at the else if line. A :| for Query's i before the split: "cannot establish the
  existence of LHS values that satisfy the such-that predicate".
*/

// BEGIN SPEC
lemma InvStep(s: State, s': State)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
// END SPEC
{
  if exists i: Node :: Increment(s, s', i) {
    // WHY: old answers are bounded by the old total; this lifts the bound to the new total.
    SumMono(s.incs, s'.incs);
  } else if exists i: Node :: Query(s, s', i) {
    var i: Node :| Query(s, s', i);
    // WHY: the new answer Sum(s.v[i]) is below the total because v[i] is below incs entrywise.
    SumMono(s.v[i], s.incs);
  }
  // WHY: Send and Merge keep incs and every bound; the verifier sees that alone.
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. SumMono is R1 on two sequences at once. InvStep has the shape of W1: split on the step,
    and call SumMono in the two branches where the bound on answers needs it (R2).
H2. SumMono: when |a| > 0, the recursive call on a[1..] and b[1..]. InvStep: Increment needs
    Sum(s.incs) <= Sum(s'.incs); Query(i) needs Sum(s.v[i]) <= Sum(s.incs).
H3. SumMono:  if |a| > 0 { SumMono(a[1..], b[1..]); }
    InvStep:  if exists i: Node :: Increment(s, s', i) {
                SumMono(s.incs, s'.incs);
              } else if exists i: Node :: Query(s, s', i) {
                var i: Node :| Query(s, s', i);
                SumMono(s.v[i], s.incs);
              }
*/
