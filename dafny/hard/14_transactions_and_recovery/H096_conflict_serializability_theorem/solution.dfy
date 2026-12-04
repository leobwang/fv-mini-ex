// H096 | Acyclic precedence graph implies serializable | 1.5-2 h | lemmas, induction, decreases, sequence extensionality, forall statement, existential witness, ghost predicate, state-passing semantics, precedence graph, conflict serializability, transactions, milestones
// GOAL
//   A history h is a seq of operations run one at a time in order (h[i] runs at time i). An
//   operation is Read(t, k) or Write(t, k, v): transaction t (a nat id) reads key k (a nat), or
//   writes the int v to it. The database db is a map<nat, int>; Get(db, k) is db[k], or 0 for an
//   absent key. Apply(db, op) is the state after op (a Read leaves db alone). Final(db, h) is the
//   state after the whole history, and ReadsOf(db, h, t) the values t's Reads see, in order, both
//   computed front to back, handing the state on. Two schedules p and q are EQUIVALENT,
//   Equiv(p, q), when from EVERY starting db they end in the same state and every transaction
//   reads the same values. Two operations CONFLICT when they belong to different transactions,
//   touch the same key, and at least one is a Write. The PRECEDENCE GRAPH PrecEdges(h) has an
//   edge (Ti, Tj) when an operation of Ti comes before a conflicting operation of Tj (M161).
//   Proj(h, t) is t's operations in h, in order. SerialOf(h, ord) runs the transactions of the
//   list ord one after another: Proj(h, ord[0]), then Proj(h, ord[1]), and so on. NoDup(ord):
//   no id occurs twice in ord. Before(ord, a, b): a occurs in ord before b.
//   Prove Serializable: if ord lists every transaction of h, each once, and every edge of the
//   precedence graph points forward in ord, then the serial schedule SerialOf(h, ord) is
//   equivalent to h. (Such an ord is a TOPOLOGICAL ORDER of the graph, and one exists exactly
//   when the graph has no cycle. Together the two facts are the conflict-serializability
//   theorem; this problem proves only the first, that a topological order gives an equivalent
//   serial schedule, and takes ord as given.) FinalAppend and ReadsAppend are given, proved
//   (M162). Rest(h, t), the operations of the other transactions, and Fwd(h, ord) are given
//   definitions that the milestones use; you may change them.
//
// GUIDE
//   Entries R1–R6 and W1–W3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
datatype Op = Read(t: nat, k: nat) | Write(t: nat, k: nat, v: int)

predicate Conflict(a: Op, b: Op) {
  a.t != b.t && a.k == b.k && (a.Write? || b.Write?)
}

ghost function PrecEdges(h: seq<Op>): set<(nat, nat)> {
  set i, j | 0 <= i < j < |h| && Conflict(h[i], h[j]) :: (h[i].t, h[j].t)
}

function Get(db: map<nat, int>, k: nat): int { if k in db then db[k] else 0 }

function Apply(db: map<nat, int>, op: Op): map<nat, int> {
  match op
  case Read(_, _) => db
  case Write(_, k, v) => db[k := v]
}

function Final(db: map<nat, int>, h: seq<Op>): map<nat, int>
  decreases |h|
{
  if |h| == 0 then db else Final(Apply(db, h[0]), h[1..])
}

function ReadsOf(db: map<nat, int>, h: seq<Op>, t: nat): seq<int>
  decreases |h|
{
  if |h| == 0 then []
  else (if h[0].Read? && h[0].t == t then [Get(db, h[0].k)] else []) + ReadsOf(Apply(db, h[0]), h[1..], t)
}

ghost predicate Equiv(p: seq<Op>, q: seq<Op>) {
  forall db :: Final(db, p) == Final(db, q) && forall t :: ReadsOf(db, p, t) == ReadsOf(db, q, t)
}

function Proj(h: seq<Op>, t: nat): seq<Op>
  decreases |h|
{
  if |h| == 0 then [] else (if h[0].t == t then [h[0]] else []) + Proj(h[1..], t)
}

function SerialOf(h: seq<Op>, ord: seq<nat>): seq<Op>
  decreases |ord|
{
  if |ord| == 0 then [] else Proj(h, ord[0]) + SerialOf(h, ord[1..])
}

ghost predicate NoDup(ord: seq<nat>) {
  forall i, j :: 0 <= i < j < |ord| ==> ord[i] != ord[j]
}

ghost predicate Before(ord: seq<nat>, a: nat, b: nat) {
  exists i, j :: 0 <= i < j < |ord| && ord[i] == a && ord[j] == b
}
// END SPEC

// GIVEN (complete): running p + q is running p, then running q from the state p ends in.
lemma {:induction false} FinalAppend(db: map<nat, int>, p: seq<Op>, q: seq<Op>)
  ensures Final(db, p + q) == Final(Final(db, p), q)
  decreases |p|
{
  if |p| == 0 {
    assert p + q == q;
  } else {
    assert (p + q)[1..] == p[1..] + q;
    FinalAppend(Apply(db, p[0]), p[1..], q);
  }
}

// GIVEN (complete): what t reads in p + q is what it reads in p, then in q from the state p
// ends in (the helper of M162).
lemma {:induction false} ReadsAppend(db: map<nat, int>, p: seq<Op>, q: seq<Op>, t: nat)
  ensures ReadsOf(db, p + q, t) == ReadsOf(db, p, t) + ReadsOf(Final(db, p), q, t)
  decreases |p|
{
  if |p| == 0 {
    assert p + q == q;
  } else {
    assert (p + q)[1..] == p[1..] + q;
    ReadsAppend(Apply(db, p[0]), p[1..], q, t);
  }
}

/* SKELETON · Serializable
  The proof pulls the transactions of ord to the front one at a time: ord[0]'s operations
  move ahead of everyone else's by neighbour swaps, then the same again for the rest. Prove the
  five milestones (after the body) in order; the helpers marked "of your own" go after END SPEC
  too (./check accepts your own declarations after END SPEC). The recursive milestones carry
  {:induction false}: their recursive call is the induction hypothesis.
  1. EquivContext (milestone): Equiv is kept by a common prefix and suffix. A forall
     statement over db with a nested one over t; in the bodies, FinalAppend and ReadsAppend
     cut each run at x (the prefix, W1) and then at p or q (the suffix, R1), after the
     regrouping assert that x + p + y is x + (p + y) (and the same for q).       R1, R2, W1
  2. A helper of your own, TwoOps(x, a): two operations of different transactions that do not
     conflict commute, Equiv([x, a], [a, x]). A forall statement over db whose body asserts
     the one equation between the two Apply(Apply(db, …), …) states (M162's step 3). The
     verifier unfolds Final and ReadsOf on two elements by itself.                    R1
  3. CommutePast (milestone): induction on s, with a := s[0] and r := s[1..]. The recursive
     call at r, TwoOps at x and a, and EquivContext twice: once with an empty prefix, [x, a]
     and [a, x], and suffix r; once with prefix [a], [x] + r and r + [x], and an empty suffix.
     Regrouping asserts connect the shapes ([x] + s, [a, x] + r, s + [x]). Chaining the
     three Equiv facts needs no step.                                             R2, R3
  4. A helper of your own, FilterIn(h, t): every element of Proj(h, t) is in h and belongs
     to t, every element of Rest(h, t) is in h and does not. Leave its body empty: Dafny
     proves it by automatic induction. Call it where the facts are needed.            R5
  5. MoveFront (milestone): induction on h with x := h[0], s := h[1..] and the recursive call
     at s; assert that [x] + s + [] is h. Case x.t == t: EquivContext with prefix [x], and the
     regrouping assert that [x] + (Proj(s, t) + Rest(s, t)) + [] is Proj(h, t) + Rest(h, t). Case
     x.t != t: x conflicts with no operation of t (one would be an edge into ord[0], and
     Fwd(h, ord) says every edge points forward in ord); FilterIn at s, CommutePast at x and
     Proj(s, t), then EquivContext twice, and regrouping asserts.            R2, R3, R5
  6. EdgesFwd (milestone): induction on h. A forall statement over every y in h[1..] that
     conflicts with h[0]: name y's position in h[1..] with var j :| …, and assert that the edge
     from position 0 to position j + 1 is in PrecEdges(h). The hypothesis at h[1..] then
     holds by itself.                                                              R6, W3
  7. FwdRest (milestone): induction on h, FilterIn at h[1..], and in the case h[0].t == t the
     step that drops the empty part of Rest(h, t). Before(ord[1..], …) needs no step.  R4, W2
  8. Two helpers of your own: ProjRest(h, t, u): for u != t, removing t first does not change
     Proj(·, u) (induction on h, with the R4 step), and SerialRest(h, t, o): for t !in o,
     SerialOf(Rest(h, t), o) == SerialOf(h, o) (induction on o, ProjRest at o[0]).      R4
  9. The main induction, a helper of your own SerialFwd(h, ord): Serializable's statement with
     Fwd(h, ord) in place of the PrecEdges hypothesis, by induction on ord (decreases |ord|).
     For t := ord[0] and r := Rest(h, t): MoveFront and FwdRest at h and ord, FilterIn at h
     (r's transactions are in ord[1..]), the recursive call at r and ord[1..], SerialRest,
     and EquivContext with prefix Proj(h, t); then regrouping asserts. ord == [] needs no step.
  10. Serializable: EdgesFwd, then SerialFwd.
  Checkpoints. The stub: "a postcondition could not be proved on this return path" on each of
  the six holes (related location: Equiv's forall db, or Fwd's |h| == 0 ||). Measured by
  deleting one step from a solution: in EquivContext, without one regrouping assert, "possible
  violation of postcondition of forall statement" on both forall statements; without one
  FinalAppend call, that error on the outer one only; without one ReadsAppend call, on the
  inner one only. TwoOps without its assert: the forall error, twice, on its forall.
  CommutePast without the recursive call: "a precondition for this call could not be proved"
  at the EquivContext call with prefix [a]; without TwoOps, that error at the call with
  [x, a]; without one EquivContext call or one regrouping assert, the postcondition error at
  if |s| > 0. MoveFront without the assert that [x] + s + [] is h, or without the regrouping
  assert of the case x.t == t: the postcondition error at if x.t == t; without the recursive
  call, the precondition error at both EquivContext calls with prefix [x]. In the case
  x.t != t: without FilterIn, the precondition error at the CommutePast call; without
  CommutePast, that error at the EquivContext call with the empty prefix; without either
  EquivContext call or either regrouping assert, the postcondition error at } else {.
  EdgesFwd without its assert: the forall error; without the recursive call, the postcondition
  error at if |h| > 0. FwdRest without FilterIn, or without the R4 step: the postcondition
  error at if h[0].t == t. ProjRest without its R4 assert or its recursive call: the
  postcondition error at if h[0].t == t. SerialRest without ProjRest or its recursive call:
  the postcondition error at if |o| > 0. SerialFwd without SerialRest: "assertion might not
  hold" at the regrouping assert about SerialOf(h, ord); without FwdRest or without FilterIn,
  the precondition error at the recursive call; without the recursive call, the precondition
  error at the EquivContext call; without MoveFront, the EquivContext call or either
  regrouping assert, the postcondition error at if |ord| > 0. Serializable without EdgesFwd:
  the precondition error at the SerialFwd call.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma Serializable(h: seq<Op>, ord: seq<nat>)
  requires NoDup(ord)
  requires forall i :: 0 <= i < |h| ==> h[i].t in ord
  requires forall e :: e in PrecEdges(h) ==> Before(ord, e.0, e.1)
  ensures Equiv(SerialOf(h, ord), h)
// END SPEC
{
  EdgesFwd(h, ord);
  SerialFwd(h, ord);
}

// GIVEN definitions that the milestones use (you may change them).
// Rest(h, t): the operations of h that do not belong to t, in order.
function Rest(h: seq<Op>, t: nat): seq<Op>
  decreases |h|
{
  if |h| == 0 then [] else (if h[0].t != t then [h[0]] else []) + Rest(h[1..], t)
}

// Fwd(h, ord): every operation conflicts only with later operations of transactions that come
// after its own in ord. It says what the PrecEdges hypothesis says, one operation at a time,
// in a form that survives removing a transaction (Rest).
ghost predicate Fwd(h: seq<Op>, ord: seq<nat>)
  decreases |h|
{
  |h| == 0 ||
  ((forall y :: y in h[1..] && Conflict(h[0], y) ==> Before(ord, h[0].t, y.t)) && Fwd(h[1..], ord))
}

// MILESTONE (optional: change or delete)
// Equivalence is kept by putting the same operations before and after.
lemma EquivContext(x: seq<Op>, p: seq<Op>, q: seq<Op>, y: seq<Op>)
  requires Equiv(p, q)
  ensures Equiv(x + p + y, x + q + y)
{
  forall db ensures Final(db, x + p + y) == Final(db, x + q + y) && forall t :: ReadsOf(db, x + p + y, t) == ReadsOf(db, x + q + y, t) {
    // WHY: FinalAppend speaks about x + (p + y); + groups to the left, so x + p + y is another term.
    assert x + p + y == x + (p + y);
    assert x + q + y == x + (q + y);
    FinalAppend(db, x, p + y);
    FinalAppend(db, x, q + y);
    var d := Final(db, x);
    FinalAppend(d, p, y);
    FinalAppend(d, q, y);
    forall t ensures ReadsOf(db, x + p + y, t) == ReadsOf(db, x + q + y, t) {
      ReadsAppend(db, x, p + y, t);
      ReadsAppend(db, x, q + y, t);
      ReadsAppend(d, p, y, t);
      ReadsAppend(d, q, y, t);
    }
  }
}

// MILESTONE (optional: change or delete)
// x moves past s when it belongs to no transaction of s and conflicts with nothing in s.
lemma {:induction false} CommutePast(x: Op, s: seq<Op>)
  requires forall y :: y in s ==> x.t != y.t && !Conflict(x, y)
  ensures Equiv([x] + s, s + [x])
  decreases |s|
{
  if |s| > 0 {
    var a, r := s[0], s[1..];
    CommutePast(x, r);
    TwoOps(x, a);
    EquivContext([], [x, a], [a, x], r);
    EquivContext([a], [x] + r, r + [x], []);
    assert [] + [x, a] + r == [x] + s;
    assert [] + [a, x] + r == [a] + ([x] + r) + [];
    assert [a] + (r + [x]) + [] == s + [x];
  }
}

// MILESTONE (optional: change or delete)
// The first transaction of ord can be pulled to the front.
lemma {:induction false} MoveFront(h: seq<Op>, ord: seq<nat>)
  requires NoDup(ord) && |ord| > 0 && Fwd(h, ord)
  ensures Equiv(Proj(h, ord[0]) + Rest(h, ord[0]), h)
  decreases |h|
{
  var t := ord[0];
  if |h| > 0 {
    var x, s := h[0], h[1..];
    MoveFront(s, ord);
    assert [x] + s + [] == h;
    if x.t == t {
      EquivContext([x], Proj(s, t) + Rest(s, t), s, []);
      assert [x] + (Proj(s, t) + Rest(s, t)) + [] == Proj(h, t) + Rest(h, t);
    } else {
      // WHY: an op of t after x that conflicts with x would need Before(ord, x.t, ord[0]),
      // which NoDup rules out; FilterIn says every op of Proj(s, t) is such an op.
      FilterIn(s, t);
      CommutePast(x, Proj(s, t));
      EquivContext([], [x] + Proj(s, t), Proj(s, t) + [x], Rest(s, t));
      EquivContext([x], Proj(s, t) + Rest(s, t), s, []);
      assert [] + ([x] + Proj(s, t)) + Rest(s, t) == [x] + (Proj(s, t) + Rest(s, t)) + [];
      assert [] + (Proj(s, t) + [x]) + Rest(s, t) == Proj(h, t) + Rest(h, t);
    }
  }
}

// MILESTONE (optional: change or delete)
// The PrecEdges hypothesis, one operation at a time.
lemma {:induction false} EdgesFwd(h: seq<Op>, ord: seq<nat>)
  requires forall e :: e in PrecEdges(h) ==> Before(ord, e.0, e.1)
  ensures Fwd(h, ord)
  decreases |h|
{
  if |h| > 0 {
    forall y | y in h[1..] && Conflict(h[0], y) ensures Before(ord, h[0].t, y.t) {
      var j :| 0 <= j < |h[1..]| && h[1..][j] == y;
      assert (h[0].t, h[j + 1].t) in PrecEdges(h);
    }
    EdgesFwd(h[1..], ord);
  }
}

// MILESTONE (optional: change or delete)
// Fwd survives removing the first transaction of ord, from h and from ord.
lemma {:induction false} FwdRest(h: seq<Op>, ord: seq<nat>)
  requires NoDup(ord) && |ord| > 0 && Fwd(h, ord)
  ensures Fwd(Rest(h, ord[0]), ord[1..])
  decreases |h|
{
  var t := ord[0];
  if |h| > 0 {
    FwdRest(h[1..], ord);
    FilterIn(h[1..], t);
    if h[0].t == t {
      // WHY: Rest(h, t) unfolds to [] + Rest(h[1..], t); the verifier does not drop the [] by itself.
      assert Rest(h, t) == Rest(h[1..], t);
    }
  }
}

// Two operations of different transactions that do not conflict commute.
lemma TwoOps(x: Op, a: Op)
  requires x.t != a.t && !Conflict(x, a)
  ensures Equiv([x, a], [a, x])
{
  forall db ensures Final(db, [x, a]) == Final(db, [a, x]) && forall t :: ReadsOf(db, [x, a], t) == ReadsOf(db, [a, x], t) {
    assert Apply(Apply(db, x), a) == Apply(Apply(db, a), x);
  }
}

// Membership facts for the two filters (automatic induction proves them).
lemma FilterIn(h: seq<Op>, t: nat)
  ensures forall y :: y in Proj(h, t) ==> y in h && y.t == t
  ensures forall y :: y in Rest(h, t) ==> y in h && y.t != t
{
}

lemma {:induction false} ProjRest(h: seq<Op>, t: nat, u: nat)
  requires u != t
  ensures Proj(Rest(h, t), u) == Proj(h, u)
  decreases |h|
{
  if |h| > 0 {
    ProjRest(h[1..], t, u);
    if h[0].t == t {
      assert Rest(h, t) == Rest(h[1..], t);
    }
  }
}

lemma {:induction false} SerialRest(h: seq<Op>, t: nat, o: seq<nat>)
  requires t !in o
  ensures SerialOf(Rest(h, t), o) == SerialOf(h, o)
  decreases |o|
{
  if |o| > 0 {
    ProjRest(h, t, o[0]);
    SerialRest(h, t, o[1..]);
  }
}

// The main induction: Serializable with Fwd in place of the PrecEdges hypothesis.
lemma {:induction false} SerialFwd(h: seq<Op>, ord: seq<nat>)
  requires NoDup(ord) && (forall i :: 0 <= i < |h| ==> h[i].t in ord) && Fwd(h, ord)
  ensures Equiv(SerialOf(h, ord), h)
  decreases |ord|
{
  if |ord| > 0 {
    var t := ord[0];
    MoveFront(h, ord);
    FwdRest(h, ord);
    var r := Rest(h, t);
    FilterIn(h, t);
    SerialFwd(r, ord[1..]);
    SerialRest(h, t, ord[1..]);
    EquivContext(Proj(h, t), SerialOf(r, ord[1..]), r, []);
    assert Proj(h, t) + SerialOf(r, ord[1..]) + [] == SerialOf(h, ord);
    assert Proj(h, t) + r + [] == Proj(h, t) + Rest(h, t);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Equiv quantifies over every start, so it is closed under context (EquivContext) and
    chains by itself (R3). One operation passes a block of operations it does not conflict
    with by neighbour swaps (CommutePast); all of ord[0]'s operations pass the others'
    (MoveFront); then induct on ord. The PrecEdges hypothesis is positional and does not
    survive removing a transaction, so turn it into Fwd first (EdgesFwd, R6) and carry Fwd
    (FwdRest, R4, R5, W2).
H2. Helpers: TwoOps(x, a) (Equiv([x, a], [a, x]) from one Apply equation), FilterIn(h, t)
    (membership facts for Proj and Rest, empty body), ProjRest and SerialRest (SerialOf does
    not see a removed transaction that ord no longer lists), and SerialFwd (the induction on
    ord). Every regrouping of a concatenation is an assert (R2): [x] + s + [] == h,
    x + p + y == x + (p + y), Rest(h, t) == Rest(h[1..], t) when h[0] is dropped (R4).
H3. lemma TwoOps(x: Op, a: Op) requires x.t != a.t && !Conflict(x, a) ensures Equiv([x, a], [a, x])
    lemma FilterIn(h: seq<Op>, t: nat)
      ensures forall y :: y in Proj(h, t) ==> y in h && y.t == t
      ensures forall y :: y in Rest(h, t) ==> y in h && y.t != t
    lemma {:induction false} ProjRest(h: seq<Op>, t: nat, u: nat)
      requires u != t ensures Proj(Rest(h, t), u) == Proj(h, u) decreases |h|
    lemma {:induction false} SerialRest(h: seq<Op>, t: nat, o: seq<nat>)
      requires t !in o ensures SerialOf(Rest(h, t), o) == SerialOf(h, o) decreases |o|
    lemma {:induction false} SerialFwd(h: seq<Op>, ord: seq<nat>)
      requires NoDup(ord) && (forall i :: 0 <= i < |h| ==> h[i].t in ord) && Fwd(h, ord)
      ensures Equiv(SerialOf(h, ord), h) decreases |ord|
    Its step: EquivContext(Proj(h, t), SerialOf(r, ord[1..]), r, []) after the recursive call
    SerialFwd(r, ord[1..]) and SerialRest(h, t, ord[1..]), with r := Rest(h, t).
*/
