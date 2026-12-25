// H097 | Strict 2PL orders conflicts by commit | 45-90 min | lemma, induction on a prefix, sequence extensionality, forall statement, quantifier instantiation, proof by contradiction, exists witness, assign such that, ghost function, lambda, lock table, strict 2PL, precedence graph, conflict serializability, transactions, milestones
// GOAL
//   Why STRICT TWO-PHASE LOCKING (strict 2PL) gives conflict-serializable histories, as a theorem.
//   Transactions (TxId, a nat id) read and write keys (Key, a nat id). A history h is a seq of
//   operations Op, run one at a time (h[n] runs at time n): LockS(t, k) and LockX(t, k) (t asks for
//   a lock on k in mode S, shared, or X, exclusive), Read(t, k), Write(t, k, v) (t writes the int v
//   to k) and Commit(t) (t ends). Every Op has a field .t; all but Commit have a key .k. The lock
//   table is as in M164 and M165: LockTable(sh, ex) has sh[k], the set of transactions granted S on
//   k, and ex[k], the transaction granted X on k. HeldMode(lt, u, k) is what u holds on k: Some(X),
//   Some(S) or None. Valid(lt): when u holds X on k, nobody else holds anything on k.
//   CompatibleReq(lt, t, k, m): if some OTHER transaction holds k, it holds S and m is S (so an X
//   request needs k free of other holders; t's own locks never block it). GrantS, GrantX and
//   ReleaseAll (all of t's locks go) change the table. Locks(h) replays h from the empty table
//   (Apply is one step): a lock request is granted, Commit(t) releases all of t's locks, and Read
//   and Write change nothing. TWO-PHASE locking means a transaction never takes a lock after it
//   has released one (a growing phase, then a shrinking phase); STRICT 2PL puts the whole
//   shrinking phase at Commit. Here Commit is the only unlock: every lock, S as well as X, is held
//   until Commit (this is strict 2PL as in Ramakrishnan and Gehrke; Bernstein et al. and Weikum and
//   Vossen call it rigorous or strong strict 2PL, since their strict 2PL holds only X locks to
//   commit). The model has no aborts. Allowed(lt, e): e may run when the table is lt; a lock
//   request needs CompatibleReq, a Read needs a lock on its key, a Write needs X on it.
//   Valid2PL(h): every h[n] is Allowed in Locks(h[..n]), the table its prefix leaves, and no Op of
//   a transaction comes after its Commit. Two Ops CONFLICT when each is a Read or a Write, they
//   belong to different transactions, touch the same key, and at least one is a Write.
//   PrecEdges(h), the precedence graph (M161), has an edge (Ti, Tj) when an Op of Ti comes before a
//   conflicting Op of Tj. IsPath(E, p): p, at least two ids, follows edges of E; Acyclic(E): no
//   path ends where it starts. Prove EdgeCommit: when h[i] and h[j] conflict and i < j, the
//   transaction of h[i] commits strictly between them. Then prove NoCycle: PrecEdges(h) has no
//   cycle, so h is conflict-serializable. RankedAcyclic is given, proved: if every edge raises a
//   rank r: nat -> nat, there is no cycle (M166). Valid, CompatibleReq, Allowed, Valid2PL,
//   PrecEdges, IsPath and Acyclic are ghost: code cannot call them. ./check accepts your own
//   declarations after END SPEC. The milestones are optional.
//
// GUIDE
//   Entries R1–R7, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two lemmas below have a SKELETON each: the order in which those entries are used,
//   milestones included.

// BEGIN SPEC
type TxId = nat
type Key = nat

datatype Mode = S | X
datatype Option<T> = None | Some(v: T)

datatype LockTable = LockTable(sh: map<Key, set<TxId>>, ex: map<Key, TxId>)

function HeldMode(lt: LockTable, u: TxId, k: Key): Option<Mode> {
  if k in lt.ex && lt.ex[k] == u then Some(X)
  else if k in lt.sh && u in lt.sh[k] then Some(S)
  else None
}

// If u holds X on k, every other w holds nothing on k.
ghost predicate Valid(lt: LockTable) {
  forall u: TxId, w: TxId, k: Key :: HeldMode(lt, u, k) == Some(X) && w != u ==> HeldMode(lt, w, k) == None
}

// If another u holds k, it holds S and m is S: X needs k free of other holders.
ghost predicate CompatibleReq(lt: LockTable, t: TxId, k: Key, m: Mode) {
  forall u: TxId :: u != t && HeldMode(lt, u, k) != None ==> HeldMode(lt, u, k) == Some(S) && m == S
}

// t joins sh[k]. (If t holds X already, HeldMode still says X.)
function GrantS(lt: LockTable, t: TxId, k: Key): LockTable {
  lt.(sh := lt.sh[k := (if k in lt.sh then lt.sh[k] else {}) + {t}])
}

// t becomes ex[k]. (An upgrader stays in sh[k]; HeldMode reads ex first.)
function GrantX(lt: LockTable, t: TxId, k: Key): LockTable {
  lt.(ex := lt.ex[k := t])
}

// t leaves every sh set, and every ex entry of t is removed.
function ReleaseAll(lt: LockTable, t: TxId): LockTable {
  LockTable(map k | k in lt.sh :: lt.sh[k] - {t},
            map k | k in lt.ex && lt.ex[k] != t :: lt.ex[k])
}

datatype Op =
  | LockS(t: TxId, k: Key)
  | LockX(t: TxId, k: Key)
  | Read(t: TxId, k: Key)
  | Write(t: TxId, k: Key, v: int)
  | Commit(t: TxId)

// One step of the lock manager.
function Apply(lt: LockTable, e: Op): LockTable {
  match e
  case LockS(t, k) => GrantS(lt, t, k)
  case LockX(t, k) => GrantX(lt, t, k)
  case Read(_, _) => lt
  case Write(_, _, _) => lt
  case Commit(t) => ReleaseAll(lt, t)
}

// The table h leaves, replayed from the empty table (peels off the LAST Op).
function Locks(h: seq<Op>): LockTable {
  if |h| == 0 then LockTable(map[], map[]) else Apply(Locks(h[..|h| - 1]), h[|h| - 1])
}

// May e run when the table is lt?
ghost predicate Allowed(lt: LockTable, e: Op) {
  match e
  case LockS(t, k) => CompatibleReq(lt, t, k, S)
  case LockX(t, k) => CompatibleReq(lt, t, k, X)
  case Read(t, k) => HeldMode(lt, t, k) != None
  case Write(t, k, _) => HeldMode(lt, t, k) == Some(X)
  case Commit(_) => true
}

// h runs under strict 2PL: each Op is allowed by the table before it, and nothing of a
// transaction follows its Commit.
ghost predicate Valid2PL(h: seq<Op>) {
  && (forall n :: 0 <= n < |h| ==> Allowed(Locks(h[..n]), h[n]))
  && (forall c, n :: 0 <= c < n < |h| && h[c].Commit? ==> h[n].t != h[c].t)
}

predicate Conflict(a: Op, b: Op) {
  && (a.Read? || a.Write?) && (b.Read? || b.Write?)
  && a.t != b.t
  && a.k == b.k
  && (a.Write? || b.Write?)
}

ghost function PrecEdges(h: seq<Op>): set<(nat, nat)> {
  set i, j | 0 <= i < j < |h| && Conflict(h[i], h[j]) :: (h[i].t, h[j].t)
}

// p follows edges of E, from each id to the next.
ghost predicate IsPath(E: set<(nat, nat)>, p: seq<nat>) {
  |p| >= 2 && forall i :: 0 <= i < |p| - 1 ==> (p[i], p[i + 1]) in E
}

ghost predicate Acyclic(E: set<(nat, nat)>) {
  forall p :: IsPath(E, p) ==> p[0] != p[|p| - 1]
}

// Given, proved: edges that raise a rank leave no cycle.
lemma RankedAcyclic(E: set<(nat, nat)>, r: nat -> nat)
  requires forall e | e in E :: r(e.0) < r(e.1)
  ensures Acyclic(E)
{
  forall p | IsPath(E, p)
    ensures p[0] != p[|p| - 1]
  {
    RankedPath(E, r, p);
  }
}

lemma RankedPath(E: set<(nat, nat)>, r: nat -> nat, p: seq<nat>)
  requires forall e | e in E :: r(e.0) < r(e.1)
  requires IsPath(E, p)
  ensures r(p[0]) < r(p[|p| - 1])
{
  assert (p[0], p[1]) in E;
  if |p| > 2 {
    RankedPath(E, r, p[1..]);
  }
}
// END SPEC

/* SKELETON · EdgeCommit
  1. LockValid (milestone): every prefix h[..n] leaves a Valid table. Induction on n: for
     n > 0, call LockValid at n - 1 (R2). Locks(h[..n]) unfolds to Apply(Locks(h[..n - 1]),
     h[n - 1]) only once you assert h[..n][..n - 1] == h[..n - 1] (R1). Valid of the new table
     is a forall over (u, w, j): a forall statement whose body mentions the OLD table's HeldMode
     at (u, j) and at (w, j), as in M165 (R3). Allowed at n - 1 is used by itself.     R1, R2, R3
  2. StillHeld (milestone): the lock h[i] needed (any lock for a Read, X for a Write) is still
     held at every later prefix h[..n] while no Commit of its transaction has run since i.
     Induction on n, from n = i + 1: the extensionality assert first (both cases need it), then,
     if n - 1 > i, the call at n - 1. Nothing else: the verifier sees by itself why the Ops of
     OTHER transactions keep the lock (a request that would take it is not CompatibleReq) and
     that h[i] itself was Allowed.                                                       R1, R2, W1
  3. EdgeCommit, by contradiction: IF no Commit of h[i].t lies strictly between i and j (write
     the condition as StillHeld's requires at n = j), call StillHeld at j and LockValid at j.
     In the table Locks(h[..j]) both transactions hold k (h[j] is Allowed too), one of them in
     X, and Valid forbids that: the verifier finds the contradiction by itself, so the branch
     needs no more. Outside it, the negated condition IS the exists.                         R4
  Checkpoints, each a step deleted from the solution. EdgeCommit without the StillHeld call, or
  without the LockValid call: "a postcondition could not be proved on this return path" at the
  `if` line, related location the exists of the ensures. LockValid without its recursive call,
  without its extensionality assert, or without the mention in its forall statement: "possible
  violation of postcondition of forall statement" at that statement's ensures. StillHeld without
  its extensionality assert, or without its recursive call: two postcondition errors at the
  `if n - 1 > i {` line, one per ensures.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma EdgeCommit(h: seq<Op>, i: nat, j: nat)
  requires Valid2PL(h)
  requires i < j < |h| && Conflict(h[i], h[j])
  ensures exists c :: i < c < j && h[c] == Commit(h[i].t)
// END SPEC
{
  if forall c :: i < c < j ==> h[c] != Commit(h[i].t) {
    StillHeld(h, i, j);
    LockValid(h, j);
  }
}

// MILESTONE (optional: change or delete)
// Every prefix of a strict-2PL history leaves a Valid lock table.
lemma LockValid(h: seq<Op>, n: nat)
  requires Valid2PL(h) && n <= |h|
  ensures Valid(Locks(h[..n]))
{
  if n > 0 {
    LockValid(h, n - 1);
    var lt := Locks(h[..n - 1]);
    // WHY: Locks peels off the last Op; h[..n] minus it is h[..n - 1] only by extensionality.
    assert h[..n][..n - 1] == h[..n - 1];
    forall u: TxId, w: TxId, j: Key | HeldMode(Locks(h[..n]), u, j) == Some(X) && w != u
      ensures HeldMode(Locks(h[..n]), w, j) == None
    {
      // WHY: Valid(lt) fires only at HeldMode(lt, ..) terms; the goal has only the new table's.
      var a, b := HeldMode(lt, u, j), HeldMode(lt, w, j);
    }
  }
}

// MILESTONE (optional: change or delete)
// The lock a Read or Write needed stays held until its transaction commits.
lemma StillHeld(h: seq<Op>, i: nat, n: nat)
  requires Valid2PL(h)
  requires i < n <= |h| && (h[i].Read? || h[i].Write?)
  requires forall c :: i < c < n ==> h[c] != Commit(h[i].t)
  ensures HeldMode(Locks(h[..n]), h[i].t, h[i].k) != None
  ensures h[i].Write? ==> HeldMode(Locks(h[..n]), h[i].t, h[i].k) == Some(X)
{
  assert h[..n][..n - 1] == h[..n - 1];
  if n - 1 > i {
    StillHeld(h, i, n - 1);
  }
}

/* SKELETON · NoCycle
  1. Rank(h, t) (milestone): the position of t's Commit in h, or |h| when t never commits. A
     ghost function that picks a witness: if exists c :: …, then var c :| … in the then-branch,
     and |h| in the else-branch.                                                             R6
  2. RankEdge (milestone): an edge (a, b) of PrecEdges(h) raises the rank. Name the two
     positions behind the edge with var i, j :| … (R5), then call EdgeCommit at them. Nothing
     else: since nothing of a transaction follows its Commit, a commits once, so Rank(h, a) is
     the c that EdgeCommit names, and b's Commit, if any, comes after j. The verifier sees both
     by itself.                                                                          R5, R6
  3. NoCycle: a forall statement over the edges e of PrecEdges(h), with ensures Rank(h, e.0) <
     Rank(h, e.1) and a body of one RankEdge call; then call RankedAcyclic with the rank as a
     lambda, t => Rank(h, t).                                                            R7, W2
  Checkpoints, each a step deleted from the solution. NoCycle without the RankedAcyclic call:
  "a postcondition could not be proved on this return path", related locations the ensures and
  "this proposition could not be proved" at the forall of Acyclic. Without the RankEdge call in
  the forall statement: "possible violation of postcondition of forall statement" at its
  ensures. Without the whole forall statement: "a precondition for this call could not be
  proved" at the RankedAcyclic call. RankEdge without the EdgeCommit call: the postcondition
  error at its opening brace. Rank without the if exists guard: "cannot establish the existence
  of LHS values that satisfy the such-that predicate".
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma NoCycle(h: seq<Op>)
  requires Valid2PL(h)
  ensures Acyclic(PrecEdges(h))
// END SPEC
{
  forall e | e in PrecEdges(h)
    ensures Rank(h, e.0) < Rank(h, e.1)
  {
    RankEdge(h, e.0, e.1);
  }
  RankedAcyclic(PrecEdges(h), t => Rank(h, t));
}

// MILESTONE (optional: change or delete; RankEdge uses Rank)
// The position of t's Commit in h, or |h| when t never commits.
ghost function Rank(h: seq<Op>, t: TxId): nat {
  // WHY: `var c :| P(c)` needs exists c :: P(c) known; the guard supplies it.
  if exists c :: 0 <= c < |h| && h[c] == Commit(t) then
    var c :| 0 <= c < |h| && h[c] == Commit(t); c
  else |h|
}

// MILESTONE (optional: change or delete)
// Every precedence edge goes from an earlier commit to a later one (or to no commit at all).
lemma RankEdge(h: seq<Op>, a: TxId, b: TxId)
  requires Valid2PL(h) && (a, b) in PrecEdges(h)
  ensures Rank(h, a) < Rank(h, b)
{
  var i, j :| 0 <= i < j < |h| && Conflict(h[i], h[j]) && (h[i].t, h[j].t) == (a, b);
  EdgeCommit(h, i, j);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two facts about the lock tables of the prefixes, each by induction on the prefix length
    (R2, R1, W1): every table is Valid, and a lock that a Read or Write used stays held until
    its transaction commits. EdgeCommit then argues by contradiction (R4). NoCycle needs a
    rank that every edge raises: the commit position (R6, W2).
H2. LockValid(h, n): Valid(Locks(h[..n])), with a forall statement as in M165 (R3).
    StillHeld(h, i, n), with requires forall c :: i < c < n ==> h[c] != Commit(h[i].t).
    EdgeCommit: if that forall holds at n = j, StillHeld(h, i, j) and LockValid(h, j) clash.
    Rank(h, t): the c with h[c] == Commit(t), else |h|. RankEdge: var i, j :| …; EdgeCommit.
H3. if forall c :: i < c < j ==> h[c] != Commit(h[i].t) { StillHeld(h, i, j); LockValid(h, j); }
    StillHeld's body: assert h[..n][..n - 1] == h[..n - 1]; if n - 1 > i { StillHeld(h, i, n - 1); }
    ghost function Rank(h: seq<Op>, t: TxId): nat {
      if exists c :: 0 <= c < |h| && h[c] == Commit(t) then var c :| 0 <= c < |h| && h[c] == Commit(t); c
      else |h| }
    NoCycle: forall e | e in PrecEdges(h) ensures Rank(h, e.0) < Rank(h, e.1) { RankEdge(h, e.0, e.1); }
             RankedAcyclic(PrecEdges(h), t => Rank(h, t));
*/
