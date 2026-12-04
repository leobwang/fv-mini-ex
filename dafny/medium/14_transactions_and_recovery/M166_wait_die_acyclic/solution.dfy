// M166 | Wait-die has no deadlock cycle | 8-12 min | lemma, induction on a sequence, strengthening, forall statement, sets of pairs, maps, waits-for graph, wait-die, deadlock
// GOAL
//   A lock manager has transactions with nat ids. ts maps each started transaction to its
//   timestamp (a nat, its start time: smaller means OLDER). W is the WAITS-FOR graph: an edge
//   (a, b) in W means transaction a is blocked, waiting for a lock that b holds. A DEADLOCK is a
//   cycle in W: a path of edges that leads from a transaction back to itself. WAIT-DIE avoids
//   them: when a requests a lock that b holds, an older a waits (Wait adds the edge (a, b)), and
//   a younger (or equal) a DIES: it aborts, so every edge into or out of a is removed from W
//   (Die). Release(b): b commits or aborts and frees its locks, so every edge into b is removed
//   from W (b's own waits stay; that only keeps extra edges). Next is one such step. Init: W is
//   empty, nobody waits yet.
//   The invariant Inv(ts, W) is frozen: every edge (a, b) of W joins two transactions in ts, with
//   ts[a] < ts[b]. InitInv (Init ==> Inv) and InvStep (Inv before a step ==> Inv after it) are
//   given, already proved. IsPath(W, p): p, a seq of at least two transaction ids, follows edges
//   of W from each one to the next. NoDeadlock(W): no path of W ends where it starts. Prove the
//   third obligation, InvSafe: Inv ==> NoDeadlock. (Safety only: this says nothing about whether
//   a waiting transaction ever gets its lock.) ./check accepts your own declarations after
//   END SPEC, such as a helper lemma.
//
// GUIDE
//   Entries R1–R4 and W1: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
// The invariant: every waits-for edge goes from an older transaction to a younger one.
predicate Inv(ts: map<nat, nat>, W: set<(nat, nat)>) {
  forall e | e in W :: e.0 in ts && e.1 in ts && ts[e.0] < ts[e.1]
}

predicate Init(W: set<(nat, nat)>) { W == {} }

// a requests a lock b holds; a is older, so a waits for b.
predicate Wait(ts: map<nat, nat>, W: set<(nat, nat)>, W': set<(nat, nat)>, a: nat, b: nat) {
  a in ts && b in ts && ts[a] < ts[b] && W' == W + {(a, b)}
}

// a requests a lock b holds; a is not older, so a aborts: no edge touches a any more.
predicate Die(ts: map<nat, nat>, W: set<(nat, nat)>, W': set<(nat, nat)>, a: nat, b: nat) {
  a in ts && b in ts && ts[a] >= ts[b] && W' == (set e | e in W && e.0 != a && e.1 != a)
}

// b commits or aborts and frees its locks: nobody waits for b any more.
predicate Release(W: set<(nat, nat)>, W': set<(nat, nat)>, b: nat) {
  W' == (set e | e in W && e.1 != b)
}

ghost predicate Next(ts: map<nat, nat>, W: set<(nat, nat)>, W': set<(nat, nat)>) {
  || (exists a: nat, b: nat :: Wait(ts, W, W', a, b))
  || (exists a: nat, b: nat :: Die(ts, W, W', a, b))
  || (exists b: nat :: Release(W, W', b))
}

// p follows edges of W, from each transaction to the next.
ghost predicate IsPath(W: set<(nat, nat)>, p: seq<nat>) {
  |p| >= 2 && forall i :: 0 <= i < |p| - 1 ==> (p[i], p[i + 1]) in W
}

// Safety: W has no cycle.
ghost predicate NoDeadlock(W: set<(nat, nat)>) {
  forall p :: IsPath(W, p) ==> p[0] != p[|p| - 1]
}

// Given: Inv holds initially and is kept by every step (the verifier proves both with no steps).
lemma InitInv(ts: map<nat, nat>, W: set<(nat, nat)>)
  requires Init(W)
  ensures Inv(ts, W)
{
}

lemma InvStep(ts: map<nat, nat>, W: set<(nat, nat)>, W': set<(nat, nat)>)
  requires Inv(ts, W) && Next(ts, W, W')
  ensures Inv(ts, W')
{
}
// END SPEC

/* SKELETON · InvSafe
  1. "The ends of a path differ" is too weak to prove by induction: the hypothesis for the path
     without its first transaction says p[1] != the last, which says nothing about p[0]. So
     state a STRONGER helper lemma of your own below InvSafe (after END SPEC): under Inv, for
     every path p of W, the timestamp goes up from p's first transaction to its last.         R2
     Its ensures first says that both ends are in ts, then compares ts at them: a map lookup
     in an ensures needs its key known to be in the map from the clauses before it.
  2. Prove the helper by induction on p. If p has more than two transactions, call the helper
     on p[1..]: a path one edge shorter, from p[1] to the same last transaction.              R1
  3. Otherwise p is one edge, (p[0], p[1]). Inv's fact about that edge is used only once the
     edge is mentioned: assert that it is in W.                                               R3
  4. InvSafe: a forall statement over the paths p of W, whose body is one call of the helper
     at p. Its conclusion gives NoDeadlock(W).                                            R4, W1
  Checkpoints. Empty InvSafe body: "a postcondition could not be proved on this return path",
  related locations the ensures and "this proposition could not be proved" at the forall of
  NoDeadlock. Inducting on the weak statement (a helper that ensures p[0] != p[|p| - 1], with
  step 2's call and step 3's assert in its body): one postcondition error at the
  `if |p| > 2 {` line, related location that ensures. Step 1's ensures with only the ts
  comparison: "element might not be in domain", twice, at the two lookups. Without step 2's
  call: three postcondition errors at the `if |p| > 2 {` line, one per clause of the helper's
  ensures. Without step 3's assert: one postcondition error at the `} else {` line, related
  location the "first is in ts" clause, p[0] in ts.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma InvSafe(ts: map<nat, nat>, W: set<(nat, nat)>)
  requires Inv(ts, W)
  ensures NoDeadlock(W)
// END SPEC
{
  forall p | IsPath(W, p) {
    Rising(ts, W, p);
  }
}

// WHY: "p[0] != p[|p| - 1]" is not inductive; "ts goes up along p" is, and it implies it.
lemma Rising(ts: map<nat, nat>, W: set<(nat, nat)>, p: seq<nat>)
  requires Inv(ts, W) && IsPath(W, p)
  ensures p[0] in ts && p[|p| - 1] in ts && ts[p[0]] < ts[p[|p| - 1]]
{
  if |p| > 2 {
    Rising(ts, W, p[1..]);
  } else {
    // WHY: p[|p| - 1] is not the term p[1]; naming the edge lets Inv fire on it.
    assert (p[0], p[1]) in W;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Prove something stronger than "no cycle" about one path, by induction on the path (R2, R1),
    then lift it to all paths with a forall statement (R4, W1).
H2. Helper: requires Inv(ts, W) && IsPath(W, p); ensures the ends are in ts and ts[first] <
    ts[last]. Body: if |p| > 2, recurse on p[1..]; else assert the one edge is in W (R3).
H3. lemma Rising(ts: map<nat, nat>, W: set<(nat, nat)>, p: seq<nat>)
      requires Inv(ts, W) && IsPath(W, p)
      ensures p[0] in ts && p[|p| - 1] in ts && ts[p[0]] < ts[p[|p| - 1]]
    { if |p| > 2 { Rising(ts, W, p[1..]); } else { assert (p[0], p[1]) in W; } }
    InvSafe: forall p | IsPath(W, p) { Rising(ts, W, p); }
*/
