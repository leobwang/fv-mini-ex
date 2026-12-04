// M168 | First-committer-wins commit | 15-20 min | set iteration, assign such that, while loop, ghost parameter, induction on a prefix, map comprehension, map merge, early return, snapshot isolation, first-committer-wins
// GOAL
//   A multi-version store maps each key k (a nat) to its CHAIN: the committed versions of k,
//   oldest first. A Version(val, cts) holds the value written (an int) and its commit timestamp
//   cts (a nat). Chain(c): commit timestamps strictly increase along c, from each version to the
//   next. Get(store, k) is k's chain, [] if k has none yet. Under snapshot isolation a transaction
//   T reads the snapshot of timestamp start and buffers its writes in ws (key -> new value). At
//   commit, FIRST-COMMITTER-WINS applies: T may commit only if no key in ws got a version with
//   cts > start, i.e. no other transaction committed a write to that key after T started (it
//   committed first, so it wins and T aborts). WriteConflict(store, ws, start) says some key does.
//   clock is the commit timestamp for T, larger than start and than every cts in the store.
//   The store is a `ghost` parameter: it is the model of the version history, and code may not
//   read it. What code has is the index newest (Indexes): newest[k] is the cts of k's newest
//   version, and the keys with no version are not in newest. Write
//   TryCommit(store, newest, ws, start, clock): ok is true exactly when there is no write
//   conflict; then store' (ghost) is the store with Version(ws[k], clock) appended to the chain of
//   every key k in ws (Installed), every chain still increases, and newest' indexes store'.
//   Otherwise ok is false, store' is store and newest' is newest.
//   CommittedAfter, WriteConflict, Installed and Indexes are ghost: code cannot call them.
//
// GUIDE
//   Entries R1–R4 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · TryCommit
  1. Walk the keys of ws one at a time: rem := ws.Keys; while rem != {}, pick a key with
     var k :| k in rem; and remove it at the end of the pass. Write no decreases: Dafny's
     guessed measure is rem itself, and it also gives rem <= ws.Keys at the loop head, so
     the picked k is known to be in ws.                                                     R1
  2. One invariant, about the keys already done (in ws, no longer in rem): none of them has
     a version newer than start. It is WriteConflict, negated, on those keys:
       forall k :: k in ws && k !in rem ==> …                                               R2
  3. In the body, code sees only newest. If k is in newest and newest[k] > start, return
     false, store, newest at once. The witness for WriteConflict is k and the index of its
     newest version; Indexes links it to newest[k], and the verifier finds both by itself.  R2
  4. Otherwise k's newest version is <= start, but the invariant needs EVERY version of k.
     Write a helper lemma of your own, below the method (./check accepts your own
     declarations after END SPEC): in a Chain, every cts is at most the newest one. Prove it
     by a recursive call on the chain without its newest version, c[..|c| - 1]. R3 is the
     mirror image (the first element is the smallest). Call it on Get(store, k) when k is in
     newest: a lemma call is ghost, so it may take the ghost store, as t[x] in W1.     R3, W1
  5. After the loop: ok := true; store' is ONE expression, store merged with a map
     comprehension over the keys of ws that gives each its chain plus the new version; newest'
     is newest merged with a comprehension that gives each key of ws the timestamp clock.
     The merge order decides which side wins on a shared key. Installed, the Chain clause and
     Indexes are then known by themselves.                                                  R4
  Checkpoints. Without the lemma call: "this invariant could not be proved to be maintained
  by the loop" on the step-2 invariant. The lemma without its recursive call: "a postcondition
  could not be proved on this return path" on the lemma's ensures. The lemma recursing on
  c[1..] instead: the same error. Without the step-2 invariant: "a postcondition could not be
  proved on this return path" at the method body's opening { (Dafny puts end-of-method
  errors there), for ensures ok <==> …. Testing newest[k] >= start: the same error, at the
  early return. Adding decreases |rem|: the same error at the early return, unless you also
  write invariant rem <= ws.Keys (R1). Merging store' the other way round, (map …) + store:
  that error at the opening {, with related location the Installed conjunct for the keys of
  ws; newest' the other way round: the same, with
  related location the forall inside Indexes. Not removing k from rem: "cannot prove
  termination; try supplying a decreases clause for the loop". Reading the store in code is
  rejected before verification: in ok, "ghost variables such as store are allowed only in
  specification contexts"; in the test before the early return, "return statement is not
  allowed in this context (because it is guarded by a specification-only expression)".
  Try a checkpoint on a copy of this file: tools/check-file <copy>.
*/

// BEGIN SPEC
// A committed version: the value written and its commit timestamp.
datatype Version = Version(val: int, cts: nat)

// A chain (oldest first): commit timestamps strictly increase from each version to the next.
predicate Chain(c: seq<Version>) {
  forall i :: 0 < i < |c| ==> c[i - 1].cts < c[i].cts
}

// The chain of k, empty if k has no version yet.
function Get(store: map<nat, seq<Version>>, k: nat): seq<Version> {
  if k in store then store[k] else []
}

// newest indexes store: exactly the keys with a version are in newest, and newest[k] is the
// commit timestamp of k's newest version (the last of its chain).
ghost predicate Indexes(newest: map<nat, nat>, store: map<nat, seq<Version>>) {
  forall k :: (k in newest <==> |Get(store, k)| > 0)
              && (k in newest ==> newest[k] == Get(store, k)[|Get(store, k)| - 1].cts)
}

// Some version of k was committed after start.
ghost predicate CommittedAfter(store: map<nat, seq<Version>>, k: nat, start: nat) {
  exists i :: 0 <= i < |Get(store, k)| && Get(store, k)[i].cts > start
}

// First-committer-wins conflict: some key written by the transaction was committed after start.
ghost predicate WriteConflict(store: map<nat, seq<Version>>, ws: map<nat, int>, start: nat) {
  exists k :: k in ws && CommittedAfter(store, k, start)
}

// store' is store with Version(ws[k], clock) appended to the chain of every key k in ws.
ghost predicate Installed(store: map<nat, seq<Version>>, ws: map<nat, int>, clock: nat,
                          store': map<nat, seq<Version>>) {
  && store'.Keys == store.Keys + ws.Keys
  && (forall k :: k in ws ==> store'[k] == Get(store, k) + [Version(ws[k], clock)])
  && (forall k :: k in store && k !in ws ==> store'[k] == store[k])
}

method TryCommit(ghost store: map<nat, seq<Version>>, newest: map<nat, nat>, ws: map<nat, int>,
                 start: nat, clock: nat)
  returns (ok: bool, ghost store': map<nat, seq<Version>>, newest': map<nat, nat>)
  requires forall k :: k in store ==> Chain(store[k])
  requires start < clock
  requires forall k, i :: k in store && 0 <= i < |store[k]| ==> store[k][i].cts < clock
  requires Indexes(newest, store)
  ensures ok <==> !WriteConflict(store, ws, start)
  ensures ok ==> Installed(store, ws, clock, store') && forall k :: k in store' ==> Chain(store'[k])
  ensures ok ==> Indexes(newest', store')
  ensures !ok ==> store' == store && newest' == newest
// END SPEC
{
  var rem := ws.Keys;
  // WHY: no decreases and no `rem <= ws.Keys`: Dafny's guessed measure (rem) gives both.
  while rem != {}
    invariant forall k :: k in ws && k !in rem ==> !CommittedAfter(store, k, start)
  {
    var k :| k in rem;
    // WHY: store is ghost, so code tests the index; Indexes ties newest[k] to the newest version.
    if k in newest && newest[k] > start {
      return false, store, newest;
    }
    // WHY: only the newest version was tested; the lemma extends "<= start" to the whole chain.
    // A lemma call is ghost, so it may take the ghost store.
    if k in newest { NewestIsMax(Get(store, k)); }
    rem := rem - {k};
  }
  ok := true;
  // WHY: the right operand of + wins on shared keys, so the new entries must be on the right.
  store' := store + map k | k in ws :: Get(store, k) + [Version(ws[k], clock)];
  newest' := newest + map k | k in ws :: clock;
}

// In a chain, every commit timestamp is at most the newest one.
lemma NewestIsMax(c: seq<Version>)
  requires Chain(c) && |c| > 0
  ensures forall i :: 0 <= i < |c| ==> c[i].cts <= c[|c| - 1].cts
{
  // WHY: recurse on the chain WITHOUT the newest version; recursing on c[1..] does not verify.
  if |c| > 1 {
    NewestIsMax(c[..|c| - 1]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. One while loop over the keys of ws (R1), with an early return on the first conflict (R2).
    Code can test only newest[k], the newest version; a helper lemma (R3, used as in W1) turns
    "the newest is <= start" into "every version is <= start". Then two merges build store' and
    newest' (R4).
H2. The invariant: forall k :: k in ws && k !in rem ==> !CommittedAfter(store, k, start).
    The test: k in newest && newest[k] > start. The lemma, by induction on the prefix
    c[..|c| - 1]: in a Chain c with |c| > 0, every c[i].cts <= c[|c| - 1].cts; call it on
    Get(store, k) under if k in newest. Then store' := store + (a map comprehension over k in ws).
H3. lemma NewestIsMax(c: seq<Version>)
      requires Chain(c) && |c| > 0
      ensures forall i :: 0 <= i < |c| ==> c[i].cts <= c[|c| - 1].cts
    { if |c| > 1 { NewestIsMax(c[..|c| - 1]); } }
    store' := store + map k | k in ws :: Get(store, k) + [Version(ws[k], clock)];
    newest' := newest + map k | k in ws :: clock;
*/
