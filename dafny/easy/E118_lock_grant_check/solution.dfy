// E118 | Lock grant check | 2-3 min | for loop, prefix invariant, early return, tuple, exists witness, lock modes, transactions
// GOAL
//   A lock manager keeps, for one key, the list holders of locks already granted on it: an entry
//   (u, md) says transaction u (a nat) holds the key in mode md. Mode is S (shared, for reading)
//   or X (exclusive, for writing). Compatible(held, req) says a lock held in mode held lets
//   ANOTHER transaction get mode req: only when both are S. Write CanGrant(holders, t, m): may
//   transaction t get mode m now? ok is true exactly when every entry of another transaction is
//   compatible with m; t's own entries are ignored (t asking again, or upgrading its S to X, which
//   then needs t to be the only holder). When ok is false, blocker is the transaction of the FIRST
//   entry that conflicts: the one t would wait for.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · CanGrant
  1. One loop over the entries: for i := 0 to |holders|. Entry i is a pair: holders[i].0 is
     its transaction, holders[i].1 its mode.                                              R1
  2. One invariant, the prefix version of the first postcondition: every entry scanned so far
     that belongs to another transaction is compatible with m.                            R2
       shape: forall j :: 0 <= j < i && … ==> …
  3. In the body: entry i conflicts when it is another transaction's AND its mode is not
     compatible with m. Then return at once: not ok, blocker = that entry's transaction.
     The invariant (entries before i) plus the test (entry i) make i the first conflict.  R3
  4. After the loop: nothing conflicted, so return ok = true (blocker is then unconstrained). R2
  Checkpoints. Without the step-2 invariant: two errors "a postcondition could not be proved on
  this return path", at the early return (the first-conflict ensures) and at the final return
  (the ok ensures). Without the early return in step 3: "this invariant could not be proved to
  be maintained by the loop". Testing only the mode, without "another transaction": two
  postcondition errors at the early return, for both ensures (t would wait for itself).
  Try a checkpoint on a copy of this file: tools/check-file <copy>.
*/

// BEGIN SPEC
datatype Mode = S | X

predicate Compatible(held: Mode, req: Mode) { held == S && req == S }

method CanGrant(holders: seq<(nat, Mode)>, t: nat, m: Mode) returns (ok: bool, blocker: nat)
  ensures ok <==> (forall i :: 0 <= i < |holders| && holders[i].0 != t ==> Compatible(holders[i].1, m))
  ensures !ok ==> (exists i :: 0 <= i < |holders| && holders[i].0 == blocker && blocker != t &&
                     !Compatible(holders[i].1, m) &&
                     (forall j :: 0 <= j < i && holders[j].0 != t ==> Compatible(holders[j].1, m)))
// END SPEC
{
  for i := 0 to |holders|
    invariant forall j :: 0 <= j < i && holders[j].0 != t ==> Compatible(holders[j].1, m)
  {
    if holders[i].0 != t && !Compatible(holders[i].1, m) {
      return false, holders[i].0;
    }
  }
  return true, 0;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Scan the list once, as W1 does with its readings, and stop at the first entry that blocks
    t (R3). The answer "granted" is only known after the whole scan.
H2. The invariant is the first ensures with |holders| replaced by i (R2). An entry blocks when
    holders[i].0 != t && !Compatible(holders[i].1, m); then return false, holders[i].0.
H3. invariant forall j :: 0 <= j < i && holders[j].0 != t ==> Compatible(holders[j].1, m)
    body: if holders[i].0 != t && !Compatible(holders[i].1, m) { return false, holders[i].0; }
*/
