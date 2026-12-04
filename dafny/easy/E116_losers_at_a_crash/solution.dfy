// E116 | Losers at a crash | 2-3 min | set comprehension, named result, iff ensures, ghost predicate, datatype, transactions and recovery
// GOAL
//   A database runs transactions, each named by a TxId t: nat, on keys k: nat holding int values.
//   Its history h: seq<Op> lists the operations in the order they ran (h[i] ran at time i):
//   Read(t, k), Write(t, k, v) (t wrote value v to key k), Commit(t) (t finished and its writes
//   stay) and Abort(t) (t finished and was rolled back). Every Op has a field .t. Started(h, t)
//   says some operation of h belongs to t. The system crashes after h. The losers are the
//   transactions that started and neither committed nor aborted: crash recovery (ARIES analysis)
//   must undo them. Write the compiled function Losers(h) returning that set; its ensures,
//   with the result named L, pins it completely. Started is ghost: the ensures may use it, code
//   may not.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · Losers
  1. Build the set by ranging over the POSITIONS of h, not over transaction ids: a set
     comprehension set i | 0 <= i < |h| && … :: h[i].t collects the txn of each chosen op.
     The bound on i is what makes the set finite, so compiled code may build it.            R1, R3
  2. The filter after the bound: the conditions of the ensures that Started leaves, written at
     t = h[i].t. Started itself needs no test: position i is an op of h[i].t.                R1, W1
  3. Nothing else. The ensures is an iff (R2): the filter gives the ==> direction, and for
     <== the verifier takes the position from Started's exists by itself.                    R2, R3
  Checkpoints. The stub {}: "a postcondition could not be proved on this return path" at {},
  related location the ensures. Steps 1–2 with one of the two filters missing: the same error,
  at the set. Ranging over ids, set t: nat | Started(h, t) && …: rejected before verification,
  "the result of a set comprehension must be finite". Testing Started(h, h[i].t) in the filter:
  rejected, "a call to a ghost predicate is allowed only in specification contexts".
*/

// BEGIN SPEC
datatype Op = Read(t: nat, k: nat) | Write(t: nat, k: nat, v: int) | Commit(t: nat) | Abort(t: nat)

ghost predicate Started(h: seq<Op>, t: nat) {
  exists i :: 0 <= i < |h| && h[i].t == t
}

function Losers(h: seq<Op>): (L: set<nat>)
  ensures forall t :: t in L <==> Started(h, t) && Commit(t) !in h && Abort(t) !in h
// END SPEC
{
  set i | 0 <= i < |h| && Commit(h[i].t) !in h && Abort(h[i].t) !in h :: h[i].t
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A set of ids cannot range over every nat, and code may not call Started (R3). Range over
    the positions i of h and collect h[i].t (R1).
H2. Position i already makes Started(h, h[i].t) true, so the filter is the two "!in h" tests,
    at h[i].t (W1). The <== direction needs no step: Started's exists names a position (R3).
H3. set i | 0 <= i < |h| && Commit(h[i].t) !in h && Abort(h[i].t) !in h :: h[i].t
*/
