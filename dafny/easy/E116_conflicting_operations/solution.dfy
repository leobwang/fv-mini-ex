// E116 | Conflicting operations | 2-3 min | predicate over a datatype, discriminators, shared destructors, test lemma, symmetry, transactions
// GOAL
//   A transaction history is a sequence of operations, run one at a time. A transaction id
//   (TxId) and a key (Key) are nats; a value is an int. An Op is Read(t, k) (transaction t reads
//   key k), Write(t, k, v) (t writes the value v to k), Commit(t) or Abort(t) (t ends, keeping or
//   undoing its writes). Read and Write are the data operations: every Op has a transaction t,
//   only a data operation has a key k. Write the body of Conflict(a, b): a and b are data
//   operations of different transactions on the same key, and at least one of them is a Write
//   (so swapping the two could change what is read or what is left in the key). Three
//   frozen lemmas with empty bodies pin it down, and your Conflict alone must make them verify:
//   ConflictTable (rows for any two transactions t != u and keys k != j), ConflictSym (the
//   order of a and b does not matter) and NoConflict (the pairs that do not conflict, for any
//   operations a and b).
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The predicate below has a SKELETON: the order in which those entries are used.

/* SKELETON · Conflict
  The body is one condition, a chain of four clauses joined by &&, one per line
  (`&& clause`). The order matters: a clause is checked knowing the clauses above it.
  1. Both are data operations: a constructor test on a, and the same on b. It comes first,
     because it is what makes the .k reads of step 3 legal.                             R1, W1
  2. Different transactions: a.t and b.t need no test, every constructor has a t.       R1, R2
  3. The same key: a.k and b.k.                                                         R1, R2
  4. At least one of the two is a Write, stated for a and for b alike, so that
     swapping a and b changes nothing.                                                  R3
  Checkpoints. The stub false: one error, "a postcondition could not be proved on this
  return path" in ConflictTable, related location the R/W row
  ensures Conflict(Read(t, k), Write(u, k, w)). Without step 1: two errors "destructor 'k' can
  only be applied to datatype values constructed by 'Read' or 'Write'" at a.k and b.k, and the
  postcondition error for the Commit row and for the first ensures of NoConflict; testing
  !a.Commit? && !b.Commit? instead gives the same two destructor errors (an Abort has no k
  either) and the NoConflict one. Without step 2: the postcondition error for the
  same-transaction row and for a.t == b.t in NoConflict; without step 3, for the
  different-keys row and for a.k != b.k in NoConflict. Step 4 as a.Write? only: two postcondition
  errors, the R/W row and ConflictSym's ensures.
*/

// BEGIN SPEC
type TxId = nat
type Key = nat

datatype Op =
  | Read(t: TxId, k: Key)
  | Write(t: TxId, k: Key, v: int)
  | Commit(t: TxId)
  | Abort(t: TxId)

predicate Conflict(a: Op, b: Op)
// END SPEC
{
  && (a.Read? || a.Write?) && (b.Read? || b.Write?)   // WHY: first, so the .k reads below are legal
  && a.t != b.t
  && a.k == b.k
  && (a.Write? || b.Write?)
}

// BEGIN SPEC
lemma ConflictTable(t: TxId, u: TxId, k: Key, j: Key, v: int, w: int)
  requires t != u && k != j
  ensures Conflict(Read(t, k), Write(u, k, w))           // a read and a write of one key
  ensures Conflict(Write(t, k, v), Write(u, k, w))       // two writes of one key
  ensures !Conflict(Read(t, k), Read(u, k))              // two reads commute
  ensures !Conflict(Write(t, k, v), Write(t, k, w))      // one transaction's own order
  ensures !Conflict(Write(t, k, v), Write(u, j, w))      // different keys
  ensures !Conflict(Commit(t), Write(u, k, w))           // Commit is not a data operation
{
}

lemma ConflictSym(a: Op, b: Op)
  ensures Conflict(a, b) == Conflict(b, a)
{
}

lemma NoConflict(a: Op, b: Op)
  ensures a.Commit? || a.Abort? ==> !Conflict(a, b)
  ensures a.t == b.t ==> !Conflict(a, b)
  ensures a.Read? && b.Read? ==> !Conflict(a, b)
  ensures (a.Read? || a.Write?) && (b.Read? || b.Write?) && a.k != b.k ==> !Conflict(a, b)
{
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The body is W1's shape: constructor tests first (R1), then the transactions, then the
    keys. Only the last clause is new: "at least one is a Write" (R3).
H2. "Data operation" is a.Read? || a.Write?, not !a.Commit? (Abort has no k either, R1).
    a.t needs no test; a.k does. Say "a Write" for both sides, as R3_AnyHonk does.
H3. && (a.Read? || a.Write?) && (b.Read? || b.Write?)   && a.t != b.t   && a.k == b.k
    and a last clause with a.Write? and b.Write? joined by ||.
*/
