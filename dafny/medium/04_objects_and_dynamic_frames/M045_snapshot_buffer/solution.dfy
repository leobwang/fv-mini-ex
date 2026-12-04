// M045 | Snapshot keeps its own frame | 8-12 min | dynamic frames, fresh(s.Repr), deep copy, client disjointness
// GOAL
//   Implement a fixed-length buffer of ints: a constructor (n zeros), Set(i, v), and Snapshot(), a
//   deep copy: a NEW buffer whose footprint is fresh (every object in it allocated by Snapshot),
//   so later writes to the original never reach it. Clients see only the ghost Contents (the
//   abstract state, a seq<int>) and the ghost Repr (the footprint: the buffer and every object it
//   owns); Valid() ties both to the array data. seq(n, f) is the sequence [f(0), ..., f(n-1)], so
//   seq(n, _ => 0) is n zeros.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each hole below has a SKELETON: the order in which those entries are used.

/* SKELETON · Valid is frozen; the hole is constructor (Buffer), which must establish it
  Read Valid first: the constructor and every method must leave all its conjuncts true.
  1. Allocate data with n slots that are known to be 0: give new an initializer.          R1
  2. The ghost model is n zeros, written as seq(n, _ => 0). (Before a `new;` line the
     constructor may only assign the fields of this, never read them, so data[..] is
     rejected here; or set data and Repr, write `new;`, then Contents := data[..].)       R1
  3. The footprint: Repr holds this and data. Both are new, so fresh(Repr) holds.          R2
  Checkpoints. Without the initializer in step 1: one "a postcondition could not be proved
  on this return path", on Valid's Contents == data[..]. Without step 2: the same error.
  Without step 3: three such errors (Valid's this in Repr and data in Repr, and
  fresh(Repr)).
*/

// BEGIN SPEC
class Buffer {
  var data: array<int>
  ghost var Contents: seq<int>
  ghost var Repr: set<object>

  ghost predicate Valid()
    reads this, Repr
    ensures Valid() ==> this in Repr
  {
    this in Repr && data in Repr && Contents == data[..]
  }

  constructor (n: nat)
    ensures Valid() && fresh(Repr) && Contents == seq(n, _ => 0)
// END SPEC
  {
    data := new int[n](_ => 0);
    Contents := seq(n, _ => 0);
    Repr := {this, data};
  }

/* SKELETON · Set
  1. Write v into slot i of data.
  2. The ghost update: Contents gets v at index i, as Bump's update in W1.                  W1
  Set allocates nothing and keeps Repr, so fresh(Repr - old(Repr)) holds (the difference is
  empty). The Client needs that promise to write b twice and keep s.                       R5
  Checkpoints. Without step 2, or without step 1: one "a postcondition could not be proved
  on this return path", on Valid's Contents == data[..].
*/

// BEGIN SPEC
  method Set(i: nat, v: int)
    requires Valid() && i < |Contents|
    modifies Repr
    ensures Valid() && fresh(Repr - old(Repr))
    ensures Contents == old(Contents)[i := v]
// END SPEC
  {
    data[i] := v;
    Contents := Contents[i := v];
  }

/* SKELETON · Snapshot
  Snapshot has no modifies clause: it may write only objects it allocates.
  1. Make the copy s with the constructor, as many slots as data. The constructor promises
     s.Valid() and fresh(s.Repr), so s.data is new and may be written.                     R2
     It also fixes the length: s.Contents is data.Length zeros and s.Valid() says
     s.Contents == s.data[..], so s.data.Length == data.Length and every s.data[k] with
     k < data.Length is in range. No assert needed.
  2. Copy every slot of data into s.data with ONE forall statement.                       R3, R4
  3. The ghost update on s: its Contents is this buffer's Contents.                         R3
  Checkpoints. Without step 2, or without step 3: one "a postcondition could not be proved
  on this return path", on Valid's Contents == data[..]. A shallow copy (s.data := data;
  with data added to s.Repr) or s := this: the same error, on fresh(s.Repr). Copying with a
  for loop that has no invariants: five errors. At the write in the loop: "assignment might
  update an array element not in the enclosing context's modifies clause" and "index out of
  range" (the loop forgets what s.data is, so its length too). At the return: three
  postcondition errors, on s.Valid()'s this in Repr and data in Repr, and on fresh(s.Repr).
*/

// BEGIN SPEC
  method Snapshot() returns (s: Buffer)
    requires Valid()
    ensures s.Valid() && fresh(s.Repr) && s.Contents == Contents
// END SPEC
  {
    s := new Buffer(data.Length);
    forall k | 0 <= k < data.Length { s.data[k] := data[k]; }
    s.Contents := Contents;
  }
}

// BEGIN SPEC
method Client()
{
  var b := new Buffer(3);
  b.Set(0, 5);
  var s := b.Snapshot();
  b.Set(1, 7);
  b.Set(0, 9);
  assert s.Valid() && s.Contents == [5, 0, 0];
  assert b.Valid() && b.Contents == [9, 7, 0];
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The constructor sets all three fields, ghost ones included (R1, R2). Set is a write and its
    ghost update, as Bump in W1. Snapshot makes a new buffer (R2), copies data into it (R4) and
    sets the new buffer's ghost field (R3).
H2. Snapshot: s := new Buffer(data.Length) gives a valid, all-zero s whose footprint is fresh
    (R2). Fill s.data from data with a forall statement (R4), then set s's ghost Contents (R3).
    Never let s share data: fresh(s.Repr) is what keeps the Client's s out of b's reach (R5).
H3. Constructor: data := new int[n](_ => 0); then the ghost fields, as SKELETON steps 2 and 3.
    Snapshot, after s := new Buffer(data.Length):
      forall k | 0 <= k < data.Length { s.data[k] := data[k]; }
*/
