// M155 | LSM read path: newest run wins | 12-18 min | induction lemma, index that shrinks with the sequence, while loop, early return, "none so far" invariant, lemma call, front-recursive ghost function, map comprehension, match, tombstone, LSM tree
// GOAL
//   An LSM tree (the store layout of LevelDB, RocksDB and Cassandra) never updates data in place.
//   Writes go to an in-memory table, the memtable, which is later frozen and written to disk as a
//   run; so the store is a stack of runs, runs[0] the newest (the memtable) and the last run the
//   oldest. A run maps keys to an Entry: Put(v) (the key was written with value v) or Del (a
//   tombstone: the key was deleted). Apply(m, run) lays one run over a map m: a Put sets the
//   key, a Del removes it, and keys the run lacks keep their value in m. Logical(runs), the
//   store's contents, lays the runs over map[] from the oldest to the newest, so the newest entry
//   for a key wins. Option<T> is None or Some(value). Apply and Logical are ghost: code cannot
//   call them.
//   First prove SkipMisses: if none of the newer runs runs[..i] has an entry for k, the whole
//   stack and the older runs runs[i..] agree at k (the same membership, the same value). Dafny
//   does not find this induction by itself. Then write Get(runs, k), the read path: look in the
//   runs newest first and stop at the first run that has k; a Del there means "not found", even
//   when an older run holds a value.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment: R2, R4, R5, R6 have a step (toggle it,
//   see the error it fixes); R1 and R3 need no step, so they have probes only.
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma and the method below each have a SKELETON: the order in which those entries are used.

/* SKELETON · SkipMisses
  1. Induction on i: split on i = 0 or i > 0.                                                  R2
     i = 0 needs no step: runs[0..] is runs (R1).
  2. i > 0: runs[0] has no entry for k, so Logical(runs), which unfolds to Apply over runs[0],
     agrees at k with the Logical of the stack without runs[0] (R1, R3: no step). What is left
     is the same claim for a smaller instance: one recursive call (R2). Choose its arguments so
     its two requires hold; slices of slices are known (R1), so no other step is needed.
  Checkpoints. An empty body, or the case split with no call: "a postcondition could not be
  proved on this return path", once per ensures. A call that shortens the stack but keeps i:
  "a precondition for this call could not be proved", on both requires. A call outside the
  i > 0 case: "lower bound out of range" and "value does not satisfy the subset constraints of
  'nat'". A call on the same arguments: "cannot prove termination".
*/

// BEGIN SPEC
datatype Option<T> = None | Some(value: T)
datatype Entry = Put(v: int) | Del

ghost function Apply(m: map<int, int>, run: map<int, Entry>): map<int, int>
{
  map x | x in m.Keys + run.Keys && !(x in run && run[x].Del?) ::
    if x in run then run[x].v else m[x]
}

ghost function Logical(runs: seq<map<int, Entry>>): map<int, int>
{ if |runs| == 0 then map[] else Apply(Logical(runs[1..]), runs[0]) }

lemma SkipMisses(runs: seq<map<int, Entry>>, i: nat, k: int)
  requires i <= |runs|
  requires forall j :: 0 <= j < i ==> k !in runs[j]
  ensures k in Logical(runs) <==> k in Logical(runs[i..])
  ensures k in Logical(runs) ==> Logical(runs)[k] == Logical(runs[i..])[k]
// END SPEC
{
  if i > 0 {
    SkipMisses(runs[1..], i - 1, k);
  }
}

/* SKELETON · Get
  1. Read the runs newest first: i from 0, a while loop while i < |runs|.                      R4
  2. Two invariants:
       i stays in range:                              i <= |runs|                             R4
       no run read so far has k:                      forall j :: 0 <= j < i ==> …            R4
     Both hold at i = 0 with no step.
  3. In the body: if k is in runs[i], call SkipMisses to move from the whole stack to
     runs[i..] (R5), then match runs[i][k] and return at once: Put(v) returns Some(v), Del
     returns None. A tombstone ends the read (R6). Otherwise i := i + 1. Past the call, no step
     is needed for the returned values: Logical(runs[i..]) unfolds by itself to Apply over
     runs[i] (R1), and Apply at k is known (R3).                                         R5, R6, W1
  4. After the loop no run has k: call SkipMisses once more, then return None. Logical of the
     empty suffix is map[] (R1): no step.                                                  R5, W1
  Checkpoints. Without the call inside the loop: "a postcondition could not be proved on this
  return path" at return Some(v), twice (once per ensures). Without the call after the loop:
  that error once, at the final return None, on the ensures k in Logical(runs) ==> …. Without
  the "no run read so far" invariant: "a precondition for this call could not be proved" at both
  calls. Without the bound: "index out of range" in that invariant, and the precondition error
  at the call after the loop. Treating Del as "keep looking": "this invariant could not be
  proved to be maintained by the loop", on the "no run read so far" invariant. Returning
  Some(Logical(runs)[k]): rejected before verification, "a call to a ghost function is allowed
  only in specification contexts".
*/

// BEGIN SPEC
method Get(runs: seq<map<int, Entry>>, k: int) returns (r: Option<int>)
  ensures k in Logical(runs) ==> r == Some(Logical(runs)[k])
  ensures k !in Logical(runs) ==> r == None
// END SPEC
{
  var i := 0;
  while i < |runs|
    invariant i <= |runs|
    invariant forall j :: 0 <= j < i ==> k !in runs[j]
  {
    if k in runs[i] {
      SkipMisses(runs, i, k);
      match runs[i][k]
      case Put(v) => return Some(v);
      // WHY: a tombstone is the newest word on k; reading on would bring an older value back.
      case Del => return None;
    }
    i := i + 1;
  }
  SkipMisses(runs, i, k);
  return None;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. SkipMisses: induction on i, as in R2's FirstAt; the recursive call is the induction
    hypothesis. Get: read newest first and stop at the first run that has k (W1); the lemma turns
    "no run read so far has k" into a fact about Logical(runs).
H2. SkipMisses, case i > 0: the call is on a smaller stack and a smaller i, so that runs[i..] is
    the same suffix for both. Get: besides the bound, the invariant is "k is in none of runs[..i]"
    (R4). Call SkipMisses(runs, i, k) before each return (R5); Del returns None at once (R6).
H3. if i > 0 { SkipMisses(runs[1..], i - 1, k); }
    invariant forall j :: 0 <= j < i ==> k !in runs[j]
    if k in runs[i] { SkipMisses(runs, i, k); match runs[i][k] case Put(v) => … case Del => … }
*/
