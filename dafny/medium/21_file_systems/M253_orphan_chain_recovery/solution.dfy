// M253 | ext4 orphan chain | 15-20 min | ghost parameter, ghost loop index, decreases, set comprehension, induction on an index, forall statement, sequence extensionality, linked list, crash recovery, file systems
// GOAL
//   ext4 deletes a file in two steps. unlink removes its last name, but the inode and its blocks
//   are freed only when the last process that has the file open closes it. An inode that is
//   unlinked and still open is an orphan. Open counts live in memory and a crash loses them, so
//   ext4 also keeps the orphans in a list on disk, and mounting after a crash walks that list and
//   frees every orphan. An inode number is an Ino (a nat). NONE = 0 ends the list (inode 0 never
//   exists). An OrphanList has head, the superblock field that names the first orphan, and next,
//   where next[i] is the link stored in orphan i's inode. Chain(o, c) says the sequence c lists
//   o's orphans in order: head is c[0] (NONE if c is empty), every orphan is a key of next and
//   is not NONE, each orphan links to the one after it, the last links to NONE, and the orphans
//   are distinct. (Distinctness follows from the other rules, since a repeat would send the list
//   round a loop that never reaches NONE; no proof here uses it.) The crash is implicit: an
//   OrphanList is what survives on disk, and recovery is a function of it.
//   (1) Write Recover: walk the links from head and return the set of the orphans, exactly the
//   elements of c. c is a ghost parameter: it describes the list to the verifier, and the code
//   may not read it. Use ONE while loop and no recursion, as mount does.
//   (2) Prove ChainUnique: two sequences that are both a chain of o are equal. So each disk state
//   has exactly one chain, and Recover's ensures, stated through the ghost c, names one set for
//   each disk.
//
// GUIDE
//   Entries R1–R6, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration with a hole below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
type Ino = nat
const NONE: Ino := 0

datatype OrphanList = OrphanList(head: Ino, next: map<Ino, Ino>)

ghost predicate Chain(o: OrphanList, c: seq<Ino>)
{
  && (if |c| == 0 then o.head == NONE else o.head == c[0])
  && (forall k: nat :: k < |c| ==> c[k] != NONE && c[k] in o.next)
  && (forall k: nat :: k + 1 < |c| ==> o.next[c[k]] == c[k + 1])
  && (|c| > 0 ==> o.next[c[|c| - 1]] == NONE)
  && (forall i: nat, j: nat :: i < j < |c| ==> c[i] != c[j])
}
// END SPEC

/* SKELETON · Recover
  1. Start with found := {} and cur := o.head. Add a ghost index k := 0, the position of cur in
     c: the code never sees c, so it cannot count positions, but the verifier can. One loop:
     while cur != NONE.                                                                       R1
  2. Three invariants:
       the index stays in range:                           k <= |c|                           R1
       cur is the orphan at position k, or NONE once all of c is read. R1 pins the pointer
       with no stop value; here the pin has two cases (k < |c|, and k == |c|)                 R1
       found holds the orphans already read: the ensures with the bound |c| replaced by k     R3
  3. A measure. From the guard cur != NONE Dafny guesses cur itself (its distance to NONE),
     but a link may lead to a larger inode number, so that guess need not go down, and nothing
     compiled bounds the walk. The orphans not read yet do:   decreases <a ghost count>       R2
  4. In the body, add cur to found, follow the link (cur := o.next[cur]), and move the ghost
     index with it (k := k + 1). The set grows by itself (R3: no assert). After the loop
     cur == NONE, so the pin gives k == |c|, and the third invariant is the ensures.     R3, R1
  Checkpoints (try each on a copy with tools/check-file <copy>). Without the bound k <= |c|:
  "index out of range" on c[j] in the found invariant, and "a postcondition could not be proved
  on this return path". Without the pin: "this invariant could not be proved to be maintained
  by the loop" on the bound and on the found invariant, "element might not be in domain" on
  o.next[cur], and the postcondition error. Without the found invariant: the postcondition
  error alone. Without the decreases line: "cannot prove termination; try supplying a decreases
  clause for the loop". Without k := k + 1: "decreases expression might not decrease". A loop
  that reads c in code, such as for i := 0 to |c| { found := found + {c[i]}; }: rejected
  before verification, "assignment to non-ghost variable is not allowed in this context,
  because the statement is in a ghost context".
*/

// BEGIN SPEC
method Recover(o: OrphanList, ghost c: seq<Ino>) returns (found: set<Ino>)
  requires Chain(o, c)
  ensures found == set k: nat | k < |c| :: c[k]
// END SPEC
{
  found := {};
  var cur := o.head;
  ghost var k: nat := 0;
  while cur != NONE
    invariant k <= |c|
    invariant cur == (if k < |c| then c[k] else NONE)
    invariant found == set j: nat | j < k :: c[j]
    decreases |c| - k  // WHY: Dafny's guess from the guard, cur, need not go down along a link
  {
    found := found + {cur};
    cur := o.next[cur];
    k := k + 1;
  }
}

lemma {:induction false} Agree(o: OrphanList, c1: seq<Ino>, c2: seq<Ino>, i: nat)
  requires Chain(o, c1) && Chain(o, c2) && i < |c1| && i < |c2|
  ensures c1[i] == c2[i]
{
  if i > 0 { Agree(o, c1, c2, i - 1); }
}

/* SKELETON · ChainUnique
  1. Write a helper lemma of your own above this SKELETON, with {:induction false}: when both c1
     and c2 are chains of o, they agree at every index i that both have. Induction on i: at
     i = 0 both are head; at i > 0, call the helper at i - 1, and the link rule at i - 1 does
     the rest.                                                                                R4
  2. In ChainUnique, call the helper at every index that both sequences have, in one forall
     statement.                                                                               R5
  3. The lengths. If c1 were shorter and not empty, its last orphan links to NONE. That orphan
     is also c2's orphan at the same index, which links to c2's next orphan, and no orphan is
     NONE. The verifier never looks at that next orphan of c2 by itself: name it with one
     assert. Then do the same with c1 and c2 swapped. An empty c1 needs nothing: head is then
     NONE, while c2[0] is head and is never NONE.                                             R6
  4. Equal lengths and agreement at every index: the verifier concludes c1 == c2 by itself.   R5
  Checkpoints (try each on a copy with tools/check-file <copy>). The empty body: "a
  postcondition could not be proved on this return path". Without the helper's recursive call:
  the same error, on the helper's ensures. Without the forall statement: "assertion might not
  hold" on both length asserts, and the postcondition error. Without the length asserts: the
  postcondition error alone.
*/

// BEGIN SPEC
lemma ChainUnique(o: OrphanList, c1: seq<Ino>, c2: seq<Ino>)
  requires Chain(o, c1) && Chain(o, c2)
  ensures c1 == c2
// END SPEC
{
  forall i: nat | i < |c1| && i < |c2| ensures c1[i] == c2[i] { Agree(o, c1, c2, i); }
  // WHY: c2[|c1|] occurs nowhere else, so "no orphan is NONE" is never applied to it
  if 0 < |c1| < |c2| { assert o.next[c1[|c1| - 1]] == c2[|c1|]; }
  if 0 < |c2| < |c1| { assert o.next[c2[|c2| - 1]] == c1[|c2|]; }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. c is ghost, so the code follows the links and a ghost index keeps its place in c (R1, as in
    W1); Dafny's guess from the guard (cur) need not go down, so the ghost list supplies the
    measure (R2). ChainUnique: agree at every index by induction (R4, R5, as in W2), then rule
    out different lengths (R6).
H2. Recover: the bound, the pin with a NONE case, the set accumulator (R3), and decreases on the
    orphans not read yet. ChainUnique: a helper Agree(o, c1, c2, i) by induction on i, called in
    a forall statement; for the lengths, assert the link out of the shorter chain's last orphan,
    read in the longer chain.
H3. invariant k <= |c|  invariant cur == (if k < |c| then c[k] else NONE)
    invariant found == set j: nat | j < k :: c[j]  decreases |c| - k
    lemma {:induction false} Agree(o: OrphanList, c1: seq<Ino>, c2: seq<Ino>, i: nat)
      requires Chain(o, c1) && Chain(o, c2) && i < |c1| && i < |c2|  ensures c1[i] == c2[i]
      { if i > 0 { Agree(o, c1, c2, i - 1); } }
    if 0 < |c1| < |c2| { assert o.next[c1[|c1| - 1]] == c2[|c1|]; }  (and with c1, c2 swapped)
*/
