// M167 | Snapshot read visibility | 5-10 min | datatypes, Option, destructor guard, backward while loop, early return, exists witness, MVCC, snapshot isolation
// GOAL
//   Multi-version concurrency control keeps every value a key ever had: its VERSION CHAIN
//   c: seq<Version>, oldest first. Version(val, cts) is the value val (an int) with its commit
//   timestamp cts: Option<nat>, where Option<T> is None or Some(v) (read .v only where .Some?
//   is known). cts is Some(n) once the writing transaction committed at time n, and None while
//   that writer has not committed. ChainOK(c): along the chain the committed versions have
//   strictly increasing timestamps. ChainOK lets None versions sit anywhere, which is a
//   generalization: in a real chain only the newest version can be uncommitted, and the read
//   below is correct even without that restriction. Under SNAPSHOT ISOLATION a
//   transaction that started at time start: nat reads the latest version committed before it
//   started: Visible(c, start, i) says c[i] committed at a time < start. Visible and ChainOK
//   are ghost predicates (specification only): code cannot call Visible, so ReadAt writes the
//   visibility test out itself. Write ReadAt(c, start): found says some version is visible,
//   and then v is the value of the visible version with the largest commit timestamp.
//   An uncommitted version is never visible, not even to its own writer (reading one's own write
//   is out of scope). Scan the chain once, from the newest end.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · ReadAt
  1. Scan from the newest end: i starts at |c|, the loop runs while i > 0, and the body
     decreases i FIRST, so in the rest of the body c[i] is the version being looked at.       R2
  2. Two invariants:
       the bound, so that j in Visible(c, start, j) below is a nat:  0 <= i <= |c|            R2
       the versions already scanned, the suffix from i, are all invisible:
                                                forall j :: i <= j < |c| ==> …                R3
  3. In the body: if c[i] is visible, return true and its value at once. Visible is ghost, so
     write the test out: c[i].cts.Some? first, then .v (R1). Before the return, assert
     Visible(c, start, i). The written-out test is the same fact, but only the term
     Visible(c, start, i) is a witness for the exists in the first ensures.               R1, R4
  4. After the loop: return false (and any v). There i <= 0, so the suffix is the whole
     chain.                                                                                   R3
  5. Nothing else. "The last visible position has the largest timestamp" follows from
     ChainOK by itself, with no step.                                                     R5, W1
  Checkpoints. Without the R3 invariant: "a postcondition could not be proved on this return
  path" twice: at `return true, …` (related location: the found ==> exists ensures) and at
  `return false, …` (related location: the found <==> exists ensures). Without the bound
  invariant: "value does not satisfy the subset constraints of 'nat'" at Visible(c, start, j)
  in the R3 invariant (j is a nat parameter, and i <= j says nothing while i may be negative;
  that is the bound's only job here: the exit needs just i <= 0, which the guard gives).
  Without the Some? guard: "destructor 'v' can only be applied to datatype values constructed
  by 'Some'" at c[i].cts.v. Without the assert of step 3: the postcondition error at
  `return true, …` (related location: the found <==> exists ensures). Testing <= start instead
  of < start: "assertion might not hold" at that assert (related location: the < in Visible's
  body); with the assert deleted too, the postcondition error at `return true, …` twice, once
  for each ensures. Testing with if Visible(c, start, i): "return statement is not allowed in
  this context (because it is guarded by a specification-only expression)", then the same
  complaint about the two assigned out-parameters: resolution errors, before any verification.
  Assigning found, v without `return`: "this invariant could not be proved to be maintained by
  the loop" on the R3 invariant (the loop goes on past the visible version).
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
datatype Option<T> = None | Some(v: T)

datatype Version = Version(val: int, cts: Option<nat>)

ghost predicate ChainOK(c: seq<Version>) {
  forall i, j :: 0 <= i < j < |c| && c[i].cts.Some? && c[j].cts.Some? ==> c[i].cts.v < c[j].cts.v
}

ghost predicate Visible(c: seq<Version>, start: nat, i: nat)
  requires i < |c|
{
  c[i].cts.Some? && c[i].cts.v < start
}

method ReadAt(c: seq<Version>, start: nat) returns (found: bool, v: int)
  requires ChainOK(c)
  ensures found <==> exists i :: 0 <= i < |c| && Visible(c, start, i)
  ensures found ==> exists i :: 0 <= i < |c| && Visible(c, start, i) && c[i].val == v
                     && forall j :: 0 <= j < |c| && Visible(c, start, j) ==> c[j].cts.v <= c[i].cts.v
// END SPEC
{
  var i := |c|;
  while i > 0
    // WHY: without 0 <= i, `i <= j` does not make j a nat, and Visible's j is a nat parameter.
    invariant 0 <= i <= |c|
    invariant forall j :: i <= j < |c| ==> !Visible(c, start, j)
  {
    i := i - 1;
    // WHY: .v exists only on Some, so the guard comes first (Visible is ghost: code cannot call it).
    if c[i].cts.Some? && c[i].cts.v < start {
      // WHY: the same fact as the test, but this term is the witness the first ensures's exists needs.
      assert Visible(c, start, i);
      return true, c[i].val;
    }
  }
  return false, 0;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Scan backward from the newest version (R2) and stop at the first visible one with an early
    return (R4). The invariant says what the skipped versions were (R3); ChainOK turns "last
    visible position" into "largest visible timestamp" by itself (R5).
H2. Two invariants: the bound on i (R2), and "no version in the scanned suffix c[i..] is
    visible" (R3). In the body: decrease i, then test c[i].cts.Some? && c[i].cts.v < start (R1)
    and return (W1). Visible(c, start, i) is not a term of that test, so assert it before the
    return: it is the witness the exists needs (R4).
H3. invariant 0 <= i <= |c|
    invariant forall j :: i <= j < |c| ==> !Visible(c, start, j)
    body: i := i - 1;
          if c[i].cts.Some? && c[i].cts.v < start {
            assert Visible(c, start, i);
            return true, c[i].val;
          }
*/
