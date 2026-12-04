// H061 | Block allocator: one spec, two implementations | 45-90 min | abstract module, two refinements, method refinement, generic method, bv16 bitmap, forall statement, set cardinality, induction on a count, ghost invariant
// GOAL
//   A block allocator hands out the 16 blocks 0..15 of a small disk. AllocatorSpec is its
//   interface. Its type A (how the allocator's state is stored) is abstract. Free(a), the
//   abstraction function, is the set of free blocks, and Inv(a) is an invariant that every
//   operation requires and keeps. Init() has all 16 blocks free. Alloc(a) is a METHOD returning
//   the new state a' and a block r: r == -1 only when no block is free (and then a' == a);
//   otherwise r was free and is now taken. Release(a, i) frees block i, which must be taken.
//   FreeCount(a) is the number of free blocks, |Free(a)| (|S| is the number of elements of a
//   set S). AllocPair(a) is written ONCE, inside AllocatorSpec, from those contracts alone: when
//   at least two blocks are free (ok) it takes two different ones x and y, otherwise it changes
//   nothing. Two modules refine AllocatorSpec. Bitmap stores one bv16 (a 16-bit word; 1 << i is
//   the word with only bit i set, | is bitwise or, & bitwise and, ! bitwise not): Used(b, i), bit
//   i is 1, means block i is taken; FreeFrom(b, i) is the set of free blocks among i .. 15, and
//   CountFrom(b, i) counts them one bit at a time. FreeList stores a seq<nat>, a stack of the
//   free block numbers, and you design its Inv. Both FreeCount bodies are given: Bitmap counts
//   with CountFrom(a, 0), FreeList answers |a|, and each relies on a lemma you prove, CountSpec
//   and LengthSpec. Write every body marked TODO; add helper functions and lemmas outside the
//   frozen regions. A refining declaration repeats the parent's signature with the same
//   parameter names (out-parameters a' and r included) and cannot add a requires or a decreases.
//   Free, FreeFrom and Inv are ghost: code cannot call them. Axiom (the @Axiom attribute, which
//   accepts a lemma without proof) is banned.
// BANNED: Axiom
//
// GUIDE
//   Entries R1–R5 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration with a hole below has a SKELETON: the order in which those entries are used.

/* SKELETON · AllocPair
  AllocPair's body is verified once, here in AllocatorSpec, against the contracts of Alloc and
  FreeCount: no body of either exists at this point (R1). Bitmap and FreeList inherit it proved.
  1. Free is ghost, so the test "at least two blocks free" must be the compiled FreeCount(a) (its
     ensures says it is |Free(a)|). Fewer than two: return a unchanged with ok false.         R1
  2. Otherwise two calls var a1, r1 := Alloc(a); and then Alloc(a1). Each call gives Alloc's
     ensures about its own argument and results (R1). The first r1 is not -1: that would need
     Free(a) == {}, and |Free(a)| >= 2.                                                        R1
  3. The second r2 is not -1 only if Free(a1) == Free(a) - {r1} is nonempty, and that comes from
     its size, |Free(a)| - 1 >= 1 (R2). The milestone OneLeft states it; call OneLeft(a, r1)
     between the two Allocs. Then return a2, true, r1, r2 (an int that is not -1 is a nat
     here).                                                                                   R2
  Checkpoints. The stub: one error, "a postcondition could not be proved on this return path",
  at its return (related location: ok == (|Free(a)| >= 2)). Without the OneLeft call: one
  error, "value does not satisfy the subset constraints of 'nat'", at the last return (r2 goes
  into y: nat). Without the FreeCount test: two errors at the OneLeft call, "a precondition for
  this call could not be proved" (related location: |Free(a)| >= 2 in OneLeft's requires) and
  the subset error (r1 goes into x: nat). OneLeft with an empty body: one postcondition error
  there, at Free(a) - {x} != {}. Each of these is reported once, here, not again in Bitmap and
  FreeList.
*/

// BEGIN SPEC
abstract module AllocatorSpec {
  type A

  ghost function Free(a: A): set<nat>

  ghost predicate Inv(a: A)

  function Init(): A
    ensures Inv(Init()) && Free(Init()) == {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}

  method Alloc(a: A) returns (a': A, r: int)
    requires Inv(a)
    ensures Inv(a') && -1 <= r < 16
    ensures r == -1 ==> Free(a) == {} && a' == a
    ensures r >= 0 ==> r in Free(a) && Free(a') == Free(a) - {r}

  function Release(a: A, i: nat): A
    requires Inv(a) && i < 16 && i !in Free(a)
    ensures Inv(Release(a, i)) && Free(Release(a, i)) == Free(a) + {i}

  function FreeCount(a: A): nat
    requires Inv(a)
    ensures FreeCount(a) == |Free(a)|

  method AllocPair(a: A) returns (a': A, ok: bool, x: nat, y: nat)
    requires Inv(a)
    ensures Inv(a')
    ensures ok == (|Free(a)| >= 2)
    ensures ok ==> x != y && x in Free(a) && y in Free(a) && Free(a') == Free(a) - {x, y}
    ensures !ok ==> a' == a
// END SPEC
  {
    if FreeCount(a) < 2 {
      return a, false, 0, 0;
    }
    var a1, r1 := Alloc(a);
    OneLeft(a, r1);
    var a2, r2 := Alloc(a1);
    return a2, true, r1, r2;
  }

  // MILESTONE (optional: change or delete)
  lemma OneLeft(a: A, x: nat)
    requires x in Free(a) && |Free(a)| >= 2
    ensures Free(a) - {x} != {}
  {
    assert |Free(a) - {x}| >= 1;
  }
}

/* SKELETON · Init
  Bitmap: block i is taken exactly when bit i of the word is 1 (Used). Free, FreeFrom, CountFrom,
  Inv and FreeCount are given.
  1. A word with every block free. Nothing new to learn here.
  Checkpoint. The stub 65535 (every bit 1): one error, "a postcondition could not be proved on
  this return path", at Init's body (related location: Free(Init()) == {0, 1, …, 15}).
*/

// BEGIN SPEC
module Bitmap refines AllocatorSpec {
  type A = bv16

  predicate Used(b: bv16, i: nat)
    requires i < 16
  {
    b & (1 << i) != 0
  }

  ghost function Free(a: A): set<nat>
  {
    set i: nat | i < 16 && !Used(a, i)
  }

  ghost function FreeFrom(b: bv16, i: nat): set<nat>
  {
    set j: nat | i <= j < 16 && !Used(b, j)
  }

  function CountFrom(b: bv16, i: nat): nat
    requires i <= 16
    decreases 16 - i
  {
    if i == 16 then 0 else CountFrom(b, i + 1) + (if Used(b, i) then 0 else 1)
  }

  ghost predicate Inv(a: A)
  {
    true
  }

  function FreeCount(a: A): nat
  {
    CountSpec(a);
    CountFrom(a, 0)
  }

  function Init(): A
// END SPEC
  {
    0
  }

/* SKELETON · Alloc
  Alloc refines a bodiless method (R3): write only its body, against the inherited ensures. The
  signature is already redeclared below, out-parameter names included.
  1. Scan the blocks: for i := 0 to 16, with the invariant "every block before i is taken"
     (Used(a, j) for 0 <= j < i). After the loop every block is taken, so Free(a) == {}: the
     answer is return a, -1;.                                                                 R3
  2. At the first block with !Used(a, i): take it, a | (1 << i), and return that word with i.
     That the free set then loses exactly i is the milestone SetBitFree: call it before the
     return. Asked alone, the verifier decides the 16 bits inside the set comprehension and
     runs out of resources.                                                                   R4
  3. SetBitFree: write a lemma about ONE position j, Used(b | (1 << i), j) == (Used(b, j) ||
     j == i), with an empty body (a bit fact), and prove SetBitFree by a forall statement over
     j < 16 that calls it.                                                                     R4
  Checkpoints. The stub: one error, "a postcondition could not be proved on this return path",
  at its return (related location: r == -1 ==> Free(a) == {} && a' == a). The loop without its
  invariant: the same error at the return after the loop. Without the SetBitFree call: one
  error, "Verification out of resource (Bitmap.Alloc)". SetBitFree with an empty body, or a
  forall statement with nothing in its body: "Verification out of resource
  (Bitmap.SetBitFree)" (the empty forall also warns "Could not find a trigger").
*/

// BEGIN SPEC
  method Alloc(a: A) returns (a': A, r: int)
// END SPEC
  {
    for i := 0 to 16
      invariant forall j :: 0 <= j < i ==> Used(a, j)
    {
      if !Used(a, i) {
        SetBitFree(a, i);
        return a | (1 << i), i;
      }
    }
    return a, -1;
  }

/* SKELETON · Release
  1. Clear bit i: a & !(1 << i). That the free set gains exactly i is the milestone
     ClearBitFree, proved as SetBitFree is (R4), with the one-bit fact for a & !(1 << i): Used
     there is (Used(b, j) && j != i). Call it inside Release's body, before the word (a lemma
     call in a function body, as in M108).                                                    R4
  Checkpoints. The stub: one error, "a postcondition could not be proved on this return path",
  at Release's body (related location: Free(Release(a, i)) == Free(a) + {i}). The word without
  the ClearBitFree call: "Verification out of resource (Bitmap.Release)".
*/

// BEGIN SPEC
  function Release(a: A, i: nat): A
// END SPEC
  {
    ClearBitFree(a, i);
    a & !(1 << i)
  }

/* SKELETON · CountSpec
  FreeCount's body (given) is CountFrom(a, 0) after a call of CountSpec, so CountSpec is what
  makes the count right.
  1. The milestone CountFromSize(b, i): CountFrom(b, i) == |FreeFrom(b, i)| for every i <= 16,
     by induction on i going UP, so it needs decreases 16 - i. In its body, for i < 16, split
     FreeFrom(b, i) into block i and FreeFrom(b, i + 1) by an assert, then call it at i + 1;
     the base case i == 16 needs nothing.                                                     R5
  2. CountSpec: FreeFrom(b, 0) is Free(b) written another way, and the verifier does not see
     that alone: assert that the two sets are equal, then call CountFromSize(b, 0).          R5
  Checkpoints. The stub: one error, "a postcondition could not be proved on this return path",
  at CountSpec's body (related location: CountFrom(b, 0) == |Free(b)|); so does the call
  CountFromSize(b, 0) without the assert of step 2. CountFromSize without its split assert: one
  such error at if i < 16 { (related location: its ensures). Without decreases 16 - i:
  "cannot prove termination; try supplying a decreases clause" at the recursive call. Without
  the recursive call it still verifies: given decreases 16 - i, Dafny's automatic induction
  supplies the fact at i + 1 (drop the decreases too and the postcondition error comes back).
*/

// BEGIN SPEC
  lemma CountSpec(b: bv16)
    ensures CountFrom(b, 0) == |Free(b)|
// END SPEC
  {
    assert Free(b) == FreeFrom(b, 0);
    CountFromSize(b, 0);
  }

  // WHY: one bit at a time, then the set by a forall statement (R4). Asked directly, the set
  // equations of SetBitFree and ClearBitFree run out of resources.
  lemma UsedSet(b: bv16, i: nat, j: nat)
    requires i < 16 && j < 16
    ensures Used(b | (1 << i), j) == (Used(b, j) || j == i)
  {
  }

  lemma UsedClear(b: bv16, i: nat, j: nat)
    requires i < 16 && j < 16
    ensures Used(b & !(1 << i), j) == (Used(b, j) && j != i)
  {
  }

  // MILESTONE (optional: change or delete)
  lemma SetBitFree(b: bv16, i: nat)
    requires i < 16
    ensures Free(b | (1 << i)) == Free(b) - {i}
  {
    forall j: nat | j < 16 {
      UsedSet(b, i, j);
    }
  }

  // MILESTONE (optional: change or delete)
  lemma ClearBitFree(b: bv16, i: nat)
    requires i < 16
    ensures Free(b & !(1 << i)) == Free(b) + {i}
  {
    forall j: nat | j < 16 {
      UsedClear(b, i, j);
    }
  }

  // MILESTONE (optional: change or delete)
  lemma CountFromSize(b: bv16, i: nat)
    requires i <= 16
    ensures CountFrom(b, i) == |FreeFrom(b, i)|
    decreases 16 - i
  {
    if i < 16 {
      assert FreeFrom(b, i) == FreeFrom(b, i + 1) + (if Used(b, i) then {} else {i});
      CountFromSize(b, i + 1);
    }
  }
}

/* SKELETON · Inv
  FreeList: the state is the list of free block numbers, Free(a) the set of its elements.
  1. Inv is yours to design (as in M108). Alloc pops the first element, and what is left must
     then be Free(a) minus that element: true only if no number appears twice. And the popped
     number is Alloc's r, which must be below 16. Two conjuncts: every element is below 16, and
     no two positions hold the same number.                                                 M108
  Checkpoints, with every other body written. The stub true: three errors, "a postcondition
  could not be proved on this return path": two at Alloc's second return (related locations:
  Inv(a') && -1 <= r < 16, and Free(a') == Free(a) - {r}) and one in LengthSpec (at
  if |a| > 0 {). Only "no repeats": one error, at Alloc's second return (-1 <= r < 16). Only
  the bound: two, at Alloc's second return (Free(a') == …) and in LengthSpec.
*/

// BEGIN SPEC
module FreeList refines AllocatorSpec {
  type A = seq<nat>

  ghost function Free(a: A): set<nat>
  {
    set x | x in a
  }

  ghost predicate Inv(a: A)
// END SPEC
  {
    (forall k :: 0 <= k < |a| ==> a[k] < 16) && (forall j, k :: 0 <= j < k < |a| ==> a[j] != a[k])
  }

/* SKELETON · Init (FreeList)
  1. The list of all 16 blocks, in any order. Nothing new to learn here.
  Checkpoint. The stub []: one error, "a postcondition could not be proved on this return
  path", at Init's body (related location: Free(Init()) == {0, 1, …, 15}).
*/

// BEGIN SPEC
  function Init(): A
// END SPEC
  {
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
  }

/* SKELETON · Alloc (FreeList)
  1. Empty list: no block is free; return it with -1. Otherwise pop: the rest a[1..] and the
     first element a[0]. With your Inv the verifier finds Free(a[1..]) == Free(a) - {a[0]} by
     itself.                                                                                  R3
  Checkpoint. The stub: one error, "a postcondition could not be proved on this return path", at
  its return (related location: r == -1 ==> Free(a) == {} && a' == a).
*/

// BEGIN SPEC
  method Alloc(a: A) returns (a': A, r: int)
// END SPEC
  {
    if |a| == 0 {
      return a, -1;
    }
    return a[1..], a[0];
  }

/* SKELETON · Release (FreeList)
  1. Push i in front. i !in Free(a) (Release's requires) keeps "no repeats". Nothing new to
     learn here.
  Checkpoint. The stub a: one error, "a postcondition could not be proved on this return
  path", at Release's body (related location: Free(Release(a, i)) == Free(a) + {i}).
*/

// BEGIN SPEC
  function Release(a: A, i: nat): A
// END SPEC
  {
    [i] + a
  }

/* SKELETON · LengthSpec
  FreeCount's body (given) is |a| after a call of LengthSpec(a).
  1. |Free(a)| == |a| when no number repeats: an induction on the list (M108). For a nonempty
     list, split Free(a) into {a[0]} and Free(a[1..]) by an assert, then call LengthSpec on
     a[1..] (shorter, so no decreases is needed). Each level adds one new element (R2).       R2
  Checkpoints. The stub: one error, "a postcondition could not be proved on this return path",
  at LengthSpec's body (related location: |Free(a)| == |a|). Without the split assert, or
  without the recursive call: one such error at if |a| > 0 {.
*/

// BEGIN SPEC
  function FreeCount(a: A): nat
  {
    LengthSpec(a);
    |a|
  }

  lemma LengthSpec(a: A)
    requires Inv(a)
    ensures |Free(a)| == |a|
// END SPEC
  {
    if |a| > 0 {
      assert Free(a) == Free(a[1..]) + {a[0]};
      LengthSpec(a[1..]);
    }
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every body in Bitmap and FreeList is short; the work is in the facts about sets. Bitmap: go
    from one bit to the set of free blocks with a forall statement (R4), and prove the count
    right by an induction that splits the set one block at a time (R5). FreeList: Inv says
    "below 16, no repeats", and its size is an induction (M108). AllocPair: FreeCount first,
    then two Allocs and a size fact between them (R1, R2).
H2. The milestones: OneLeft (assert the size of Free(a) - {x}, R2); SetBitFree and ClearBitFree
    (a one-bit lemma with an empty body, then forall j: nat | j < 16 { UsedSet(b, i, j); }, R4);
    CountFromSize (decreases 16 - i, assert the split of FreeFrom(b, i), recursive call, R5).
    CountSpec: assert Free(b) == FreeFrom(b, 0), then CountFromSize(b, 0). LengthSpec: assert
    the split, then the recursive call. Bitmap Alloc scans with the invariant "all before i are
    taken".
H3. AllocPair: if FreeCount(a) < 2 { return a, false, 0, 0; }
               var a1, r1 := Alloc(a); OneLeft(a, r1); var a2, r2 := Alloc(a1);
               return a2, true, r1, r2;
    One bit:   lemma UsedSet(b: bv16, i: nat, j: nat) requires i < 16 && j < 16
                 ensures Used(b | (1 << i), j) == (Used(b, j) || j == i) { }
    CountFromSize: if i < 16 {
                     assert FreeFrom(b, i) == FreeFrom(b, i + 1) + (if Used(b, i) then {} else {i});
                     CountFromSize(b, i + 1); }
    FreeList:  Inv: (forall k :: 0 <= k < |a| ==> a[k] < 16) && (forall j, k :: 0 <= j < k < |a| ==> a[j] != a[k])
               LengthSpec: if |a| > 0 { assert Free(a) == Free(a[1..]) + {a[0]}; LengthSpec(a[1..]); }
*/
