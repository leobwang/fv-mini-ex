// M258 | Clone and delete keep refcounts exact | 15-20 min | induction on a prefix, {:induction false}, seq extensionality, forall statement, automatic induction, seq comprehension, set comprehension, datatypes, copy-on-write, reference counts, file systems
// GOAL
//   A copy-on-write file system lets files share blocks. There are NB = 16 blocks, numbered
//   0..NB-1, and a file is the sequence of the block numbers it points at (a block may appear
//   more than once). CountIn(l, b) is how many entries of l equal b, and Refs(files, b) adds
//   CountIn over all files: the number of pointers to block b. Both peel off the LAST element.
//   The state S(files, rc, free) holds the files, a reference count rc[b] per block (ints, so a
//   decrement is plain subtraction) and the set free of blocks the allocator may hand out.
//   Inv(s): rc has NB entries, every pointer is < NB, rc[b] is exactly Refs(files, b) for every
//   b < NB, and free is exactly the blocks whose count is 0.
//   seq(NB, b requires 0 <= b < NB => e) is the sequence of the NB values of e at b = 0, ...,
//   NB-1; "requires 0 <= b < NB" is a precondition on that function of b, so that s.rc[b] in e
//   is in bounds. Clone(s, i) appends a copy of file i that shares its blocks (a reflink: no
//   data is copied), adds file i's pointers to rc, and leaves free alone, since a clone
//   allocates nothing. Delete(s, i) removes file i from the list, subtracts its pointers from
//   rc, and adds the blocks whose count reaches 0 to free. Prove RemoveRefs (the pointers of
//   file i plus those of the other files are all the pointers), that Clone and Delete preserve
//   Inv, and FreeBlockUnused: under Inv no file points at a free block, so handing it out again
//   cannot corrupt a file. RemoveRefs carries {:induction false}, which turns off Dafny's
//   automatic induction: without it, Dafny would supply the induction hypothesis itself.
//
// GUIDE
//   Entries R1–R4, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const NB: nat := 16

function CountIn(l: seq<nat>, b: nat): nat
{
  if |l| == 0 then 0 else CountIn(l[..|l| - 1], b) + (if l[|l| - 1] == b then 1 else 0)
}

function Refs(files: seq<seq<nat>>, b: nat): nat
{
  if |files| == 0 then 0 else Refs(files[..|files| - 1], b) + CountIn(files[|files| - 1], b)
}

datatype S = S(files: seq<seq<nat>>, rc: seq<int>, free: set<nat>)

ghost predicate Inv(s: S)
{
  && |s.rc| == NB
  && (forall i: nat, k: nat :: i < |s.files| && k < |s.files[i]| ==> s.files[i][k] < NB)
  && (forall b: nat :: b < NB ==> s.rc[b] == Refs(s.files, b))
  && s.free == set b: nat | b < NB && s.rc[b] == 0
}

function Clone(s: S, i: nat): S
  requires |s.rc| == NB && i < |s.files|
{
  S(s.files + [s.files[i]], seq(NB, b requires 0 <= b < NB => s.rc[b] + CountIn(s.files[i], b)), s.free)
}

function Delete(s: S, i: nat): S
  requires |s.rc| == NB && i < |s.files|
{
  var rc' := seq(NB, b requires 0 <= b < NB => s.rc[b] - CountIn(s.files[i], b));
  S(s.files[..i] + s.files[i + 1..], rc', s.free + set b: nat | b < NB && rc'[b] == 0)
}
// END SPEC

/* SKELETON · RemoveRefs
  1. Induction on files from the end, as Refs peels it: let n := |files| - 1 (the last file)
     and split on where file i is, i < n or i == n.                                           R1
  2. i < n: the file removed lies inside files[..n]. Call RemoveRefs on files[..n] with the
     same i and b: the induction hypothesis. files[..n] is a slice of files, so no decreases
     clause is needed.                                                                    R1, W1
  3. Still i < n: Refs of the shortened list unfolds by itself to its last file plus Refs of
     the rest, but the verifier does not see that "the rest" is the shortened list of
     files[..n]. Assert that sequence equation: the shortened list without its last file
     equals files[..n] with file i removed.                                                   R2
  4. i == n: removing the last file leaves files[..n], and Refs(files, b) unfolds to exactly
     that list plus CountIn(files[n], b). Again the verifier needs the sequence equation as an
     assert.                                                                                  R2
  Checkpoints (try them on a copy with tools/check-file <copy>). The stub { }: "a
  postcondition could not be proved on this return path", related location the ensures.
  Without the recursive call, or without the step 3 assert: that error at the `if`. Without
  the step 4 assert: that error at the `else`. The recursive call on files[1..] (the front)
  instead of files[..n]: the hypothesis talks about a list Refs never unfolds to, and the
  error stays at the `if`. The recursive call before the `if`: "a precondition for this call
  could not be proved", related location requires i < |files| (it fails when i == n).
*/

// BEGIN SPEC
lemma {:induction false} RemoveRefs(files: seq<seq<nat>>, i: nat, b: nat)
  requires i < |files|
  ensures Refs(files[..i] + files[i + 1..], b) + CountIn(files[i], b) == Refs(files, b)
// END SPEC
{
  var n := |files| - 1;
  if i < n {
    RemoveRefs(files[..n], i, b);
    // WHY: Refs of the shortened list unfolds to its own prefix; tie that prefix to files[..n].
    assert (files[..i] + files[i + 1..])[..n - 1] == files[..n][..i] + files[..n][i + 1..];
  } else {
    assert files[..i] + files[i + 1..] == files[..n];
  }
}

/* SKELETON · CloneInv
  1. Two parts of Inv hold by themselves after a clone: every pointer is still < NB, and the
     counts: Refs(files + [f], b) unfolds once to Refs(files, b) + CountIn(f, b), which is the
     new rc[b].
  2. The free part does not. free is unchanged, so the verifier must know that no block of
     file i was free: CountIn(files[i], b) <= rc[b] for every b < NB. That is RemoveRefs at
     files, i and b (the other files' pointers are a nat). Call it for every b at once with a
     forall statement; the set equation for free then closes by itself.                   R3, W2
  Checkpoints. The stub { }: "a postcondition could not be proved on this return path" at the
  body, with the related locations the ensures and, inside Inv, the free conjunct ("this
  proposition could not be proved" on s.free == set b ...).
*/

// BEGIN SPEC
lemma CloneInv(s: S, i: nat)
  requires Inv(s) && i < |s.files|
  ensures Inv(Clone(s, i))
// END SPEC
{
  // WHY: free is unchanged, so every block of file i must already have been in use.
  forall b: nat | b < NB { RemoveRefs(s.files, i, b); }
}

/* SKELETON · DeleteInv
  1. The new count is rc[b] - CountIn(files[i], b), and Inv must hold of the shortened list
     files[..i] + files[i + 1..]. RemoveRefs at every b < NB says exactly that the shortened
     list's Refs is that difference: one forall statement. The pointer bound and the free set
     then close by themselves.                                                            R3, W2
  Checkpoints. The stub { }: "a postcondition could not be proved on this return path" at the
  body, with the related locations the ensures and, inside Inv, the counts conjunct ("this
  proposition could not be proved" on forall b: nat :: b < NB ==> s.rc[b] == Refs(s.files, b)).
*/

// BEGIN SPEC
lemma DeleteInv(s: S, i: nat)
  requires Inv(s) && i < |s.files|
  ensures Inv(Delete(s, i))
// END SPEC
{
  forall b: nat | b < NB { RemoveRefs(s.files, i, b); }
}

// Proved by Dafny's automatic induction.
lemma Counted(l: seq<nat>, k: nat)
  requires k < |l|
  ensures CountIn(l, l[k]) > 0
{
}

/* SKELETON · FreeBlockUnused
  1. b is free, so rc[b] == 0 and Refs(files, b) == 0. RemoveRefs at files, j and b splits
     that 0 into two nats, so CountIn(files[j], b) == 0.                                      R4
  2. A helper lemma, written by you above this SKELETON: an entry of a list is counted,
     k < |l| ==> CountIn(l, l[k]) > 0. Dafny's automatic induction proves it with an empty
     body (do not add {:induction false} to it). Call it at files[j] and k: if files[j][k]
     were b, the count would be both 0 and > 0.                                               R4
  Checkpoints. The stub { }: "a postcondition could not be proved on this return path", related
  location the ensures. With only one of the two lemma calls: the same error.
*/

// BEGIN SPEC
lemma FreeBlockUnused(s: S, b: nat, j: nat, k: nat)
  requires Inv(s) && b in s.free
  requires j < |s.files| && k < |s.files[j]|
  ensures s.files[j][k] != b
// END SPEC
{
  RemoveRefs(s.files, j, b);
  Counted(s.files[j], k);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. RemoveRefs is an induction on files that peels the last file, like Refs, with a case
    split on whether file i is the last one (R1, W1); slices of concatenations need asserted
    sequence equations (R2). The three other lemmas use RemoveRefs: at every block (a forall
    statement, R3) for Clone and Delete, and at one file for FreeBlockUnused, together with a
    helper that automatic induction proves (R4).
H2. RemoveRefs: n := |files| - 1; if i < n, call RemoveRefs(files[..n], i, b) and assert the
    shortened list's prefix equals files[..n]'s shortened list; else assert the shortened list
    equals files[..n]. CloneInv and DeleteInv: forall b: nat | b < NB { RemoveRefs(...); }.
    FreeBlockUnused: RemoveRefs at j, then the helper at files[j] and k.
H3. RemoveRefs, i < n:
      RemoveRefs(files[..n], i, b);
      assert (files[..i] + files[i + 1..])[..n - 1] == files[..n][..i] + files[..n][i + 1..];
    i == n:  assert files[..i] + files[i + 1..] == files[..n];
    CloneInv, DeleteInv:  forall b: nat | b < NB { RemoveRefs(s.files, i, b); }
    Helper:  lemma Counted(l: seq<nat>, k: nat) requires k < |l| ensures CountIn(l, l[k]) > 0 { }
    FreeBlockUnused:  RemoveRefs(s.files, j, b); Counted(s.files[j], k);
*/
