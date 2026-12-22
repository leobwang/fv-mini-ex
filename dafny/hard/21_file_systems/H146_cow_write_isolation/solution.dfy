// H146 | Copy-on-write write isolation | 1-1.5 h | lemma, helper lemmas, milestones, induction on a prefix, {:induction false}, sequence update, choosing a lemma argument, forall statement, seq comprehension, set comprehension, datatypes, copy-on-write, reference counts, aliasing, refinement, file systems [R57]
// GOAL
//   A reflink copy (cp --reflink, also called a clone) makes a new file that points at the same
//   disk blocks as the old one instead of copying them. Files then share blocks, so a write to a
//   shared block must not show up in the other files. There are NB = 16 blocks, numbered
//   0..NB-1, and a file is the sequence of the block numbers it points at (a block may appear in
//   several files, and several times in one file). CountIn(l, b) is how many entries of l equal
//   b, and Refs(files, b) adds CountIn over all files: the number of pointers to block b. Both
//   peel off the LAST element. The state S(files, rc, free, data) holds the files, a reference
//   count rc[b] per block (ints), the set free of blocks the allocator may hand out, and
//   data[b], the contents of block b (one int per block). Inv(s): rc and data have NB entries,
//   every pointer is < NB, rc[b] is exactly Refs(files, b) for every b < NB, and free is exactly
//   the blocks whose count is 0. Content(s, f) is what a reader of file f sees: the sequence of
//   data[files[f][k]] for k = 0, ..., |files[f]| - 1 (seq(n, k => e) is the sequence of the n
//   values of e at k = 0, ..., n - 1), and View(s) lists Content(s, f) for every file f.
//   Clone(s, i) is the reflink copy of file i: it appends a file that points at file i's blocks,
//   adds file i's pointers to rc, and leaves free and data alone (nothing is allocated or
//   copied). Redirect(files, f, k, x) is files with entry k of file f changed to x.
//   Write(s, f, k, v, nb) writes the value v at position k of file f, whose block is b. If b is
//   shared (rc[b] > 1) it copies on write: v goes into the free block nb (a parameter, since a
//   compiled function cannot pick a block for itself), entry k of file f is redirected to nb,
//   rc[b] drops by 1, rc[nb] becomes 1, and nb leaves free. Otherwise it overwrites b in place,
//   as XFS with reflinks (and Btrfs for nodatacow files) does for a block no other file shares.
//   Prove WriteInv (Write keeps Inv), WriteContent (file f now reads v at position k and is
//   otherwise unchanged), WriteIsolation (every other file reads exactly as before),
//   WriteRefines (View after Write is View before with only entry k of file f set to v) and
//   CloneRefines (Clone keeps Inv, and View after Clone is View before with a copy of file i's
//   contents appended). Together the two Refines lemmas say that the shared state, seen through
//   View, behaves like eager copying, where every file holds its own copy of its blocks. The
//   three counting milestones carry {:induction false}, which turns off Dafny's automatic
//   induction: the induction hypothesis is known only where you call the lemma on a smaller
//   argument (automatic induction would not find CountUpdate or RefsUpdate anyway; it would find
//   FileRefs, and the attribute makes you write that one yourself).
//
// GUIDE
//   Entries R1–R4, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   WriteInv, WriteContent, WriteIsolation, WriteRefines, CloneRefines and each MILESTONE have a
//   SKELETON: the order in which those entries are used.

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

datatype S = S(files: seq<seq<nat>>, rc: seq<int>, free: set<nat>, data: seq<int>)

ghost predicate Inv(s: S)
{
  && |s.rc| == NB && |s.data| == NB
  && (forall i: nat, k: nat :: i < |s.files| && k < |s.files[i]| ==> s.files[i][k] < NB)
  && (forall b: nat :: b < NB ==> s.rc[b] == Refs(s.files, b))
  && s.free == set b: nat | b < NB && s.rc[b] == 0
}

// What a reader of file f sees.
function Content(s: S, f: nat): seq<int>
  requires |s.data| == NB && f < |s.files|
  requires forall k: nat :: k < |s.files[f]| ==> s.files[f][k] < NB
{
  seq(|s.files[f]|, k requires 0 <= k < |s.files[f]| => s.data[s.files[f][k]])
}

// Every file's contents: the abstract state.
ghost function View(s: S): seq<seq<int>>
  requires |s.data| == NB
  requires forall i: nat, k: nat :: i < |s.files| && k < |s.files[i]| ==> s.files[i][k] < NB
{
  seq(|s.files|, f requires 0 <= f < |s.files| => Content(s, f))
}

// files with entry k of file f pointing at block x instead.
function Redirect(files: seq<seq<nat>>, f: nat, k: nat, x: nat): seq<seq<nat>>
  requires f < |files| && k < |files[f]|
{
  var l: seq<nat> := files[f][k := x];
  files[f := l]
}

function Write(s: S, f: nat, k: nat, v: int, nb: nat): S
  requires Inv(s) && f < |s.files| && k < |s.files[f]|
  requires s.rc[s.files[f][k]] > 1 ==> nb in s.free
{
  var b := s.files[f][k];
  if s.rc[b] > 1 then
    S(Redirect(s.files, f, k, nb), s.rc[b := s.rc[b] - 1][nb := 1], s.free - {nb}, s.data[nb := v])
  else
    s.(data := s.data[b := v])
}

function Clone(s: S, i: nat): S
  requires |s.rc| == NB && i < |s.files|
{
  S(s.files + [s.files[i]], seq(NB, b requires 0 <= b < NB => s.rc[b] + CountIn(s.files[i], b)), s.free, s.data)
}
// END SPEC

// MILESTONE (optional: change or delete)
/* SKELETON · CountUpdate (milestone)
  Replacing entry k of l by x loses one b if l[k] was b, and gains one if x is b. Both sides
  are sums, so no nat is ever subtracted.
  1. Induction from the end, as CountIn peels: let n := |l| - 1 (the last entry) and split on
     where entry k is, k < n or k == n.                                                      R1
  2. k < n: the replacement happens inside l[..n]. Call CountUpdate on l[..n] with the same
     k, x and b: the induction hypothesis. That the prefix of l[k := x] is l[..n][k := x] is
     known with no step.                                                                     R1
  3. k == n: no step. CountIn's own unfolding of l[k := x] gives the claim.
  Checkpoints (try them on a copy with tools/check-file <copy>). The empty body: "a
  postcondition could not be proved on this return path", related location the ensures. The
  split without the recursive call: that error at the `if`. The recursive call before the
  `if`: "a precondition for this call could not be proved", related location requires
  k < |l| (it fails when k == n).
*/
lemma {:induction false} CountUpdate(l: seq<nat>, k: nat, x: nat, b: nat)
  requires k < |l|
  ensures CountIn(l[k := x], b) + (if l[k] == b then 1 else 0)
       == CountIn(l, b) + (if x == b then 1 else 0)
{
  var n := |l| - 1;
  if k < n {
    CountUpdate(l[..n], k, x, b);
  }
}

// MILESTONE (optional: change or delete)
/* SKELETON · RefsUpdate (milestone)
  The same change, counted over all files: redirecting one pointer moves Refs exactly as it
  moves CountIn of the file that holds it.
  1. Induction from the end, as Refs peels: let n := |files| - 1 (the last file) and split on
     where file f is, f < n or f == n.                                                       W1
  2. f < n: the redirect happens inside files[..n]. Call RefsUpdate on files[..n]: the
     induction hypothesis. That the prefix of Redirect(files, f, k, x) is
     Redirect(files[..n], f, k, x) is known with no step.                                R1, W1
  3. f == n: Refs unfolds to the untouched files[..n] plus CountIn of the changed last file.
     CountUpdate on that file gives its change.                                              W1
  Checkpoints. The empty body: "a postcondition could not be proved on this return path",
  related location the ensures. Without the recursive call: that error at the `if`. Without
  the CountUpdate call: that error at the `else`.
*/
lemma {:induction false} RefsUpdate(files: seq<seq<nat>>, f: nat, k: nat, x: nat, b: nat)
  requires f < |files| && k < |files[f]|
  ensures Refs(Redirect(files, f, k, x), b) + (if files[f][k] == b then 1 else 0)
       == Refs(files, b) + (if x == b then 1 else 0)
{
  var n := |files| - 1;
  if f < n {
    RefsUpdate(files[..n], f, k, x, b);
  } else {
    CountUpdate(files[f], k, x, b);
  }
}

// MILESTONE (optional: change or delete)
/* SKELETON · Unreferenced (milestone)
  A block with no pointers is pointed at by no entry. This is why a free block can be handed
  out: writing into it changes no file.
  1. One RefsUpdate call at (g, j), with a replacement block that YOU choose: if files[g][j]
     were b, redirecting it to any block other than b would lower a count of 0 by one, and a
     nat cannot go below 0. The verifier never chooses the block for you.                    R2
  Checkpoints. The empty body: "a postcondition could not be proved on this return path",
  related location the ensures. The call with b itself as the replacement: the same error
  (one b removed, one b added, nothing learned).
*/
lemma Unreferenced(files: seq<seq<nat>>, b: nat, g: nat, j: nat)
  requires Refs(files, b) == 0
  requires g < |files| && j < |files[g]|
  ensures files[g][j] != b
{
  // WHY: if files[g][j] were b, redirecting it elsewhere would push a count of 0 below 0.
  RefsUpdate(files, g, j, b + 1, b);
}

// MILESTONE (optional: change or delete)
/* SKELETON · SoleReference (milestone)
  A block with at most one pointer, held at (f, k), is pointed at by no other position. This
  is why writing in place is safe when rc is 1.
  1. Redirect (f, k) away from b, as in Unreferenced: one RefsUpdate call. In the redirected
     files b has no pointers left.                                                       R2, W2
  2. Unreferenced on the REDIRECTED files at (g, j). Position (g, j) differs from (f, k), so
     its entry is the same there as in files: known with no step.                            W2
  Checkpoints. Without step 1: "a precondition for this call could not be proved", related
  location requires Refs(files, b) == 0. Without step 2: "a postcondition could not be proved
  on this return path", related location the ensures. Step 2 on files instead of the
  redirected files: the precondition error again.
*/
lemma SoleReference(files: seq<seq<nat>>, b: nat, f: nat, k: nat, g: nat, j: nat)
  requires Refs(files, b) <= 1
  requires f < |files| && k < |files[f]| && files[f][k] == b
  requires g < |files| && j < |files[g]| && (g, j) != (f, k)
  ensures files[g][j] != b
{
  RefsUpdate(files, f, k, b + 1, b);
  Unreferenced(Redirect(files, f, k, b + 1), b, g, j);
}

/* SKELETON · WriteInv
  1. A write in place changes only data, so Inv holds by itself there. A copy changes the
     counts: the new rc[x] must be Refs(Redirect(files, f, k, nb), x), for every block
     x < NB. That is RefsUpdate at every block: one forall statement. Its requires hold on
     both paths, so it needs no `if`. The rest (b differs from nb, rc[nb] was 0, the new free
     set) then closes by itself.                                                             R3
  Checkpoints. The stub { }: "a postcondition could not be proved on this return path", with
  the related locations the ensures and, inside Inv, the counts conjunct ("this proposition
  could not be proved" on forall b: nat :: b < NB ==> s.rc[b] == Refs(s.files, b)).
*/

// BEGIN SPEC
lemma WriteInv(s: S, f: nat, k: nat, v: int, nb: nat)
  requires Inv(s) && f < |s.files| && k < |s.files[f]|
  requires s.rc[s.files[f][k]] > 1 ==> nb in s.free
  ensures Inv(Write(s, f, k, v, nb))
// END SPEC
{
  forall x: nat | x < NB { RefsUpdate(s.files, f, k, nb, x); }
}

/* SKELETON · WriteContent
  1. Split the proof as Write splits, on whether block b = files[f][k] is shared: the facts
     each branch needs hold only on that branch.                                             R4
  2. Copy (rc[b] > 1): entry k now points at nb, which holds v. Every entry of file f must
     differ from nb, or it would read v too. nb is free, so it has no pointers: Unreferenced at
     every position of file f, in one forall statement.                                      R3
  3. In place (otherwise): b itself now holds v. Every OTHER entry of file f must differ from
     b. Here rc[b] <= 1, so SoleReference at every position j != k of file f, in one forall
     statement whose range excludes k.                                                   R3, R4
  The sequence equation then closes by itself, element by element (R3).
  Checkpoints. The stub { }: "a postcondition could not be proved on this return path",
  related location the ensures. Without the step 2 forall: that error at the `if`. Without
  the step 3 forall: that error at the `else`. Step 3's forall without `j != k` in its range:
  "a precondition for this call could not be proved", related location requires
  ... (g, j) != (f, k). SoleReference in the copy branch instead of Unreferenced: that
  precondition error on requires Refs(files, b) <= 1, and the postcondition error at the `if`.
*/

// BEGIN SPEC
lemma WriteContent(s: S, f: nat, k: nat, v: int, nb: nat)
  requires Inv(s) && f < |s.files| && k < |s.files[f]|
  requires s.rc[s.files[f][k]] > 1 ==> nb in s.free
  ensures Content(Write(s, f, k, v, nb), f) == Content(s, f)[k := v]
// END SPEC
{
  var b := s.files[f][k];
  if s.rc[b] > 1 {
    forall j: nat | j < |s.files[f]| { Unreferenced(s.files, nb, f, j); }
  } else {
    forall j: nat | j < |s.files[f]| && j != k { SoleReference(s.files, b, f, k, f, j); }
  }
}

/* SKELETON · WriteIsolation
  The same two branches as WriteContent, over the entries of every OTHER file g != f.        R4
  1. Copy: no entry of any file points at nb (Unreferenced, in one forall statement over the
     file g and the position j).                                                             R3
  2. In place: no entry of another file points at b (SoleReference, in one forall statement
     over g != f and j).                                                                 R3, R4
  The equation for every g then closes by itself.
  Checkpoints. The stub { }: "a postcondition could not be proved on this return path",
  related location the ensures. Without the step 1 forall: that error at the `if`. Without
  the step 2 forall: that error at the `else`.
*/

// BEGIN SPEC
lemma WriteIsolation(s: S, f: nat, k: nat, v: int, nb: nat)
  requires Inv(s) && f < |s.files| && k < |s.files[f]|
  requires s.rc[s.files[f][k]] > 1 ==> nb in s.free
  ensures forall g: nat :: g < |s.files| && g != f ==> Content(Write(s, f, k, v, nb), g) == Content(s, g)
// END SPEC
{
  var b := s.files[f][k];
  if s.rc[b] > 1 {
    forall g: nat, j: nat | g < |s.files| && j < |s.files[g]| { Unreferenced(s.files, nb, g, j); }
  } else {
    forall g: nat, j: nat | g < |s.files| && g != f && j < |s.files[g]| {
      SoleReference(s.files, b, f, k, g, j);
    }
  }
}

/* SKELETON · WriteRefines
  1. WriteContent and WriteIsolation describe every file of the new View: call both. The
     equation between the two Views then closes by itself, file by file (R3).                R3
  Checkpoints. The stub { }, or only one of the two calls: "a postcondition could not be
  proved on this return path", related location the ensures.
*/

// BEGIN SPEC
lemma WriteRefines(s: S, f: nat, k: nat, v: int, nb: nat)
  requires Inv(s) && f < |s.files| && k < |s.files[f]|
  requires s.rc[s.files[f][k]] > 1 ==> nb in s.free
  ensures View(Write(s, f, k, v, nb)) == View(s)[f := View(s)[f][k := v]]
// END SPEC
{
  WriteContent(s, f, k, v, nb);
  WriteIsolation(s, f, k, v, nb);
}

// MILESTONE (optional: change or delete)
/* SKELETON · FileRefs (milestone)
  One file's pointers to b are among all the pointers to b.
  1. Induction from the end, as Refs peels: let n := |files| - 1 (the last file) and split on
     where file i is, i < n or i == n.                                                       W1
  2. i < n: file i lies inside files[..n]. Call FileRefs on files[..n]: the induction
     hypothesis. Refs(files, b) is Refs(files[..n], b) plus a nat, and that files[..n][i] is
     files[i] is known with no step.                                                     R1, W1
  3. i == n: no step. Refs's own unfolding is Refs(files[..n], b) + CountIn(files[n], b).
  Checkpoints. The empty body: "a postcondition could not be proved on this return path",
  related location the ensures. The split without the recursive call: that error at the `if`.
*/
lemma {:induction false} FileRefs(files: seq<seq<nat>>, i: nat, b: nat)
  requires i < |files|
  ensures CountIn(files[i], b) <= Refs(files, b)
{
  var n := |files| - 1;
  if i < n {
    FileRefs(files[..n], i, b);
  }
}

/* SKELETON · CloneRefines
  1. Most of it closes by itself. The View half: Clone changes no block and appends a file
     with file i's pointers. The counts: Refs(files + [files[i]], b) unfolds once to
     Refs(files, b) + CountIn(files[i], b), which is the new rc[b]. The pointer bound too.
  2. The free part does not. free is unchanged, so no block of file i may have count 0:
     CountIn(files[i], x) <= rc[x] for every block x < NB. That is FileRefs at every block:
     one forall statement. The set equation for free then closes by itself.                  R3
  Checkpoints. The stub { }: "a postcondition could not be proved on this return path", with
  the related locations the ensures and, inside Inv, the free conjunct ("this proposition
  could not be proved" on s.free == set b: nat | b < NB && s.rc[b] == 0).
*/

// BEGIN SPEC
lemma CloneRefines(s: S, i: nat)
  requires Inv(s) && i < |s.files|
  ensures Inv(Clone(s, i)) && View(Clone(s, i)) == View(s) + [View(s)[i]]
// END SPEC
{
  forall x: nat | x < NB { FileRefs(s.files, i, x); }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Everything rests on one counting fact: redirecting one pointer changes Refs by "minus the
    old block, plus the new one" (CountUpdate, then RefsUpdate: induction on a prefix, R1,
    W1). Called at a block of your choice it answers both aliasing questions (R2, W2): a free
    block has no pointer (Unreferenced) and a block with rc 1 has no second pointer
    (SoleReference). The four Write lemmas split as Write splits (R4) and call those lemmas
    at every block or position with a forall statement (R3). CloneRefines needs one more
    count, one file's pointers among all of them (FileRefs, the same induction as W1), at
    every block (R3).
H2. CountUpdate: n := |l| - 1; if k < n, call CountUpdate(l[..n], k, x, b). RefsUpdate: the
    same split on f, with CountUpdate(files[f], k, x, b) in the last-file case. Unreferenced:
    RefsUpdate at (g, j) with a replacement other than b. SoleReference: RefsUpdate at (f, k)
    the same way, then Unreferenced on Redirect(files, f, k, …). WriteInv: one forall over
    x < NB calling RefsUpdate(s.files, f, k, nb, x). WriteContent, WriteIsolation:
    if s.rc[b] > 1, forall statements calling Unreferenced(s.files, nb, …); else forall
    statements calling SoleReference(s.files, b, f, k, …). WriteRefines: two calls.
    FileRefs: n := |files| - 1; if i < n, call FileRefs(files[..n], i, b). CloneRefines: one
    forall over x < NB calling FileRefs(s.files, i, x).
H3. Unreferenced:   RefsUpdate(files, g, j, b + 1, b);
    SoleReference:  RefsUpdate(files, f, k, b + 1, b);
                    Unreferenced(Redirect(files, f, k, b + 1), b, g, j);
    WriteInv:       forall x: nat | x < NB { RefsUpdate(s.files, f, k, nb, x); }
    WriteContent:   var b := s.files[f][k];
                    if s.rc[b] > 1 {
                      forall j: nat | j < |s.files[f]| { Unreferenced(s.files, nb, f, j); }
                    } else {
                      forall j: nat | j < |s.files[f]| && j != k { SoleReference(s.files, b, f, k, f, j); }
                    }
    WriteIsolation: the same, with forall g: nat, j: nat | g < |s.files| && j < |s.files[g]|
                    (and g != f in the else branch).
    CloneRefines:   forall x: nat | x < NB { FileRefs(s.files, i, x); }
*/
