// H144 | Directory rename keeps the tree acyclic | 70-110 min | while loop, ghost ranking measure, decreases, exists witness, such-that, forall statement, induction lemma, seq append, map comprehension, isolate_assertions, milestones, datatypes, file systems
// GOAL
//   A file system is an inode table fs: FS, a map from inode numbers (Ino, a nat) to inodes. A
//   directory Dir(entries, parent) maps names (Name, a string) to inode numbers and records the
//   directory that holds it (its ".."); File(size) is a regular file. ROOT = 0 is the root.
//   Lookup(fs, d, n) is Some(c) when d is a directory in fs whose entry n names c, else None.
//   Walk(fs, cur, p) follows the names of the path p (a seq<Name>) from cur, one Lookup each,
//   front to back. Ranked(fs, depth): the map depth gives every inode a depth that grows
//   strictly along every entry. TreeWF(fs) says the directories form a tree: the root is a
//   directory that is its own parent; every entry names an inode in fs that is not the root; a
//   child directory's parent field is the directory holding the entry; every other directory's
//   parent is a directory with an entry naming it; no directory names one child directory under
//   two names (with the parent clause: no hard links to directories); and some depth map ranks
//   fs, so no directory is inside itself. AncestorOrSelf(fs, c, x): some path walks from c to
//   x, so x is c or lies in c's subtree.
//   rename(2) of a directory, reduced to the move itself: Move(fs, sd, sn, dd, dn) takes the
//   directory c that entry sn of directory sd names, removes that entry, adds the entry dn -> c
//   to directory dd, and sets c's parent to dd (sd == dd is allowed; dn is a new name in dd).
//   Moving c into its own subtree would cut it off in a cycle, so Linux refuses with EINVAL.
//   Write Rename: it returns EINVAL exactly when dd is c or lies inside c, and otherwise
//   Ok(Move(...)), which is again a tree. Like the kernel, it decides by climbing the parent
//   fields from dd towards the root, in ONE while loop with no recursion. Walk, Ranked, TreeWF
//   and AncestorOrSelf are ghost: specs, invariants, asserts and lemmas may use them, code may
//   not. Rename carries {:isolate_assertions}: each of its goals is checked as its own proof,
//   so an error points at the goal that failed. The MILESTONEs are optional lemmas: change them
//   or delete them. WalkSnoc and NoWalkEndsAtRoot carry {:induction false}, so the recursive
//   call you write is the induction (without it Dafny proves NoWalkEndsAtRoot by itself).
//   MoveKeepsTree needs its {:isolate_assertions}: checked as one proof, the lemma runs out of
//   resources.
//
// GUIDE
//   Entries R1–R9, W1–W3: one per construct, each an experiment (toggle its step, see the error
//   it fixes; R6 and R7 have no step, only probes: uncomment one, see what the verifier knows).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Rename and each MILESTONE below have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
type Ino = nat
type Name = string
const ROOT: Ino := 0

datatype Option<T> = None | Some(v: T)
datatype Result<T> = EINVAL | Ok(value: T)
datatype Inode = Dir(entries: map<Name, Ino>, parent: Ino) | File(size: nat)
type FS = map<Ino, Inode>

function Lookup(fs: FS, d: Ino, n: Name): Option<Ino>
{
  if d in fs && fs[d].Dir? && n in fs[d].entries then Some(fs[d].entries[n]) else None
}

ghost function Walk(fs: FS, cur: Ino, p: seq<Name>): Option<Ino>
  decreases |p|
{
  if |p| == 0 then Some(cur)
  else match Lookup(fs, cur, p[0])
    case None => None
    case Some(c) => Walk(fs, c, p[1..])
}

// depth covers every inode, and grows strictly from a directory to each inode it names.
ghost predicate Ranked(fs: FS, depth: map<Ino, nat>)
{
  && (forall i: Ino :: i in fs ==> i in depth)
  && (forall d: Ino, n: Name :: d in fs && fs[d].Dir? && n in fs[d].entries && fs[d].entries[n] in fs
        ==> depth[d] < depth[fs[d].entries[n]])
}

ghost predicate TreeWF(fs: FS)
{
  && ROOT in fs && fs[ROOT].Dir? && fs[ROOT].parent == ROOT
  && (forall d: Ino, n: Name :: d in fs && fs[d].Dir? && n in fs[d].entries ==>
        fs[d].entries[n] in fs && fs[d].entries[n] != ROOT)
  && (forall d: Ino, n: Name :: d in fs && fs[d].Dir? && n in fs[d].entries
        && fs[fs[d].entries[n]].Dir?
        ==> fs[fs[d].entries[n]].parent == d)
  && (forall x: Ino :: x in fs && fs[x].Dir? && x != ROOT ==>
        && fs[x].parent in fs && fs[fs[x].parent].Dir?
        && exists n: Name :: n in fs[fs[x].parent].entries && fs[fs[x].parent].entries[n] == x)
  && (forall d: Ino, n1: Name, n2: Name ::
        d in fs && fs[d].Dir? && n1 in fs[d].entries && n2 in fs[d].entries
        && fs[d].entries[n1] == fs[d].entries[n2] && fs[fs[d].entries[n1]].Dir?
        ==> n1 == n2)
  && (exists depth: map<Ino, nat> :: Ranked(fs, depth))
}

// x is c, or lies somewhere below c.
ghost predicate AncestorOrSelf(fs: FS, c: Ino, x: Ino)
{
  exists p: seq<Name> :: Walk(fs, c, p) == Some(x)
}

function Move(fs: FS, sd: Ino, sn: Name, dd: Ino, dn: Name): FS
  requires sd in fs && fs[sd].Dir? && sn in fs[sd].entries
  requires fs[sd].entries[sn] in fs && fs[fs[sd].entries[sn]].Dir?
  requires dd in fs && fs[dd].Dir? && dn !in fs[dd].entries
{
  var c := fs[sd].entries[sn];
  var fs1 := fs[sd := Dir(fs[sd].entries - {sn}, fs[sd].parent)];
  var fs2 := fs1[dd := Dir(fs1[dd].entries[dn := c], fs1[dd].parent)];
  fs2[c := Dir(fs2[c].entries, dd)]
}
// END SPEC

// MILESTONE (optional: change or delete)
// One more name at the END of a path: Walk of p + [n] is Walk of p, then one Lookup of n.
/* SKELETON · WalkSnoc (milestone)
  Walk peels names off the FRONT of the path, so a fact about the BACK needs an induction on p
  (the recursive call is on the rest p[1..]; decreases |p| is already in the header, because
  the call changes cur, which comes before p among the parameters).
  1. If p is not empty: the slice identity for (p + [n])[1..], so that Walk of p + [n] can
     unfold one name and be compared with the rest.                                         R1
  2. Still in that branch, match on Lookup(fs, cur, p[0]): on None both sides are None with no
     step; on Some(c), the recursive call on c and p[1..].                                    R1
  3. If p is empty there is nothing to do: p + [n] is [n].
  Checkpoints. The empty body: "a postcondition could not be proved on this return path" at
  the opening brace, related location the ensures. Without the slice identity: the same error
  at the `case Some(c) =>` line. With `case Some(c) =>` left empty (no recursive call): the
  same error at that line.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/
lemma {:induction false} WalkSnoc(fs: FS, cur: Ino, p: seq<Name>, n: Name)
  ensures Walk(fs, cur, p + [n]) == match Walk(fs, cur, p) case None => None case Some(y) => Lookup(fs, y, n)
  decreases |p|
{
  if |p| > 0 {
    // WHY: Walk peels the first name; the verifier does not see what is left of p + [n] by itself.
    assert (p + [n])[1..] == p[1..] + [n];
    match Lookup(fs, cur, p[0])
    case None =>
    case Some(c) => WalkSnoc(fs, c, p[1..], n);
  }
}

// MILESTONE (optional: change or delete)
// One step of the climb: for a directory x other than c and ROOT, x is in c's subtree exactly
// when its parent is.
/* SKELETON · AncestorViaParents (milestone)
  Two directions, each an `if` on one side of the <==>.
  1. If AncestorOrSelf(fs, c, x): name a path p from c to x. It is not empty (x is not c).
     Name its front part q and its last name, and tell the verifier that p is q + [last]. R3, R2
     An assert here does it, at a high cost: every quantifier of TreeWF is in sight. Cheaper:
     state the split of a nonempty p in a small lemma of its own (empty body) and call it.
  2. WalkSnoc at q and last: the walk of q ended at a directory y whose entry last names x.
     x is a directory, so TreeWF's parent clause makes y the parent of x, and q is the path
     the other side asks for. The verifier finds that witness by itself (the call put the
     term Walk(fs, c, q) in the proof).                                                R1, R3
  3. If AncestorOrSelf(fs, c, <the parent>): name a path p from c to the parent, and an entry n
     of the parent that names x (TreeWF says one exists). WalkSnoc at p and n: Walk of p + [n]
     reaches x, and that term is the witness.                                          R3, R1
  Checkpoints. The empty body: "a postcondition could not be proved on this return path" at
  the opening brace, related location the ensures. Without the split of step 1, or without
  the WalkSnoc call of step 2: that error, reported at the `if` of step 3. Without the
  WalkSnoc call of step 3: the same error, at the same `if`.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/
lemma AncestorViaParents(fs: FS, c: Ino, x: Ino)
  requires TreeWF(fs)
  requires x in fs && fs[x].Dir? && x != ROOT && x != c
  ensures AncestorOrSelf(fs, c, x) <==> AncestorOrSelf(fs, c, fs[x].parent)
{
  var y := fs[x].parent;
  if AncestorOrSelf(fs, c, x) {
    var p :| Walk(fs, c, p) == Some(x);
    var q, last := p[..|p| - 1], p[|p| - 1];
    SplitLast(p);
    WalkSnoc(fs, c, q, last);
  }
  if AncestorOrSelf(fs, c, y) {
    var p :| Walk(fs, c, p) == Some(y);
    var n :| n in fs[y].entries && fs[y].entries[n] == x;
    WalkSnoc(fs, c, p, n);
  }
}

// WHY: here the only fact in sight is about p, so this is cheap. As an assert inside AncestorViaParents the
// same fact competes with every quantifier of TreeWF, and cost more than ten times as much.
lemma SplitLast(p: seq<Name>)
  requires |p| > 0
  ensures p == p[..|p| - 1] + [p[|p| - 1]]
{
}

// MILESTONE (optional: change or delete)
// No walk that starts below the root ever arrives at the root (no entry names ROOT).
/* SKELETON · NoWalkEndsAtRoot (milestone)
  1. Induction on p, as in WalkSnoc: if p is not empty, match on Lookup(fs, cur, p[0]); on
     Some(c) the recursive call on c and p[1..]. c is an entry target, so it is not ROOT,
     which is the call's requires.                                                           R1
  Checkpoints. The empty body: "a postcondition could not be proved on this return path" at
  the opening brace, related location the ensures. With `case Some(c) =>` left empty: the same
  error at that line.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/
lemma {:induction false} NoWalkEndsAtRoot(fs: FS, cur: Ino, p: seq<Name>)
  requires TreeWF(fs) && cur != ROOT
  ensures Walk(fs, cur, p) != Some(ROOT)
  decreases |p|
{
  if |p| > 0 {
    match Lookup(fs, cur, p[0])
    case None =>
    case Some(c) => NoWalkEndsAtRoot(fs, c, p[1..]);
  }
}

// MILESTONE (optional: change or delete)
// A depth map for the tree after the move: push c's whole subtree down below dd.
/* SKELETON · ShiftedWitness (milestone)
  Write c for fs[sd].entries[sn]. The new entry dd -> c needs depth[dd] < depth[c], which the
  old map need not satisfy; lifting only c would break the entries below c. So every inode in
  c's subtree moves down by the same amount K, which keeps every entry inside the subtree.
  1. Name a depth map of the old tree.                                                      R7
  2. K, one more than dd's depth, and the new map: a map comprehension over the old map's
     keys, adding K exactly at the inodes i with AncestorOrSelf(fs, c, i).                  R4
  3. The subtree is closed under entries: a forall statement over every directory d in the
     subtree and every entry n of d, ensuring its target is in the subtree too. Inside, name
     a path from c to d, and WalkSnoc at that path and n gives the witness.       R5, R3, R1
  4. c itself is in its subtree: the empty path is the witness.                             R3
  5. Assert that the new map ranks Move(fs, sd, sn, dd, dn): the witness for the ensures.
     (dd is not in the subtree, by the requires, so dd keeps its depth.)                    R3
  Checkpoints. The empty body: "a postcondition could not be proved on this return path" at
  the opening brace, related location the ensures. Without the whole forall statement of step
  3: "assertion might not hold" at step 5, related location the line of Ranked about entries.
  Every other missing step gives one of two results: the error named below, or "Verification
  out of resource" at the lemma (the verifier searches for a path until the limit). Which one
  depends on how the proof is written: the order of the conditions in the forall statement, or
  of steps 3 and 4, is enough to change it. Both mean that the step is missing.
    Without the WalkSnoc call of step 3: "possible violation of postcondition of forall
      statement" at its ensures, related location the exists of AncestorOrSelf.
    Without step 4: "assertion might not hold" at step 5, related location the line of Ranked
      about entries.
    Without step 5: the error of the empty body.
    With a wrong map (K := 1, K added at c only, or K added at every inode) the assert of step
      5 is false: the same error as without step 4.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/
lemma ShiftedWitness(fs: FS, sd: Ino, sn: Name, dd: Ino, dn: Name)
  requires TreeWF(fs)
  requires sd in fs && fs[sd].Dir? && sn in fs[sd].entries && fs[fs[sd].entries[sn]].Dir?
  requires dd in fs && fs[dd].Dir? && dn !in fs[dd].entries
  requires !AncestorOrSelf(fs, fs[sd].entries[sn], dd)
  ensures exists depth2: map<Ino, nat> :: Ranked(Move(fs, sd, sn, dd, dn), depth2)
{
  var c := fs[sd].entries[sn];
  var depth :| Ranked(fs, depth);
  var K := depth[dd] + 1;
  var depth2 := map i | i in depth :: if AncestorOrSelf(fs, c, i) then depth[i] + K else depth[i];
  forall d: Ino, n: Name | d in fs && fs[d].Dir? && n in fs[d].entries && AncestorOrSelf(fs, c, d)
    ensures AncestorOrSelf(fs, c, fs[d].entries[n])
  {
    var p :| Walk(fs, c, p) == Some(d);
    WalkSnoc(fs, c, p, n);
  }
  // WHY: a path to c, kept inside the block so that only the fact about c stays in sight.
  assert AncestorOrSelf(fs, c, c) by { assert Walk(fs, c, []) == Some(c); }
  assert Ranked(Move(fs, sd, sn, dd, dn), depth2);
}

// MILESTONE (optional: change or delete)
// The move keeps the tree a tree when dd is not inside c.
/* SKELETON · MoveKeepsTree (milestone)
  Write c for fs[sd].entries[sn] and fs' for Move(fs, sd, sn, dd, dn). Only three inodes
  change (sd, dd and c); the verifier proves most clauses of TreeWF(fs') by itself.
  1. The depth map: call ShiftedWitness.
  2. The parent clause: a forall statement over the non-root directories x of fs', ensuring
     both parts of the clause. Two cases. x == c: its new parent dd names it; assert the
     entry dd has under dn. Any other x: name the old entry of its parent that names x (from
     TreeWF(fs)), and assert that x's parent field is unchanged and that the same name still
     names x in fs'. The asserts about entries are the witnesses.                   R5, R3, R7
  3. Two stepping stones for the remaining clauses, each a plain assert with no body.        R6
     The entries: every entry (d, n) of fs' other than the new (dd, dn) is an old entry, with
     the same target, and is not (sd, sn): `assert forall d: Ino, n: Name :: … ==> …;`. It is
     too long for one line: start a new line right after the `::`, another at the `==>`, and
     indent what follows it deeper than the `==>`. Other breaks can give the warning
     "unusual indentation in …", and a warning fails ./check.
     The inodes: fs' has the keys of fs, every inode is still a directory or still a file,
     and every directory other than c keeps its parent.
  Checkpoints. The empty body: "Verification out of resource" twice at the ensures, and "a
  postcondition could not be proved on this return path" with the related location the exists
  depth line of TreeWF. Without step 1: one of those two errors at the ensures or the brace.
  Without the whole forall statement of step 2: the postcondition error at the opening brace,
  related location the line `forall x: Ino :: …` of TreeWF. Without the witness of either case
  of step 2: "possible violation of postcondition of forall statement" at the forall
  statement's second ensures. Without step 3 (both stepping stones):
  "Verification out of resource" at the ensures, once or twice, depending on the order of your
  steps. One stepping stone can be enough: the entries alone verify; the inodes alone verify
  or run out of resources, again depending on the order. The assert in step 2 that x's parent
  field is unchanged only makes the proof cheaper. Without {:isolate_assertions}:
  "Verification out of resource" at the lemma.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/
lemma {:isolate_assertions} MoveKeepsTree(fs: FS, sd: Ino, sn: Name, dd: Ino, dn: Name)
  requires TreeWF(fs)
  requires sd in fs && fs[sd].Dir? && sn in fs[sd].entries && fs[fs[sd].entries[sn]].Dir?
  requires dd in fs && fs[dd].Dir? && dn !in fs[dd].entries
  requires !AncestorOrSelf(fs, fs[sd].entries[sn], dd)
  ensures TreeWF(Move(fs, sd, sn, dd, dn))
{
  var c := fs[sd].entries[sn];
  var fs' := Move(fs, sd, sn, dd, dn);
  ShiftedWitness(fs, sd, sn, dd, dn);
  forall x: Ino | x in fs' && fs'[x].Dir? && x != ROOT
    ensures fs'[x].parent in fs' && fs'[fs'[x].parent].Dir?
    ensures exists n: Name :: n in fs'[fs'[x].parent].entries && fs'[fs'[x].parent].entries[n] == x
  {
    if x == c {
      assert fs'[dd].entries[dn] == c;
    } else {
      var n :| n in fs[fs[x].parent].entries && fs[fs[x].parent].entries[n] == x;
      assert fs'[x].parent == fs[x].parent;
      assert fs'[fs'[x].parent].entries[n] == x;
    }
  }
  // WHY: without these stepping stones the "parents" and "one name per child" clauses of TreeWF run out of
  // resources. Every entry but the new one is an old entry:
  assert forall d: Ino, n: Name ::
    d in fs' && fs'[d].Dir? && n in fs'[d].entries && !(d == dd && n == dn)
    ==> n in fs[d].entries && fs'[d].entries[n] == fs[d].entries[n] && (d != sd || n != sn);
  // ... and every inode keeps its kind, every directory but c its parent:
  assert fs'.Keys == fs.Keys;
  assert forall x: Ino ::
    x in fs'
    ==> x in fs && fs'[x].Dir? == fs[x].Dir?
        && (fs[x].Dir? && x != c ==> fs'[x].parent == fs[x].parent);
}

/* SKELETON · Rename
  Write c for fs[sd].entries[sn], the directory being moved.
  1. Name a depth map of fs with a ghost variable: the code never reads it, the loop's
     measure does.                                                                          R7
  2. Climb: x starts at dd; one loop while x is neither ROOT nor c, x := fs[x].parent. Its
     measure is x's depth, which drops at every step up (TreeWF names x in its parent, and
     depth grows along entries).                                                       R8, W2
  3. Two invariants:
       x is a directory of fs, so fs[x].parent is defined and the measure is too:
         x in fs && …                                                                       R8
       the question does not change as x climbs: dd is inside c exactly when x is:
         AncestorOrSelf(fs, c, dd) <==> …                                                   R8
  4. In the body, before the step up: AncestorViaParents at x (the guard gives its requires).
  5. After the loop, x is c or ROOT. If x == c: dd is inside c; the empty path witnesses
     AncestorOrSelf(fs, c, c). Return EINVAL.                                               R3
  6. Otherwise x == ROOT, and ROOT is not inside c: a forall statement over all paths p,
     ensuring the walk from c along p does not end at ROOT, by NoWalkEndsAtRoot. (c is not
     ROOT: it is an entry target.)                                                     R9, W3
  7. MoveKeepsTree, then return Ok(Move(fs, sd, sn, dd, dn)).
  Checkpoints. Without the decreases: "Verification out of resource" at the `while` line.
  Without the first invariant: "element might not be in domain" at the decreases, and "a
  precondition for this call could not be proved" twice at the AncestorViaParents call,
  related location its `requires x in fs && …`. Without the second invariant: "a
  postcondition could not be proved on this return path" at `return EINVAL;`, related
  location the EINVAL ensures, and "a precondition for this call could not be proved" at the
  MoveKeepsTree call, related location its `requires !AncestorOrSelf(…)`. Without the
  AncestorViaParents call: "this invariant could not be proved to be maintained by the loop"
  on the second invariant. Without step 5's witness: the postcondition error at `return
  EINVAL;`. Without the NoWalkEndsAtRoot call: "possible violation of postcondition of forall
  statement" at the forall line; without the whole forall statement: "a precondition for this
  call could not be proved" at the MoveKeepsTree call. Without the MoveKeepsTree call:
  "Verification out of resource" twice at the second ensures, and "a postcondition could not
  be proved on this return path" at the final return, related location the exists depth line
  of TreeWF. Deciding in code with `if AncestorOrSelf(fs, c, dd) { return EINVAL; }`: rejected
  before verification, "return statement is not allowed in this context (because it is
  guarded by a specification-only expression)", with a second error at the same line,
  "assignment to non-ghost variable is not allowed in this context".
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
method {:isolate_assertions} Rename(fs: FS, sd: Ino, sn: Name, dd: Ino, dn: Name) returns (res: Result<FS>)
  requires TreeWF(fs)
  requires sd in fs && fs[sd].Dir? && sn in fs[sd].entries && fs[fs[sd].entries[sn]].Dir?
  requires dd in fs && fs[dd].Dir? && dn !in fs[dd].entries
  ensures res.EINVAL? <==> AncestorOrSelf(fs, fs[sd].entries[sn], dd)
  ensures res.Ok? ==> res.value == Move(fs, sd, sn, dd, dn) && TreeWF(res.value)
// END SPEC
{
  var c := fs[sd].entries[sn];
  ghost var depth :| Ranked(fs, depth);
  var x := dd;
  while x != ROOT && x != c
    invariant x in fs && fs[x].Dir?
    invariant AncestorOrSelf(fs, c, dd) <==> AncestorOrSelf(fs, c, x)
    decreases depth[x]
  {
    AncestorViaParents(fs, c, x);
    x := fs[x].parent;
  }
  if x == c {
    assert Walk(fs, c, []) == Some(c);
    return EINVAL;
  }
  // WHY: x == ROOT here; refuting "some path from c reaches ROOT" takes every path at once.
  forall p: seq<Name> ensures Walk(fs, c, p) != Some(ROOT) {
    NoWalkEndsAtRoot(fs, c, p);
  }
  MoveKeepsTree(fs, sd, sn, dd, dn);
  return Ok(Move(fs, sd, sn, dd, dn));
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Rename is W2's climb (R7, R8) with the invariant "dd is inside c exactly when x is",
    kept by AncestorViaParents; the end needs a witness (R3) on one branch and a refutation
    over all paths (R9) on the other. The milestones are inductions on a path (R1, as in W1),
    a split at the last name (R2), witnesses (R3), and a shifted depth map (R4, R5).
H2. Loop: invariant x in fs && fs[x].Dir?, the <==> invariant, decreases depth[x]. WalkSnoc's
    ensures is a match on Walk(fs, cur, p). AncestorViaParents: split p as q + [last] and use
    the parent clause; the other way, add the parent's entry naming x. ShiftedWitness: shift
    c's subtree by K = depth[dd] + 1, after proving the subtree closed under entries.
    MoveKeepsTree: ShiftedWitness, a forall statement for the parent clause, and two
    stepping-stone asserts, about the entries of fs' and about its inodes.
H3. Rename: ghost var depth :| Ranked(fs, depth);  while x != ROOT && x != c
      invariant x in fs && fs[x].Dir?  invariant AncestorOrSelf(fs, c, dd) <==> AncestorOrSelf(fs, c, x)
      decreases depth[x]  { AncestorViaParents(fs, c, x); x := fs[x].parent; }
      if x == c { assert Walk(fs, c, []) == Some(c); return EINVAL; }
      forall p: seq<Name> ensures Walk(fs, c, p) != Some(ROOT) { NoWalkEndsAtRoot(fs, c, p); }
    ShiftedWitness: var depth2 := map i | i in depth ::
      if AncestorOrSelf(fs, c, i) then depth[i] + K else depth[i];
    AncestorViaParents, the split as its own lemma: lemma SplitLast(p: seq<Name>)
      requires |p| > 0  ensures p == p[..|p| - 1] + [p[|p| - 1]] {}
    MoveKeepsTree, the stepping stones (keep these line breaks):
      assert forall d: Ino, n: Name ::
        d in fs' && fs'[d].Dir? && n in fs'[d].entries && !(d == dd && n == dn)
        ==> n in fs[d].entries && fs'[d].entries[n] == fs[d].entries[n] && (d != sd || n != sn);
      assert fs'.Keys == fs.Keys;
      assert forall x: Ino ::
        x in fs'
        ==> x in fs && fs'[x].Dir? == fs[x].Dir?
            && (fs[x].Dir? && x != c ==> fs'[x].parent == fs[x].parent);
*/
