// M249 | Path concatenation and .. at the root | 10-15 min | seq induction, {:induction false}, decreases, slices of a concatenation, seq comprehension, Option, match, path resolution, file systems
// GOAL
//   A file system is an inode table fs: FS, a map from inode numbers (Ino, a nat) to inodes. An
//   inode is a directory Dir(entries, parent), whose entries map names (Name, a string) to inode
//   numbers and whose parent is the inode number of the directory above it, or a regular file
//   File(size). ROOT = 0 is the root directory; RootOK(fs) says it is a directory of fs that is
//   its own parent. A path p is a sequence of names, already split on '/'. Step(fs, d, n) moves
//   one name from directory d: "." stays at d, ".." goes to d's parent, any other name is the
//   directory lookup Lookup(fs, d, n); each gives None when d is not a directory of fs (or the
//   name is missing). Walk(fs, cur, p) does Step for each name of p, front to back, from cur:
//   [] gives Some(cur), and the first failed Step gives None. Prove WalkAppend: walking p + q
//   (p followed by q) is walking p, then q from wherever p ended; if p fails, p + q fails. Then
//   prove DotDotAtRoot: seq(k, _ => "..") is the path of k ".." names, and from the root any
//   number of them changes nothing. Both lemmas carry {:induction false}, which turns off
//   Dafny's automatic induction: the induction hypothesis is known only where your proof calls
//   the lemma on a smaller argument. WalkAppend's header is split into two frozen regions with one
//   editable line between them, for a decreases clause only: any other clause there (a requires,
//   an ensures) changes the statement, and the solution does not count.
//
// GUIDE
//   Entries R1–R5, W1–W2: one per construct, each an experiment (toggle its step, see the error it
//   fixes; R4 has no step, only probes: uncomment one, see what the verifier knows).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
type Ino = nat
type Name = string
const ROOT: Ino := 0

datatype Option<T> = None | Some(v: T)
datatype Inode = Dir(entries: map<Name, Ino>, parent: Ino) | File(size: nat)
type FS = map<Ino, Inode>

function Lookup(fs: FS, d: Ino, n: Name): Option<Ino>
{
  if d in fs && fs[d].Dir? && n in fs[d].entries then Some(fs[d].entries[n]) else None
}

function Step(fs: FS, d: Ino, n: Name): Option<Ino>
{
  if n == "." then (if d in fs && fs[d].Dir? then Some(d) else None)
  else if n == ".." then (if d in fs && fs[d].Dir? then Some(fs[d].parent) else None)
  else Lookup(fs, d, n)
}

ghost function Walk(fs: FS, cur: Ino, p: seq<Name>): Option<Ino>
  decreases |p|
{
  if |p| == 0 then Some(cur)
  else match Step(fs, cur, p[0])
    case None => None
    case Some(c) => Walk(fs, c, p[1..])
}

ghost predicate RootOK(fs: FS)
{
  ROOT in fs && fs[ROOT].Dir? && fs[ROOT].parent == ROOT
}
// END SPEC

/* SKELETON · WalkAppend
  1. Induction on p, the path Walk peels from the front: split on |p| == 0.                  R1
  2. |p| == 0: walking p gives Some(cur), so the goal is about a concatenation whose front
     is empty. Knowing p is empty does not let the verifier simplify the path it walks: one
     extensionality assert on that path does.                                               R2
  3. |p| > 0: the walk of p + q unfolds by itself one name, and that name is p[0]. What is
     left of the path is not yet in the form the induction call talks about: one
     extensionality assert relates the two.                                                 R3
  4. Name the inode reached by the first Step. If there is none, p and p + q fail at the
     same name; no step. If there is one, finishing p + q from it is the induction
     hypothesis: call WalkAppend there.                                              R4, R1, W2
  5. In that call the inode argument is a new number that may be larger than cur, so
     Dafny's default termination measure (the parameters in order, fs then cur) fails. Put a
     decreases clause on the path on the editable line between the two spec regions, in
     place of the comment.                                                                  R1
  Checkpoints (try them on a copy with tools/check-file <copy>). The stub: "a
  postcondition could not be proved on this return path", twice, one for each ensures.
  Without step 5: one error, "cannot prove termination; try supplying a decreases clause",
  at the recursive call. Without the step 2 assert (or with an assert that p is empty
  instead): the postcondition error at the `if`, related location the second ensures.
  Without the step 3 assert, or without the call: the postcondition error twice at the
  case of the match where the Step succeeded, one for each ensures. Taking `.v` of the Step
  result with no match: "destructor 'v' can only be applied to datatype values constructed
  by 'Some'".
*/

// BEGIN SPEC
lemma {:induction false} WalkAppend(fs: FS, cur: Ino, p: seq<Name>, q: seq<Name>)
  ensures Walk(fs, cur, p).None? ==> Walk(fs, cur, p + q) == None
  ensures Walk(fs, cur, p).Some? ==> Walk(fs, cur, p + q) == Walk(fs, Walk(fs, cur, p).v, q)
// END SPEC
  decreases p
// BEGIN SPEC
{
// END SPEC
  if |p| == 0 {
    assert p + q == q;
  } else {
    assert (p + q)[1..] == p[1..] + q;
    match Step(fs, cur, p[0]) {
      case None =>
      case Some(c) => WalkAppend(fs, c, p[1..], q);
    }
  }
}

/* SKELETON · DotDotAtRoot
  1. Induction on k: split on k == 0. Here the recursive call changes only k, which comes
     before rest, so the default termination measure works and no decreases is needed.     R5
  2. k == 0: seq(0, _ => "..") is empty, and the goal needs the empty path plus rest to be
     rest: the same extensionality assert as WalkAppend's step 2.                          R2
  3. k > 0: the first name is "..", and at the root (RootOK) the Step on it gives
     Some(ROOT) by itself. What is left of the path must be put in the form the induction
     call talks about. That takes two facts, the slice of a concatenation (R3) and the
     first element dropped from a seq comprehension (R5): one assert that combines them,
     or two asserts, one each.                                                         R3, R5
  4. Call DotDotAtRoot on k - 1 and rest: the induction hypothesis.                         R5
  Checkpoints. The stub: "a postcondition could not be proved on this return path",
  related location the ensures. Without the step 2 assert: that error at the `if`. Without
  the step 3 assert(s), or with only one of the two, or without the call: that error at the
  `else`.
*/

// BEGIN SPEC
lemma {:induction false} DotDotAtRoot(fs: FS, k: nat, rest: seq<Name>)
  requires RootOK(fs)
  ensures Walk(fs, ROOT, seq(k, _ => "..") + rest) == Walk(fs, ROOT, rest)
{
// END SPEC
  if k == 0 {
    assert seq(k, _ => "..") + rest == rest;
  } else {
    assert (seq(k, _ => "..") + rest)[1..] == seq(k - 1, _ => "..") + rest;
    DotDotAtRoot(fs, k - 1, rest);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both lemmas are inductions that follow Walk, which peels the first name. Each step needs
    the rest of the path in the form the induction hypothesis talks about: extensionality
    asserts on sequences (R2, R3, R5). WalkAppend also needs a decreases clause (R1) and a
    match to name the inode reached after one step (R4, W2).
H2. WalkAppend: base case assert p + q == q; otherwise assert the slice of p + q, match on
    Step(fs, cur, p[0]) and recurse in the Some case; decreases p on the editable line.
    DotDotAtRoot: the same base assert with seq(k, _ => "..") for p; otherwise one assert that
    the tail of the path is seq(k - 1, _ => "..") + rest, then recurse on k - 1.
H3. WalkAppend: `decreases p`; base: assert p + q == q;  step: assert (p + q)[1..] == p[1..] + q;
    and, in the case Some(c) of the match, WalkAppend(fs, c, p[1..], q);
    DotDotAtRoot: base: assert seq(k, _ => "..") + rest == rest;
    step: assert (seq(k, _ => "..") + rest)[1..] == seq(k - 1, _ => "..") + rest;  then the
    call on k - 1.
*/
