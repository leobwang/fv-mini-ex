// H143 | realpath: resolve and canonicalize through inodes | 60-90 min | lexicographic loop decreases, refinement invariant, name stack, two out-parameters, snoc induction, {:induction false}, decreases, last-element split, well-formedness lemmas, milestones, ghost spec function, Option, symlinks, path resolution, file systems
// GOAL
//   realpath(3) turns a path into the canonical absolute path of the file it names: no ".",
//   no "..", no symlink. A file system is an inode table fs: FS, a map from inode numbers
//   (Ino, a nat) to inodes. An inode is a directory Dir(entries, parent), whose entries map
//   names (Name, a string) to inode numbers and whose parent is the directory above it, a
//   regular file File(size), or a symbolic link Symlink(target, absolute), whose target is a
//   path. A path is a sequence of names, already split on '/'. ROOT = 0 is the root
//   directory. Lookup(fs, d, n) is Some(c) when d is a directory of fs whose entry n names c,
//   and None otherwise. WF(fs) (well-formed): the root is a directory and its own parent, no
//   entry names ROOT, and a directory named by an entry of d has d as its parent.
//   Resolve(fs, cur, p, fuel) resolves p from directory cur one name at a time and gives
//   Found(i) (p names inode i), ENOENT (a missing name or inode), ENOTDIR (a name looked up
//   in a non-directory) or ELOOP. "." stays at cur and ".." goes to cur's parent. A name that
//   is a symlink is replaced by the link's target in front of the rest of p, resolved from
//   ROOT if the target is absolute and from the link's own directory if not; that costs one
//   unit of fuel, and with none left the answer is ELOOP. The last name is followed too.
//   MAXSYMLINKS = 40, as in Linux. PlainWalk(fs, cur, q) follows the names of q with Lookup
//   alone and gives None at any ".", ".." or symlink. Write Realpath with ONE while loop and
//   no recursion (the exercise is the loop; ./check cannot tell, so this rule is on you):
//   r is Resolve from ROOT with MAXSYMLINKS, and when r is Found(i), q is a canonical path
//   that PlainWalk takes from ROOT to i, empty when i is ROOT itself.
//   Resolve and PlainWalk are ghost: specs, invariants and asserts may use them, code may
//   not; Lookup is compiled. The MILESTONEs below the method keep the name stack q
//   canonical; the recursive one carries {:induction false}, which turns off Dafny's
//   automatic induction, so its induction hypothesis is a recursive call you write.
//
// GUIDE
//   Entries R1–R5, W1–W2: one per construct, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used, the
//   milestones included.

// BEGIN SPEC
type Ino = nat
type Name = string
const ROOT: Ino := 0
const MAXSYMLINKS: nat := 40

datatype Option<T> = None | Some(v: T)
datatype Inode = Dir(entries: map<Name, Ino>, parent: Ino) | File(size: nat)
               | Symlink(target: seq<Name>, absolute: bool)
type FS = map<Ino, Inode>
datatype Res = Found(ino: Ino) | ENOENT | ENOTDIR | ELOOP

function Lookup(fs: FS, d: Ino, n: Name): Option<Ino>
{
  if d in fs && fs[d].Dir? && n in fs[d].entries then Some(fs[d].entries[n]) else None
}

ghost predicate WF(fs: FS)
{
  && ROOT in fs && fs[ROOT].Dir? && fs[ROOT].parent == ROOT
  && (forall d: Ino, n: Name :: Lookup(fs, d, n) != Some(ROOT))
  && (forall d: Ino, n: Name, c: Ino ::
        Lookup(fs, d, n) == Some(c) && c in fs && fs[c].Dir? ==> fs[c].parent == d)
}

ghost function Resolve(fs: FS, cur: Ino, p: seq<Name>, fuel: nat): Res
  decreases fuel, |p|
{
  if |p| == 0 then Found(cur)
  else if cur !in fs then ENOENT
  else if !fs[cur].Dir? then ENOTDIR
  else if p[0] == "." then Resolve(fs, cur, p[1..], fuel)
  else if p[0] == ".." then Resolve(fs, fs[cur].parent, p[1..], fuel)
  else if p[0] !in fs[cur].entries then ENOENT
  else
    var c := fs[cur].entries[p[0]];
    if c !in fs then ENOENT
    else if fs[c].Symlink? then
      if fuel == 0 then ELOOP
      else Resolve(fs, if fs[c].absolute then ROOT else cur, fs[c].target + p[1..], fuel - 1)
    else Resolve(fs, c, p[1..], fuel)
}

ghost function PlainWalk(fs: FS, cur: Ino, q: seq<Name>): Option<Ino>
  decreases |q|
{
  if |q| == 0 then Some(cur)
  else if q[0] == "." || q[0] == ".." then None
  else match Lookup(fs, cur, q[0])
    case None => None
    case Some(c) => if c in fs && fs[c].Symlink? then None else PlainWalk(fs, c, q[1..])
}
// END SPEC

/* SKELETON · Realpath
  The loop state is (cur, rest, fuel, q): the directory reached, the names still to resolve,
  the budget left, and the name stack q, a canonical path from ROOT to cur. The MILESTONEs
  after the method are the stack's three facts.
  1. Start at cur := ROOT with rest := p, fuel := MAXSYMLINKS and q := []. One loop, while
     rest is not empty. A symlink makes rest LONGER while fuel goes down by one, so the
     loop needs the measure Resolve itself uses, as a decreases clause on the loop.       R1
  2. Two invariants:
       finishing from here gives the answer: Resolve from the loop state is the result of
       the whole call (M248's "what is left", with the budget as one more argument)       R2
       the stack is canonical: PlainWalk takes q from ROOT to cur                     W1, W2
  3. The body does what Resolve does, with Resolve's tests in Resolve's order, in code
     (cur in fs, fs[cur].Dir?, the name n := rest[0], n in fs[cur].entries, ...). Where
     Resolve gives an error, return it at once with the q you have: return ENOENT, q;
       "."   drop it from rest.
       ".."  cur moves to its parent. Unless cur is ROOT (its own parent), pop the last
             name off q, after a call of PopParent, which says the shorter stack walks
             to the parent.                                                           W2
       a symlink with fuel left: an absolute target restarts at ROOT with an empty
             stack; a relative one keeps cur and q. Either way rest becomes the target
             in front of the rest, and fuel goes down by one.
       any other entry c: call PlainSnoc at ROOT, q and n BEFORE pushing n onto q (it
             says the longer stack walks one more lookup), then move cur to c.        W1
  4. After the loop: r := Found(cur). When cur is ROOT, AtRoot says q is already [].      R4
  5. The milestones.
       PlainSnoc: induction on q, which PlainWalk peels from the FRONT. For a nonempty q,
         relate (q + [n])[1..] to q[1..] + [n], match on the first Lookup, and in the
         Some case call PlainSnoc on the c it found and q[1..]. The call changes cur, so
         the lemma needs a decreases on the path, on its own line under the ensures. R3, R5
       PopParent and AtRoot: split q at its last name, then call PlainSnoc on the prefix
         and that name. WF does the rest by itself: its parent clause in PopParent, its
         "no entry names ROOT" clause in AtRoot.                                         R4
  Checkpoints (each is the finished file with one step undone; try them on a copy with
  tools/check-file <copy>).
  - The empty body: "a postcondition could not be proved on this return path" at the
    method's opening brace, once for each of the three ensures, and "out-parameter 'q'
    (and 'r') ... might be uninitialized at this return point" at the closing brace.
  - The loop with no invariants and no lemma calls: four errors. The postcondition error at
    the opening brace (second and third ensures) and at the first `return ENOENT, q;`
    (first ensures), and "upper bound below lower bound or above length of sequence" at
    the pop.
  - Without the loop's decreases: "cannot prove termination; try supplying a decreases
    clause for the loop" at the while. With decreases |rest| alone: "decreases expression
    might not decrease" there.
  - Without the "what is left" invariant: the postcondition error at the opening brace,
    related location the first ensures. Without the stack invariant: the same for the
    second ensures, and "a precondition for this call could not be proved" at the
    PopParent and AtRoot calls (related location: their PlainWalk requires).
  - Without the PopParent call, without the PlainSnoc call, or keeping the old q at an
    absolute symlink: "this invariant could not be proved to be maintained by the loop" on
    the stack invariant. PopParent called at ROOT too (no cur != ROOT test): "a
    precondition for this call could not be proved", related location c != ROOT.
  - A missing name that does not return (going on with rest[1..]): the "maintained" error
    on the "what is left" invariant. No test of cur in fs: "element might not be in
    domain" at the next fs[cur].
  - Without the AtRoot call (with the pop tested on cur != ROOT, as in step 3): the
    postcondition error at the opening brace, related location the third ensures.
  - PlainSnoc without its decreases: "cannot prove termination; try supplying a decreases
    clause" at the recursive call. Without the slice assert, or without the call: the
    postcondition error at `case Some(c) =>`.
  - PopParent without the split: the postcondition error at its opening brace. Without the
    PlainSnoc call: "Verification out of resource (PopParent)", the verifier searching for
    a fact it does not have. AtRoot without the split: the postcondition error at
    `if q != [] {`.
  - Calling Resolve in the code: rejected before verification, "a call to a ghost function
    is allowed only in specification contexts".
*/

// BEGIN SPEC
method Realpath(fs: FS, p: seq<Name>) returns (r: Res, q: seq<Name>)
  requires WF(fs)
  ensures r == Resolve(fs, ROOT, p, MAXSYMLINKS)
  ensures r.Found? ==> PlainWalk(fs, ROOT, q) == Some(r.ino)
  ensures r == Found(ROOT) ==> q == []
// END SPEC
{
  var cur, rest, fuel := ROOT, p, MAXSYMLINKS;
  q := [];
  while |rest| > 0
    invariant Resolve(fs, cur, rest, fuel) == Resolve(fs, ROOT, p, MAXSYMLINKS)
    invariant PlainWalk(fs, ROOT, q) == Some(cur)
    decreases fuel, |rest|   // WHY: a symlink makes rest longer, but spends one unit of fuel
  {
    var n := rest[0];
    if cur !in fs { return ENOENT, q; }
    if !fs[cur].Dir? { return ENOTDIR, q; }
    if n == "." {
      rest := rest[1..];
    } else if n == ".." {
      if cur != ROOT {
        PopParent(fs, q, cur);
        q := q[..|q| - 1];
      }
      cur, rest := fs[cur].parent, rest[1..];
    } else if n !in fs[cur].entries {
      return ENOENT, q;
    } else {
      var c := fs[cur].entries[n];
      if c !in fs { return ENOENT, q; }
      if fs[c].Symlink? {
        if fuel == 0 { return ELOOP, q; }
        if fs[c].absolute { cur, q := ROOT, []; }
        rest, fuel := fs[c].target + rest[1..], fuel - 1;
      } else {
        PlainSnoc(fs, ROOT, q, n);   // WHY: before the push, while q is still the old stack
        cur, q, rest := c, q + [n], rest[1..];
      }
    }
  }
  r := Found(cur);
  if cur == ROOT { AtRoot(fs, q); }
}

// MILESTONE (optional: change or delete)
// The push step: walking q + [n] is walking q, then one plain step on n from where q ended.
lemma {:induction false} PlainSnoc(fs: FS, cur: Ino, q: seq<Name>, n: Name)
  ensures PlainWalk(fs, cur, q + [n]) ==
          match PlainWalk(fs, cur, q) case None => None case Some(d) => PlainWalk(fs, d, [n])
  decreases |q|   // WHY: the call moves cur to c, which may be a larger number
{
  if |q| > 0 {
    assert (q + [n])[1..] == q[1..] + [n];
    match Lookup(fs, cur, q[0]) {
      case None =>
      case Some(c) => PlainSnoc(fs, c, q[1..], n);
    }
  }
}

// MILESTONE (optional: change or delete)
// The pop step: a canonical path to a directory c other than ROOT ends in c's own name, so
// dropping its last name walks to c's parent.
lemma PopParent(fs: FS, q: seq<Name>, c: Ino)
  requires WF(fs) && PlainWalk(fs, ROOT, q) == Some(c)
  requires c != ROOT && c in fs && fs[c].Dir?
  ensures |q| > 0 && PlainWalk(fs, ROOT, q[..|q| - 1]) == Some(fs[c].parent)
{
  var k := |q| - 1;
  assert q[..k] + [q[k]] == q;
  PlainSnoc(fs, ROOT, q[..k], q[k]);
}

// MILESTONE (optional: change or delete)
// The only canonical path to ROOT is the empty one.
lemma AtRoot(fs: FS, q: seq<Name>)
  requires WF(fs) && PlainWalk(fs, ROOT, q) == Some(ROOT)
  ensures q == []
{
  if q != [] {
    var k := |q| - 1;
    assert q[..k] + [q[k]] == q;
    PlainSnoc(fs, ROOT, q[..k], q[k]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The loop is Resolve run by hand, as in M248 but with a budget and a growing work list
    (R1, R2). The stack q stays canonical through the milestones: PlainSnoc before a push
    (W1), PopParent before a pop (W2), AtRoot at the end.
H2. Measure: fuel first, then the length of rest. Invariants: Resolve from (cur, rest,
    fuel) is the answer, and PlainWalk takes q from ROOT to cur. PlainSnoc: the R3 snoc
    induction, with the R5 match to name the directory reached. PopParent, AtRoot: the R4
    split, then PlainSnoc.
H3. decreases fuel, |rest|
    invariant Resolve(fs, cur, rest, fuel) == Resolve(fs, ROOT, p, MAXSYMLINKS)
    invariant PlainWalk(fs, ROOT, q) == Some(cur)
    PlainSnoc: decreases |q|, then if |q| > 0 { assert (q + [n])[1..] == q[1..] + [n];
      match Lookup(fs, cur, q[0]) { case None => case Some(c) => PlainSnoc(fs, c, q[1..], n); } }
    PopParent, AtRoot: var k := |q| - 1; assert q[..k] + [q[k]] == q;
      PlainSnoc(fs, ROOT, q[..k], q[k]);   (AtRoot: inside if q != [] { ... })
*/
