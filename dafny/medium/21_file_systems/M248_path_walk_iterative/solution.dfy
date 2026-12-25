// M248 | Iterative path walk | 8-12 min | while loop, early return, suffix invariant, ghost spec function, Option, map, datatypes, path resolution, file systems
// GOAL
//   A file system is an inode table fs: FS, a map from inode numbers (Ino, a nat) to inodes. An
//   inode is a directory Dir(entries), whose entries map names (Name, a string) to inode numbers,
//   or a regular file File(size). ROOT = 0 is the root directory's inode number. A path p is a
//   sequence of names, already split on '/'. There are no symlinks, and "." and ".." get no
//   special treatment here. Lookup(fs, d, n) is Some(c) when d is a directory in fs whose entry n
//   names c, and None otherwise. Walk(fs, cur, p) resolves p from cur one name at a time, front to
//   back: [] gives Some(cur), and a missing entry or a non-directory on the way gives None. Write
//   Resolve, which returns exactly Walk(fs, ROOT, p), with ONE while loop and no recursion, as a
//   kernel's path walk does. Walk is ghost: specs, invariants and asserts may use it, code may
//   not. Lookup is compiled, so code may call it. The check does not see the loop:
//   a compiled recursive copy of Walk passes too.
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes; R4 has no step, only probes: uncomment one, see what the verifier knows).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Resolve
  1. Start at the root, cur := ROOT, with an index i := 0 into p. One loop: while i < |p|.    R1
  2. Two invariants:
       the index stays in range, so p[i..] is defined and i == |p| after the loop:  i <= |p|   R1
       finishing the walk from here gives the answer. Walk recurses on the FRONT of the path,
       so the loop state (cur, i) is Walk part-way through: resolving the names not read yet,
       from cur, gives the result of the whole walk.
         Walk(fs, ROOT, p) == Walk(…, <the names not read yet>)                                R2
  3. In the body, Lookup the next name in cur and match on the result (R4). On None the walk
     has failed: return None at once (R3). On Some(c), move cur to c. Then i := i + 1. The
     verifier unfolds Walk one name on p[i..] by itself to keep the invariant; no assert is
     needed.                                                                     R4, R3, R2
  4. After the loop no names are left (p[i..] is empty), so the second invariant says the
     answer is Walk(fs, cur, []), which is Some(cur).                                         R2
  Checkpoints. Without the R1 invariant: "lower bound out of range" on p[i..] in the R2
  invariant, and "a postcondition could not be proved on this return path" at the final return
  (i > |p| is not ruled out). Without the R2 invariant: that postcondition error alone, at the
  final return. On None without the return (falling through to i := i + 1): "this invariant
  could not be proved to be maintained by the loop" on the R2 invariant. Without i := i + 1:
  "cannot prove termination; try supplying a decreases clause for the loop". With the walk so
  far as the invariant, Walk(fs, ROOT, p[..i]) == Some(cur), instead of R2's: "this invariant
  could not be proved to be maintained by the loop" on it (Walk of p[..i + 1] starts again at
  ROOT, so the verifier sees no link to cur), and the postcondition error at the final return.
  Calling Walk in the code: rejected before verification, "a call to a ghost function is
  allowed only in specification contexts".
*/

// BEGIN SPEC
type Ino = nat
type Name = string
const ROOT: Ino := 0

datatype Option<T> = None | Some(v: T)
datatype Inode = Dir(entries: map<Name, Ino>) | File(size: nat)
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

method Resolve(fs: FS, p: seq<Name>) returns (r: Option<Ino>)
  ensures r == Walk(fs, ROOT, p)
// END SPEC
{
  var cur := ROOT;
  var i := 0;
  while i < |p|
    invariant i <= |p|
    invariant Walk(fs, ROOT, p) == Walk(fs, cur, p[i..])
  {
    match Lookup(fs, cur, p[i]) {
      case None => return None;
      case Some(c) => cur := c;
    }
    i := i + 1;
  }
  return Some(cur);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Walk is ghost, so the code cannot call it; it walks with Lookup in a loop and keeps the
    current directory in a variable. W1 is the same loop on another recursive function.
H2. Invariants: the bound (R1) and "the rest of the walk from cur gives the answer" (R2), on the
    suffix p[i..]. In the body, match on Lookup (R4) and return None at once on a failed lookup
    (R3).
H3. invariant i <= |p|  invariant Walk(fs, ROOT, p) == Walk(fs, cur, p[i..])
*/
