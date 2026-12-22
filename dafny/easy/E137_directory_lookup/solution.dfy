// E137 | Directory lookup | 1-2 min | map lookup, datatype discriminator, guard order, Option, iff ensures, inode table, file systems
// GOAL
//   A file system is an inode table fs: FS, a map from an inode number (Ino, a nat) to an inode.
//   An inode is Dir(entries), a directory whose entries map a name (Name, a string) to the
//   inode number it names, or File(size), a regular file. Option<T> is None or Some(value).
//   Write Lookup(fs, d, n), one step of path resolution: Some(i) when d is an inode of fs, that
//   inode is a directory, and it has an entry named n, with i the inode that entry names; None
//   otherwise (no such inode, not a directory, or no such name). The two ensures pin it.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · Lookup
  1. The test that decides Some or None is the right side of the first ensures: three facts
     joined by &&, in this order. Each is legal only behind the ones to its left: fs[d] needs
     d in fs, and fs[d].entries needs fs[d].Dir?.                                            R1
  2. if <that test> then Some(<the entry named n in directory d>) else None. The result is a
     Some exactly when the test holds, so the first ensures holds on both branches; the second
     reads the value, which exists only in the then-branch.                                  R2
  Checkpoints. The stub None: "a postcondition could not be proved on this return path",
  related location the first ensures. The test without fs[d].Dir?: "destructor 'entries' can
  only be applied to datatype values constructed by 'Dir'". Without n in fs[d].entries:
  "element might not be in domain" at the lookup in the then-branch. fs[d].Dir? written before
  d in fs: "element might not be in domain" at that fs[d]. Some(d) in the then-branch: the
  postcondition error, related location the second ensures.
*/

// BEGIN SPEC
type Ino = nat
type Name = string
datatype Option<T> = None | Some(value: T)
datatype Inode = Dir(entries: map<Name, Ino>) | File(size: nat)
type FS = map<Ino, Inode>

function Lookup(fs: FS, d: Ino, n: Name): Option<Ino>
  ensures Lookup(fs, d, n).Some? <==> (d in fs && fs[d].Dir? && n in fs[d].entries)
  ensures Lookup(fs, d, n).Some? ==> Lookup(fs, d, n).value == fs[d].entries[n]
// END SPEC
{
  if d in fs && fs[d].Dir? && n in fs[d].entries then Some(fs[d].entries[n]) else None
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The right side of the first ensures is the whole test: the body is an if-then-else on it
    with an option result (R2).
H2. Keep the order of the three tests (R1): the inode exists, it is a Dir, the name is one of
    its entries. Some(the entry) behind them, None otherwise.
H3. if d in fs && fs[d].Dir? && n in fs[d].entries then Some(…) else None, with … read off the
    second ensures.
*/
