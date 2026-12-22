// M251 | mkdir and rmdir keep a connected tree | 20 min | induction lemma, decreases, exists witness, ranking map, such-that, forall statement, seq append, map update, datatypes, file systems
// GOAL
//   A file system is an inode table fs: FS, a map from inode numbers (Ino, a nat) to inodes. A
//   directory Dir(entries, parent) maps names (Name, a string) to inode numbers and records the
//   directory that holds it (its ".."); File(size) is a regular file. ROOT = 0 is the root.
//   Lookup(fs, d, n) is Some(c) when d is a directory in fs whose entry n names c, else None.
//   Walk(fs, cur, p) follows the names of the path p (a seq<Name>) from cur, one Lookup each,
//   front to back. TreeWF(fs) says the directories form one connected tree: the root is a
//   directory that is its own parent; every entry names an inode in fs that is not the root; a
//   child directory's parent field is the directory holding the entry; no directory is named by
//   two entries (no hard links to directories); some depth map is Ranked(fs, depth): it gives
//   every inode of fs a depth, and the depth grows strictly along every entry (so no directory
//   is inside itself); and every inode is Reachable: some path walks to it from ROOT.
//   Mkdir(fs, d, n, f) adds the entry n -> f to the directory d and a new empty directory f
//   with parent d. Rmdir(fs, d, n) removes the entry n from d, and removes the inode c that n
//   named. MkdirKeepsWalks: a walk that worked before Mkdir still works after it, and d's path
//   plus [n] reaches f. RmdirKeepsWalks: when c is an empty directory, a walk that worked before
//   Rmdir and does not end at c still works after it. Prove these two walk lemmas, then that
//   Mkdir keeps TreeWF, and that Rmdir keeps it when c is an empty directory. The walk lemmas
//   are {:induction false}: with `decreases |p|` added and the attribute removed, Dafny proves
//   RmdirKeepsWalks by automatic induction with an empty body, and the point is to write the
//   induction yourself. The TreeWF lemmas are {:isolate_assertions}: Dafny checks each
//   assertion, and each clause of the ensures, as its own proof, so the clauses it proves by
//   itself do not share one resource budget and the proofs keep headroom under the limit.
//
// GUIDE
//   Entries R1–R6, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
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

ghost predicate Reachable(fs: FS, i: Ino)
{
  exists p: seq<Name> :: Walk(fs, ROOT, p) == Some(i)
}

ghost predicate TreeWF(fs: FS)
{
  && ROOT in fs && fs[ROOT].Dir? && fs[ROOT].parent == ROOT
  && (forall d: Ino, n: Name :: d in fs && fs[d].Dir? && n in fs[d].entries ==>
        fs[d].entries[n] in fs && fs[d].entries[n] != ROOT)
  && (forall d: Ino, n: Name :: d in fs && fs[d].Dir? && n in fs[d].entries
        && fs[d].entries[n] in fs && fs[fs[d].entries[n]].Dir?
        ==> fs[fs[d].entries[n]].parent == d)
  && (forall d1: Ino, n1: Name, d2: Ino, n2: Name ::
        d1 in fs && fs[d1].Dir? && n1 in fs[d1].entries
        && d2 in fs && fs[d2].Dir? && n2 in fs[d2].entries
        && fs[d1].entries[n1] == fs[d2].entries[n2]
        && fs[d1].entries[n1] in fs && fs[fs[d1].entries[n1]].Dir?
        ==> d1 == d2 && n1 == n2)
  && (exists depth: map<Ino, nat> :: Ranked(fs, depth))
  && (forall i: Ino :: i in fs ==> Reachable(fs, i))
}

function Mkdir(fs: FS, d: Ino, n: Name, f: Ino): FS
  requires d in fs && fs[d].Dir? && n !in fs[d].entries
{
  fs[d := Dir(fs[d].entries[n := f], fs[d].parent)][f := Dir(map[], d)]
}

function Rmdir(fs: FS, d: Ino, n: Name): FS
  requires d in fs && fs[d].Dir? && n in fs[d].entries
{
  fs[d := Dir(fs[d].entries - {n}, fs[d].parent)] - {fs[d].entries[n]}
}
// END SPEC

/* SKELETON · MkdirKeepsWalks
  Write fs' for Mkdir(fs, d, n, f). Induction on the path p, by recursion on its rest p[1..].
  1. Add `decreases |p|` on its own line after END SPEC, before `{`. The recursive call changes
     cur, which comes before p among the parameters, so Dafny's guessed measure fails.         R1
  2. If p is not empty: name the inode the first name leads to (fs[cur].entries[p[0]]: the
     walk worked, so cur is a directory in fs with that entry) and call the lemma on it and
     p[1..], with the same i. That gives both ensures for the rest of the path; Walk unfolds
     one name by itself on both sides, since the first lookup is the same in fs' (n was not in
     d, and f was not in fs).                                                                  R2
  3. The second ensures walks p + [n]. Walk peels the FIRST name, so tell the verifier what
     is left after it: the slice identity for (p + [n])[1..].                                  R3
  4. If p is empty there is nothing to do: the walk stays at cur, which is i; when i == d,
     Walk(fs', d, [n]) is one lookup, of the new entry.
  Checkpoints. Without step 1: "cannot prove termination; try supplying a decreases clause" at
  the recursive call. Without the recursive call: "a postcondition could not be proved on this
  return path", twice, one for each ensures. Without step 3: that error once, for the second
  ensures (the one with p + [n]).
*/

// BEGIN SPEC
lemma {:induction false} MkdirKeepsWalks(fs: FS, d: Ino, n: Name, f: Ino, cur: Ino, p: seq<Name>, i: Ino)
  requires d in fs && fs[d].Dir? && n !in fs[d].entries && f !in fs
  requires Walk(fs, cur, p) == Some(i)
  ensures Walk(Mkdir(fs, d, n, f), cur, p) == Some(i)
  ensures i == d ==> Walk(Mkdir(fs, d, n, f), cur, p + [n]) == Some(f)
// END SPEC
  decreases |p|
{
  if |p| > 0 {
    var c := fs[cur].entries[p[0]];
    MkdirKeepsWalks(fs, d, n, f, c, p[1..], i);
    // WHY: Walk peels the first name; the verifier does not see what is left of p + [n] by itself.
    assert (p + [n])[1..] == p[1..] + [n];
  }
}

/* SKELETON · RmdirKeepsWalks
  Write c for fs[d].entries[n], the empty directory that Rmdir removes, and fs' for
  Rmdir(fs, d, n). The same induction as MkdirKeepsWalks, with one ensures.
  1. Add `decreases |p|` on its own line after END SPEC, before `{`.                          R1
  2. If p is not empty: name the inode the first name leads to and call the lemma on it and
     p[1..]. Nothing else: the first lookup is the same in fs'. A walk that enters c ends at
     c (c has no entries), and i is not c; so the walk does not start at c, and its first
     lookup does not use the removed entry d/n, which goes to c.                               R2
  Checkpoints. Without step 1: "cannot prove termination; try supplying a decreases clause" at
  the recursive call. Without the recursive call: "a postcondition could not be proved on this
  return path".
*/

// BEGIN SPEC
lemma {:induction false} RmdirKeepsWalks(fs: FS, d: Ino, n: Name, cur: Ino, p: seq<Name>, i: Ino)
  requires d in fs && fs[d].Dir? && n in fs[d].entries
  requires fs[d].entries[n] in fs && fs[fs[d].entries[n]].Dir? && fs[fs[d].entries[n]].entries == map[]
  requires Walk(fs, cur, p) == Some(i) && i != fs[d].entries[n]
  ensures Walk(Rmdir(fs, d, n), cur, p) == Some(i)
// END SPEC
  decreases |p|
{
  if |p| > 0 {
    var c := fs[cur].entries[p[0]];
    RmdirKeepsWalks(fs, d, n, c, p[1..], i);
  }
}

/* SKELETON · MkdirKeepsTree
  Write fs' for Mkdir(fs, d, n, f). Every clause of TreeWF(fs') except two is proved by the
  verifier by itself: the depth map (an exists) and Reachable (a forall of exists).
  1. Name a depth map of the old tree from the TreeWF(fs) requires.                            R4
  2. Give the new tree its depth map as a witness: the old one, with the new directory f one
     deeper than its parent d (an update of the map at f).                                     R5
  3. A forall statement over the inodes i of fs', ensuring Reachable(fs', i).                 R6
     Inside, two cases.
     - i is the new directory f: it had no path before (f was not in fs), so take a path p of
       its parent d in the old tree (R4) and call MkdirKeepsWalks with ROOT, p and d. Its second
       ensures mentions Walk(fs', ROOT, p + [n]), and that term is the witness.          R4, R6
     - any other i: take its old path p and call MkdirKeepsWalks with ROOT, p and i.     R4, R6
  Checkpoints. Without step 2: "a postcondition could not be proved on this return path", with
  the related location "this proposition could not be proved" on the exists depth line of
  TreeWF. The old map unchanged as the witness, assert Ranked(fs', depth): "assertion might not
  hold", twice, related to both lines of Ranked (f has no depth in it). Without the call in
  either case of step 3: "possible violation of postcondition of forall statement", related
  location on the exists line of Reachable. Asking for an old path of f itself,
  `var p :| Walk(fs, ROOT, p) == Some(f);`: "cannot establish the existence of LHS values that
  satisfy the such-that predicate" (f was not in fs, so no old walk ends there).
*/

// BEGIN SPEC
lemma {:isolate_assertions} MkdirKeepsTree(fs: FS, d: Ino, n: Name, f: Ino)
  requires TreeWF(fs)
  requires d in fs && fs[d].Dir? && n !in fs[d].entries && f !in fs
  ensures TreeWF(Mkdir(fs, d, n, f))
// END SPEC
{
  var fs' := Mkdir(fs, d, n, f);
  var depth :| Ranked(fs, depth);
  assert Ranked(fs', depth[f := depth[d] + 1]);
  forall i: Ino | i in fs' ensures Reachable(fs', i) {
    if i == f {
      // WHY: f has no old path; its parent d has one, and p + [n] extends it.
      var p :| Walk(fs, ROOT, p) == Some(d);
      MkdirKeepsWalks(fs, d, n, f, ROOT, p, d);
    } else {
      var p :| Walk(fs, ROOT, p) == Some(i);
      MkdirKeepsWalks(fs, d, n, f, ROOT, p, i);
    }
  }
}

/* SKELETON · RmdirKeepsTree
  Write c for fs[d].entries[n] and fs' for Rmdir(fs, d, n). Again only the depth map and
  Reachable need you; "no entry is left naming c" follows from the no-two-entries clause by
  itself.
  1. Name a depth map of the old tree (R4) and assert that it still ranks fs' (R5): fewer
     inodes and fewer entries, so nothing new needs a depth. The assert is still needed: the
     verifier looks for the term Ranked(fs', <a map>), and finds only Ranked(fs, depth).  R4, R5
  2. A forall statement over the inodes i of fs' (R6): take i's old path p (R4) and call
     RmdirKeepsWalks with ROOT, p and i. i is in fs', so it is not c.                     R4, R6
  Checkpoints. Without the assert of step 1: "a postcondition could not be proved on this return
  path", related location on the exists depth line of TreeWF. Without the call in step 2:
  "possible violation of postcondition of forall statement", related location on the exists
  line of Reachable.
*/

// BEGIN SPEC
lemma {:isolate_assertions} RmdirKeepsTree(fs: FS, d: Ino, n: Name)
  requires TreeWF(fs)
  requires d in fs && fs[d].Dir? && n in fs[d].entries
  requires fs[fs[d].entries[n]].Dir? && fs[fs[d].entries[n]].entries == map[]
  ensures TreeWF(Rmdir(fs, d, n))
// END SPEC
{
  var fs' := Rmdir(fs, d, n);
  var depth :| Ranked(fs, depth);
  assert Ranked(fs', depth);
  forall i: Ino | i in fs' ensures Reachable(fs', i) {
    var p :| Walk(fs, ROOT, p) == Some(i);
    RmdirKeepsWalks(fs, d, n, ROOT, p, i);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The walk lemmas are inductions on p, like R2 (and R1 for the measure); Mkdir's also needs
    R3's slice identity for p + [n]. The TreeWF lemmas prove two exists: the depth map (name the
    old one, R4; give the new one, R5) and, for each inode, a path (a forall statement, R6, whose
    body names an old path and calls a walk lemma). W1 and W2 combine them on other objects.
H2. Walk lemmas: `if |p| > 0 { var c := <the child>; <recursive call on c, p[1..]>; <slice
    assert> }`. Mkdir: the new depth is the old map updated at f to depth[d] + 1; for the new
    directory f use d's old path. Rmdir: the old depth map, asserted, works as it is.
H3. MkdirKeepsWalks / RmdirKeepsWalks, after END SPEC:  decreases |p|
      if |p| > 0 { var c := fs[cur].entries[p[0]]; MkdirKeepsWalks(fs, d, n, f, c, p[1..], i);
                   assert (p + [n])[1..] == p[1..] + [n]; }
    MkdirKeepsTree:  var depth :| Ranked(fs, depth);
      assert Ranked(Mkdir(fs, d, n, f), depth[f := depth[d] + 1]);
      forall i: Ino | i in Mkdir(fs, d, n, f) ensures Reachable(Mkdir(fs, d, n, f), i) {
        if i == f { var p :| Walk(fs, ROOT, p) == Some(d); MkdirKeepsWalks(fs, d, n, f, ROOT, p, d); }
        else { var p :| Walk(fs, ROOT, p) == Some(i); MkdirKeepsWalks(fs, d, n, f, ROOT, p, i); } }
    RmdirKeepsTree: the same, with assert Ranked(Rmdir(fs, d, n), depth) and RmdirKeepsWalks.
*/
