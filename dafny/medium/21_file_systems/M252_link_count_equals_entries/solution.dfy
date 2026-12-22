// M252 | Link counts equal directory entries | 15-20 min | set comprehension of pairs, set cardinality, set extensionality, forall statement, helper lemma, map update, datatypes, link counts, file systems
// GOAL
//   A file system is an inode table fs: FS, a map from inode numbers (Ino, a nat) to inodes. An
//   inode is a directory Dir(entries), whose entries map names (Name, a string) to inode numbers,
//   or a regular file File(nlink, size), where nlink is its link count. A directory entry (d, n)
//   is a pair: the directory d and a name n in it. Links(fs, i) is the set of entries that name
//   inode i. NlinkOK(fs) is the invariant fsck checks: every entry names an inode in the table,
//   and every file's nlink is the number of entries that name it, |Links(fs, i)|. Directories
//   carry no count here (Link never creates a hard link to a directory, and "." and ".." are
//   not modeled). Link(fs, d, n, i) adds the entry n -> i to directory d (n is new there) and
//   adds 1 to file i's nlink, as link(2) does. Unlink(fs, d, n) removes the entry n of d, which
//   names a file, and subtracts 1 from that file's nlink; at the last link it deletes the inode
//   from the table (open files are not modeled). Prove that Link and Unlink both preserve NlinkOK.
//   You may add helper lemmas outside the spec regions; the SKELETONs say which.
//
// GUIDE
//   Entries R1–R4, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
type Ino = nat
type Name = string
const ROOT: Ino := 0

datatype Inode = Dir(entries: map<Name, Ino>) | File(nlink: nat, size: nat)
type FS = map<Ino, Inode>

ghost function Links(fs: FS, i: Ino): set<(Ino, Name)>
{
  set d: Ino, n: Name | d in fs && fs[d].Dir? && n in fs[d].entries && fs[d].entries[n] == i :: (d, n)
}

ghost predicate NlinkOK(fs: FS)
{
  (forall d: Ino, n: Name :: d in fs && fs[d].Dir? && n in fs[d].entries ==> fs[d].entries[n] in fs)
  && (forall i: Ino :: i in fs && fs[i].File? ==> fs[i].nlink == |Links(fs, i)|)
}

function Link(fs: FS, d: Ino, n: Name, i: Ino): FS
  requires d in fs && fs[d].Dir? && n !in fs[d].entries
  requires i in fs && fs[i].File?
{
  fs[d := Dir(fs[d].entries[n := i])][i := fs[i].(nlink := fs[i].nlink + 1)]
}

function Unlink(fs: FS, d: Ino, n: Name): FS
  requires d in fs && fs[d].Dir? && n in fs[d].entries
  requires fs[d].entries[n] in fs && fs[fs[d].entries[n]].File?
{
  var i := fs[d].entries[n];
  var fs1 := fs[d := Dir(fs[d].entries - {n})];
  if fs[i].nlink <= 1 then fs1 - {i}
  else fs1[i := fs[i].(nlink := fs[i].nlink - 1)]
}
// END SPEC

/* SKELETON · LinkOK
  1. After LinkOK, outside the spec regions, write a helper lemma that says how Link changes the
     link set of ANY inode j. The linked file i gains exactly the new entry (d, n); every other
     inode keeps its set. Give the helper Link's two requires and nothing else (no NlinkOK);
     its ensures is one set equation with an if on j == i. Dafny proves it with an empty body,
     member by member. The small context is the point: see "Prove set equations in a small
     context" in the cheatsheet's Traps.                                           R2, W1
  2. In LinkOK, call the helper for every inode at once: a forall statement over j: Ino whose
     body is the one call.                                                             R3
  3. Nothing else is needed. (d, n) was not in i's set (n was new in d), so its size goes up by
     one, like nlink (R2). Every other file keeps its set, so its size (R3). Every entry
     still names an inode of the table.
  Checkpoints. Without the forall statement: "a postcondition could not be proved on this
  return path", with "this proposition could not be proved" on the second conjunct of NlinkOK
  (the counts). With the forall statement kept but its body empty: the same error, preceded by
  "Warning: Could not find a trigger for this quantifier" on the forall statement (a body-less
  forall j: Ino mentions nothing to trigger on). With the forall statement restricted to
  j != i: the same error. Writing the helper's i case as Links(fs, j) alone: that postcondition
  error on the helper's ensures, and the same counts error in LinkOK. Inlining the helper (an
  assert of the equation for i, and a forall statement with an empty body for j != i) verifies
  with tools/check-file on most solver seeds, but LinkOK then costs 4M to 7M resource units
  depending on the seed, around the 5M strict limit, against under about 1M with the helper.
*/

// BEGIN SPEC
lemma LinkOK(fs: FS, d: Ino, n: Name, i: Ino)
  requires NlinkOK(fs)
  requires d in fs && fs[d].Dir? && n !in fs[d].entries
  requires i in fs && fs[i].File?
  ensures NlinkOK(Link(fs, d, n, i))
// END SPEC
{
  forall j: Ino {
    LinkLinks(fs, d, n, i, j);
  }
}

// How Link changes the link set of any inode j. WHY: a lemma of its own, with only Link's
// requires in its context, so the set equation is cheap to prove (see the cheatsheet's Traps).
lemma LinkLinks(fs: FS, d: Ino, n: Name, i: Ino, j: Ino)
  requires d in fs && fs[d].Dir? && n !in fs[d].entries
  requires i in fs && fs[i].File?
  ensures Links(Link(fs, d, n, i), j) == if j == i then Links(fs, j) + {(d, n)} else Links(fs, j)
{
}

/* SKELETON · UnlinkOK
  1. After UnlinkOK, a second helper of the same form: how Unlink changes the link set of any
     inode j. Write i for fs[d].entries[n], the file being unlinked: it loses exactly (d, n),
     and every other inode keeps its set. The same equation holds in both branches of Unlink,
     because deleting the file inode itself removes no directory entry. Unlink's two requires,
     nothing else; an empty body.                                                    R2, W1
  2. In UnlinkOK, name i := fs[d].entries[n] and fs' := Unlink(fs, d, n), and call the helper
     for every j with a forall statement.                                               R3
  3. If i keeps some links (nlink > 1), the counts are now proved: (d, n) was in i's set, so
     its size drops by one, like nlink (R2).
  4. If this was the last link, Unlink deletes i from the table, and the first conjunct of
     NlinkOK needs: no entry of fs' names i. Under `if fs[i].nlink <= 1 { … }`:
       a. i's link set in fs' is empty: nlink was 1 and one entry went. Assert its SIZE is 0
          (a size fact, which Dafny gets from the helper and NlinkOK).               R2, W2
       b. A forall statement over e: Ino, m: Name, for the entries of directories of fs',
          ensuring each names an inode of fs'. In its body: if the entry named i, it would be
          a member of i's link set; assert that membership, and the size 0 contradicts it.
                                                                                     R4, W2
  Checkpoints. Without the helper call in step 2: "a postcondition could not be proved on this
  return path" at the `if` of step 4, with "this proposition could not be proved" on the counts
  conjunct of NlinkOK, and "assertion might not hold" on the size assert of step 4a. Without
  the membership assert of step 4b: "possible violation of postcondition of forall statement"
  on the ensures of step 4b. Asserting Links(fs', i) == {} instead of its size: "assertion
  might not hold" on that assert. Without step 4 at all: "a postcondition could not be proved
  on this return path", with "this proposition could not be proved" on the first conjunct of
  NlinkOK (every entry names an inode in the table). Without step 4a alone, the solution's
  text happens to verify, but only by luck: under 20 random solver seeds it failed 17 times
  with the forall statement error above, and with step 4a it failed none. Keep the assert.
*/

// BEGIN SPEC
lemma UnlinkOK(fs: FS, d: Ino, n: Name)
  requires NlinkOK(fs)
  requires d in fs && fs[d].Dir? && n in fs[d].entries
  requires fs[d].entries[n] in fs && fs[fs[d].entries[n]].File?
  ensures NlinkOK(Unlink(fs, d, n))
// END SPEC
{
  var i := fs[d].entries[n];
  var fs' := Unlink(fs, d, n);
  forall j: Ino {
    UnlinkLinks(fs, d, n, j);
  }
  if fs[i].nlink <= 1 {
    // WHY: the size, not `Links(fs', i) == {}`, which Dafny does not get in one step.
    assert |Links(fs', i)| == 0;
    forall e: Ino, m: Name | e in fs' && fs'[e].Dir? && m in fs'[e].entries
      ensures fs'[e].entries[m] in fs'
    {
      if fs'[e].entries[m] == i {
        assert (e, m) in Links(fs', i);
      }
    }
  }
}

// How Unlink changes the link set of any inode j: the same equation in both of Unlink's branches.
lemma UnlinkLinks(fs: FS, d: Ino, n: Name, j: Ino)
  requires d in fs && fs[d].Dir? && n in fs[d].entries
  requires fs[d].entries[n] in fs && fs[fs[d].entries[n]].File?
  ensures Links(Unlink(fs, d, n), j) == if j == fs[d].entries[n] then Links(fs, j) - {(d, n)} else Links(fs, j)
{
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Everything is about sets. State how each operation changes Links(_, j) as one set equation
    in a helper lemma with a small context (R2, W1), then use it for every inode with a forall
    statement (R3). At the last link, a set of size 0 has no members (R4, W2).
H2. Helper: ensures Links(Op(fs, …), j) == if j == i then Links(fs, j) ± {(d, n)} else
    Links(fs, j), with + for Link and - for Unlink. Each spec lemma starts with
    forall j: Ino { Helper(…, j); }. UnlinkOK's last-link case asserts |Links(fs', i)| == 0,
    then proves "every entry names an inode" with a forall statement over (e, m).
H3. lemma LinkLinks(fs: FS, d: Ino, n: Name, i: Ino, j: Ino)
      requires d in fs && fs[d].Dir? && n !in fs[d].entries
      requires i in fs && fs[i].File?
      ensures Links(Link(fs, d, n, i), j) == if j == i then Links(fs, j) + {(d, n)} else Links(fs, j)
    UnlinkLinks(fs, d, n, j): Unlink's requires, and the same ensures with fs[d].entries[n] for i
    and - for +. Last link:
      assert |Links(fs', i)| == 0;
      forall e: Ino, m: Name | e in fs' && fs'[e].Dir? && m in fs'[e].entries
        ensures fs'[e].entries[m] in fs'
      { if fs'[e].entries[m] == i { assert (e, m) in Links(fs', i); } }
*/
