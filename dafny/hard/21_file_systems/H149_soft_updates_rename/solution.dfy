// H149 | Soft-updates rename: crashes only leak | 60-90 min | write-order design, opaque and reveal, set comprehension cardinality, map update and removal, forall statement, prefix step, seq induction, {:induction false}, decreases, crash-point enumeration, milestones, soft updates, crash model, file systems
// GOAL
//   Soft updates (McKusick and Ganger) order a file system's metadata writes so that after a
//   crash at ANY point the disk can be mounted without fsck: it may LEAK (a link count that is
//   too high, a block marked used that no file owns) but it never DANGLES (an entry naming a
//   freed inode, a file owning a block marked free), and it changes nothing the rename does not
//   concern (the other names, and which blocks a file owns). Prove it for rename(2).
//   A disk d: Disk is a sequence of 4 blocks (Blk). SRC = 0 and DST = 1 are two different
//   directories DirB(entries), whose entries map names (Name, a string) to inode numbers (Ino,
//   a nat). ITAB = 2 is the inode table ITab(inodes): each allocated inode maps to its
//   Meta(nlink, blocks), its link count and the set of data blocks it owns. BMAP = 3 is the
//   block bitmap BMap(used), the set of blocks marked used. Shape(d) says d has this form. All
//   inodes are regular files. Names(m, i) is the set of names that map to i in m, and Count(d,
//   i) is the number of entries naming i in the two directories. LeakOnly(d): every entry
//   names an allocated inode, and each allocated inode has nlink >= Count and its blocks marked
//   used. Consistent(d): LeakOnly, every nlink equals its Count, and no block has two owners.
//   PosixRename(d, a, b) is rename("src/a", "dst/b") done at once: b in dst names f, the inode
//   that a named, and a leaves src. If b named a file g before, g loses one link, and when it
//   had only that one it is freed: it leaves the inode table and its blocks leave the bitmap.
//   Preserved(d, c, a, b) compares a crash state c with the disk d before the rename: every file
//   still in the inode table is an old one and owns exactly its old blocks; src is the old src,
//   with or without a; dst is the old dst, before or after b names f; and a is gone only once b
//   names f.
//   Crash model: Write(addr, val) overwrites block addr with val; Apply(d, ws) performs the
//   writes ws front to back; InBounds(d, ws) says each one addresses a block of d. Each write
//   is atomic and writes reach the disk in program order, so a crash after k writes leaves
//   Crash(d, ws, k) = Apply(d, ws[..k]).
//   (1) Write RenamePlan(d, a, b): the single-block writes of the rename, in an order you pick.
//   (2) Prove RenameDone: after the whole plan, the disk is PosixRename(d, a, b).
//   (3) Prove RenameCrashSafe: after a crash at any k, the disk is LeakOnly and Preserved, f is
//   still named by some entry, and if b existed it still does.
//   Both lemmas start from a Consistent disk where a is in src and b does not already name f.
//   Names is opaque: outside a `reveal Names();` the verifier knows nothing about its body,
//   which keeps the proofs inside the resource limit. The milestone ApplySnoc carries
//   {:induction false}, which turns off Dafny's automatic induction: its induction hypothesis
//   is a recursive call you write.
//
// GUIDE
//   Entries R1–R7, W1–W2 (a volume knob, a shelf of books): one per construct, each an
//   experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   RenamePlan, RenameDone and RenameCrashSafe below each have a SKELETON: the order in which
//   those entries are used, the milestones included.

// BEGIN SPEC
type Ino = nat
type Name = string

datatype Meta = Meta(nlink: nat, blocks: set<nat>)
datatype Blk = DirB(entries: map<Name, Ino>) | ITab(inodes: map<Ino, Meta>) | BMap(used: set<nat>)
type Disk = seq<Blk>
datatype Write = Write(addr: nat, val: Blk)

ghost predicate InBounds(d: Disk, ws: seq<Write>) {
  forall i: nat :: i < |ws| ==> ws[i].addr < |d|
}

function Apply(d: Disk, ws: seq<Write>): Disk
  requires InBounds(d, ws)
  ensures |Apply(d, ws)| == |d|
  decreases ws
{
  if |ws| == 0 then d else Apply(d[ws[0].addr := ws[0].val], ws[1..])
}

function Crash(d: Disk, ws: seq<Write>, k: nat): Disk
  requires InBounds(d, ws) && k <= |ws|
{
  Apply(d, ws[..k])
}

const SRC: nat := 0
const DST: nat := 1
const ITAB: nat := 2
const BMAP: nat := 3

ghost predicate Shape(d: Disk) {
  |d| == 4 && d[SRC].DirB? && d[DST].DirB? && d[ITAB].ITab? && d[BMAP].BMap?
}

ghost opaque function Names(m: map<Name, Ino>, i: Ino): set<Name> {
  set n: Name | n in m && m[n] == i
}

ghost function Count(d: Disk, i: Ino): nat
  requires Shape(d)
{
  |Names(d[SRC].entries, i)| + |Names(d[DST].entries, i)|
}

// May leak, never dangles.
ghost predicate LeakOnly(d: Disk) {
  && Shape(d)
  && (forall n: Name :: n in d[SRC].entries ==> d[SRC].entries[n] in d[ITAB].inodes)
  && (forall n: Name :: n in d[DST].entries ==> d[DST].entries[n] in d[ITAB].inodes)
  && (forall i: Ino :: i in d[ITAB].inodes ==>
        d[ITAB].inodes[i].nlink >= Count(d, i) && d[ITAB].inodes[i].blocks <= d[BMAP].used)
}

ghost predicate Consistent(d: Disk) {
  && LeakOnly(d)
  && (forall i: Ino :: i in d[ITAB].inodes ==> d[ITAB].inodes[i].nlink == Count(d, i))
  && (forall i: Ino, j: Ino :: i in d[ITAB].inodes && j in d[ITAB].inodes && i != j ==>
        d[ITAB].inodes[i].blocks !! d[ITAB].inodes[j].blocks)
}

// What a rename may change at a crash point besides link counts and freed files: only the names
// a and b, with b new before a is gone. Every file still there owns exactly its old blocks.
ghost predicate Preserved(d: Disk, c: Disk, a: Name, b: Name)
  requires Shape(d) && a in d[SRC].entries
{
  && Shape(c)
  && (forall i: Ino :: i in c[ITAB].inodes ==>
        i in d[ITAB].inodes && c[ITAB].inodes[i].blocks == d[ITAB].inodes[i].blocks)
  && (c[SRC].entries == d[SRC].entries || c[SRC].entries == d[SRC].entries - {a})
  && (c[DST].entries == d[DST].entries || c[DST].entries == d[DST].entries[b := d[SRC].entries[a]])
  && (a in c[SRC].entries || c[DST].entries == d[DST].entries[b := d[SRC].entries[a]])
}

function PosixRename(d: Disk, a: Name, b: Name): Disk
  requires LeakOnly(d) && a in d[SRC].entries
{
  var src := d[SRC].entries;
  var dst := d[DST].entries;
  var t := d[ITAB].inodes;
  var moved := d[SRC := DirB(src - {a})][DST := DirB(dst[b := src[a]])];
  if b !in dst then moved
  else
    var g := dst[b];
    if t[g].nlink > 1 then moved[ITAB := ITab(t[g := Meta(t[g].nlink - 1, t[g].blocks)])]
    else moved[ITAB := ITab(t - {g})][BMAP := BMap(d[BMAP].used - t[g].blocks)]
}
// END SPEC

/* SKELETON · RenamePlan
  The plan is the list of single-block writes the rename issues: a sequence literal of
  Write(addr, val) values. Every prefix of it is a possible crash state, and each one must be
  LeakOnly and Preserved. Two soft-updates rules decide the order:
    (a) a new entry needs a spare link: raise f's nlink in the inode table BEFORE a directory
        gains a second entry naming f;
    (b) never free before the last pointer is gone: drop the old name only after the new one is
        on disk, lower or free g only after its entry b is overwritten, and clear g's blocks
        only after g has left the inode table.
  1. Name f (the inode that a names), the inode table t, and PosixRename(d, a, b).
  2. Five writes, in the order rules (a) and (b) force: the inode table with f's nlink one
     higher (its blocks unchanged), dst with b naming f, src without a, the final inode table,
     the final bitmap. A crash between the last two leaks g's blocks; that is allowed.
  3. For the last two writes, use the blocks of PosixRename(d, a, b) itself. Then the disk after
     the whole plan is PosixRename(d, a, b) block by block, and RenameDone has no table or
     bitmap to compare.
  Checkpoints (each one change to the solution, so with the solution's proofs; try them on a
  copy with tools/check-file <copy>).
  - dst written before f's nlink is raised: "possible violation of postcondition of forall
    statement" at Early's forall statement (after that write two entries name f, and its nlink
    counts one of them).
  - src written before dst: "a postcondition could not be proved on this return path" in Early,
    related location ensures Preserved(…) and its last clause (a is gone and b does not name
    f yet).
  - the bitmap written before the final inode table: that error in Late, related location
    ensures LeakOnly(…) and LeakOnly's last clause (g still owns blocks marked free).
  - f's blocks changed in the first write (to {}, or to the whole bitmap): that error in Early,
    related location ensures Preserved(…) and its clause on blocks.
  - the stub's []: "a precondition for this call could not be proved" at each CrashStep(d, p, 0)
    call, and "function precondition could not be proved" at Early's and Late's ensures: an
    empty plan has no write 0, and no crash point after it.
*/

// BEGIN SPEC
function RenamePlan(d: Disk, a: Name, b: Name): seq<Write>
  requires Consistent(d) && a in d[SRC].entries
  ensures InBounds(d, RenamePlan(d, a, b))
// END SPEC
{
  var f := d[SRC].entries[a];
  var t := d[ITAB].inodes;
  var done := PosixRename(d, a, b);
  [Write(ITAB, ITab(t[f := Meta(t[f].nlink + 1, t[f].blocks)])),  // a spare link for f first
   Write(DST, DirB(d[DST].entries[b := f])),
   Write(SRC, DirB(d[SRC].entries - {a})),
   Write(ITAB, done[ITAB]),                                       // f back down; g down or freed
   Write(BMAP, done[BMAP])]                                       // g's blocks, once g is gone
}

/* SKELETON · RenameDone
  Apply peels the FRONT of the plan, but a crash point cuts it at the END: Crash(d, p, k) is
  Apply(d, p[..k]). The milestones ApplySnoc and CrashStep turn one into the other, once for
  every proof about the plan.
  1. ApplySnoc is an induction on ws. Its recursive call will pass a new disk (the disk after
     ws[0]), not a smaller one, so the default termination measure fails. Add a decreases
     clause on the plan, on its own line under the ensures.                                R1
  2. ApplySnoc's body: for a nonempty ws, Apply(d, ws + [w]) unfolds by itself to the disk after
     ws[0] and the rest (ws + [w])[1..]; assert that rest is ws[1..] + [w], then call ApplySnoc
     on the disk after ws[0], ws[1..] and w: the induction hypothesis.                     R2
  3. CrashStep: the first k + 1 writes are the first k followed by write k. Assert that, then
     call ApplySnoc on ws[..k] and ws[k].                                                  R3
  4. RenameDone: name p := RenamePlan(d, a, b) and call CrashStep(d, p, j) for j = 0, 1, 2, 3, 4.
     Each call adds one write; with step 3 of SKELETON · RenamePlan, the last disk is
     PosixRename(d, a, b) block by block, and the verifier compares the four blocks itself.
  5. The last call is about Crash(d, p, 5) = Apply(d, p[..5]), the goal about Apply(d, p). p has
     5 writes, but p[..5] and p are different terms: assert that they are equal.           R3
  Checkpoints (each one change to the solution). RenameDone empty, without one of the calls at
  1, 2, 3 or 4, or without the step-5 assert: "a postcondition could not be proved on this
  return path", related location its ensures. The call at 0 may go: one write unfolds by
  itself. ApplySnoc empty: that error at its body; without the step-2 assert or the call: that
  error at the `if`. Without step 1: "cannot prove termination; try supplying a decreases
  clause", at the recursive call. CrashStep without its assert or its call: the postcondition
  error, related location its ensures.
*/

// BEGIN SPEC
lemma RenameDone(d: Disk, a: Name, b: Name)
  requires Consistent(d) && a in d[SRC].entries
  requires b in d[DST].entries ==> d[DST].entries[b] != d[SRC].entries[a]
  ensures Apply(d, RenamePlan(d, a, b)) == PosixRename(d, a, b)
// END SPEC
{
  var p := RenamePlan(d, a, b);
  CrashStep(d, p, 0);
  CrashStep(d, p, 1);
  CrashStep(d, p, 2);
  CrashStep(d, p, 3);
  CrashStep(d, p, 4);
  assert p[..5] == p;
}

/* SKELETON · RenameCrashSafe
  Split the crash points into two phases, the milestones Early (a crash after 0 to 3 writes:
  the directories change, the inode table holds f's raised nlink) and Late (after 4 or 5: the
  clean-up). Then the body is one if: k <= 3 calls Early, otherwise Late.
  1. The counting lemmas. Names is opaque: reveal it inside these three, and nowhere else.  R4
     NamesPut (milestone): how |Names(m, i)| changes under m[n := v]. Three cases: n stops
     naming i, n starts naming i, or neither. In each, assert the set equation (Names(m, i)
     minus {n}, plus {n}, or unchanged); the size follows by itself.                     R5, W1
     NamesDel, your own, next to it, for removing n: ensures |Names(m - {n}, i)| ==
     |Names(m, i)| - (if n in m && m[n] == i then 1 else 0). Two cases, the same way.      R5
     Named, your own: requires n in m, ensures |Names(m, m[n])| >= 1. Mention the member.  R6
  2. Early: name p, src, dst and f, and call CrashStep(d, p, j) for j = 0, 1, 2. With those
     facts the verifier works out Crash(d, p, k) for each k <= 3 by itself. Name it c.
  3. The counts. c's directories are src or src - {a}, and dst or dst[b := f]. Call
     NamesPut(dst, b, f, i) and NamesDel(src, a, i): the verifier picks the line that applies.
     At i = f the two calls give Count(c, f) >= 1: a size is a nat, so NamesDel's "minus 1" at
     f already says src named f at least once.
  4. LeakOnly's link clause is a forall over the inode table: prove it with a forall statement
     over i: Ino | i in c[ITAB].inodes whose body makes the two calls at i. The other clauses
     need no step, and neither does Preserved.                                                R7
  5. Late: the same, with CrashStep for j = 0 to 4. One more case: g freed (b was in dst, and
     g's nlink in d was at most 1). g has left the inode table, so the entry clauses need "no
     entry names g". The two calls at g say Count(c, g) is 0; then one forall statement per
     directory, ensures c[SRC].entries[n] != g (and the same for DST), calls Named in its body.
                                                                                   R6, R7, W2
  Checkpoints (each one change to the solution). The body without its else (Early for every
  k): "a precondition for this call could not be proved" at the call, related location
  requires k <= 3. NamesPut without its reveal: "assertion might not hold" at its three set
  equations, plus the postcondition error; without one of its asserts: "a postcondition could
  not be proved on this return path" at that branch. Named without its assert: the
  postcondition error; without its reveal: "assertion might not hold" at the assert. Early
  without one of its CrashStep calls: five errors on the forall statement's line, the first
  "destructor 'inodes' can only be applied to datatype values constructed by 'ITab'": the
  verifier no longer knows what c is. Without the NamesPut or the NamesDel call at f: the
  postcondition error, related location ensures Count(…) >= 1 (Late verifies without its
  NamesDel call at f). Without the forall statement:
  the postcondition error, related location ensures LeakOnly(…) and LeakOnly's link clause;
  without either call in its body: "possible violation of postcondition of forall statement".
  Late without the two calls at g, or without only the NamesPut call at g: that forall error
  at both directory forall statements (NamesPut's "minus 1" is what says dst named g, which
  pins both of g's counts); without only the NamesDel call at g: that forall error at the src
  forall statement only.
*/

// BEGIN SPEC
lemma RenameCrashSafe(d: Disk, a: Name, b: Name, k: nat)
  requires Consistent(d) && a in d[SRC].entries
  requires b in d[DST].entries ==> d[DST].entries[b] != d[SRC].entries[a]
  requires k <= |RenamePlan(d, a, b)|
  ensures LeakOnly(Crash(d, RenamePlan(d, a, b), k))
  ensures Preserved(d, Crash(d, RenamePlan(d, a, b), k), a, b)
  ensures Count(Crash(d, RenamePlan(d, a, b), k), d[SRC].entries[a]) >= 1
  ensures b in d[DST].entries ==> b in Crash(d, RenamePlan(d, a, b), k)[DST].entries
// END SPEC
{
  if k <= 3 {
    Early(d, a, b, k);
  } else {
    Late(d, a, b, k);
  }
}

// MILESTONE (optional: change or delete)
// One more write at the end: apply the others, then overwrite one block.
lemma {:induction false} ApplySnoc(d: Disk, ws: seq<Write>, w: Write)
  requires InBounds(d, ws) && w.addr < |d|
  ensures InBounds(d, ws + [w])
  ensures Apply(d, ws + [w]) == Apply(d, ws)[w.addr := w.val]
  decreases ws
{
  if |ws| > 0 {
    assert (ws + [w])[1..] == ws[1..] + [w];
    ApplySnoc(d[ws[0].addr := ws[0].val], ws[1..], w);
  }
}

// MILESTONE (optional: change or delete)
// The disk after k + 1 writes is the disk after k writes with write k done.
lemma CrashStep(d: Disk, ws: seq<Write>, k: nat)
  requires InBounds(d, ws) && k < |ws|
  ensures Crash(d, ws, k + 1) == Crash(d, ws, k)[ws[k].addr := ws[k].val]
{
  assert ws[..k + 1] == ws[..k] + [ws[k]];
  ApplySnoc(d, ws[..k], ws[k]);
}

// MILESTONE (optional: change or delete)
// Pointing name n at v: i loses n if n named it, and gains n if v is i.
lemma NamesPut(m: map<Name, Ino>, n: Name, v: Ino, i: Ino)
  ensures |Names(m[n := v], i)| ==
          |Names(m, i)| - (if n in m && m[n] == i then 1 else 0) + (if v == i then 1 else 0)
{
  reveal Names();
  if n in m && m[n] == i && v != i {
    assert Names(m[n := v], i) == Names(m, i) - {n};
  } else if !(n in m && m[n] == i) && v == i {
    assert Names(m[n := v], i) == Names(m, i) + {n};
  } else {
    assert Names(m[n := v], i) == Names(m, i);
  }
}

// Removing name n: i loses n if n named it.
lemma NamesDel(m: map<Name, Ino>, n: Name, i: Ino)
  ensures |Names(m - {n}, i)| == |Names(m, i)| - (if n in m && m[n] == i then 1 else 0)
{
  reveal Names();
  if n in m && m[n] == i {
    assert Names(m - {n}, i) == Names(m, i) - {n};
  } else {
    assert Names(m - {n}, i) == Names(m, i);
  }
}

// An inode that an entry names has a count of at least 1.
lemma Named(m: map<Name, Ino>, n: Name)
  requires n in m
  ensures |Names(m, m[n])| >= 1
{
  reveal Names();
  assert n in Names(m, m[n]);
}

// MILESTONE (optional: change or delete)
// The directory phase: a crash after 0 to 3 writes.
lemma Early(d: Disk, a: Name, b: Name, k: nat)
  requires Consistent(d) && a in d[SRC].entries
  requires b in d[DST].entries ==> d[DST].entries[b] != d[SRC].entries[a]
  requires k <= 3
  ensures LeakOnly(Crash(d, RenamePlan(d, a, b), k))
  ensures Preserved(d, Crash(d, RenamePlan(d, a, b), k), a, b)
  ensures Count(Crash(d, RenamePlan(d, a, b), k), d[SRC].entries[a]) >= 1
  ensures b in d[DST].entries ==> b in Crash(d, RenamePlan(d, a, b), k)[DST].entries
{
  var p := RenamePlan(d, a, b);
  var src := d[SRC].entries;
  var dst := d[DST].entries;
  var f := src[a];
  CrashStep(d, p, 0);
  CrashStep(d, p, 1);
  CrashStep(d, p, 2);
  var c := Crash(d, p, k);
  NamesPut(dst, b, f, f);
  NamesDel(src, a, f);
  forall i: Ino | i in c[ITAB].inodes ensures c[ITAB].inodes[i].nlink >= Count(c, i) {
    NamesPut(dst, b, f, i);
    NamesDel(src, a, i);
  }
}

// MILESTONE (optional: change or delete)
// The clean-up phase: a crash after 4 or 5 writes.
lemma Late(d: Disk, a: Name, b: Name, k: nat)
  requires Consistent(d) && a in d[SRC].entries
  requires b in d[DST].entries ==> d[DST].entries[b] != d[SRC].entries[a]
  requires 4 <= k <= 5
  ensures LeakOnly(Crash(d, RenamePlan(d, a, b), k))
  ensures Preserved(d, Crash(d, RenamePlan(d, a, b), k), a, b)
  ensures Count(Crash(d, RenamePlan(d, a, b), k), d[SRC].entries[a]) >= 1
  ensures b in d[DST].entries ==> b in Crash(d, RenamePlan(d, a, b), k)[DST].entries
{
  var p := RenamePlan(d, a, b);
  var src := d[SRC].entries;
  var dst := d[DST].entries;
  var f := src[a];
  CrashStep(d, p, 0);
  CrashStep(d, p, 1);
  CrashStep(d, p, 2);
  CrashStep(d, p, 3);
  CrashStep(d, p, 4);
  var c := Crash(d, p, k);
  NamesPut(dst, b, f, f);
  NamesDel(src, a, f);
  forall i: Ino | i in c[ITAB].inodes ensures c[ITAB].inodes[i].nlink >= Count(c, i) {
    NamesPut(dst, b, f, i);
    NamesDel(src, a, i);
  }
  if b in dst && d[ITAB].inodes[dst[b]].nlink <= 1 {
    // WHY: g is freed, so no entry may name it any more: its count is 0.
    var g := dst[b];
    NamesPut(dst, b, f, g);
    NamesDel(src, a, g);
    forall n: Name | n in c[SRC].entries ensures c[SRC].entries[n] != g {
      Named(c[SRC].entries, n);
    }
    forall n: Name | n in c[DST].entries ensures c[DST].entries[n] != g {
      Named(c[DST].entries, n);
    }
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Order the writes by the two soft-updates rules of SKELETON · RenamePlan. The proofs walk
    the plan one write at a time with CrashStep (R1, R2, R3), count entries by set equations
    under a reveal (R4, R5, R6, W1), and prove LeakOnly's foralls with forall statements (R7,
    W2).
H2. Plan: f's nlink up, then dst with b := f, then src without a, then the inode table and the
    bitmap of PosixRename(d, a, b). RenameDone: CrashStep at 0 to 4, then p[..5] == p. Early and
    Late: CrashStep at 0 to 2 (0 to 4), NamesPut and NamesDel at f, and a forall statement over
    c's inode table whose body calls both at i. Late's freed g: both calls at g, then a forall
    statement per directory calling Named. RenameCrashSafe: Early when k <= 3, else Late.
H3. var f := d[SRC].entries[a]; var t := d[ITAB].inodes; var done := PosixRename(d, a, b);
    [Write(ITAB, ITab(t[f := Meta(t[f].nlink + 1, t[f].blocks)])),
     Write(DST, DirB(d[DST].entries[b := f])), Write(SRC, DirB(d[SRC].entries - {a})),
     Write(ITAB, done[ITAB]), Write(BMAP, done[BMAP])]
    ApplySnoc: decreases ws, then if |ws| > 0 { assert (ws + [w])[1..] == ws[1..] + [w];
      ApplySnoc(d[ws[0].addr := ws[0].val], ws[1..], w); }
    CrashStep: assert ws[..k + 1] == ws[..k] + [ws[k]]; ApplySnoc(d, ws[..k], ws[k]);
    NamesPut: reveal Names(); then, per case, assert Names(m[n := v], i) == Names(m, i) - {n};
      (or + {n}, or == Names(m, i)). NamesDel(m, n, i), ensures
      |Names(m - {n}, i)| == |Names(m, i)| - (if n in m && m[n] == i then 1 else 0): reveal
      Names(); then assert Names(m - {n}, i) == Names(m, i) - {n}; (or == Names(m, i)).
      Named: reveal Names(); assert n in Names(m, m[n]);
    Early: var c := Crash(d, p, k); NamesPut(dst, b, f, f); NamesDel(src, a, f);
      forall i: Ino | i in c[ITAB].inodes ensures c[ITAB].inodes[i].nlink >= Count(c, i) {
        NamesPut(dst, b, f, i); NamesDel(src, a, i); }
    Late, if b in dst && d[ITAB].inodes[dst[b]].nlink <= 1: var g := dst[b];
      NamesPut(dst, b, f, g); NamesDel(src, a, g);
      forall n: Name | n in c[SRC].entries ensures c[SRC].entries[n] != g {
        Named(c[SRC].entries, n); }            (and the same for c[DST])
*/
