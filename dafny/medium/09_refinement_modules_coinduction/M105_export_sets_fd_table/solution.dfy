// M105 | Opaque handles with named export sets | 10-15 min | named export set, opaque type, import M`E, lemma call
// GOAL
//   Model a process's file-descriptor table. A descriptor (fd) is a nat naming an open file. In
//   Table(open, next), open is the set of open fds and next is the next fd to hand out. next only
//   grows, so a closed fd is never handed out again (unlike POSIX open(), which reuses the lowest
//   free fd). Init() has 0, 1, 2 open (stdin, stdout, stderr). Open(t) returns the pair (new table,
//   new fd), whose parts are Open(t).0 and Open(t).1. Close(t, fd) closes fd. IsOpen(t, fd) tells
//   whether fd is open, and Valid(t) is the table's invariant. Write those five bodies so that the
//   frozen lemmas with empty bodies verify: InitSpec, OpenSpec and CloseSpec in FdTable, and the
//   three lemmas of Fsck, which reads the fields through export set Debug. Then prove
//   Shell.TwoFiles, which imports export set Public: there Table is opaque (no fields, no
//   constructor) and every body is hidden.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration with a hole below has a SKELETON: the order in which those entries are used.

/* SKELETON · Valid
  1. Valid is the invariant that makes Open safe: on every table that Init, Open and Close can
     reach, the fd Open hands out must not be open yet. Fsck.ValidBoundsOpen states, on the
     fields, the property Valid must give.                                                   R1
  2. Export set Debug REVEALS Valid (R1), so Fsck's frozen lemmas see this body. Public only
     PROVIDES it (R2): Shell never sees the body.                                            R1, R2
  Checkpoint. The stub body true (with the other four bodies written): two errors, "a
  postcondition could not be proved on this return path", in OpenSpec (at !IsOpen(t, Open(t).1))
  and in ValidBoundsOpen (at the forall of its ensures).
*/

// BEGIN SPEC
module FdTable {
  export Public provides Table, Valid, Init, Open, Close, IsOpen, InitSpec, OpenSpec, CloseSpec
  export Debug reveals Table, Valid, IsOpen, Init, Open, Close

  datatype Table = Table(open: set<nat>, next: nat)

  ghost predicate Valid(t: Table)
// END SPEC
  {
    forall fd :: fd in t.open ==> fd < t.next
  }

/* SKELETON · IsOpen
  1. Fsck.IsOpenReadsSet fixes what IsOpen means on the fields; Debug reveals this body to it.  R1
  Checkpoint. The stub body false: three errors, "a postcondition could not be proved on this
  return path": in InitSpec (at the forall of its second ensures), in OpenSpec (at
  IsOpen(Open(t).0, Open(t).1); related location: false) and in IsOpenReadsSet (at the <==>).
*/

// BEGIN SPEC
  predicate IsOpen(t: Table, fd: nat)
// END SPEC
  {
    fd in t.open
  }

/* SKELETON · Init
  1. InitSpec says which fds are open at the start, Fsck.NextIsCounter where next starts. Inside
     FdTable every body is visible, so InitSpec is checked against this body directly.          R2
  Checkpoints. The stub Table({}, 0): two errors, "a postcondition could not be proved on this
  return path", in InitSpec (at the forall of its second ensures) and in NextIsCounter (at
  D.Init().next == 3). Table({0, 1, 2}, 0): the InitSpec error moves to Valid(Init()).
*/

// BEGIN SPEC
  function Init(): Table
// END SPEC
  {
    Table({0, 1, 2}, 3)
  }

/* SKELETON · Open
  1. OpenSpec says how the open set changes, Fsck.NextIsCounter which fd is handed out and where
     next goes. Build the pair as Tick does in the guide's Gauge (R4).                          R4
  Checkpoints. Forgetting to move next: two errors, "a postcondition could not be proved on this
  return path", in OpenSpec (at Valid(Open(t).0)) and in NextIsCounter (at
  D.Open(t).0.next == t.next + 1). The stub (t, 0): four such errors, two in OpenSpec (one per
  side of the && in its second ensures) and two in NextIsCounter (one per side of the &&).
*/

// BEGIN SPEC
  function Open(t: Table): (Table, nat)
// END SPEC
  {
    (Table(t.open + {t.next}, t.next + 1), t.next)
  }

/* SKELETON · Close
  1. CloseSpec says how the open set changes, Fsck.NextIsCounter what happens to next.         R2
  Checkpoint. The stub t: one error in CloseSpec, "a postcondition could not be proved on this
  return path" (at the forall of its second ensures).
*/

// BEGIN SPEC
  function Close(t: Table, fd: nat): Table
// END SPEC
  {
    Table(t.open - {fd}, t.next)
  }

/* SKELETON · TwoFiles
  1. Shell imports FdTable`Public (R2): F.Table is opaque and every body hidden. Every fact
     comes from a call to one of the three exported lemmas.                                  R2
  2. Valid is a token (R3): find which ensures give it and which requires need it, and order
     the calls along the run so that each requires is met, as W1 does with Ok.              R3, W1
  3. A lemma about F.Open(x) speaks about the table and fd that this Open returned, because
     the requires name the parts of each pair (R4). So call it at the table the step STARTS
     from. The Close needs a call too. No assert is needed.                                  R4, W1
  Checkpoints. An empty body: four errors, "a postcondition could not be proved on this return
  path" (2 < a and 2 < b are reported separately). The first link of the Valid chain missing:
  "a precondition for this call could not be proved" at the next call that needs Valid, plus
  postcondition errors at 2 < a and 2 < b. Every link of the chain in place but no call about the
  Close: one postcondition error, at the IsOpen clause.
*/

// BEGIN SPEC
  lemma InitSpec()
    ensures Valid(Init())
    ensures forall x: nat :: IsOpen(Init(), x) <==> x < 3
  {}

  lemma OpenSpec(t: Table)
    requires Valid(t)
    ensures Valid(Open(t).0)
    ensures !IsOpen(t, Open(t).1) && IsOpen(Open(t).0, Open(t).1)
    ensures forall x: nat :: x != Open(t).1 ==> (IsOpen(Open(t).0, x) <==> IsOpen(t, x))
  {}

  lemma CloseSpec(t: Table, fd: nat)
    requires Valid(t)
    ensures Valid(Close(t, fd))
    ensures forall x: nat :: IsOpen(Close(t, fd), x) <==> (IsOpen(t, x) && x != fd)
  {}
}

module Shell {
  import F = FdTable`Public

  lemma TwoFiles(t1: F.Table, a: nat, t2: F.Table, b: nat)
    requires (t1, a) == F.Open(F.Init())
    requires (t2, b) == F.Open(t1)
    ensures 2 < a && 2 < b
    ensures a != b
    ensures F.IsOpen(F.Close(t2, a), b)
// END SPEC
  {
    F.InitSpec();
    F.OpenSpec(F.Init());
    F.OpenSpec(t1);
    F.CloseSpec(t2, a);
  }
}

// BEGIN SPEC
module Fsck {
  import D = FdTable`Debug

  lemma ValidBoundsOpen(t: D.Table)
    requires D.Valid(t)
    ensures forall fd :: fd in t.open ==> fd < t.next
  {}

  lemma IsOpenReadsSet(t: D.Table, fd: nat)
    ensures D.IsOpen(t, fd) <==> fd in t.open
  {}

  lemma NextIsCounter(t: D.Table, fd: nat)
    ensures D.Init().next == 3
    ensures D.Open(t).1 == t.next && D.Open(t).0.next == t.next + 1
    ensures D.Close(t, fd).next == t.next
  {}
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Inside FdTable everything is visible, so the five bodies are one line each, and the frozen
    lemmas in FdTable and Fsck then verify by themselves. In Shell nothing is visible (R2): every
    fact about F.Open, F.Close and F.IsOpen must come from a lemma call, as in W1.
H2. Valid is a token passed from lemma to lemma (R3): InitSpec gives Valid(F.Init()), which
    OpenSpec needs; OpenSpec at F.Init() gives Valid(t1), which the next OpenSpec needs; that
    one gives Valid(t2), which CloseSpec needs. Call each at the table the run reached (R4).
H3. Valid: forall fd :: fd in t.open ==> fd < t.next      Open: (Table(t.open + {t.next}, t.next + 1), t.next)
    TwoFiles: F.InitSpec(); F.OpenSpec(F.Init()); F.OpenSpec(t1); F.CloseSpec(t2, a);
*/
