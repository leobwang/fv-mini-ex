// M177 | Undo log restores the file tree | 8-12 min | map update and removal, back-recursive spec, cons lemma, induction, decreases, sandbox
// GOAL
//   The rollback leg of a generate -> check -> rollback agent loop. A Path is a list of names
//   and an FS maps each file's Path to its contents (directories are implicit). An untrusted
//   agent sends ANY sequence of Ops: Write(p, data) creates file p or overwrites it with data;
//   Delete(p) removes p (nothing happens if p is absent). Apply(fs, o) does one Op. Before each
//   Op the sandbox logs its undo record, the BEFORE-IMAGE of p: UndoFor(fs, o) is
//   Restore(p, old contents) when p is a file of fs, else Remove(p). ApplyUndo(fs, u) does one
//   record. Run(fs, ops) applies ops oldest first and returns (final FS, log), log[i] being the
//   record for ops[i]; Rollback(s, log) applies the records of log to s newest first. Prove that
//   rolling back the whole log gives back the starting tree exactly. No crashes here: the
//   rollback runs to its end (H106 adds crashes). All spec functions are ghost. The lemma is
//   {:induction false}: Dafny's automatic induction is off, so the induction hypothesis is a
//   recursive call you write.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · RollbackRestores
  1. Induction on ops: split on |ops| == 0 (that case needs no proof code) and |ops| > 0.      R4
  2. For |ops| > 0, Run unfolds one op by itself: its tree and log come from Run on the tree
     after ops[0] and the rest ops[1..], with ops[0]'s undo record put in FRONT of that log.
     Naming that recursive result with a var keeps the calls short.                           R4
  3. Rollback takes records from the BACK of the log, so nothing is known about Rollback of a
     log with one record put in front. State a helper lemma about exactly that term: Rollback
     of (record + log) in terms of Rollback of log alone. (Which record is undone last?)
     Prove it by induction on the log. With the tree as first parameter, the default measure
     fails because the tree changes in the recursive call: add a decreases on the log's length
     (or make the log the first parameter). And Rollback of (record + log) unfolds by one
     record only after a sequence-equality step that names what is left of (record + log)
     once its last record is gone.                                                           W1 (R2, R3)
  4. Back in step 2's case: call the helper at the recursive result and ops[0]'s record, and
     the induction hypothesis on the tree after ops[0] and ops[1..] (either order). Undoing a
     single op is then left, and the verifier knows that by itself.                           R1, R4
  Checkpoints. Empty body: "a postcondition could not be proved on this return path" at the
  body's opening brace, with the ensures as related location. Step 4 without the helper
  call, or without the induction hypothesis: the same error at if |ops| > 0. In the
  reference helper: without the decreases, "cannot prove termination; try supplying a
  decreases clause" at its recursive call; without the sequence-equality step, the
  postcondition error at its if |log| > 0. A helper that undoes the front record FIRST is
  false: the postcondition error on the helper, and on the main lemma.
*/

// BEGIN SPEC
type Path = seq<string>
type FS = map<Path, seq<int>>

datatype Op = Write(p: Path, data: seq<int>) | Delete(p: Path)
datatype Undo = Restore(p: Path, data: seq<int>) | Remove(p: Path)

ghost function Apply(fs: FS, o: Op): FS
{
  match o
  case Write(p, d) => fs[p := d]
  case Delete(p) => fs - {p}
}

ghost function UndoFor(fs: FS, o: Op): Undo
{
  if o.p in fs then Restore(o.p, fs[o.p]) else Remove(o.p)
}

ghost function ApplyUndo(fs: FS, u: Undo): FS
{
  match u
  case Restore(p, d) => fs[p := d]
  case Remove(p) => fs - {p}
}

ghost function Run(fs: FS, ops: seq<Op>): (FS, seq<Undo>)
  decreases |ops|
{
  if |ops| == 0 then (fs, [])
  else
    var rest := Run(Apply(fs, ops[0]), ops[1..]);
    (rest.0, [UndoFor(fs, ops[0])] + rest.1)
}

ghost function Rollback(s: FS, log: seq<Undo>): FS
  decreases |log|
{
  if |log| == 0 then s else Rollback(ApplyUndo(s, log[|log| - 1]), log[..|log| - 1])
}

lemma {:induction false} RollbackRestores(fs: FS, ops: seq<Op>)
  ensures Rollback(Run(fs, ops).0, Run(fs, ops).1) == fs
  decreases |ops|
// END SPEC
{
  if |ops| > 0 {
    var rest := Run(Apply(fs, ops[0]), ops[1..]);
    RollbackCons(rest.0, UndoFor(fs, ops[0]), rest.1);
    RollbackRestores(Apply(fs, ops[0]), ops[1..]);
  }
}

lemma {:induction false} RollbackCons(s: FS, u: Undo, log: seq<Undo>)
  ensures Rollback(s, [u] + log) == ApplyUndo(Rollback(s, log), u)
  decreases |log|
{
  if |log| > 0 {
    assert ([u] + log)[..|log|] == [u] + log[..|log| - 1];  // WHY: Rollback peels the LAST record
    RollbackCons(ApplyUndo(s, log[|log| - 1]), u, log[..|log| - 1]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Run puts each undo record at the FRONT of the log; Rollback takes records from the BACK.
    The induction on ops (R4) gets stuck on Rollback of [record] + log: state a helper lemma
    about exactly that term, as W1 does for Unwind.
H2. The helper says the front record is undone LAST, after the rest of the log. Prove it by
    induction on the log (R3: decreases |log| and a recursive call); the R2 step splits
    [u] + log without its last record. In the main lemma's case |ops| > 0, call the helper at
    the recursive Run result, then the induction hypothesis; undoing one op is automatic (R1).
H3. lemma {:induction false} RollbackCons(s: FS, u: Undo, log: seq<Undo>)
      ensures Rollback(s, [u] + log) == ApplyUndo(Rollback(s, log), u)
      decreases |log|
    its case |log| > 0:  assert ([u] + log)[..|log|] == [u] + log[..|log| - 1];
                         RollbackCons(ApplyUndo(s, log[|log| - 1]), u, log[..|log| - 1]);
    main case |ops| > 0: var rest := Run(Apply(fs, ops[0]), ops[1..]);
                         RollbackCons(rest.0, UndoFor(fs, ops[0]), rest.1);
                         RollbackRestores(Apply(fs, ops[0]), ops[1..]);
*/
