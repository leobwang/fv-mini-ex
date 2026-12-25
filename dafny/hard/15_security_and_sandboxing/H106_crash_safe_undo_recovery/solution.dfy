// H106 | Crash-safe patch rollback | 45-90 min | crash model, undo log, idempotent recovery, generalized induction, bounded map comprehension, witness with :|, fold over crash points, sandbox
// GOAL
//   M177's model, unchanged: an FS maps each file's Path to its contents; an untrusted agent
//   sends any sequence of Ops (Write(p, data), Delete(p)); UndoFor(fs, o) is o's undo record,
//   the before-image of o's path (Restore(p, old contents), or Remove(p) if p was no file);
//   Run(fs0, ops) applies ops oldest first and returns (final FS, log), and Rollback(s, log)
//   applies the records of log to s newest first. Now the machine may crash. Its durable steps
//   are atomic (no torn writes): for each op, append its record UndoFor(current FS, op) to the
//   log, then apply the op; recovery applies the whole durable log newest first, one record per
//   step, and the log is truncated only after recovery ends. A crash may come between any two
//   durable steps, recovery included, any number of times; after it the disk holds exactly what
//   the durable steps so far produced. CrashState(fs0, ops, S, L): disk S with log L is where
//   the forward phase can crash: after k ops, (S, L) == Run(fs0, ops[..k]), or with op k's
//   record appended but op k not applied. A crash during a recovery that started from disk s,
//   after the newest j records of L were undone, leaves Rollback(s, L[|L| - j..]), the log
//   still L. Partial(S, L, js) is the disk after recovery crashed at the points js, one after
//   another (each j <= |L|). The attacker picks ops and the whole crash schedule (k, the kind of
//   state, js). Prove Recovery: one complete recovery from any of these states gives back fs0
//   exactly. The lesson: a full undo by before-images writes, on every path L touches, its
//   oldest before-image, whatever the disk holds there, so a recovery that crashes and restarts
//   from the whole log needs no compensation log records (CLRs). Contrast topic 14's H102
//   (ARIES-style): its recovery first redoes the log from the page's LSN and undoes only the
//   unfinished transactions, so each undo step is itself logged as a CLR, which redo replays
//   and which marks the update as already undone. All spec functions are ghost.
//   The milestones carry {:induction false}: Dafny's automatic induction is off, so each
//   induction hypothesis is a recursive call you write.
//
// GUIDE
//   Entries R1–R4 and W1–W3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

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

ghost predicate CrashState(fs0: FS, ops: seq<Op>, S: FS, L: seq<Undo>)
{
  exists k :: 0 <= k <= |ops| && S == Run(fs0, ops[..k]).0 &&
    (L == Run(fs0, ops[..k]).1 || (k < |ops| && L == Run(fs0, ops[..k]).1 + [UndoFor(S, ops[k])]))
}

ghost function Partial(s: FS, L: seq<Undo>, js: seq<nat>): FS
  requires forall i | 0 <= i < |js| :: js[i] <= |L|
  decreases |js|
{
  if |js| == 0 then s else Partial(Rollback(s, L[|L| - js[0]..]), L, js[1..])
}
// END SPEC

/* SKELETON · Recovery
  Prove the milestones first; they sit after Recovery's body, in this order.
  1. Overlay: its body is a map comprehension. Dafny accepts one only when the keys range over
     a finite set built from sets you have: here s's keys outside T together with fs0's keys
     inside T (set operations on .Keys and T). The value is fs0's on T and s's elsewhere.
     OverlayAgree then verifies with its empty body: that is the check that Overlay is right.  R1
  2. RollbackCons: M177's helper (the front record is undone last), with M177's proof.        M177
  3. Key: what a full rollback does from ANY tree s, not only from the tree Run produced.
     Induction on ops as in M177: in the case |ops| > 0, RollbackCons at the recursive Run
     result, then the induction hypothesis. In that call the tree being rolled back stays s;
     only the starting tree moves on, to the tree after ops[0]. The paths touched by a log with
     one record in front need no step.                                                         W1, R2
  4. RunAgrees: running ops changes nothing outside the paths its log touches. The same
     induction, without RollbackCons.                                                          R2
  5. PartialAgrees: "agrees with fs0 outside the paths L touches" survives every crash during
     recovery. Induction on js. A crashed recovery is a rollback by a suffix of L, so first
     state and prove a helper of your own: a rollback changes nothing outside the paths its log
     touches (induction on the log from its back, as Rollback unfolds; give it
     {:induction false} and a decreases like the milestones). In the case |js| > 0: the helper
     at that suffix, then the induction hypothesis at the tree the crash left. The paths a
     suffix of L touches are among L's with no step.                                           W2, W3, R2
  6. Recovery: name the crash point. Copy CrashState's body into a var k :| …, with the bound
     check on k first, and name the log of the k finished ops.                                 R3
  7. The disk S agrees with fs0 outside what that log touches (step 4), so also outside what L
     touches (L touches at least as much, with no step); step 5 carries this to the tree the
     crashed recoveries left, Partial(S, L, js). Name that tree.                               R2
  8. Split on the kind of crash state, testing L against the log of step 6. Equal: Key at the
     tree of step 7 gives an Overlay, and OverlayAgree turns it into fs0. Otherwise L is that log
     with op k's record appended, and Rollback undoes that NEWEST record first by itself: call
     Key at the tree after that one record, then OverlayAgree there. Its requires holds by
     itself: the record holds S's contents at op k's path, which is fs0's unless the shorter
     log touches that path.                                                                    R4
  Checkpoints. An empty body: one error, "a postcondition could not be proved on this return
  path", at the opening brace, related location the ensures. Without the RunAgrees call: "a
  precondition for this call could not be proved" at the PartialAgrees call, related location
  its requires with AgreeOutside. Without the PartialAgrees call: that error at both OverlayAgree
  calls. Without Key in a case: the postcondition error at that case's `if` or `else`. Without
  OverlayAgree in the second case: "Verification out of resource (Recovery)", the map equality
  is too much for this lemma's large context, while OverlayAgree's own empty body proves it (in
  the first case the verifier happens to manage without the call). Key at the tree of step 7
  in the second case: out of resource as well. Key on ops[..k + 1]: the postcondition error at
  `else`, since Dafny does not know that L is Run's log of the first k + 1 ops (true, but it
  needs a lemma of your own about Run on ops[..k + 1]; the peel of step 8 needs none).
  The var k :| … with the bound check after the slice: "upper bound below lower bound or above
  length of sequence" at ops[..k]. In Key, without the RollbackCons call or the induction
  hypothesis, or with the hypothesis at a tree other than s: the postcondition error at
  `if |ops| > 0`. Overlay as map p | (p in s && p !in T) || (p in fs0 && p in T) :: …: rejected
  before verification, "the result of a map comprehension must be finite, but Dafny's
  heuristics can't figure out how to produce a bounded set of values for 'p'". In
  PartialAgrees, without the helper call: the precondition error at the recursive call.
*/

// BEGIN SPEC
lemma Recovery(fs0: FS, ops: seq<Op>, S: FS, L: seq<Undo>, js: seq<nat>)
  requires CrashState(fs0, ops, S, L)
  requires forall i | 0 <= i < |js| :: js[i] <= |L|
  ensures Rollback(Partial(S, L, js), L) == fs0
// END SPEC
{
  var k :| 0 <= k <= |ops| && S == Run(fs0, ops[..k]).0 &&
    (L == Run(fs0, ops[..k]).1 || (k < |ops| && L == Run(fs0, ops[..k]).1 + [UndoFor(S, ops[k])]));
  var L0 := Run(fs0, ops[..k]).1;
  RunAgrees(fs0, ops[..k]);
  PartialAgrees(fs0, L, S, js);
  var X := Partial(S, L, js);
  if L == L0 {
    Key(fs0, ops[..k], X);
    OverlayAgree(X, fs0, Touched(L0));
  } else {
    var u := UndoFor(S, ops[k]);
    Key(fs0, ops[..k], ApplyUndo(X, u));
    OverlayAgree(ApplyUndo(X, u), fs0, Touched(L0));  // WHY: the map equality in its own small context
  }
}

// MILESTONE (optional: change or delete; Key, RunAgrees and PartialAgrees use Touched)
// Touched(log): the paths log has a record for. AgreeOutside(a, b, T): a and b have the same
// files, with the same contents, at every path outside T. Overlay(s, fs0, T): fs0 at the paths
// of T and s at every other path (a path that is no file there is no file in the result).
// OverlayAgree is the check of Overlay: once Overlay is right, its empty body verifies.
ghost function Touched(log: seq<Undo>): set<Path>
{
  set u | u in log :: u.p
}

ghost predicate AgreeOutside(a: FS, b: FS, T: set<Path>)
{
  forall p :: p !in T ==> (p in a <==> p in b) && (p in a ==> a[p] == b[p])
}

ghost function Overlay(s: FS, fs0: FS, T: set<Path>): FS
{
  map p | p in (s.Keys - T) + (fs0.Keys * T) :: if p in T then fs0[p] else s[p]
}

lemma OverlayAgree(s: FS, fs0: FS, T: set<Path>)
  requires AgreeOutside(s, fs0, T)
  ensures Overlay(s, fs0, T) == fs0
{
}

// MILESTONE (optional: change or delete)
// M177's bridge: the record in front is undone last.
lemma {:induction false} RollbackCons(s: FS, u: Undo, log: seq<Undo>)
  ensures Rollback(s, [u] + log) == ApplyUndo(Rollback(s, log), u)
  decreases |log|
{
  if |log| > 0 {
    assert ([u] + log)[..|log|] == [u] + log[..|log| - 1];
    RollbackCons(ApplyUndo(s, log[|log| - 1]), u, log[..|log| - 1]);
  }
}

// MILESTONE (optional: change or delete)
// Rolling back Run's log from ANY tree s puts fs0's contents on every touched path and leaves
// s on the others.
lemma {:induction false} Key(fs0: FS, ops: seq<Op>, s: FS)
  ensures Rollback(s, Run(fs0, ops).1) == Overlay(s, fs0, Touched(Run(fs0, ops).1))
  decreases |ops|
{
  if |ops| > 0 {
    var rest := Run(Apply(fs0, ops[0]), ops[1..]);
    RollbackCons(s, UndoFor(fs0, ops[0]), rest.1);
    Key(Apply(fs0, ops[0]), ops[1..], s);  // WHY: same s; only the starting tree moves on
  }
}

// MILESTONE (optional: change or delete)
// The ops change nothing outside the paths their log touches.
lemma {:induction false} RunAgrees(fs0: FS, ops: seq<Op>)
  ensures AgreeOutside(Run(fs0, ops).0, fs0, Touched(Run(fs0, ops).1))
  decreases |ops|
{
  if |ops| > 0 {
    RunAgrees(Apply(fs0, ops[0]), ops[1..]);
  }
}

// MILESTONE (optional: change or delete)
// Crashes during recovery keep "agrees with fs0 outside the paths L touches".
lemma {:induction false} PartialAgrees(fs0: FS, L: seq<Undo>, s: FS, js: seq<nat>)
  requires forall i | 0 <= i < |js| :: js[i] <= |L|
  requires AgreeOutside(s, fs0, Touched(L))
  ensures AgreeOutside(Partial(s, L, js), fs0, Touched(L))
  decreases |js|
{
  if |js| > 0 {
    RollbackOutside(s, L[|L| - js[0]..]);
    PartialAgrees(fs0, L, Rollback(s, L[|L| - js[0]..]), js[1..]);
  }
}

// The helper of step 5: a rollback changes nothing outside the paths its log touches.
lemma {:induction false} RollbackOutside(s: FS, log: seq<Undo>)
  ensures AgreeOutside(Rollback(s, log), s, Touched(log))
  decreases |log|
{
  if |log| > 0 {
    RollbackOutside(ApplyUndo(s, log[|log| - 1]), log[..|log| - 1]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Recovery restarts from the whole log L any number of times, so look for one fact that every
    tree on the way keeps: it agrees with fs0 outside the paths L touches (RunAgrees, then
    PartialAgrees). Key turns that fact into "a full rollback gives fs0" (OverlayAgree).
H2. Key: induction on ops with RollbackCons and the induction hypothesis at the SAME tree s
    (W1). PartialAgrees: induction on js with a helper "a rollback changes nothing outside the
    paths its log touches" (W2, W3). Recovery: var k :| … (R3), then a case split on the kind
    of crash state; in the second case the appended record is undone first (R4), so Key goes
    at the tree after it. Follow each Key call by OverlayAgree.
H3. Overlay:  map p | p in (s.Keys - T) + (fs0.Keys * T) :: if p in T then fs0[p] else s[p]
    helper:   lemma {:induction false} RollbackOutside(s: FS, log: seq<Undo>)
                ensures AgreeOutside(Rollback(s, log), s, Touched(log))
                decreases |log|
    Recovery: var k :| …; var L0 := Run(fs0, ops[..k]).1;
              RunAgrees(fs0, ops[..k]); PartialAgrees(fs0, L, S, js); var X := Partial(S, L, js);
              if L == L0 { Key(fs0, ops[..k], X); OverlayAgree(X, fs0, Touched(L0)); }
              else { var u := UndoFor(S, ops[k]);
                     Key(fs0, ops[..k], ApplyUndo(X, u)); OverlayAgree(ApplyUndo(X, u), fs0, Touched(L0)); }
*/
