// H091 | LSM write path and compaction refine a map | 30-50 min | datatypes, match in a lemma, induction with {:induction false}, sequence reshaping, stepping-stone asserts, exists witness, map override, refinement, tombstone, LSM tree, milestones
// GOAL
//   M155's LSM tree, now with its write path. A run maps keys to an Entry: Put(v) (the key was
//   written with value v) or Del (a tombstone: the key was deleted). Apply(m, run) lays one run
//   over a map m, and Logical(runs) lays the runs over map[] from the oldest (the last) to the
//   newest (runs[0]), so the newest entry for a key wins; both are copied from M155. The state
//   LSM(mem, runs) is the memtable mem (the in-memory run that takes every write, newer than all
//   runs) above the on-disk runs; Abs(s) = Logical([s.mem] + s.runs) is the map it stores.
//   Live(run) keeps only the Put entries of run. Merge(s, i, gc) replaces the runs i and i + 1
//   by one run, runs[i + 1] + runs[i] (map override: on a shared key the newer run i wins); with
//   gc it also drops that run's tombstones (Live). The operations Step(s, op), allowed when
//   Enabled(s, op): Write(k, v) and Delete(k) put Put(v) or Del into mem; Flush writes mem out
//   as the new runs[0] and empties mem; Compact(i) is Merge(s, i, false); CompactBottom merges
//   the two oldest runs with gc. AbsStep(m, op) is what op does to the stored map: m[k := v] for
//   a write, m - {k} for a delete, nothing for the rest. Prove StepRefines: every step does
//   AbsStep to Abs. Prove MidGCUnsound: dropping tombstones when an older run exists can change
//   Abs. The lesson: a tombstone may be dropped only when no older run is left. Apply, Logical
//   and Abs are ghost. The milestone LogicalFrame carries {:induction false}: Dafny's automatic
//   induction is off, so its induction hypothesis is a recursive call you write.
//
// GUIDE
//   Entries R1–R6 and W1–W2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two lemmas below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
datatype Entry = Put(v: int) | Del

ghost function Apply(m: map<int, int>, run: map<int, Entry>): map<int, int>
{
  map x | x in m.Keys + run.Keys && !(x in run && run[x].Del?) ::
    if x in run then run[x].v else m[x]
}

ghost function Logical(runs: seq<map<int, Entry>>): map<int, int>
{ if |runs| == 0 then map[] else Apply(Logical(runs[1..]), runs[0]) }

datatype LSM = LSM(mem: map<int, Entry>, runs: seq<map<int, Entry>>)

ghost function Abs(s: LSM): map<int, int> { Logical([s.mem] + s.runs) }

function Live(run: map<int, Entry>): map<int, Entry>
{ map k | k in run && run[k].Put? :: run[k] }

function Merge(s: LSM, i: nat, gc: bool): LSM
  requires i + 1 < |s.runs|
{
  var merged := s.runs[i + 1] + s.runs[i];
  LSM(s.mem, s.runs[..i] + [if gc then Live(merged) else merged] + s.runs[i + 2..])
}

datatype Op = Write(k: int, v: int) | Delete(k: int) | Flush | Compact(i: nat) | CompactBottom

predicate Enabled(s: LSM, op: Op)
{
  match op
  case Compact(i) => i + 1 < |s.runs|
  case CompactBottom => |s.runs| >= 2
  case _ => true
}

function Step(s: LSM, op: Op): LSM
  requires Enabled(s, op)
{
  match op
  case Write(k, v) => LSM(s.mem[k := Put(v)], s.runs)
  case Delete(k) => LSM(s.mem[k := Del], s.runs)
  case Flush => LSM(map[], [s.mem] + s.runs)
  case Compact(i) => Merge(s, i, false)
  case CompactBottom => Merge(s, |s.runs| - 2, true)
}

ghost function AbsStep(m: map<int, int>, op: Op): map<int, int>
{
  match op
  case Write(k, v) => m[k := v]
  case Delete(k) => m - {k}
  case _ => m
}
// END SPEC

/* SKELETON · StepRefines
  The milestones LogicalFrame, CompactAt and BottomAt below are one decomposition; change or
  delete them. Prove them first; they sit after MidGCUnsound.
  1. LogicalFrame: Logical(p + t) depends on t only through Logical(t). Induction on p: when p
     is non-empty, the recursive call at p[1..], and for each of t1 and t2 one extensionality
     step showing that (p + t)[1..] is p[1..] + t. When p is empty, the step that p + t is t,
     for each.                                                                        R1, W1
  2. CompactAt: name the part of the stack above the pair, p = [s.mem] + s.runs[..i], and the
     part below it, rest = s.runs[i + 2..]. Logical of [merged run] + rest equals Logical of
     [run i, run i + 1] + rest with no step (R3), so LogicalFrame applies with those two as t1
     and t2. The lemma speaks about p + t; the goal speaks about [s.mem] + (the runs of the
     merged state) and [s.mem] + s.runs. Assert that each of these is p + (its t).  R2, R3, W1
  3. BottomAt: write n = |s.runs|. The same shape at i = n - 2, where rest is empty, so t1 is
     the one run Live(merged) and t2 the two runs [run n - 2, run n - 1]. Dropping the
     tombstones is safe here because nothing older is left: Logical of one run over map[]
     ignores its tombstones (R3). But Logical of a two-run literal does not unfold by itself
     here: give the verifier Logical of the last run alone as a stepping stone before the
     LogicalFrame call.                                                                  R4, R2
  4. StepRefines: match on op. Write, Delete and Flush need NO step: the verifier unfolds Abs
     one level and compares the two maps key by key by itself (R3). Compact(i) is CompactAt,
     CompactBottom is BottomAt; a catch-all case covers the other three.                R5
  Checkpoints. StepRefines with an empty body: one error, "a postcondition could not be proved
  on this return path", at the opening brace, related location its ensures. Without the
  CompactAt call: that error at `case Compact(i) =>`; without BottomAt, at
  `case CompactBottom =>`. In LogicalFrame, without the recursive call or either slice step:
  the postcondition error at `if |p| > 0 {`; without either step of the empty case, at
  `} else {`. In CompactAt, without the LogicalFrame call or either reshaping assert: the
  postcondition error at its opening brace. In BottomAt, without the stepping stone: "a
  precondition for this call could not be proved" at the LogicalFrame call, related location
  its requires Logical(t1) == Logical(t2); without a reshaping assert: the postcondition error.
*/

// BEGIN SPEC
lemma StepRefines(s: LSM, op: Op)
  requires Enabled(s, op)
  ensures Abs(Step(s, op)) == AbsStep(Abs(s), op)
// END SPEC
{
  match op
  case Compact(i) => CompactAt(s, i);
  case CompactBottom => BottomAt(s);
  case _ =>
}

/* SKELETON · MidGCUnsound
  1. Choose the witness: an empty memtable over three runs, the newest with a tombstone for
     some key, the middle one empty, the oldest with a value for that key; i = 0. The stack
     stores no value for the key. Merging runs 0 and 1 with gc drops the tombstone, and the old
     value comes back.                                                                      R6
  2. The verifier never invents a witness: it tries only terms already in the proof (R6), so
     the asserts must mention the merged state. Literal stacks unfold only a level or two
     (R4), so build the facts in stepping stones, as in W2: the runs of the merged state as a
     literal (an extensionality assert; [map[], oldest] and the unsimplified [Live(...), oldest]
     both work), the key in Logical of the oldest run alone, and the key not in
     Logical(s.runs): the three runs WITHOUT the memtable. A stepping stone must name the term
     the verifier unfolds to. Abs(s) unfolds one level to Apply(Logical(([s.mem] +
     s.runs)[1..]), s.mem), and the verifier does not rewrite ([s.mem] + s.runs)[1..] into
     s.runs by itself, so the fact it can use is about Logical(s.runs), one level below the
     stack you first think of.                                                          R4, W2
  Checkpoints. An empty body: "a postcondition could not be proved on this return path" at the
  opening brace, related location the ensures. Without any one of the three stepping stones:
  the same error. A stone at the wrong depth, assert 1 !in Logical([s.mem] + s.runs): the
  assert itself verifies, and the lemma still fails with that same error (a missing stone and
  a misplaced one look alike; check that each stone names Logical(s.runs), Logical([oldest])
  and the merged runs). assert 1 !in Abs(s) instead: "assertion might not hold" at it, plus the
  same error. A two-run witness (the tombstone run over the value run, i = 0): the same
  error, since i + 2 < |s.runs| asks for a run older than the merged pair, and with none
  (BottomAt) dropping the tombstone is safe.
*/

// BEGIN SPEC
lemma MidGCUnsound()
  ensures exists s: LSM, i: nat :: i + 2 < |s.runs| && Abs(Merge(s, i, true)) != Abs(s)
// END SPEC
{
  var oldest: map<int, Entry> := map[1 := Put(5)];
  var s := LSM(map[], [map[1 := Del], map[], oldest]);
  assert Merge(s, 0, true).runs == [map[], oldest];
  assert 1 in Logical([oldest]);
  assert 1 !in Logical(s.runs);
}

// MILESTONE (optional: change or delete)
// Logical(p + t) depends on t only through Logical(t).
lemma {:induction false} LogicalFrame(p: seq<map<int, Entry>>, t1: seq<map<int, Entry>>, t2: seq<map<int, Entry>>)
  requires Logical(t1) == Logical(t2)
  ensures Logical(p + t1) == Logical(p + t2)
  decreases |p|
{
  if |p| > 0 {
    LogicalFrame(p[1..], t1, t2);
    assert (p + t1)[1..] == p[1..] + t1;
    assert (p + t2)[1..] == p[1..] + t2;
  } else {
    assert p + t1 == t1;
    assert p + t2 == t2;
  }
}

// MILESTONE (optional: change or delete)
// Merging two adjacent runs, the newer one winning, keeps the stored map.
lemma CompactAt(s: LSM, i: nat)
  requires i + 1 < |s.runs|
  ensures Abs(Merge(s, i, false)) == Abs(s)
{
  var p, rest := [s.mem] + s.runs[..i], s.runs[i + 2..];
  LogicalFrame(p, [s.runs[i + 1] + s.runs[i]] + rest, [s.runs[i], s.runs[i + 1]] + rest);
  assert [s.mem] + Merge(s, i, false).runs == p + ([s.runs[i + 1] + s.runs[i]] + rest);
  assert [s.mem] + s.runs == p + ([s.runs[i], s.runs[i + 1]] + rest);
}

// MILESTONE (optional: change or delete)
// At the bottom, the merged run's tombstones hide nothing, so dropping them keeps the stored map.
lemma BottomAt(s: LSM)
  requires |s.runs| >= 2
  ensures Abs(Merge(s, |s.runs| - 2, true)) == Abs(s)
{
  var n := |s.runs|;
  var p := [s.mem] + s.runs[..n - 2];
  // WHY: Logical of a two-run literal unfolds one level only here; its last level is the stepping stone.
  assert Logical([s.runs[n - 1]]) == Apply(map[], s.runs[n - 1]);
  LogicalFrame(p, [Live(s.runs[n - 1] + s.runs[n - 2])], [s.runs[n - 2], s.runs[n - 1]]);
  assert [s.mem] + Merge(s, n - 2, true).runs == p + [Live(s.runs[n - 1] + s.runs[n - 2])];
  assert [s.mem] + s.runs == p + [s.runs[n - 2], s.runs[n - 1]];
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Abs reads the memtable as the newest run, so Write and Delete change only the newest run,
    and Flush only relabels it: no step (R3). Each compaction changes two adjacent runs deep in
    the stack: show that Logical of a stack depends on the part below a point only through
    Logical of that part (LogicalFrame). MidGCUnsound wants a concrete stack (R6).
H2. LogicalFrame: induction on p with the slice step (R1). CompactAt and BottomAt: write both
    stacks as p + t (R2) and call LogicalFrame with t1, t2 that differ only in the merged pair
    (W1); BottomAt also needs the stepping stone Logical([s.runs[n - 1]]), n = |s.runs| (R4).
    StepRefines: match op (R5). MidGCUnsound: a tombstone above a value with an empty run
    between, merged at 0 with gc, then stepping stones (R6, W2).
H3. CompactAt:  var p, rest := [s.mem] + s.runs[..i], s.runs[i + 2..];
                LogicalFrame(p, [s.runs[i + 1] + s.runs[i]] + rest, [s.runs[i], s.runs[i + 1]] + rest);
                assert [s.mem] + Merge(s, i, false).runs == p + ([s.runs[i + 1] + s.runs[i]] + rest);
    BottomAt:   assert Logical([s.runs[n - 1]]) == Apply(map[], s.runs[n - 1]);  then as CompactAt.
    MidGCUnsound: var oldest: map<int, Entry> := map[1 := Put(5)];
                  var s := LSM(map[], [map[1 := Del], map[], oldest]);
                  assert Merge(s, 0, true).runs == [map[], oldest];
                  then 1 in Logical([oldest]) and 1 !in Logical(s.runs) (not [s.mem] + s.runs).
*/
