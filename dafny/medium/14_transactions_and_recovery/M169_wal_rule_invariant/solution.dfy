// M169 | Log before page | 15-20 min | state machine, inductive invariant, step datatype, match, sequence extensionality, slices, forall statement, helper lemma, write-ahead logging, crash recovery
// GOAL
//   A database keeps pages (page ids p: nat, each holding an int) in a volatile cache and on
//   disk, plus a log of records: Upd(t, p, v) (transaction t: nat set page p to v) and Commit(t).
//   Only the prefix log[..flushed] is durable (forced to disk); flushed is a prefix length.
//   Val(L, p) is page p's value once the records of L are applied in order to an all-zero disk.
//   A copy of a page is Page(val, n): n is the length of the log prefix it reflects, i.e. it
//   reflects exactly p's own records in L[..n] (n = 0: none of them). In the terms of ARIES
//   (the standard log-based recovery algorithm), with record log[i] at log sequence number
//   (LSN) i, n is the copy's pageLSN + 1 (pageLSN: the LSN of the last record the copy
//   reflects) and flushed is flushedLSN + 1 (flushedLSN: the LSN of the last durable record),
//   so the test pageLSN <= flushedLSN reads n <= flushed here. Reflects(L, p, pg) says so:
//   pg.n <= |L| and pg.val == Val(L[..pg.n], p). acked is the set of transactions told they
//   committed.
//   The steps are frozen (Step, Enabled, Apply): Update(t, p, v) appends Upd(t, p, v) and puts
//   Page(v, |log| + 1) in the cache; FlushLog(m) makes log[..m] durable; WritePage(p) copies the
//   cache page to disk, only if its n <= flushed (the WAL rule: log before page); CommitTx(t)
//   appends Commit(t); Ack(t) acknowledges t, only once Commit(t) is durable; CrashStep is
//   Crash(s): the log is cut to its durable prefix and the cache is lost (it becomes the disk).
//   Init: an empty log, cache == disk with every page Page(0, 0), nothing acked. Safe(s): every
//   disk page is explained by the durable log, and every acknowledged commit is in it. The
//   inductive invariant Inv is frozen, and InitInv (Init ==> Inv) is proved (the verifier
//   closes it with {}). Prove the other two obligations: InvSafe (Inv ==> Safe) and InvStep
//   (Inv before any step ==> Inv after it). Val, Reflects, Init, Inv and Safe are ghost.
//   Where the two guards enter your proof: Inv's disk conjunct n <= flushed is the WAL rule.
//   WritePage's guard keeps it (the verifier does that case by itself), and it is exactly what
//   lets a disk copy survive the cut of the log to flushed, in InvSafe and in CrashStep. Ack's
//   guard keeps the acked conjunct; the appending steps must carry it over.
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below with a hole has a SKELETON: the order in which those entries are used.
//   ./check accepts your own declarations after END SPEC: put your helper lemmas there.
//   Try a checkpoint on a copy: tools/check-file <copy>

// BEGIN SPEC
datatype Rec = Upd(t: nat, p: nat, v: int) | Commit(t: nat)

datatype Page = Page(val: int, n: nat)

datatype State = State(log: seq<Rec>, flushed: nat, cache: map<nat, Page>,
                       disk: map<nat, Page>, acked: set<nat>)

// page p's value after the records of L, applied in order to an all-zero disk
ghost function Val(L: seq<Rec>, p: nat): int {
  if |L| == 0 then 0
  else if L[|L| - 1].Upd? && L[|L| - 1].p == p then L[|L| - 1].v
  else Val(L[..|L| - 1], p)
}

// pageLSN convention: the copy pg of page p reflects exactly p's records in L[..pg.n]
ghost predicate Reflects(L: seq<Rec>, p: nat, pg: Page) {
  pg.n <= |L| && pg.val == Val(L[..pg.n], p)
}

datatype Step = Update(t: nat, p: nat, v: int) | FlushLog(m: nat) | WritePage(p: nat)
              | CommitTx(t: nat) | Ack(t: nat) | CrashStep

// fail-stop crash: the durable log prefix, the disk, flushed and acked survive; the cache is lost
function Crash(s: State): State
  requires s.flushed <= |s.log|
{
  s.(log := s.log[..s.flushed], cache := s.disk)
}

predicate Enabled(s: State, st: Step) {
  && s.flushed <= |s.log|
  && match st
     case Update(t, p, v) => p in s.cache
     case FlushLog(m) => s.flushed <= m <= |s.log|
     case WritePage(p) => p in s.cache && s.cache[p].n <= s.flushed
     case CommitTx(t) => true
     case Ack(t) => Commit(t) in s.log[..s.flushed]
     case CrashStep => true
}

function Apply(s: State, st: Step): State
  requires Enabled(s, st)
{
  match st
  case Update(t, p, v) =>
    s.(log := s.log + [Upd(t, p, v)], cache := s.cache[p := Page(v, |s.log| + 1)])
  case FlushLog(m) => s.(flushed := m)
  case WritePage(p) => s.(disk := s.disk[p := s.cache[p]])
  case CommitTx(t) => s.(log := s.log + [Commit(t)])
  case Ack(t) => s.(acked := s.acked + {t})
  case CrashStep => Crash(s)
}

ghost predicate Init(s: State) {
  && s.log == [] && s.flushed == 0 && s.cache == s.disk && s.acked == {}
  && forall p :: p in s.disk ==> s.disk[p] == Page(0, 0)
}

ghost predicate Safe(s: State) {
  && s.flushed <= |s.log|
  && (forall p :: p in s.disk ==> Reflects(s.log[..s.flushed], p, s.disk[p]))
  && (forall t :: t in s.acked ==> Commit(t) in s.log[..s.flushed])
}

ghost predicate Inv(s: State) {
  && s.flushed <= |s.log|
  // every cache page reflects a prefix of the current log
  && (forall p :: p in s.cache ==> Reflects(s.log, p, s.cache[p]))
  // every disk page reflects only durable records
  && (forall p :: p in s.disk ==> s.disk[p].n <= s.flushed && Reflects(s.log, p, s.disk[p]))
  // every acknowledged commit is durable
  && (forall t :: t in s.acked ==> Commit(t) in s.log[..s.flushed])
}

lemma InitInv(s: State)
  requires Init(s)
  ensures Inv(s)
{
}
// END SPEC

/* SKELETON · InvSafe
  1. Safe's disk conjunct is Inv's, with the log cut to its durable prefix. Write a helper
     lemma of your own, after END SPEC, about ONE page copy: if pg.n <= f <= |L| and
     Reflects(L, p, pg), then Reflects(L[..f], p, pg). Its requires pg.n <= f is where the
     WAL rule (Inv's n <= flushed) is used. Its proof is one extensionality assert, R2's
     with pg.n for n.                                                                        R2
  2. Lift it to every disk page with a forall statement whose body is one call of the
     helper, at f = flushed.                                                                  R3
  Checkpoints. The empty body: "a postcondition could not be proved on this return path" at
  the opening {, related location Safe's disk conjunct. The helper without its assert: the
  same error at the helper's {, related location the body of Reflects.
*/

// BEGIN SPEC
lemma InvSafe(s: State)
  requires Inv(s)
  ensures Safe(s)
// END SPEC
{
  forall q | q in s.disk { Truncate(s.log, s.flushed, q, s.disk[q]); }
}

/* SKELETON · InvStep
  1. match st, with a case for each step that the verifier cannot do by itself; the others
     go to case _ =>. Run the empty match first: a failing case is reported at its own case
     line. Each conjunct of Inv is reported once, at one case where it fails, so a case can
     stay silent until the cases reported are fixed.                                     R4, W1
  2. Update(t, p, v) and CommitTx(t) append one record r to the log. Write a second helper
     lemma, after END SPEC: Reflects(L, p, pg) gives Reflects(L + [r], p, pg) (R1's assert,
     with pg.n for n). In each of the two cases lift it with forall statements, once over the
     cache pages and once over the disk pages. The new cache page of Update needs nothing.  R1, R3
  3. The same two cases: the acked conjunct asks, for every acked t', that Commit(t') is in
     a prefix of the longer log. One assert of R1's form, at n = flushed, carries every acked
     membership over.                                                                        R1
  4. CrashStep: Crash(s) is a step like any other. The new cache is the old disk and the log
     is cut to flushed: lift InvSafe's helper over the disk pages.                     R2, R3, W1
  Checkpoints. The empty body: three errors "a postcondition could not be proved on this
  return path" at the opening {, with related locations Inv's cache, disk and acked
  conjuncts. The match with four empty cases (Update, CommitTx, CrashStep, _): three errors,
  two at the CommitTx case line (the disk conjunct and the acked conjunct) and one at the
  CrashStep case line (the cache conjunct); Update is silent. With CommitTx and CrashStep
  done and Update empty: three errors at the Update case line, on all three conjuncts. In a
  finished Update case, without the forall over the cache pages: one error at that case line,
  on the cache conjunct; without the one over the disk pages: on the disk conjunct; without
  step 3's assert: on the acked conjunct. Without step 4: one error at the CrashStep case
  line, on the cache conjunct. The helper without its assert: one error at the helper's {,
  related location the body of Reflects.
*/

// BEGIN SPEC
lemma InvStep(s: State, st: Step)
  requires Inv(s) && Enabled(s, st)
  ensures Inv(Apply(s, st))
// END SPEC
{
  match st
  case Update(t, p, v) =>
    forall q | q in s.cache { Extend(s.log, Upd(t, p, v), q, s.cache[q]); }
    forall q | q in s.disk { Extend(s.log, Upd(t, p, v), q, s.disk[q]); }
    // WHY: Commit(t') in a prefix is membership in a different term; equate the two prefixes.
    assert (s.log + [Upd(t, p, v)])[..s.flushed] == s.log[..s.flushed];
  case CommitTx(t) =>
    forall q | q in s.cache { Extend(s.log, Commit(t), q, s.cache[q]); }
    forall q | q in s.disk { Extend(s.log, Commit(t), q, s.disk[q]); }
    assert (s.log + [Commit(t)])[..s.flushed] == s.log[..s.flushed];
  case CrashStep =>
    // WHY: the crash is an ordinary step; the new cache is the old disk, against a cut log.
    forall q | q in s.disk { Truncate(s.log, s.flushed, q, s.disk[q]); }
  case _ =>
}

// One page copy still reflects the log after a record is appended.
lemma Extend(L: seq<Rec>, r: Rec, p: nat, pg: Page)
  requires Reflects(L, p, pg)
  ensures Reflects(L + [r], p, pg)
{
  assert (L + [r])[..pg.n] == L[..pg.n];
}

// One page copy whose records are all below f still reflects the log cut to f.
lemma Truncate(L: seq<Rec>, f: nat, p: nat, pg: Page)
  requires pg.n <= f <= |L| && Reflects(L, p, pg)
  ensures Reflects(L[..f], p, pg)
{
  // WHY: Val unfolds from the back, so Val(L[..f][..n]) and Val(L[..n]) need the terms equated.
  assert L[..f][..pg.n] == L[..pg.n];
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Run the stub and read which conjunct fails where. Every failure is a page copy (or an
    acked commit) whose log changed: appended (Update, CommitTx) or cut (CrashStep, and the
    durable prefix in Safe). The verifier knows the shorter prefix element by element, but not
    that it is the same sequence (R1, R2).
H2. Two helper lemmas about one page copy, one per kind of change, each proved by one
    extensionality assert (R1, R2). Lift them over the cache and disk maps with forall
    statements (R3), inside a match on st (R4, W1). The acked conjunct needs one more R1
    assert, at n = flushed.
H3. lemma Extend(L: seq<Rec>, r: Rec, p: nat, pg: Page)
      requires Reflects(L, p, pg) ensures Reflects(L + [r], p, pg)
    { assert (L + [r])[..pg.n] == L[..pg.n]; }
    lemma Truncate(L: seq<Rec>, f: nat, p: nat, pg: Page)
      requires pg.n <= f <= |L| && Reflects(L, p, pg) ensures Reflects(L[..f], p, pg)
    { assert L[..f][..pg.n] == L[..pg.n]; }
    InvSafe: forall q | q in s.disk { Truncate(s.log, s.flushed, q, s.disk[q]); }
    InvStep, case CommitTx(t) (Update is the same with Upd(t, p, v)):
      forall q | q in s.cache { Extend(s.log, Commit(t), q, s.cache[q]); }
      forall q | q in s.disk { Extend(s.log, Commit(t), q, s.disk[q]); }
      assert (s.log + [Commit(t)])[..s.flushed] == s.log[..s.flushed];
*/
