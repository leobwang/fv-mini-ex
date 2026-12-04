// M171 | Crash during redo: pageLSN makes redo idempotent | 15-20 min | lemmas, automatic induction, decreases, generalizing a lemma, forall statement, assign such that, exists witness, map comprehension, datatypes, crash recovery, pageLSN, redo
// GOAL
//   Recovery repeats history: it redoes the log's updates on the disk pages. The log L is a seq
//   of records Upd(p, delta): add the int delta to the value of page p (a nat id). The LSN (log
//   sequence number) of L[i] is i. Updates are increments, so applying one twice gives the wrong
//   value. A copy of a page is Page(val, n), where n is its pageLSN: the copy reflects all of its
//   own records in L[..n] (n = 0: none of them). Step(pg, p, L, i) redoes record i on page p's
//   copy pg: only if it is p's record and pg does not reflect it yet (pg.n <= i), and then
//   val := val + delta and n := i + 1. RedoFrom(pg, p, L, i) runs Step for i, i + 1, ...,
//   |L| - 1; Partial(pg, p, L, m) runs it for 0, ..., m - 1 only. A State has the log, the disk
//   pages and the cache (volatile page copies). Crash(s) is the given fail-stop crash: the log
//   and the disk survive, the cache is lost. Recover(s) redoes the whole log on every disk page
//   and writes each page back (its cache is empty). MidRedo(s0, s) says s is s0 caught partway
//   through Recover(s0): the same log and page ids, and each disk page was last written back
//   after SOME prefix of the pass: the first m records, m chosen page by page (m = 0: the page
//   was not written back yet). Prove that recovery is idempotent. CrashDuringRedo: a crash at
//   any point of recovery, then recovery again, gives what the first recovery would have.
//   RecoverTwice: a crash after recovery, then recovery again, changes nothing. Both are false
//   without the pageLSN test pg.n <= i (a redone increment would be added again). There are no
//   transactions here: redo repeats every update. MidRedo is ghost.
//
// GUIDE
//   Entries R1–R5, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below with a hole has a SKELETON: the order in which those entries are used.
//   ./check accepts your own declarations after END SPEC: put your helper lemmas there.
//   Try a checkpoint on a copy: tools/check-file <copy>

// BEGIN SPEC
datatype Rec = Upd(p: nat, delta: int)

datatype Page = Page(val: int, n: nat)

datatype State = State(log: seq<Rec>, disk: map<nat, Page>, cache: map<nat, Page>)

// fail-stop crash: the log and the disk survive, the cache is lost
function Crash(s: State): State {
  s.(cache := map[])
}

// redo record i on page p's copy pg: only p's records that pg does not reflect yet (pg.n <= i)
function Step(pg: Page, p: nat, L: seq<Rec>, i: nat): Page
  requires i < |L|
{
  if L[i].p == p && pg.n <= i then Page(pg.val + L[i].delta, i + 1) else pg
}

// the redo pass over L[i..] for one page
function RedoFrom(pg: Page, p: nat, L: seq<Rec>, i: nat): Page
  requires i <= |L|
  decreases |L| - i
{
  if i == |L| then pg else RedoFrom(Step(pg, p, L, i), p, L, i + 1)
}

// the page after the first m records of the redo pass
function Partial(pg: Page, p: nat, L: seq<Rec>, m: nat): Page
  requires m <= |L|
{
  if m == 0 then pg else Step(Partial(pg, p, L, m - 1), p, L, m - 1)
}

// recovery: redo the whole log on every disk page and write the page back
function Recover(s: State): State {
  State(s.log, map p | p in s.disk :: RedoFrom(s.disk[p], p, s.log, 0), map[])
}

// s is s0 caught partway through Recover(s0): each disk page was last written back after the
// first m records of the pass, for some m chosen page by page; the cache may hold anything
ghost predicate MidRedo(s0: State, s: State) {
  && s.log == s0.log
  && s.disk.Keys == s0.disk.Keys
  && forall p :: p in s0.disk ==>
       exists m :: 0 <= m <= |s.log| && s.disk[p] == Partial(s0.disk[p], p, s.log, m)
}
// END SPEC

/* SKELETON · CrashDuringRedo
  1. Both sides are Recover of a state with the same log and the same page ids, so the goal is
     one equation per page p of s0: RedoFrom(s.disk[p], p, s.log, 0) == RedoFrom(s0.disk[p],
     p, s.log, 0). Prove it in a forall statement over the pages of s0 with that ensures; the
     map equality then follows by itself.                                                 R3, W1
  2. In its body, name the prefix after which page p was written back: var m :| …, MidRedo's
     exists at p.                                                                         R4, W1
  3. Three helper lemmas about ONE page copy pg, written after END SPEC. Each is proved by
     Dafny's automatic induction, with an empty body, once its statement is general enough:
       Split: the pass from 0 on pg is the pass from m on Partial(pg, p, L, m).               R2
       Covered: every record i < m of page p has i < Partial(pg, p, L, m).n (the partial pass
         reflects each of p's records it has passed). Partial counts DOWN on m, so induction
         on m needs no decreases, as for R2_mid.                                              R2
       Skip: if every record i of page p with k <= i < m has i < pg.n, the pass from k on pg
         is the pass from m. RedoFrom counts UP, so give it decreases m - k.                   R1
  4. In the body, call Split and Covered on s0's page at m, and Skip on s's page from 0 to m.  W1
  Checkpoints. The empty body: "a postcondition could not be proved on this return path" at the
  opening {. In the finished body, without the Split call or without the Skip call: "possible
  violation of postcondition of forall statement" on the forall's ensures; without the Covered
  call: "a precondition for this call could not be proved" at the Skip call, related location
  Skip's requires. Skip without its decreases: "a postcondition could not be proved on this
  return path" at Skip's opening {.
*/

// BEGIN SPEC
lemma CrashDuringRedo(s0: State, s: State)
  requires MidRedo(s0, s)
  ensures Recover(Crash(s)) == Recover(s0)
// END SPEC
{
  forall p | p in s0.disk
    ensures RedoFrom(s.disk[p], p, s.log, 0) == RedoFrom(s0.disk[p], p, s.log, 0)
  {
    var m :| 0 <= m <= |s.log| && s.disk[p] == Partial(s0.disk[p], p, s.log, m);
    Split(s0.disk[p], p, s.log, m);
    // WHY: the increments below m are already in s.disk[p]; its pageLSN makes them no-ops.
    Covered(s0.disk[p], p, s.log, m);
    Skip(s.disk[p], p, s.log, 0, m);
  }
}

/* SKELETON · RecoverTwice
  1. Recover(s) is s caught at the END of its own pass: MidRedo(s, Recover(s)) holds with
     m = |s.log| for every page. MidRedo's last conjunct is a forall of exists. A forall
     statement over the pages of s whose body is one call of Split at m = |s.log| gives it:
     the call puts the witness Partial(…, |s.log|) into the proof, and the verifier finds the
     exists by itself (no ensures line is needed).                                      R5, R3
  2. Then call CrashDuringRedo(s, Recover(s)). Crash(Recover(s)) == Recover(s) is known by
     itself, since the cache is already empty.
  Checkpoints. The empty body: "a postcondition could not be proved on this return path" at the
  opening {. Without the forall statement: "a precondition for this call could not be proved"
  at the CrashDuringRedo call, related locations its requires MidRedo(s0, s) and MidRedo's
  forall conjunct.
*/

// BEGIN SPEC
lemma RecoverTwice(s: State)
  ensures Recover(Crash(Recover(s))) == Recover(s)
// END SPEC
{
  // WHY: Split at |s.log| mentions Partial(…, |s.log|), the witness for MidRedo's exists.
  forall p | p in s.disk { Split(s.disk[p], p, s.log, |s.log|); }
  CrashDuringRedo(s, Recover(s));
}

// Split: running the pass from 0 is running it to m (Partial), then from m.
lemma Split(pg: Page, p: nat, L: seq<Rec>, m: nat)
  requires m <= |L|
  ensures RedoFrom(pg, p, L, 0) == RedoFrom(Partial(pg, p, L, m), p, L, m)
{
}

// Covered: after the first m records, the page reflects every one of its records below m.
lemma Covered(pg: Page, p: nat, L: seq<Rec>, m: nat)
  requires m <= |L|
  ensures forall i :: 0 <= i < m && L[i].p == p ==> i < Partial(pg, p, L, m).n
{
}

// Skip: records the page already reflects are no-ops.
lemma Skip(pg: Page, p: nat, L: seq<Rec>, k: nat, m: nat)
  requires k <= m <= |L|
  requires forall i :: k <= i < m && L[i].p == p ==> i < pg.n
  ensures RedoFrom(pg, p, L, k) == RedoFrom(pg, p, L, m)
  // WHY: RedoFrom counts up; automatic induction follows this measure, not the default one.
  decreases m - k
{
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Everything is page by page. A page written back after m records is
    Partial(s0.disk[p], p, s.log, m) (m = 0: never written back), and the pass from 0 on it
    first meets the records below m, which it already reflects: so they are no-ops. Name m with
    :| (R4), and prove the per-page facts as helper lemmas that Dafny's automatic induction
    proves (R1, R2).
H2. Split: RedoFrom(pg, p, L, 0) == RedoFrom(Partial(pg, p, L, m), p, L, m). Covered: every
    record of p below m is below Partial(pg, p, L, m).n. Skip: if the records of p in k .. m - 1
    are below pg.n, RedoFrom(pg, p, L, k) == RedoFrom(pg, p, L, m) (decreases m - k). Lift
    them with a forall statement (R3, W1). RecoverTwice: R5's witness step, then the other lemma.
H3. The three helper statements (each with an empty body):
    lemma Split(pg: Page, p: nat, L: seq<Rec>, m: nat)
      requires m <= |L| ensures RedoFrom(pg, p, L, 0) == RedoFrom(Partial(pg, p, L, m), p, L, m)
    lemma Covered(pg: Page, p: nat, L: seq<Rec>, m: nat)
      requires m <= |L| ensures forall i :: 0 <= i < m && L[i].p == p ==> i < Partial(pg, p, L, m).n
    lemma Skip(pg: Page, p: nat, L: seq<Rec>, k: nat, m: nat)
      requires k <= m <= |L| requires forall i :: k <= i < m && L[i].p == p ==> i < pg.n
      ensures RedoFrom(pg, p, L, k) == RedoFrom(pg, p, L, m) decreases m - k
*/
