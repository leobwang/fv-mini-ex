// H102 | Crash during undo: compensation log records | 60-90 min | lemmas, automatic induction, decreases, generalizing a lemma, exists witness, assign such that, forall statement, sequence extensionality, datatypes, crash recovery, ARIES, undo, compensation log records, pageLSN
// GOAL
//   ARIES-style recovery of ONE page (ARIES: the standard database crash-recovery algorithm,
//   redo then undo): redo the log, then undo the losers' updates, logging a compensation log
//   record (CLR) for each update undone. The log L is a seq of records; the LSN (log sequence
//   number: a record's position in the log) of L[i] is i. Upd(t, before, after): transaction
//   (txn) t, a nat, changed the page from before to after.
//   Commit(t): t committed. CLR(t, val, comp): recovery set the page back to val, undoing the Upd
//   at LSN comp; Compensated(L, i) says some CLR in L has comp == i. Apply(v, r) is the page value
//   after record r on a page that held v: an Upd sets after, a CLR sets val, a Commit changes
//   nothing. Replay(v0, L) applies all of L from v0, the value at the start of the log. A disk
//   page is Page(val, n) with pageLSN n: WALConsistent(v0, L, pg) (WAL: write-ahead logging, a
//   record is durable in the log before the page it changes reaches disk) says the page reflects
//   exactly L[..n] (n <= |L| and val == Replay(v0, L[..n])). A loser is a txn with an Upd in L and
//   no Commit in L. Owed(L, k) lists, in decreasing LSN order, the CLRs still owed for the records
//   below k: CLR(t, before, i) for each loser Upd at i < k that is not Compensated (Owes(L, i));
//   ToUndo(L) is Owed(L, |L|). A State has the durable log, the disk page and the cache (an
//   Option: None or Some(page)). Crash(s) is the frozen fail-stop crash: the log and the disk
//   survive, the cache is lost. Recover(s) redoes the log from the pageLSN on (RedoFrom: the
//   records below n are on the page already), then undoes (Undo): for each owed CLR in order it
//   appends the CLR to the log, forced (made durable) before the page changes, and sets the value
//   to its val. It writes the page back with n = the new log length. Every record carries a whole
//   value (an Upd its after, a CLR its val), so redo from LSN 0 would reach the same value: the
//   pageLSN only saves work here, and what this problem checks is the CLR bookkeeping.
//   CommittedUpTo(v0, L, k) is v0 with the after-images of the Upds below k by committed txns
//   (Commit anywhere in L) applied in log order; CommittedValue(v0, L) is CommittedUpTo(v0, L,
//   |L|). Prove three things. RecoverCorrect: recovery reaches CommittedValue when L has no CLR
//   (NoCLR), is Faithful (each Upd's before is the value just before it) and Strict (after an Upd
//   by T, an Upd by another txn comes only after Commit(T)). CrashDuringUndo: a crash at any point
//   of recovery, then recovery again, gives exactly what the first recovery would have: the same
//   page and the same log, so no CLR is written twice. MidUndo(v0, s0, s) says s is s0 caught
//   partway: s's log is s0's plus the first c owed CLRs, for some c, and s's disk page is
//   WAL-consistent with that log. RecoverTwice: a crash after recovery, then recovery again,
//   changes nothing. MidUndo is ghost. Axiom (the @Axiom attribute, which accepts a lemma
//   without proof) is banned.
// BANNED: Axiom
//
// GUIDE
//   Entries R1–R7, W1–W3: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below with a hole has a SKELETON: the order in which those entries are used.
//   ./check accepts your own declarations after END SPEC: put your helper lemmas there.
//   Try a checkpoint on a copy: tools/check-file <copy>

// BEGIN SPEC
datatype Rec = Upd(t: nat, before: int, after: int) | Commit(t: nat) | CLR(t: nat, val: int, comp: nat)

datatype Page = Page(val: int, n: nat)

datatype Option<T> = None | Some(value: T)

datatype State = State(log: seq<Rec>, disk: Page, cache: Option<Page>)

// fail-stop crash: the log and the disk survive, the cache is lost
function Crash(s: State): State {
  s.(cache := None)
}

// the page value after record r, on a page that held v
function Apply(v: int, r: Rec): int {
  match r
  case Upd(_, _, after) => after
  case Commit(_) => v
  case CLR(_, val, _) => val
}

function Replay(v0: int, L: seq<Rec>): int {
  if |L| == 0 then v0 else Apply(Replay(v0, L[..|L| - 1]), L[|L| - 1])
}

predicate WALConsistent(v0: int, L: seq<Rec>, pg: Page) {
  pg.n <= |L| && pg.val == Replay(v0, L[..pg.n])
}

predicate NoCLR(L: seq<Rec>) {
  forall i :: 0 <= i < |L| ==> !L[i].CLR?
}

predicate Faithful(v0: int, L: seq<Rec>) {
  forall i :: 0 <= i < |L| && L[i].Upd? ==> L[i].before == Replay(v0, L[..i])
}

predicate Strict(L: seq<Rec>) {
  forall i, j :: 0 <= i < j < |L| && L[i].Upd? && L[j].Upd? && L[i].t != L[j].t ==>
    Commit(L[i].t) in L[i + 1..j]
}

predicate Compensated(L: seq<Rec>, i: nat) {
  exists j :: 0 <= j < |L| && L[j].CLR? && L[j].comp == i
}

// the Upd at i is a loser's, and no CLR in L undoes it yet
predicate Owes(L: seq<Rec>, i: nat)
  requires i < |L|
{
  L[i].Upd? && Commit(L[i].t) !in L && !Compensated(L, i)
}

// the CLRs owed for the records below k, highest LSN first
function Owed(L: seq<Rec>, k: nat): (r: seq<Rec>)
  requires k <= |L|
  ensures forall j :: 0 <= j < |r| ==> r[j].CLR? && r[j].comp < k && Owes(L, r[j].comp)
                                       && r[j] == CLR(L[r[j].comp].t, L[r[j].comp].before, r[j].comp)
{
  if k == 0 then []
  else if Owes(L, k - 1) then [CLR(L[k - 1].t, L[k - 1].before, k - 1)] + Owed(L, k - 1)
  else Owed(L, k - 1)
}

function ToUndo(L: seq<Rec>): seq<Rec> {
  Owed(L, |L|)
}

// the redo pass: apply L[i..] to the value v
function RedoFrom(v: int, L: seq<Rec>, i: nat): int
  requires i <= |L|
  decreases |L| - i
{
  if i == |L| then v else RedoFrom(Apply(v, L[i]), L, i + 1)
}

// the undo pass: apply the CLRs in order (each one is logged before the page changes)
function Undo(v: int, clrs: seq<Rec>): int
  decreases |clrs|
{
  if |clrs| == 0 then v else Undo(Apply(v, clrs[0]), clrs[1..])
}

function Recover(s: State): State
  requires s.disk.n <= |s.log|
{
  var clrs := ToUndo(s.log);
  var v := Undo(RedoFrom(s.disk.val, s.log, s.disk.n), clrs);
  State(s.log + clrs, Page(v, |s.log| + |clrs|), None)
}

// s is s0 caught partway through Recover(s0): the first c owed CLRs are durable, and the disk
// page is one the run could have written (WAL-consistent with the durable log)
ghost predicate MidUndo(v0: int, s0: State, s: State) {
  exists c :: 0 <= c <= |ToUndo(s0.log)| && s.log == s0.log + ToUndo(s0.log)[..c]
              && WALConsistent(v0, s.log, s.disk)
}

// v0 with the after-images of the committed txns (Commit in all of L) applied, below k
function CommittedUpTo(v0: int, L: seq<Rec>, k: nat): int
  requires k <= |L|
{
  if k == 0 then v0
  else if L[k - 1].Upd? && Commit(L[k - 1].t) in L then L[k - 1].after
  else CommittedUpTo(v0, L, k - 1)
}

function CommittedValue(v0: int, L: seq<Rec>): int {
  CommittedUpTo(v0, L, |L|)
}
// END SPEC


/* SKELETON · RecoverCorrect
  Prove the milestones first; they sit after RecoverTwice (CommittedLast is the last one).
  1. RedoAny: redo from a WAL-consistent page gives Replay of the whole log. As stated it is not
     an induction: write a helper of your own, the same equation from ANY start i <= |L| (the
     page value there is Replay(v0, L[..i])). Dafny's automatic induction proves it once you give
     it RedoFrom's measure, plus two sequence steps: one to unfold Replay at L[..i + 1], one for
     the end case i == |L|. RedoAny calls the helper at pg.n.                      R1, R2, R3, W1
  2. RecoverVal: the page value Recover writes back is the val of the LAST owed CLR, or
     Replay(v0, s.log) when nothing is owed. RedoAny, then a second helper of your own: Undo on
     a list of CLRs (every entry CLR?, which Owed's ensures gives) ends at the last one's val, or
     at v for the empty list. Automatic induction proves it once it has Undo's measure. Call it
     at Replay(v0, s.log) and ToUndo(s.log).                                                  R1
  3. CommittedLast: the committed value is the val of the last owed CLR (the lowest LSN: the
     first loser update), or Replay(v0, L) when nothing is owed. A third helper of your own, the
     same at any k <= |L|, about CommittedUpTo(v0, L, k), Owed(L, k) and Replay(v0, L[..k]).
     Prove it by an explicit induction on k: mark it {:induction false}, call it at k - 1, and
     add the R2 step. Strictness enters in one case, which the verifier settles by itself from
     Strict and Owed's ensures: L[k - 1] is a committed Upd while a CLR is owed below k - 1.
     That cannot happen: the owed CLR's Upd, a loser's, comes first, so Strict would put Commit
     of the loser in L. CommittedLast calls the helper at |L|, with the R3 step.  R2, R3, W1, W3
  4. RecoverCorrect: RecoverVal, then CommittedLast.
  Checkpoints. The empty body: "a postcondition could not be proved on this return path" at the
  opening {. Without either call: the same error. In the RedoAny helper, without the
  decreases: the same error, at the else line; without one of the two sequence steps: the
  same error, at the line of the case that lacks it. In the Undo helper without the decreases:
  the same error at its opening {. In RecoverVal, without either call: the same error. In the
  CommittedLast helper, without the recursive call or the R2 step: the same error, at the
  if k > 0; without its {:induction false} (the call kept) the result depends on details:
  with the requires order of H3 it ends in "Verification out of resource" at the helper's
  name, and with k <= |L| as the first requires it verifies (both measured). Keep the
  {:induction false}. In CommittedLast, without the R3 step: the same error. Without
  CommittedLast's {:induction false} it still verifies, with about 20 times the verifier's work.
*/

// BEGIN SPEC
lemma RecoverCorrect(v0: int, s: State)
  requires NoCLR(s.log) && Faithful(v0, s.log) && Strict(s.log)
  requires WALConsistent(v0, s.log, s.disk)
  ensures Recover(Crash(s)).disk.val == CommittedValue(v0, s.log)
// END SPEC
{
  RecoverVal(v0, s);
  CommittedLast(v0, s.log);
}

/* SKELETON · CrashDuringUndo
  1. OneMore: appending the FIRST owed CLR x to the log removes exactly x from the owed list.
     Three helpers of your own, about a CLR x appended to L:
       AddCLR: for every i, Compensated(L + [x], i) holds exactly when Compensated(L, i) does or
         i == x.comp. Quantify over i: nat (Compensated takes a nat; with i: int each use gives
         "value does not satisfy the subset constraints of 'nat'"). A forall statement with that
         ensures; in its body name the witness of
         Compensated(L, i) and show the same witness works in L + [x], and show the new last
         record is the witness for x.comp.                                          R5, R6, R7, W2
       Same: below x.comp (k <= x.comp) nothing changes: Owed(L + [x], k) == Owed(L, k).
         Automatic induction after the AddCLR call.
       Top: if x is the first entry of Owed(L, k), then Owed(L + [x], k) is Owed(L, k)[1..].
         Automatic induction after the AddCLR call, plus Same where L[k - 1] is the owed record.
     OneMore calls Top at |L|: the appended CLR itself is never owed.
  2. ToUndoShrinks: after the first c owed CLRs are appended, the rest are still owed. An
     explicit induction on c: call it at c - 1, regroup L + X[..c] as (L + X[..c - 1]) + [X[c - 1]]
     (X = ToUndo(L)), and call OneMore on L + X[..c - 1]. The case c == 0 needs L + X[..0] == L.
                                                                                          R4, W3
  3. CrashDuringUndo: name the c of MidUndo. Call ToUndoShrinks at c, and RecoverVal for s0 and
     for s. One sequence step is needed: L + X[..0] == L (for c == 0). A second one, the final
     log s.log + X[c..] == L + X, is optional but keeps the proof cheap.                 R5, R4
  Checkpoints. The empty body: "a postcondition could not be proved on this return path" at the
  opening {. Without the ToUndoShrinks call, either RecoverVal call, or the L + X[..0] step: the
  same error. Without the final-log step it still verifies, with about 3 times the verifier's
  work (small edits elsewhere can then push it past the limit). In AddCLR without either
  witness step: "possible violation of postcondition of forall statement". In Same without the
  AddCLR call: the postcondition error at its opening {; in Top without the AddCLR or the Same
  call: the same error, at the if. In ToUndoShrinks without the recursive call: the
  postcondition error and "a precondition for this call could not be proved" at the OneMore
  call; without the regrouping step or the OneMore call: the postcondition error; without the
  c == 0 step: the postcondition error, at the else.
*/

// BEGIN SPEC
lemma CrashDuringUndo(v0: int, s0: State, s: State)
  requires WALConsistent(v0, s0.log, s0.disk)
  requires MidUndo(v0, s0, s)
  ensures Recover(Crash(s)) == Recover(s0)
// END SPEC
{
  var L := s0.log;
  var X := ToUndo(L);
  var c :| 0 <= c <= |X| && s.log == L + X[..c] && WALConsistent(v0, s.log, s.disk);
  ToUndoShrinks(L, c);
  RecoverVal(v0, s0);
  RecoverVal(v0, s);
  // WHY: for c == 0 the log is L + X[..0]; the verifier does not see by itself that it is L.
  assert L + X[..0] == L;
  assert s.log + X[c..] == L + X;
}

/* SKELETON · RecoverTwice
  1. Recover(s) is s caught at the END of its own run, c = |ToUndo(s.log)|. For MidUndo's
     exists, its page needs RecoverVal, and the exists needs the witness term: X[..|X|] == X
     for X = ToUndo(s.log).                                                                   R3
  2. Then call CrashDuringUndo(v0, s, Recover(s)).
  Checkpoints. The empty body: "a postcondition could not be proved on this return path" at the
  opening {. Without the R3 step or the RecoverVal call: "a precondition for this call could
  not be proved" at the CrashDuringUndo call, related location MidUndo's exists.
*/

// BEGIN SPEC
lemma RecoverTwice(v0: int, s: State)
  requires WALConsistent(v0, s.log, s.disk)
  ensures Recover(Crash(Recover(s))) == Recover(s)
// END SPEC
{
  RecoverVal(v0, s);
  var X := ToUndo(s.log);
  assert X[..|X|] == X;
  CrashDuringUndo(v0, s, Recover(s));
}

// MILESTONE (optional: change or delete)
// Redo from a WAL-consistent page reaches Replay of the whole log.
lemma RedoAny(v0: int, L: seq<Rec>, pg: Page)
  requires WALConsistent(v0, L, pg)
  ensures RedoFrom(pg.val, L, pg.n) == Replay(v0, L)
{
  RedoReplay(v0, L, pg.n);
}

lemma RedoReplay(v0: int, L: seq<Rec>, i: nat)
  requires i <= |L|
  ensures RedoFrom(Replay(v0, L[..i]), L, i) == Replay(v0, L)
  // WHY: RedoFrom counts up; automatic induction follows this measure, not the default one.
  decreases |L| - i
{
  if i == |L| {
    assert L[..i] == L;
  } else {
    assert L[..i + 1][..i] == L[..i];
  }
}

// MILESTONE (optional: change or delete)
// The page value Recover writes back: the last owed CLR's val, or Replay if nothing is owed.
lemma RecoverVal(v0: int, s: State)
  requires WALConsistent(v0, s.log, s.disk)
  ensures Recover(s).disk.val ==
          (if |ToUndo(s.log)| == 0 then Replay(v0, s.log) else ToUndo(s.log)[|ToUndo(s.log)| - 1].val)
{
  RedoAny(v0, s.log, s.disk);
  UndoLast(Replay(v0, s.log), ToUndo(s.log));
}

lemma UndoLast(v: int, clrs: seq<Rec>)
  requires forall j :: 0 <= j < |clrs| ==> clrs[j].CLR?
  ensures Undo(v, clrs) == (if |clrs| == 0 then v else clrs[|clrs| - 1].val)
  decreases |clrs|
{
}

// MILESTONE (optional: change or delete)
// Logging the first owed CLR removes it, and only it, from the owed list.
lemma OneMore(L: seq<Rec>)
  requires |ToUndo(L)| > 0
  ensures ToUndo(L + [ToUndo(L)[0]]) == ToUndo(L)[1..]
{
  Top(L, ToUndo(L)[0], |L|);
}

lemma AddCLR(L: seq<Rec>, x: Rec)
  requires x.CLR?
  ensures forall i: nat :: Compensated(L + [x], i) <==> Compensated(L, i) || i == x.comp
{
  forall i: nat
    ensures Compensated(L + [x], i) <==> Compensated(L, i) || i == x.comp
  {
    if Compensated(L, i) {
      var j :| 0 <= j < |L| && L[j].CLR? && L[j].comp == i;
      assert (L + [x])[j] == L[j];
    }
    assert (L + [x])[|L|] == x;
  }
}

lemma Same(L: seq<Rec>, x: Rec, k: nat)
  requires x.CLR? && k <= x.comp && k <= |L|
  ensures Owed(L + [x], k) == Owed(L, k)
{
  AddCLR(L, x);
}

lemma Top(L: seq<Rec>, x: Rec, k: nat)
  requires k <= |L| && |Owed(L, k)| > 0 && x == Owed(L, k)[0]
  ensures Owed(L + [x], k) == Owed(L, k)[1..]
{
  AddCLR(L, x);
  if Owes(L, k - 1) {
    Same(L, x, k - 1);
  }
}

// MILESTONE (optional: change or delete)
// After the first c owed CLRs are logged, exactly the others are still owed.
lemma ToUndoShrinks(L: seq<Rec>, c: nat)
  requires c <= |ToUndo(L)|
  ensures ToUndo(L + ToUndo(L)[..c]) == ToUndo(L)[c..]
{
  var X := ToUndo(L);
  if c > 0 {
    ToUndoShrinks(L, c - 1);
    assert L + X[..c] == (L + X[..c - 1]) + [X[c - 1]];
    OneMore(L + X[..c - 1]);
  } else {
    assert L + X[..0] == L;
  }
}

// MILESTONE (optional: change or delete)
// The committed value is the before-image of the first loser update (the last owed CLR's val).
// {:induction false}: this lemma needs no induction on L, and trying one costs the verifier.
lemma {:induction false} CommittedLast(v0: int, L: seq<Rec>)
  requires NoCLR(L) && Faithful(v0, L) && Strict(L)
  ensures CommittedValue(v0, L) ==
          (if |ToUndo(L)| == 0 then Replay(v0, L) else ToUndo(L)[|ToUndo(L)| - 1].val)
{
  CommittedUntil(v0, L, |L|);
  assert L[..|L|] == L;
}

// WHY: {:induction false} and the explicit call. Automatic induction alone also proves it, but
// fragilely: small edits elsewhere can push it past the resource limit.
lemma {:induction false} CommittedUntil(v0: int, L: seq<Rec>, k: nat)
  requires NoCLR(L) && Faithful(v0, L) && Strict(L)
  requires k <= |L|
  ensures CommittedUpTo(v0, L, k) ==
          (if |Owed(L, k)| == 0 then Replay(v0, L[..k]) else Owed(L, k)[|Owed(L, k)| - 1].val)
{
  if k > 0 {
    CommittedUntil(v0, L, k - 1);
    assert L[..k][..k - 1] == L[..k - 1];
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Everything goes through Replay. Redo from any WAL-consistent page reaches Replay of the
    whole log, and the undo pass ends at the last CLR's val. So both runs in CrashDuringUndo end
    at the same value once you know which CLRs the second run still owes: exactly the ones the
    first run had not logged yet. Generalize each recursion lemma to a middle point (W1).
H2. RedoAny via RedoFrom(Replay(v0, L[..i]), L, i) == Replay(v0, L) for every i (R1-R3).
    RecoverVal: RedoAny, then Undo on CLRs ends at the last val (R1). OneMore via AddCLR (R5-R7,
    W2), Same (below x.comp nothing changes) and Top (the first owed entry drops out).
    ToUndoShrinks: induction on c with the regrouping step (R4, W3). CommittedLast via the same
    equation at every k <= |L|, with Owed(L, k) and L[..k], by explicit induction (W3).
H3. lemma RedoReplay(v0: int, L: seq<Rec>, i: nat) requires i <= |L|
      ensures RedoFrom(Replay(v0, L[..i]), L, i) == Replay(v0, L) decreases |L| - i
    lemma UndoLast(v: int, clrs: seq<Rec>) requires forall j :: 0 <= j < |clrs| ==> clrs[j].CLR?
      ensures Undo(v, clrs) == (if |clrs| == 0 then v else clrs[|clrs| - 1].val) decreases |clrs|
    lemma AddCLR(L: seq<Rec>, x: Rec) requires x.CLR?
      ensures forall i: nat :: Compensated(L + [x], i) <==> Compensated(L, i) || i == x.comp
    lemma Same(L: seq<Rec>, x: Rec, k: nat) requires x.CLR? && k <= x.comp && k <= |L|
      ensures Owed(L + [x], k) == Owed(L, k)
    lemma Top(L: seq<Rec>, x: Rec, k: nat) requires k <= |L| && |Owed(L, k)| > 0 && x == Owed(L, k)[0]
      ensures Owed(L + [x], k) == Owed(L, k)[1..]
    lemma {:induction false} CommittedUntil(v0: int, L: seq<Rec>, k: nat) requires NoCLR(L) &&
      Faithful(v0, L) && Strict(L) && k <= |L| ensures CommittedUpTo(v0, L, k) ==
      (if |Owed(L, k)| == 0 then Replay(v0, L[..k]) else Owed(L, k)[|Owed(L, k)| - 1].val)
    ToUndoShrinks, c > 0: ToUndoShrinks(L, c - 1);
      assert L + X[..c] == (L + X[..c - 1]) + [X[c - 1]]; OneMore(L + X[..c - 1]);
*/
