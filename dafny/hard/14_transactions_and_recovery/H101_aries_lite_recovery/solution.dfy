// H101 | ARIES-lite: redo then undo | 90-120 min | datatypes, sequence extensionality, slices, generalized induction, automatic induction, lemma with returns, if with :|, forall statement, map comprehension, write-ahead logging, crash recovery, ARIES, durability, milestones
// GOAL
//   ARIES-style crash recovery under STEAL (a page may reach disk before its writer commits)
//   and NO-FORCE (a commit need not write its pages), so recovery must redo AND undo. Pages are
//   p: nat holding an int, all 0 at the start. The log holds Upd(t, p, before, after)
//   (transaction t: nat changed page p from before to after) and Commit(t); the LSN (log
//   sequence number) of record log[i] is i. A State has the log, flushed (only log[..flushed]
//   is durable), a volatile cache and the disk (pages Page(val, n)), and acked (the
//   transactions the client was told committed). The frozen Crash(s) keeps log[..flushed], the
//   disk and acked, and resets the cache to the disk (Recover reads only the disk). Val(L, p)
//   is p's value after every Upd of L, in order. pageLSN convention: Reflects(L, p, pg) says
//   the copy pg shows exactly p's records in L[..pg.n], so n is one PAST the last LSN the page
//   shows (real ARIES stores that last LSN and redoes a record when pageLSN < LSN; here the
//   same test reads n <= LSN, and a page no record has reached has n = 0, with no -1 sentinel).
//   AtCrash(s) is what holds when the crash hits: flushed <= |log|; Faithful(log) (each Upd's
//   before is its page's value just before it); Strict(log) (if another transaction updates a
//   page after t did, t's Commit comes in between: strict locking); the write-ahead logging
//   (WAL) rule (each disk page has n <= flushed, so every record it shows is durable, and
//   reflects the log); every page the durable log updates is on the disk (perhaps still as
//   Page(0, 0)); and every acked t has a durable Commit. Committed(L) is the set of t with
//   Commit(t) in L; Losers(L) the t with an Upd in L but no Commit in L. CVal(L, C, p) is Val
//   counting only the Upds of the transactions in C, and the target CommittedState(L, pages)
//   maps each page to CVal at Committed(L). The frozen Recover(c) works page by page: redo
//   (RedoFrom applies record i to the page iff it is an Upd of p and the page's n <= i, then
//   n := i + 1), then undo (UndoPage, newest record first, puts back the before of every Upd of
//   p by a loser). Prove RecoverCorrect: from Crash(s), recovery gives exactly the committed
//   state on every disk page (so on every page the durable log touches). Then prove
//   AckedDurable (durability, the D of ACID): LastWin(L, i) says L[i] is an Upd and every later
//   Upd of its page in L is a loser's; when L[i] is by an acked transaction, recovery leaves
//   L[i]'s after on its page, even if a loser's later value had reached the disk (steal). Val,
//   CVal, Reflects, Faithful, Strict, AtCrash, LastWin and CommittedState are ghost; the rest
//   are compiled. Your helper lemmas need no {:induction false} (cheatsheet Traps). Axiom (the
//   @Axiom attribute, which accepts a lemma without proof) is banned.
// BANNED: Axiom
//
// GUIDE
//   Entries R1–R8 and W1–W2: one per construct, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.
//   ./check accepts your own declarations after END SPEC: put your helper lemmas there.
//   Try a checkpoint on a copy: tools/check-file <copy>

// BEGIN SPEC
datatype Rec = Upd(t: nat, p: nat, before: int, after: int) | Commit(t: nat)

datatype Page = Page(val: int, n: nat)

datatype State = State(log: seq<Rec>, flushed: nat, cache: map<nat, Page>,
                       disk: map<nat, Page>, acked: set<nat>)

// fail-stop crash: the durable log prefix, the disk, flushed and acked survive; the cache is
// reset to the disk
function Crash(s: State): State
  requires s.flushed <= |s.log|
{
  s.(log := s.log[..s.flushed], cache := s.disk)
}

// page p's value after every Upd of L, applied in order to an all-zero disk
ghost function Val(L: seq<Rec>, p: nat): int {
  if |L| == 0 then 0
  else if L[|L| - 1].Upd? && L[|L| - 1].p == p then L[|L| - 1].after
  else Val(L[..|L| - 1], p)
}

// the same, counting only the Upds of the transactions in C
ghost function CVal(L: seq<Rec>, C: set<nat>, p: nat): int {
  if |L| == 0 then 0
  else if L[|L| - 1].Upd? && L[|L| - 1].p == p && L[|L| - 1].t in C then L[|L| - 1].after
  else CVal(L[..|L| - 1], C, p)
}

// pageLSN convention: the copy pg of page p reflects exactly p's records in L[..pg.n]
ghost predicate Reflects(L: seq<Rec>, p: nat, pg: Page) {
  pg.n <= |L| && pg.val == Val(L[..pg.n], p)
}

// every Upd logs the value its page had just before it
ghost predicate Faithful(L: seq<Rec>) {
  forall i :: 0 <= i < |L| && L[i].Upd? ==> L[i].before == Val(L[..i], L[i].p)
}

// strictness: when another transaction updates a page after t did, t committed in between
ghost predicate Strict(L: seq<Rec>) {
  forall i, j :: 0 <= i < j < |L| && L[i].Upd? && L[j].Upd? && L[i].p == L[j].p && L[i].t != L[j].t
    ==> exists c :: i < c < j && L[c] == Commit(L[i].t)
}

// what holds when the crash hits
ghost predicate AtCrash(s: State) {
  && s.flushed <= |s.log|
  && Faithful(s.log)
  && Strict(s.log)
  && (forall p :: p in s.disk ==> s.disk[p].n <= s.flushed && Reflects(s.log, p, s.disk[p]))
  && (forall i :: 0 <= i < s.flushed && s.log[i].Upd? ==> s.log[i].p in s.disk)
  && (forall t :: t in s.acked ==> Commit(t) in s.log[..s.flushed])
}

// the transactions with a Commit record in L
function Committed(L: seq<Rec>): set<nat> {
  set i | 0 <= i < |L| && L[i].Commit? :: L[i].t
}

// the transactions with an Upd in L and no Commit in L
function Losers(L: seq<Rec>): set<nat> {
  set i | 0 <= i < |L| && L[i].Upd? && L[i].t !in Committed(L) :: L[i].t
}

// L[i] is an Upd, and every later Upd of its page in L is by a loser
ghost predicate LastWin(L: seq<Rec>, i: int) {
  0 <= i < |L| && L[i].Upd?
  && forall j :: i < j < |L| && L[j].Upd? && L[j].p == L[i].p ==> L[j].t in Losers(L)
}

// the recovery target: every page's value after the committed transactions' Upds only
ghost function CommittedState(L: seq<Rec>, pages: set<nat>): map<nat, int> {
  map p | p in pages :: CVal(L, Committed(L), p)
}

// redo pass on page p from LSN i: record i is applied iff it is an Upd of p and pg.n <= i
function RedoFrom(pg: Page, p: nat, L: seq<Rec>, i: nat): Page
  requires i <= |L|
  decreases |L| - i
{
  if i == |L| then pg
  else if L[i].Upd? && L[i].p == p && pg.n <= i then RedoFrom(Page(L[i].after, i + 1), p, L, i + 1)
  else RedoFrom(pg, p, L, i + 1)
}

// record r is undone on page p: an Upd of p by a transaction in Ls
predicate Undoes(r: Rec, p: nat, Ls: set<nat>) {
  r.Upd? && r.p == p && r.t in Ls
}

// undo pass, newest record first: put back the before of every record that Undoes says
function UndoPage(v: int, p: nat, L: seq<Rec>, Ls: set<nat>): int
  decreases |L|
{
  if |L| == 0 then v
  else if Undoes(L[|L| - 1], p, Ls) then UndoPage(L[|L| - 1].before, p, L[..|L| - 1], Ls)
  else UndoPage(v, p, L[..|L| - 1], Ls)
}

// recovery, page by page: redo the whole durable log from LSN 0, then undo the losers
function Recover(c: State): map<nat, int> {
  map p | p in c.disk :: UndoPage(RedoFrom(c.disk[p], p, c.log, 0).val, p, c.log, Losers(c.log))
}
// END SPEC

/* SKELETON · RecoverCorrect
  Work bottom-up: prove the five milestones below this lemma first, in order. Each is a hole;
  change or delete any of them if you prefer your own route. Steps marked "a helper of your
  own" are lemmas you write after END SPEC, next to the milestone they serve. Recursive calls
  marked "optional" are made for you by Dafny's automatic induction (R5, cheatsheet Traps):
  write them to see the induction, or leave them out.
  1. FaithfulPrefix. The crash cuts the log to L[..f], and Faithful must survive the cut. A
     forall statement over the Upd positions i < f, whose body is the slice step that turns
     L[..f][..i] into L[..i]. (Strict survives the cut with no step.)                          R1
  2. RedoReplay. RedoFrom recurses FORWARD from LSN 0, so an induction needs the fact at every
     start i: a helper of your own with decreases |L| - i, which RedoReplay calls at i = 0.
     Its hypothesis says what the page reflects at i. The page may be AHEAD of i (n > i: redo
     skips records it already shows), so it reflects the records before the larger of i and n,
     not the records before i (that slice in Dafny, and the bound it needs: cheatsheet row "a
     slice up to the larger of two positions"). Two cases: i == |L| (the step that turns L[..|L|] into L), and
     i < |L| (the slice step for L[..i + 1][..i], then, optional, the recursive call at i + 1
     with the page that record i leaves). The decreases is needed either way: automatic
     induction uses it too.                                                       R2, R3, R4, W1
  3. UndoFirst. UndoPage peels off the LAST record, so the induction is from the back, on
     k = |L| - 1 (the decreases |L| is given). If k is f, nothing before f is undone: a helper
     of your own, UndoNone (no record of L Undoes p, so UndoPage gives v back), which Dafny
     proves with an empty body. Otherwise, optional, the recursive call on L[..k] at the value
     record k leaves. So the one step you must write is the UndoNone call when k == f.     R5
  4. CommittedSplit. Two helpers of your own. Agree: when every Upd of p in L is by C,
     CVal(L, C, p) == Val(L, p) (an empty body). Skip: when no Upd of p from position f on is
     by C, CVal(L, C, p) == CVal(L[..f], C, p). From the back: if |L| > f, the slice step for
     L[..|L| - 1][..f] (then, optional, the recursive call on L[..|L| - 1]); otherwise the step
     L[..f] == L. CommittedSplit is Agree on L[..f], then Skip.                         R2, R3, R5
  5. PageRecovers. RedoReplay first. Then split on whether some record of L Undoes p, with an
     if and :|. If one does, name the FIRST one with a lemma of your own that returns it (from
     any position g that Undoes p, a position f <= g that does, with none before it), then
     UndoFirst and CommittedSplit at f. Otherwise UndoNone, CommittedSplit at |L| and the
     L[..|L|] step. Faithful (the before at f) and Strict (every Upd of p from f on is a
     loser's) are used with no step of yours.                                        R6, R7, W2
  6. RecoverCorrect. FaithfulPrefix at flushed. Then a forall statement over the disk pages:
     the slice step that carries the page's Reflects from s.log to the durable log (its n is
     <= flushed), then PageRecovers. The map equality needs no step.                     R1, R8
  Checkpoints. The stub: "a postcondition could not be proved on this return path" at each empty
  body, related location its ensures. In RecoverCorrect, without the FaithfulPrefix call: "a
  precondition for this call could not be proved" at the PageRecovers call, related location
  Faithful(L) in its requires; without the slice step: the same error, related location
  Reflects(L, p, pg); without the PageRecovers call: "possible violation of postcondition of
  forall statement". FaithfulPrefix without its slice step: that forall error. The RedoGen
  hypothesis written at L[..i]: the precondition error at the call in RedoReplay and at the
  recursive call of the skip case, or, if you left the calls out, the precondition error at
  RedoReplay's call and the postcondition error at the else; with pg.n <= i added to it instead:
  two precondition errors, both at RedoReplay's call, one with related location Val(L[..i], p)
  and one with related location pg.n <= i (the call at 0 fails on both), with or without the
  calls. RedoGen without pg.n <= |L| in its requires: "upper bound below lower bound or above
  length of sequence" at the slice in its hypothesis, and the postcondition error at
  if i == |L|, with or without the calls. RedoGen without decreases |L| - i: "cannot prove
  termination; try supplying a decreases clause" at both recursive calls, or, if you left the
  calls out, the postcondition error at the else; without the L[..|L|] step: the postcondition
  error at if i == |L|; without the slice step: the precondition error at the skip case's
  recursive call, or the postcondition error at the else if you left the calls out. UndoFirst
  without the UndoNone call: the postcondition error at if k == f. Skip without its slice step:
  the postcondition error at if |L| > f; without the L[..f] == L step: the same error at the
  else. In PageRecovers, UndoFirst at g instead of the first position: the precondition error at
  that call, related location UndoFirst's "nothing before f" requires. Without the RedoReplay
  call, or without any one step of the else branch: the postcondition error at the else only
  (when a loser touched p, undo overwrites whatever redo left). The first-position lemma without
  its recursive call: the postcondition error at its {, related location its forall j conjunct.
*/

// BEGIN SPEC
lemma RecoverCorrect(s: State)
  requires AtCrash(s)
  ensures Recover(Crash(s)) == CommittedState(Crash(s).log, s.disk.Keys)
// END SPEC
{
  var L := s.log[..s.flushed];
  FaithfulPrefix(s.log, s.flushed);
  forall p | p in s.disk
    ensures Recover(Crash(s))[p] == CommittedState(L, s.disk.Keys)[p]
  {
    // WHY: the disk page reflects s.log[..n]; the lemma wants the durable log's L[..n]
    assert L[..s.disk[p].n] == s.log[..s.disk[p].n];
    PageRecovers(L, p, s.disk[p]);
  }
}

// MILESTONE (optional: change or delete)
// The crash cut keeps the before-images faithful.
lemma FaithfulPrefix(L: seq<Rec>, f: nat)
  requires f <= |L| && Faithful(L)
  ensures Faithful(L[..f])
{
  forall i | 0 <= i < f && L[i].Upd? ensures L[i].before == Val(L[..f][..i], L[i].p) {
    assert L[..f][..i] == L[..i];
  }
}

// MILESTONE (optional: change or delete)
// Redo from any copy that reflects L ends at p's value after all of L, whatever its pageLSN.
lemma RedoReplay(pg: Page, p: nat, L: seq<Rec>)
  requires Reflects(L, p, pg)
  ensures RedoFrom(pg, p, L, 0).val == Val(L, p)
{
  RedoGen(pg, p, L, 0);
}

// WHY: at start i the page may be ahead of i (n > i), so it reflects L[..max(i, n)], not L[..i]
lemma RedoGen(pg: Page, p: nat, L: seq<Rec>, i: nat)
  requires i <= |L| && pg.n <= |L|
  requires pg.val == Val(L[..if i < pg.n then pg.n else i], p)
  ensures RedoFrom(pg, p, L, i).val == Val(L, p)
  decreases |L| - i
{
  if i == |L| {
    assert L[..|L|] == L;
  } else {
    assert L[..i + 1][..i] == L[..i];
    // WHY: optional: automatic induction makes these two calls (it uses the decreases too)
    if L[i].Upd? && L[i].p == p && pg.n <= i {
      RedoGen(Page(L[i].after, i + 1), p, L, i + 1);
    } else {
      RedoGen(pg, p, L, i + 1);
    }
  }
}

// MILESTONE (optional: change or delete)
// Undo ends at the before of the first record it undoes, whatever value it starts from.
lemma UndoFirst(v: int, p: nat, L: seq<Rec>, Ls: set<nat>, f: nat)
  requires f < |L| && Undoes(L[f], p, Ls)
  requires forall j :: 0 <= j < f ==> !Undoes(L[j], p, Ls)
  ensures UndoPage(v, p, L, Ls) == L[f].before
  decreases |L|
{
  var k := |L| - 1;
  if k == f {
    UndoNone(L[f].before, p, L[..k], Ls);
  } else if Undoes(L[k], p, Ls) {
    // WHY: optional: automatic induction makes this call and the next one
    UndoFirst(L[k].before, p, L[..k], Ls, f);
  } else {
    UndoFirst(v, p, L[..k], Ls, f);
  }
}

lemma UndoNone(v: int, p: nat, L: seq<Rec>, Ls: set<nat>)
  requires forall j :: 0 <= j < |L| ==> !Undoes(L[j], p, Ls)
  ensures UndoPage(v, p, L, Ls) == v
{
}

// MILESTONE (optional: change or delete)
// p's records before f are all by C and none after: the C-value is the value before f.
lemma CommittedSplit(L: seq<Rec>, C: set<nat>, p: nat, f: nat)
  requires f <= |L|
  requires forall j :: 0 <= j < f && L[j].Upd? && L[j].p == p ==> L[j].t in C
  requires forall j :: f <= j < |L| && L[j].Upd? && L[j].p == p ==> L[j].t !in C
  ensures CVal(L, C, p) == Val(L[..f], p)
{
  Agree(L[..f], C, p);
  Skip(L, C, p, f);
}

lemma Agree(L: seq<Rec>, C: set<nat>, p: nat)
  requires forall j :: 0 <= j < |L| && L[j].Upd? && L[j].p == p ==> L[j].t in C
  ensures CVal(L, C, p) == Val(L, p)
{
}

lemma Skip(L: seq<Rec>, C: set<nat>, p: nat, f: nat)
  requires f <= |L|
  requires forall j :: f <= j < |L| && L[j].Upd? && L[j].p == p ==> L[j].t !in C
  ensures CVal(L, C, p) == CVal(L[..f], C, p)
{
  if |L| > f {
    assert L[..|L| - 1][..f] == L[..f];
    // WHY: optional: automatic induction makes this call
    Skip(L[..|L| - 1], C, p, f);
  } else {
    assert L[..f] == L;
  }
}

// MILESTONE (optional: change or delete)
// One page: redo, then undo, gives the committed value.
lemma PageRecovers(L: seq<Rec>, p: nat, pg: Page)
  requires Faithful(L) && Strict(L) && Reflects(L, p, pg)
  ensures UndoPage(RedoFrom(pg, p, L, 0).val, p, L, Losers(L)) == CVal(L, Committed(L), p)
{
  var Ls := Losers(L);
  RedoReplay(pg, p, L);
  var v := RedoFrom(pg, p, L, 0).val;
  if g :| 0 <= g < |L| && Undoes(L[g], p, Ls) {
    // WHY: UndoFirst needs the FIRST undone record; g is just some undone record
    var f := First(L, p, Ls, g);
    UndoFirst(v, p, L, Ls, f);
    CommittedSplit(L, Committed(L), p, f);
  } else {
    UndoNone(v, p, L, Ls);
    CommittedSplit(L, Committed(L), p, |L|);
    assert L[..|L|] == L;
  }
}

lemma First(L: seq<Rec>, p: nat, Ls: set<nat>, g: nat) returns (f: nat)
  requires g < |L| && Undoes(L[g], p, Ls)
  ensures f <= g && Undoes(L[f], p, Ls) && forall j :: 0 <= j < f ==> !Undoes(L[j], p, Ls)
{
  f := g;
  if j :| 0 <= j < g && Undoes(L[j], p, Ls) {
    f := First(L, p, Ls, j);
  }
}

/* SKELETON · AckedDurable
  A corollary of RecoverCorrect: no new milestone, and Skip (step 4) does the CVal work.
  1. RecoverCorrect(s): now Recover(Crash(s)) is CommittedState, so on L[i].p (a disk page:
     AtCrash) it is CVal(L, Committed(L), L[i].p), with L the durable log.
  2. A forall statement over the positions i with LastWin(L, i) and L[i].t acked, whose body is
     one call: Skip at f = i + 1. Its requires holds with no step: every later Upd of the page
     is a loser's, and a loser has no Commit, so it is not in Committed(L). Then CVal(L[..i + 1],
     ...) unfolds by itself: its last record is L[i], by a transaction with a durable Commit
     (acked, AtCrash), so in Committed(L) with no step either.                              R1
  Checkpoints. Without the RecoverCorrect call, or without the Skip call: "possible violation
  of postcondition of forall statement". Skip at i instead of i + 1: "a precondition for this
  call could not be proved", related location Skip's requires about the positions from f on
  (L[i] itself is committed).
*/

// BEGIN SPEC
lemma AckedDurable(s: State)
  requires AtCrash(s)
  ensures forall i :: LastWin(Crash(s).log, i) && Crash(s).log[i].t in s.acked
            ==> Recover(Crash(s))[Crash(s).log[i].p] == Crash(s).log[i].after
// END SPEC
{
  var L := s.log[..s.flushed];
  // WHY: the theorem above turns Recover into CVal on every disk page, and L[i].p is one
  RecoverCorrect(s);
  forall i | LastWin(L, i) && L[i].t in s.acked ensures Recover(Crash(s))[L[i].p] == L[i].after {
    // WHY: acked means a durable Commit, so L[i].t is in Committed(L), and the later Upds of the
    // page are losers', so none is in Committed(L): CVal stops at L[..i + 1], whose last is L[i]
    Skip(L, Committed(L), L[i].p, i + 1);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Recover is page by page, so prove one page (PageRecovers) and lift it over the disk with
    a forall statement (R8). On one page, redo ends at Val(L, p) whatever the page's n, undo
    ends at the before of the first record it undoes, and Faithful says that before is
    Val(L[..f], p), the committed value (CommittedSplit). AckedDurable is a corollary: once
    RecoverCorrect holds, it is a fact about CVal alone.
H2. RedoReplay: generalize over the start LSN i (R4, W1); the page reflects the records before
    max(i, n). UndoFirst and Skip go from the back, on L[..|L| - 1]; automatic induction gives
    the hypothesis on the shorter log (R5), so what you write are the base cases and the slice
    steps. The first undone record: a lemma that returns it (R7), inside an if with :| (R6, W2).
    Strict and the map equality need no step of yours. In AckedDurable, no committed Upd of the
    page comes after the acked record, so CVal stops right after it: that is Skip.
H3. lemma RedoGen(pg: Page, p: nat, L: seq<Rec>, i: nat)
      requires i <= |L| && pg.n <= |L|
      requires pg.val == Val(L[..if i < pg.n then pg.n else i], p)
      ensures RedoFrom(pg, p, L, i).val == Val(L, p)  decreases |L| - i
    lemma First(L: seq<Rec>, p: nat, Ls: set<nat>, g: nat) returns (f: nat)
      requires g < |L| && Undoes(L[g], p, Ls)
      ensures f <= g && Undoes(L[f], p, Ls) && forall j :: 0 <= j < f ==> !Undoes(L[j], p, Ls)
    UndoFirst:  if |L| - 1 == f { UndoNone(L[f].before, p, L[..f], Ls); }
    With L := s.log[..s.flushed], the slice step for a disk page p in RecoverCorrect is
      assert L[..s.disk[p].n] == s.log[..s.disk[p].n];
    and the step for a position i in AckedDurable is  Skip(L, Committed(L), L[i].p, i + 1);
*/
