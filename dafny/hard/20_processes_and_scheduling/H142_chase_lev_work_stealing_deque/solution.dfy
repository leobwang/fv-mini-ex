// H142 | Chase-Lev work-stealing deque under SC | 90-120 min | ghost state machine, pcs with snapshot fields, compare-and-swap, stale snapshots, recursive multiset over an index range, induction on a range, frame lemma, multiset counting, per-step lemmas, ghost while loop in a lemma, learner-written inductive invariant, trace induction, milestones, processes, work stealing, Chase-Lev
// GOAL
//   A work-stealing scheduler gives each CPU a deque (double-ended queue) of tasks: the owner
//   CPU pushes and pops at the bottom end, an idle CPU (the thief) steals from the top end. This
//   is the Chase-Lev deque in the form of Le et al. (PPoPP 2013), with one owner and one thief,
//   under sequential consistency (every step is one atomic access in one global order; no weak
//   memory). buf is an unbounded array with no resizing, a map from index to task; Get(buf, i)
//   reads index i, and -1 if it was never written. top and bottom are shared ints; the live
//   tasks sit at top .. bottom - 1. Each pushed task is a fresh id from the ghost counter next
//   (0, 1, 2, ...). Owner and Thief are the two program counters (pcs: the step each thread runs
//   next), carrying the thread's local snapshots b, t, x. Push is ONE step, buf[bottom] := next;
//   bottom := bottom + 1. That is a reduction, frozen in the spec: two accesses count as one
//   atomic step, because no thief step between them could tell the difference. Only the owner
//   writes buf and bottom, and while the owner is idle (the only time it pushes) the thief never
//   reads buf[i] for i >= bottom. Pop: P1 b := bottom - 1; bottom := b. P2 t := top. P3: if t < b,
//   take buf[b], done; if t == b, CAS(top, t, t + 1) (compare-and-swap: if top still equals t, set
//   it to t + 1 and succeed, else fail), taking buf[b] on success, then P4; if t > b (empty), P4.
//   P4 bottom := b + 1, done. (Reading buf[b] inside the P3 step is sound: nobody else writes
//   it.) Steal: S1 t := top. S2 if t < bottom go on, else give up (empty). S3 x := buf[t].
//   S4 CAS(top, t, t + 1), taking x on success. A failed CAS takes nothing. The ghost seq taken
//   records every successful take. Window(buf, lo, hi) is the multiset of Get(buf, i) for
//   lo <= i < hi; Ids(n) is the multiset {0, ..., n - 1}. Safety(s): taken has no duplicates
//   (NoDup), every taken id is in 0 .. next - 1, and when both threads are idle, taken plus the
//   live window are exactly the ids pushed so far. IsTrace(tr): tr[0] satisfies Init (empty
//   deque, both idle) and every two neighbours are one Next step apart (OwnerNext or ThiefNext).
//   Prove Safe: every state of every trace is safe. Not modelled: resizing, several thieves,
//   integer wraparound, weak memory. Safety is not inductive: you design the inductive
//   invariant Inv (its body is the hole). The milestones are WindowLow (Window peeled at its
//   low end), OwnerStep and ThiefStep (each kind of step keeps Inv), and InvSafety.
//
// GUIDE
//   Entries R1–R7, W1–W3: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration below with a hole has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
// The owner's pc: Idle (next: push or P1), or the pop step it runs next, with its snapshots.
datatype Owner = Idle | P2(b: int) | P3(b: int, t: int) | P4(b: int)

// The thief's pc: Ready (next: S1), or the steal step it runs next, with its snapshots.
datatype Thief = Ready | S2(t: int) | S3(t: int) | S4(t: int, x: int)

// buf: the array; top, bottom: the shared indices; o, th: the two pcs;
// next: the next fresh id; taken: every successful take, in order
datatype St = St(buf: map<int, int>, top: int, bottom: int, o: Owner, th: Thief,
                 ghost next: nat, ghost taken: seq<int>)

// read index i of the array; -1 (never an id) if it was never written
function Get(buf: map<int, int>, i: int): int
{
  if i in buf then buf[i] else -1
}

// the multiset of Get(buf, i) for lo <= i < hi, peeled at the high end
ghost function Window(buf: map<int, int>, lo: int, hi: int): multiset<int>
  decreases hi - lo
{
  if lo >= hi then multiset{} else Window(buf, lo, hi - 1) + multiset{Get(buf, hi - 1)}
}

// the multiset {0, 1, ..., n - 1}
ghost function Ids(n: int): multiset<int>
  decreases n
{
  if n <= 0 then multiset{} else Ids(n - 1) + multiset{n - 1}
}

ghost predicate Init(s: St)
{
  s == St(map[], 0, 0, Idle, Ready, 0, [])
}

// owner, idle: buf[bottom] := next; bottom := bottom + 1 (one step, see the GOAL)
ghost predicate Push(s: St, s': St)
{
  && s.o == Idle
  && s' == s.(buf := s.buf[s.bottom := s.next], bottom := s.bottom + 1, next := s.next + 1)
}

// P1: b := bottom - 1; bottom := b
ghost predicate Pop1(s: St, s': St)
{
  s.o == Idle && s' == s.(bottom := s.bottom - 1, o := P2(s.bottom - 1))
}

// P2: t := top
ghost predicate Pop2(s: St, s': St)
{
  s.o.P2? && s' == s.(o := P3(s.o.b, s.top))
}

// P3: t < b: take buf[b], done. t == b: CAS(top, t, t + 1), take buf[b] on success; P4.
// t > b: empty; P4.
ghost predicate Pop3(s: St, s': St)
{
  && s.o.P3?
  && var b, t := s.o.b, s.o.t;
     s' == if t < b then s.(o := Idle, taken := s.taken + [Get(s.buf, b)])
           else if t == b && s.top == t then s.(top := t + 1, o := P4(b), taken := s.taken + [Get(s.buf, b)])
           else s.(o := P4(b))
}

// P4: bottom := b + 1, done
ghost predicate Pop4(s: St, s': St)
{
  s.o.P4? && s' == s.(bottom := s.o.b + 1, o := Idle)
}

// S1: t := top
ghost predicate Steal1(s: St, s': St)
{
  s.th == Ready && s' == s.(th := S2(s.top))
}

// S2: read bottom; t < bottom: go on, else give up
ghost predicate Steal2(s: St, s': St)
{
  s.th.S2? && s' == s.(th := if s.th.t < s.bottom then S3(s.th.t) else Ready)
}

// S3: x := buf[t]
ghost predicate Steal3(s: St, s': St)
{
  s.th.S3? && s' == s.(th := S4(s.th.t, Get(s.buf, s.th.t)))
}

// S4: CAS(top, t, t + 1), take x on success; done either way
ghost predicate Steal4(s: St, s': St)
{
  && s.th.S4?
  && s' == if s.top == s.th.t then s.(top := s.top + 1, th := Ready, taken := s.taken + [s.th.x])
           else s.(th := Ready)
}

ghost predicate OwnerNext(s: St, s': St)
{
  Push(s, s') || Pop1(s, s') || Pop2(s, s') || Pop3(s, s') || Pop4(s, s')
}

ghost predicate ThiefNext(s: St, s': St)
{
  Steal1(s, s') || Steal2(s, s') || Steal3(s, s') || Steal4(s, s')
}

ghost predicate Next(s: St, s': St)
{
  OwnerNext(s, s') || ThiefNext(s, s')
}

// no id occurs twice
ghost predicate NoDup(xs: seq<int>)
{
  forall i, j :: 0 <= i < j < |xs| ==> xs[i] != xs[j]
}

// nothing taken twice, only pushed ids taken, and (both idle) nothing lost
ghost predicate Safety(s: St)
{
  && NoDup(s.taken)
  && (forall i :: 0 <= i < |s.taken| ==> 0 <= s.taken[i] < s.next)
  && (s.o == Idle && s.th == Ready ==> multiset(s.taken) + Window(s.buf, s.top, s.bottom) == Ids(s.next))
}

ghost predicate IsTrace(tr: seq<St>)
{
  |tr| > 0 && Init(tr[0]) && forall i :: 0 <= i < |tr| - 1 ==> Next(tr[i], tr[i + 1])
}
// END SPEC

/* SKELETON · Inv
  Inv is yours: a predicate on one state that holds at Init, is kept by every Next step, and
  gives Safety. Safety alone is not kept: its nothing-lost part is silent while a thread is
  inside a pop or a steal, and no part mentions a snapshot. Inv must say what each snapshot still guarantees.
  Its roles, one conjunct per line, each with a comment naming its role, so that an error's
  related location points at the one that fails (what each one says is yours to find; H2 and H3
  tell):
    1. the end: how far top can get. The live window ends at bottom while the owner is idle.
       Where does it end during a pop, when P1 has lowered bottom but the task at b is not
       taken yet? Decide it for each owner pc, and write it as your own function of the state,
       outside the spec;
    2. the owner's snapshot b: what it says about bottom during a pop;
    3. the take with no CAS: what must hold of top for an owner about to do it;
    4. the thief's snapshot t: how a stale t compares with top;
    5. the race: which indices a thief whose CAS would succeed now may aim at. Walk through a
       pop: the answer depends on how far the owner has got;
    6. the thief's snapshot x: what it holds when the CAS would succeed;
    7. nothing lost: Safety's third conjunct holds only while both are idle. State one that
       holds in every state, with your end from role 1.
  Dafny checks Init ==> Inv by itself (no lemma needed, if your roles are right).
  The file as you get it (Inv `true`, every body empty) shows five errors: one at WindowLow's
  `{`, three at InvSafety's and one at Safe's. OwnerStep and ThiefStep pass there only because
  Inv is `true`; they start to fail once you write a real Inv.
  Checkpoints, with every other body from the solution and roles written as in the solution. An
  equivalent Inv written another way can fail in other places; where one did, the text says so.
  Errors say "a postcondition could not be proved on this return path" unless quoted otherwise.
  Inv left `true` (the stub's): five errors, none in OwnerStep or ThiefStep: "a precondition for
  this call could not be proved" at the S4 helper's WindowLow call (lo < hi), and in InvSafety
  one at its `{` (related location Safety's nothing-lost conjunct) plus three "possible violation
  of postcondition of forall statement" at its two forall ensures. Inv := Safety(s): ten errors,
  in both step lemmas and their helpers (Safety is not kept): nine with related locations inside
  Safety, and the precondition error at the WindowLow call.
  Two first guesses that fail. The end as bottom at every owner pc: five errors. If role 5 does
  not use your end function, two are at OwnerStep's `} else if Pop3` line and two at the Pop3
  helper's `{` (roles 1 and 7 each time), and one is the precondition error at the WindowLow
  call. If role 5 does use it, three are at that OwnerStep line (roles 1, 5 and 7) and two at
  the Pop3 helper's `{` (roles 1 and 7). Role 5 as "below bottom" and nothing else: one error,
  at OwnerStep's `} else if Pop3` line, role 5.
  Without role 1: one error at the Push helper's `{`, role 7. Without role 2: errors for roles 1
  and 7 at the Pop3 helper's `{`, and more; four to eight in all, depending on whether your end
  uses bottom or the owner's b during a pop, and whether role 5 uses your end function (the
  solution's Inv: seven, in OwnerStep, the Pop3 helper and the S4 helper). Without role 3: one
  at the Pop3 helper's `{`, role 1. Without role 4: one there, role 5. Without role 5: three, at
  the Push helper's `{` (role 6), at the S4 helper's `if s.top == s.th.t` line (role 3), and the
  precondition error at its WindowLow call. Without role 6: one at that `if` line, role 7.
  Without role 7: four, all in InvSafety: those of `true` except the precondition error.
  Try a checkpoint on a copy: tools/check-file <copy>
*/

// the end of the live window: bottom, or bottom + 1 while the owner is inside a pop
function End(s: St): int
{
  if s.o.Idle? then s.bottom else s.bottom + 1
}

ghost predicate Inv(s: St)
{
  // 1. top never passes the end of the live window
  && s.top <= End(s)
  // 2. inside a pop, the owner's b is bottom
  && (!s.o.Idle? ==> s.o.b == s.bottom)
  // 3. an owner about to take b with no CAS: the thief has not reached b
  && (s.o.P3? && s.o.t < s.o.b ==> s.top <= s.o.b)
  // 4. the thief's stale t: never ahead of top
  && (!s.th.Ready? ==> s.th.t <= s.top)
  // 5. the race: a thief whose CAS would win aims at a live task
  && ((s.th.S3? || s.th.S4?) && s.top == s.th.t ==>
        s.th.t < s.bottom || (s.o.P2? && s.th.t == s.o.b) || (s.o.P3? && s.th.t == s.o.b == s.o.t))
  // 6. a thief whose CAS would win holds the task at its index
  && (s.th.S4? && s.top == s.th.t ==> s.th.x == Get(s.buf, s.th.t))
  // 7. nothing lost
  && multiset(s.taken) + Window(s.buf, s.top, End(s)) == Ids(s.next)
}

/* SKELETON · WindowLow
  Window peels its HIGH end, so Window(buf, lo, hi) unfolds to Window(buf, lo, hi - 1) and the
  task at hi - 1 by itself (R1). The thief takes from the LOW end, which needs this lemma.
  1. Induction on hi - lo: if lo + 1 < hi, call WindowLow(buf, lo, hi - 1). Both sides then
     unfold at hi - 1 by themselves.                                                      R1, R2
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return
  path" at WindowLow's `{`, related location its ensures.
*/

// MILESTONE (optional: change or delete)
lemma WindowLow(buf: map<int, int>, lo: int, hi: int)
  requires lo < hi
  ensures Window(buf, lo, hi) == multiset{Get(buf, lo)} + Window(buf, lo + 1, hi)
  decreases hi - lo
{
  if lo + 1 < hi {
    WindowLow(buf, lo, hi - 1);
  }
}

// Window does not see writes outside lo .. hi - 1 (Dafny's own induction proves it)
lemma WindowFrame(buf: map<int, int>, buf': map<int, int>, lo: int, hi: int)
  requires forall i :: lo <= i < hi ==> Get(buf', i) == Get(buf, i)
  ensures Window(buf', lo, hi) == Window(buf, lo, hi)
  decreases hi - lo
{
}

/* SKELETON · OwnerStep
  1. Split on the step with `if Push(s, s') { … } else if Pop3(s, s') { … }`, and give each of
     the two its own helper lemma (requires Inv(s) and that step, ensures Inv(s')). Pop1, Pop2
     and Pop4 need no step.
  2. Push writes buf[bottom], outside the window. A frame lemma WindowFrame: if buf' agrees
     with buf on lo <= i < hi, Window(buf', lo, hi) == Window(buf, lo, hi). Dafny proves it by
     its own induction (empty body). Call it at (top, bottom); the new task then joins at the
     high end by unfolding (R1).                                                          R3, W1
  3. Pop3 takes the task at b. If t < b, the window loses its high end by unfolding (no step).
     If the CAS wins, the one slot at b is all there was: assert that
     Window(buf, b, b + 1) is multiset{Get(buf, b)}.                                     R1, R4
  Checkpoints, on a copy of the solution. All errors say "a postcondition could not be proved
  on this return path", related location role 7. Empty OwnerStep (helpers not called): one
  error at OwnerStep's `{`. Without the WindowFrame call: one at the Push helper's `{`.
  Without the assert: one at the Pop3 helper's `{`. The two helper bodies written straight into
  OwnerStep's branches: "Verification out of resource (OwnerStep)" with the solution's Inv. With
  two equivalent ones it verified, but used 6 to 8 of the 10 million resource units allowed.
*/

// MILESTONE (optional: change or delete)
lemma OwnerStep(s: St, s': St)
  requires Inv(s) && OwnerNext(s, s')
  ensures Inv(s')
{
  // WHY: one lemma per step that moves the window; all of them inline here make one
  // verification condition (the formula Dafny hands the solver) too big for the resource limit.
  if Push(s, s') {
    PushInv(s, s');
  } else if Pop3(s, s') {
    Pop3Inv(s, s');
  }
}

lemma PushInv(s: St, s': St)
  requires Inv(s) && Push(s, s')
  ensures Inv(s')
{
  // WHY: the write at bottom is outside the window top .. bottom - 1.
  WindowFrame(s.buf, s'.buf, s.top, s.bottom);
}

lemma Pop3Inv(s: St, s': St)
  requires Inv(s) && Pop3(s, s')
  ensures Inv(s')
{
  // WHY: the CAS branch; the window top .. b + 1 is the single slot b there.
  assert Window(s.buf, s.o.b, s.o.b + 1) == multiset{Get(s.buf, s.o.b)};
}

/* SKELETON · ThiefStep
  1. Split on Steal4 with `if Steal4(s, s') { … }` and give S4 its own helper lemma, as in
     OwnerStep. Steal1, Steal2 and Steal3 need no step.
  2. In the helper: only a successful CAS (top equals the thief's t) changes the window. top
     moves past the task taken, so the window loses its LOW end: call WindowLow at
     (top, your end). A failed CAS needs no step.                                         W1
  Checkpoints, on a copy of the solution. Empty ThiefStep: one error, "a postcondition could
  not be proved on this return path" at ThiefStep's `{`, related location role 7. Without the
  WindowLow call: the same error at the helper's `if s.top == s.th.t` line. With no helper (one
  branch `if Steal4(s, s') && s.top == s.th.t` around the call): it verifies. It used about 7
  of the 10 million resource units allowed with the solution's Inv, and 2 to 3 million with
  equivalent ones written another way. With the helper (solution's Inv) ThiefStep used 0.3
  million and the helper 0.6 million.
*/

// MILESTONE (optional: change or delete)
lemma ThiefStep(s: St, s': St)
  requires Inv(s) && ThiefNext(s, s')
  ensures Inv(s')
{
  // WHY: as in OwnerStep, the step that moves the window gets its own lemma (resource limit).
  if Steal4(s, s') {
    Steal4Inv(s, s');
  }
}

lemma Steal4Inv(s: St, s': St)
  requires Inv(s) && Steal4(s, s')
  ensures Inv(s')
{
  if s.top == s.th.t {
    // WHY: the thief takes the LOW end of the window; Window unfolds only at the high end.
    WindowLow(s.buf, s.top, End(s));
  }
}

// Ids(n) holds each of 0 .. n - 1 once (Dafny's own induction proves it). One x, not
// forall x: the forall version's trigger Ids(n)[x] never appears in InvSafety's goals.
lemma IdsCount(n: nat, x: int)
  ensures Ids(n)[x] == if 0 <= x < n then 1 else 0
{
}

/* SKELETON · InvSafety
  1. A helper IdsCount(n, x): Ids(n)[x] is 1 when 0 <= x < n, else 0. Dafny proves it by its
     own induction (empty body). State it for ONE x: a `forall x` version is never used,
     because its trigger, the term Ids(n)[x], appears nowhere in these goals.             R6
  2. Range of taken: a forall statement over i, with the ensures; body IdsCount(next, taken[i]).
     Role 7 bounds the count of x in taken by its count in Ids(next).                     R6, W2
  3. NoDup: a forall statement over i < j, with the ensures taken[i] != taken[j]; body
     IdsCount at taken[i], then split taken at j (two equal entries would count twice).   R5, W2
  4. Nothing lost while both are idle: no step (your end is bottom then).
  Checkpoints, on a copy of the solution. Empty body: two errors, "a postcondition could not be
  proved on this return path" at InvSafety's `{`, related locations NoDup and the range
  conjunct of Safety (nothing-lost needs no step). Without the first forall statement: one of
  them, the range conjunct. IdsCount stated `forall x` and called as IdsCount(s.next): three
  "possible violation of postcondition of forall statement", two at the range ensures (one per
  bound) and one at the NoDup ensures. Without the split assert, or without the IdsCount call
  in the second forall: one such error, at the NoDup ensures.
*/

// MILESTONE (optional: change or delete)
lemma InvSafety(s: St)
  requires Inv(s)
  ensures Safety(s)
{
  forall i | 0 <= i < |s.taken|
    ensures 0 <= s.taken[i] < s.next
  {
    IdsCount(s.next, s.taken[i]);
  }
  forall i, j | 0 <= i < j < |s.taken|
    ensures s.taken[i] != s.taken[j]
  {
    IdsCount(s.next, s.taken[i]);
    // WHY: two equal entries, one in each part, would count twice in multiset(taken).
    assert s.taken == s.taken[..j] + s.taken[j..];
  }
}

/* SKELETON · Safe
  1. A ghost while loop in the lemma: var k := 0; while k < |tr|, with invariants k <= |tr| and
     "Inv holds at every index below k".                                                     R7
  2. Body: if k > 0, the pair (tr[k - 1], tr[k]) is one Next step: if OwnerNext, OwnerStep on
     it, else ThiefStep. Then k := k + 1.                                                     W3
  3. After the loop: a forall statement over 0 <= i < |tr| whose body is InvSafety(tr[i]).   W3
  Checkpoints, on a copy of the solution. Empty body: one error, "a postcondition could not be
  proved on this return path" at Safe's `{`. Without the Inv invariant: five "a precondition
  for this call could not be proved" at the OwnerStep call, one per Inv conjunct (roles 1-5).
  Without the OwnerStep call, or without the ThiefStep call: "this invariant could not be
  proved to be maintained by the loop" on the Inv invariant. Without k <= |tr|: "index out of
  range" at tr[i] in that invariant. Without the final forall statement: the postcondition
  error at the `while` line.
  Try a checkpoint on a copy: tools/check-file <copy>
*/

// BEGIN SPEC
lemma Safe(tr: seq<St>)
  requires IsTrace(tr)
  ensures forall i :: 0 <= i < |tr| ==> Safety(tr[i])
// END SPEC
{
  var k := 0;
  while k < |tr|
    invariant k <= |tr|
    invariant forall i :: 0 <= i < k ==> Inv(tr[i])
  {
    if k > 0 {
      if OwnerNext(tr[k - 1], tr[k]) {
        OwnerStep(tr[k - 1], tr[k]);
      } else {
        ThiefStep(tr[k - 1], tr[k]);
      }
    }
    k := k + 1;
  }
  forall i | 0 <= i < |tr| {
    InvSafety(tr[i]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The work is Inv (its SKELETON). Walk the last-element race by hand: one task at index 0
    (top 0, bottom 1). The thief runs S1 and S2 (t 0; bottom is still 1, so it goes on). The
    owner runs P1 (b 0, bottom 0) and P2 (t 0). The thief runs S3. Both CASes now target
    top == 0, and exactly one wins. Inv must allow that state and say who may still take index
    0. Then the lemmas are R1 + R2 (WindowLow), R3 (WindowFrame), R1's one-slot probe (the
    Pop3 assert), R5 + R6 (InvSafety) and R7 + W3 (Safe).
H2. Role 1: the window's end is bottom + 1 during the whole pop (P2, P3 and P4). P1 lowered
    bottom to b, but until P3 decides, index b may hold a live task. P4 is the pc to watch: top
    is b + 1 == bottom + 1 there (after the owner's CAS wins, say), so "top never passes the
    end" needs bottom + 1 at P4 too, and the window is empty. With bottom + 1 only at P2 and P3
    you get three errors: at OwnerStep's `} else if Pop3` line (role 7) and two at the Pop3
    helper's `{` (roles 1 and 7). Role 3: top has not passed b. Role 5: a thief whose t equals
    top aims below bottom, or at the owner's b while the owner has not decided: at P2, or at P3
    having read t == b, so that the two CASes race. An owner at P3 that read t < b takes b with
    no CAS, so no thief may win b then; if role 5 allows b at every P3 you get two errors, at the
    Pop3 helper's `{` (role 5) and at the S4 helper's `if s.top == s.th.t` line (role 3). Role 7
    is Safety's equation with your end in place of bottom, at every state.
H3. function End(s: St): int { if s.o.Idle? then s.bottom else s.bottom + 1 }
    Inv roles 1-7:
      s.top <= End(s)
      !s.o.Idle? ==> s.o.b == s.bottom
      s.o.P3? && s.o.t < s.o.b ==> s.top <= s.o.b
      !s.th.Ready? ==> s.th.t <= s.top
      (s.th.S3? || s.th.S4?) && s.top == s.th.t ==>
        s.th.t < s.bottom || (s.o.P2? && s.th.t == s.o.b) || (s.o.P3? && s.th.t == s.o.b == s.o.t)
      s.th.S4? && s.top == s.th.t ==> s.th.x == Get(s.buf, s.th.t)
      multiset(s.taken) + Window(s.buf, s.top, End(s)) == Ids(s.next)
    WindowLow body: if lo + 1 < hi { WindowLow(buf, lo, hi - 1); }
    Push helper: WindowFrame(s.buf, s'.buf, s.top, s.bottom);
    Pop3 helper: assert Window(s.buf, s.o.b, s.o.b + 1) == multiset{Get(s.buf, s.o.b)};
    S4 helper: if s.top == s.th.t { WindowLow(s.buf, s.top, End(s)); }
    ThiefStep: if Steal4(s, s') { Steal4Inv(s, s'); }  (Steal4Inv: your S4 helper)
    NoDup body: IdsCount(s.next, s.taken[i]); assert s.taken == s.taken[..j] + s.taken[j..];
*/
