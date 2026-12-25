// H114 | Escrow refunds under re-entrant interleavings | 45-75 min | datatypes, match, inductive invariant design, sum-update lemma, pointwise-sum induction, {:induction false}, fold induction, fold over a concatenation, stepping-stone assert, existential witness, milestones, re-entrancy, trading systems
// GOAL
//   An auction escrow holds the deposits of n bidders and refunds them (only the refunds are
//   modeled, not the auction). Bidders are indices 0 .. n - 1, and init[k] is bidder k's
//   deposit in whole currency units. A refund is not atomic: the contract pays k by an external
//   call, k's own code runs during that call, and it may call the contract again before the
//   call returns (re-entrancy, the bug behind the 2016 DAO hack). So a refund of k is two
//   steps, Begin(k) and Finish(k), and an adversary picks the schedule: any seq<Op> of steps,
//   in any order, Begins and Finishes of any bidders interleaved, repeated or left out.
//   Vault(owed, flight, recv, bal) is the state: owed[k] is what the contract still owes k,
//   flight[k] the amount of k's payment in flight (Begin(k) has run, Finish(k) has not),
//   recv[k] what k has received, and bal the money the contract holds. Init(init) owes each
//   bidder the deposit, has nothing in flight or received, and holds Sum(init).
//   Exec is the frozen step of a contract written checks-effects-interactions (CEI: check,
//   update your own books, and only then call out). Begin(k): if k is owed something, set
//   owed[k] to 0 and put that amount in flight. Finish(k): the call delivers flight[k] to k,
//   out of bal. A step whose check fails (k out of range, nothing owed, bal too small) changes
//   nothing, as a reverted call would. Run folds Exec over the schedule from the left.
//   Got(s, k) is recv[k], or 0 if k is not a bidder.
//   Safe(init, s): the lengths are n; no money is created or destroyed
//   (Sum(recv) + bal == Sum(init)); the books balance (bal is exactly what is still owed or in
//   flight); nobody receives more than their deposit; and a bidder refunded in full is owed
//   nothing and has nothing in flight. Exactly once is two facts. At most once: every schedule
//   ends Safe (EscrowCorrect), however the steps interleave, so nobody is ever paid past the
//   deposit. The refund completes: whatever schedule the adversary ran before k's refund began, k's
//   own Begin(k) then Finish(k) leaves k paid in full (Refund), so what ran before can neither
//   block k's refund nor shrink it. Refund is a fact about one concrete two-step extension of the
//   run, not an "eventually" property. Prove EscrowCorrect and Refund. Then ExecBad and RunBad: the
//   same contract with the interaction before the effect. Its Begin(k) pays owed[k] at once, and
//   only its Finish(k), after the call returns, sets owed[k] to 0 (Finish(k) never pays; it only
//   zeroes owed[k], so a Finish(k) with no Begin(k) before it pays nobody). Prove Exploit: for two
//   bidders who deposited 5 each, some schedule pays bidder 0 more than its deposit, which no Safe
//   state allows. Safe is not inductive. You write the inductive invariant Inv (its body is the
//   hole) and prove it with the milestones. SumUpdate is given: M192's lemma, already proved. The
//   milestones Sum3, SumZeros, RunInv and RunAppend carry {:induction false}: Dafny's automatic
//   induction would prove RunInv and RunAppend without their recursive calls (and run out of
//   resource on an empty Sum3), and the point is to write each induction yourself. On SumZeros it
//   changes nothing (automatic induction does not see that the tail of n zeros is n - 1 zeros) and
//   is kept for uniformity.
//
// GUIDE
//   Entries R1–R9, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration below with a hole has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
function Sum(s: seq<nat>): nat {
  if |s| == 0 then 0 else s[0] + Sum(s[1..])
}

lemma SumUpdate(s: seq<nat>, i: nat, v: nat)
  requires i < |s|
  ensures Sum(s[i := v]) == Sum(s) - s[i] + v
// END SPEC
  // Given (M192): an induction on i, with the call on the tail.
{
  if i > 0 { SumUpdate(s[1..], i - 1, v); }
}

// BEGIN SPEC
datatype Vault = Vault(owed: seq<nat>, flight: seq<nat>, recv: seq<nat>, bal: nat)
datatype Op = Begin(p: nat) | Finish(p: nat)

predicate Has(s: Vault, p: nat) {
  p < |s.owed| && p < |s.flight| && p < |s.recv|
}

function Init(init: seq<nat>): Vault {
  Vault(init, seq(|init|, _ => 0), seq(|init|, _ => 0), Sum(init))
}

// checks-effects-interactions: Begin checks and updates the books, Finish is the interaction
function Exec(s: Vault, o: Op): Vault {
  match o
  case Begin(p) =>
    if !Has(s, p) || s.owed[p] == 0 then s
    else s.(owed := s.owed[p := 0], flight := s.flight[p := s.owed[p]])
  case Finish(p) =>
    if !Has(s, p) || s.flight[p] > s.bal then s
    else s.(flight := s.flight[p := 0], recv := s.recv[p := s.recv[p] + s.flight[p]],
            bal := s.bal - s.flight[p])
}

function Run(s: Vault, sched: seq<Op>): Vault
  decreases |sched|
{
  if |sched| == 0 then s else Run(Exec(s, sched[0]), sched[1..])
}

// what bidder k has received; 0 if k is not a bidder
function Got(s: Vault, k: nat): nat {
  if k < |s.recv| then s.recv[k] else 0
}

predicate Safe(init: seq<nat>, s: Vault) {
  && |s.owed| == |init| && |s.flight| == |init| && |s.recv| == |init|
  // no money is created or destroyed
  && Sum(s.recv) + s.bal == Sum(init)
  // the books balance: the contract holds exactly what it still owes or is paying out
  && s.bal == Sum(s.owed) + Sum(s.flight)
  // nobody receives more than their deposit
  && (forall k :: 0 <= k < |init| ==> s.recv[k] <= init[k])
  // at most once: a bidder refunded in full is owed nothing and has nothing in flight
  && (forall k :: 0 <= k < |init| && s.recv[k] == init[k] ==> s.owed[k] == 0 && s.flight[k] == 0)
}
// END SPEC

/* SKELETON · Inv
  Inv is yours. Write one conjunct per line, with a comment naming its role, so that an error's
  related location points at the one that fails. Find the conjuncts by counterexamples to
  induction (R1). Start from two of Safe's own facts, the lengths and the books balance: the
  lengths alone pass StepInv (no step can break them), and EscrowCorrect's error then asks for a sum
  fact. Then run StepInv and read each error's related location. It names a conjunct that some
  step breaks from a state your Inv allows but no schedule reaches. Ask which step, and what
  fact about the old state rules that state out; add that fact as a new conjunct, and repeat.
  The solution has four roles, and the formulas are yours. Three are named here:
    1. the three lengths are |init|;
    2. per bidder, the deposit is accounted for: owed, in flight and received add up to it;
    3. left to you: one per-bidder fact, found from the counterexample to induction below;
    4. the books balance, as in Safe.
  Roles 2 and 4 give Safe's sums (with Sum3), role 2 its two per-bidder clauses. Role 3 is the
  design step: it rules out a state that roles 1, 2 and 4 allow but no schedule reaches. Ask
  which steps make owed[k] and flight[k] nonzero, and whether one run can have both at once.
  Checkpoints, with every other body from the solution (try each on a copy with
  tools/check-file <copy>). Inv = true: seven errors. Five in EscrowCorrect: "a postcondition could
  not be proved on this return path" at EscrowCorrect's `{` (related location Safe's Sum(s.recv) +
  s.bal == Sum(init)) and four times "a precondition for this call could not be proved" at the Sum3
  call (its three length requires and its pointwise requires). Two in Refund: the postcondition
  error at its `{`, and the precondition error at its SumUpdate call (related location `requires i <
  |s|`). The lengths alone: three errors, none in StepInv: EscrowCorrect's postcondition error
  (related location the same clause of Safe), the Sum3 call at its pointwise requires, and Refund's
  postcondition error. The first guess, the lengths and the books: three errors. StepInv fails at
  the Begin branch's if line, related location the books; EscrowCorrect's Sum3 call at its pointwise
  requires; Refund at its `{`. The state behind the first: owed[k] = 3 and flight[k] = 2; Begin(k)
  leaves owed[k] = 0 and flight[k] = 3, so the owed and in-flight sums drop by 2 while bal does not.
  With roles 1, 2 and 4 (no role 3): one error, the same StepInv error with related location role 2.
  Without role 2: two errors, EscrowCorrect's Sum3 call at its pointwise requires and Refund at its
  `{`. Without role 4: StepInv verifies; EscrowCorrect fails at its `{`, related location Safe's
  Sum(s.recv) + s.bal == Sum(init), and Refund at its `{`. Safe's books clause is not reported:
  Dafny checks each clause assuming the ones before it, and the books follow from the failed
  conservation clause and Sum3's ensures. (The unchanged stub's EscrowCorrect reports five clauses
  of Safe at once.)
*/

ghost predicate Inv(init: seq<nat>, s: Vault)
{
  // 1. the lengths
  && |s.owed| == |init| && |s.flight| == |init| && |s.recv| == |init|
  // 2. every unit of k's deposit is owed, in flight or received
  && (forall k :: 0 <= k < |init| ==> s.owed[k] + s.flight[k] + s.recv[k] == init[k])
  // 3. a payment in flight means nothing is still owed
  && (forall k :: 0 <= k < |init| ==> s.owed[k] == 0 || s.flight[k] == 0)
  // 4. the books balance
  && s.bal == Sum(s.owed) + Sum(s.flight)
}

/* SKELETON · StepInv
  1. Split on the step: `match o` with a case for Begin(p) and one for Finish(p), no catch-all.
     Exec unfolds by itself in each case.                                                      R2
  2. In each case, branch on Exec's own check, the other way round: `if Has(s, p) && …`. On
     the failing side Exec(s, o) is s, and Inv needs no step. Roles 1-3 need no step on the
     other side either: a sequence update changes one index and keeps the length.
  3. The books (role 4) need SumUpdate, one call per sequence inside Sum that the step
     changes, at that sequence and index and the new value. Begin changes owed and flight
     (two calls); Finish changes flight (one call; recv is in no Sum of Inv). The calls go
     inside the branch: SumUpdate requires the index in range, which Has gives.               R2
  Checkpoints (try each on a copy with tools/check-file <copy>). The empty body: "a
  postcondition could not be proved on this return path" at the lemma's `{`, related location
  role 4. Without either Begin call: the same error at the Begin branch's if line. Without the
  Finish call: the same at the Finish branch's if line. The owed call moved above the if: "a
  precondition for this call could not be proved" at that call, related location SumUpdate's
  `requires i < |s|`. A contract that skips the "nothing owed" check (drop `|| s.owed[p] == 0`
  from Exec in a scratch copy): two postcondition errors at the Begin branch's if line,
  related locations roles 2 and 4. A re-entrant Begin(k) while k's payment is in flight then
  sets flight[k] to 0, and the payment vanishes.
*/

// MILESTONE (optional: change or delete)
lemma StepInv(init: seq<nat>, s: Vault, o: Op)
  requires Inv(init, s)
  ensures Inv(init, Exec(s, o))
{
  match o
  case Begin(p) =>
    if Has(s, p) && s.owed[p] != 0 {
      SumUpdate(s.owed, p, 0);
      // WHY: flight[p] is 0 here (role 3), so the new flight is old flight plus owed[p]
      SumUpdate(s.flight, p, s.owed[p]);
    }
  case Finish(p) =>
    if Has(s, p) && s.flight[p] <= s.bal {
      SumUpdate(s.flight, p, 0);
    }
}

/* SKELETON · Sum3
  1. Induction on the sequences, following Sum's head-first shape s[0] + Sum(s[1..]): under
     `if |a| > 0` (the requires make the four lengths equal, so testing any one of them works),
     one recursive call on the four tails a[1..], b[1..], c[1..], d[1..].                      R3
  2. The call's requires need no step: the tails have equal lengths, and their k-th elements
     are the originals' (k + 1)-th, which the verifier knows by itself.
  Checkpoints (try each on a copy with tools/check-file <copy>). The empty body: "a
  postcondition could not be proved on this return path" at the lemma's `{`, related location
  its ensures. Without {:induction false} the empty body runs out of resource instead
  ("Verification out of resource" at the lemma's name).
*/

// MILESTONE (optional: change or delete)
lemma {:induction false} Sum3(a: seq<nat>, b: seq<nat>, c: seq<nat>, d: seq<nat>)
  requires |a| == |d| && |b| == |d| && |c| == |d|
  requires forall k :: 0 <= k < |d| ==> a[k] + b[k] + c[k] == d[k]
  ensures Sum(a) + Sum(b) + Sum(c) == Sum(d)
{
  if |a| > 0 { Sum3(a[1..], b[1..], c[1..], d[1..]); }
}

/* SKELETON · SumZeros
  1. Induction on n: for n > 0, a recursive call at n - 1.                                     R4
  2. Before the call, one extensionality step: the tail of the n zeros is the n - 1 zeros.
     Sum(seq(n, _ => 0)) unfolds to its head plus the Sum of its tail, and the verifier does
     not see by itself that the tail is seq(n - 1, _ => 0).                                    R4
  Checkpoints (try each on a copy with tools/check-file <copy>). Without the assert, or
  without the call: "a postcondition could not be proved on this return path" at the if
  line, on the ensures.
*/

// MILESTONE (optional: change or delete)
lemma {:induction false} SumZeros(n: nat)
  ensures Sum(seq(n, _ => 0)) == 0
{
  if n > 0 {
    assert seq(n, _ => 0)[1..] == seq(n - 1, _ => 0);
    SumZeros(n - 1);
  }
}

/* SKELETON · RunInv
  1. Induction on the schedule, generalized over the start state s: EscrowCorrect starts at
     Init(init), but after one step the rest of the schedule runs from Exec(s, sched[0]), so the
     lemma must hold for every s with Inv(init, s). For a nonempty schedule, Run unfolds by itself
     to Run(Exec(s, sched[0]), sched[1..]).                                                   R5
  2. Two calls: StepInv at s and sched[0] (Inv holds at the next state), then the recursive
     call at that NEXT state on sched[1..].                                                    R5
  Checkpoints (try each on a copy with tools/check-file <copy>). Without the StepInv call: "a
  precondition for this call could not be proved" at the recursive call, related locations
  its requires Inv(init, s) and role 4. Without the recursive call, or with it at the old
  state s: five errors (Dafny lists at most five per lemma), "a postcondition could not be
  proved on this return path" at the if line, one per conjunct of Inv it cannot show.
*/

// MILESTONE (optional: change or delete)
lemma {:induction false} RunInv(init: seq<nat>, s: Vault, sched: seq<Op>)
  requires Inv(init, s)
  ensures Inv(init, Run(s, sched))
  decreases |sched|
{
  if |sched| > 0 {
    StepInv(init, s, sched[0]);
    // WHY: the hypothesis at the NEXT state, not at s
    RunInv(init, Exec(s, sched[0]), sched[1..]);
  }
}

/* SKELETON · EscrowCorrect
  1. Inv at the start state. Init's flight is a comprehension of zeros, and its Sum is in the
     books (role 4): one milestone gives that Sum. The rest of Inv at Init needs no step (roles
     1-3 read Init's entries one by one; Init's recv is in no Sum of Inv).                     W1
  2. Inv at the end: the fold milestone, from the start state over the whole schedule.         W1
  3. Safe from Inv at the end. The lengths and the per-bidder clauses need no step (roles 1
     and 2). Conservation is a fact about Sums that role 2 states entry by entry: the
     pointwise-sum milestone turns it into Sums, and with role 4 it is the clause. A `var` for
     the final state keeps that call short.                                                    W1
  Checkpoints (try each on a copy with tools/check-file <copy>). Without step 1: "a
  precondition for this call could not be proved" at the RunInv call, related location role 4.
  Without step 2: five errors, the postcondition error below and four times that precondition
  error at the Sum3 call (its three length requires and its pointwise requires). Without step
  3: "a postcondition could not be proved on this return path" at EscrowCorrect's `{`, related
  location Safe's Sum(s.recv) + s.bal == Sum(init).
*/

// BEGIN SPEC
lemma EscrowCorrect(init: seq<nat>, sched: seq<Op>)
  ensures Safe(init, Run(Init(init), sched))
// END SPEC
{
  SumZeros(|init|);
  RunInv(init, Init(init), sched);
  var s := Run(Init(init), sched);
  Sum3(s.owed, s.flight, s.recv, init);
}

/* SKELETON · RunAppend
  1. Induction on a, generalized over the start state as in RunInv: for a nonempty a, the
     recursive call at the NEXT state, Exec(s, a[0]), on a[1..] and the same b.               R6
  2. Run(s, a + b) unfolds by itself to Run(Exec(s, a[0]), (a + b)[1..]), and the head
     (a + b)[0] is known to be a[0]. The tail is not: one extensionality step before the call,
     (a + b)[1..] == a[1..] + b, makes the call's ensures about the same sequence.             R6
  3. The empty case needs a step too: Run(s, a) is s, but the verifier does not see by itself
     that a + b is b when a is empty. Assert it.                                               R6
  Checkpoints (try each on a copy with tools/check-file <copy>). The empty body: "a
  postcondition could not be proved on this return path" at the lemma's `{`, related location
  its ensures. Without step 3: the same error at the `if |a| == 0` line. Without the
  extensionality step of step 2, or without the call: the same error at the `else` line.
*/

// MILESTONE (optional: change or delete)
lemma {:induction false} RunAppend(s: Vault, a: seq<Op>, b: seq<Op>)
  ensures Run(s, a + b) == Run(Run(s, a), b)
  decreases |a|
{
  if |a| == 0 {
    assert a + b == b;
  } else {
    assert (a + b)[1..] == a[1..] + b;
    RunAppend(Exec(s, a[0]), a[1..], b);
  }
}

/* SKELETON · Refund
  1. Inv after the adversary's schedule: EscrowCorrect's steps 1 and 2.                       W1
  2. Split the run into the adversary's part and k's own two steps (the concatenation
     milestone). `var`s for the state after sched and the state after k's Begin keep the rest
     short.                                                                                    R6
  3. Inv after k's Begin: the step milestone at the state after sched. Roles 2 and 3 then say,
     with no step, that k is owed nothing there and its amount in flight is all it is still
     due.                                                                                      R5
  4. Finish(k)'s check: k's amount in flight must be at most bal. The books (role 4) put bal at
     Sum(owed) + Sum(flight), but the verifier does not know that one entry is at most its
     Sum. The update lemma gives that bound (R7); which state and which sequence it must be
     about is this step's question.                                                            R7
  5. Run on a symbolic start state does not unfold through both of k's steps by itself. One
     stepping-stone assert about the run of the last step alone (R8); then Exec unfolds by
     itself.                                                                                   R8
  Checkpoints (try each on a copy with tools/check-file <copy>). The empty body, or without
  the split, the step milestone, the bound or the stepping stone: "a postcondition could not
  be proved on this return path" at Refund's `{`, related location its ensures. Without
  SumZeros: "a precondition for this call could not be proved" at the RunInv call, related
  location role 4. Without RunInv: five times that precondition error at the StepInv call,
  each with a conjunct of Inv as related location (Dafny lists at most five per lemma). The
  bound taken on init instead of the state where Finish(k) runs: the postcondition error at
  Refund's `{` (after the adversary's schedule, init[k] <= Sum(init) says nothing about the
  books at that state). Both of k's steps in one assert, from the state after sched, in place
  of step 5: "assertion might not hold" at that assert.
*/

// BEGIN SPEC
lemma Refund(init: seq<nat>, sched: seq<Op>, k: nat)
  requires k < |init|
  ensures Got(Run(Init(init), sched + [Begin(k), Finish(k)]), k) == init[k]
// END SPEC
{
  SumZeros(|init|);
  RunInv(init, Init(init), sched);
  // WHY: Run of a concatenation is the run of the second part from where the first ends
  RunAppend(Init(init), sched, [Begin(k), Finish(k)]);
  var s := Run(Init(init), sched);
  var s1 := Exec(s, Begin(k));
  StepInv(init, s, Begin(k));
  // WHY: Finish's check is s1.flight[k] <= s1.bal, and s1.flight[k] <= Sum(s1.flight) <= s1.bal
  SumUpdate(s1.flight, k, 0);
  // WHY: on a symbolic state Run does not unfold through both steps by itself
  assert Run(s1, [Finish(k)]) == Exec(s1, Finish(k));
}

/* SKELETON · Exploit
  1. Find the attack by hand on ExecBad. Bidder 0's call is in progress after Begin(0), and
     owed[0] is still 5. What can bidder 0's code do from inside that call?
  2. The verifier never invents a witness (R9): assert a fact about RunBad at your schedule,
     written as a literal: the value of bidder 0's recv[0] after it. RunBad on a literal start
     state and a literal schedule unfolds by itself (unlike Run from the symbolic state s in
     Refund), and the asserted fact then gives Got(…, 0) > 5 and the exists.                  R9
  Checkpoints (try each on a copy with tools/check-file <copy>). The empty body: "a
  postcondition could not be proved on this return path" at Exploit's `{`, related location
  its ensures. Schedules with no re-entrancy are not witnesses, and each gives "assertion might
  not hold" at the assert `RunBad(Init([5, 5]), w).recv[0] > 5`: w = [Begin(0)] (one honest
  payment, recv[0] is 5), w = [Finish(0)] (a return from a call that never began pays nobody),
  and the honest w = [Begin(0), Finish(0), Begin(0)] (the second Begin is refused: owed[0] is
  0 by then).
*/

// BEGIN SPEC
// interaction before effect: Begin pays at once, Finish updates the books only afterwards
function ExecBad(s: Vault, o: Op): Vault {
  match o
  case Begin(p) =>
    if !Has(s, p) || s.owed[p] == 0 || s.owed[p] > s.bal then s
    else s.(recv := s.recv[p := s.recv[p] + s.owed[p]], bal := s.bal - s.owed[p])
  case Finish(p) =>
    if !Has(s, p) then s else s.(owed := s.owed[p := 0])
}

function RunBad(s: Vault, sched: seq<Op>): Vault
  decreases |sched|
{
  if |sched| == 0 then s else RunBad(ExecBad(s, sched[0]), sched[1..])
}

lemma Exploit()
  ensures exists sched :: Got(RunBad(Init([5, 5]), sched), 0) > 5
// END SPEC
{
  // bidder 0 re-enters during its own call: owed[0] is still 5, so it is paid twice
  assert RunBad(Init([5, 5]), [Begin(0), Begin(0)]).recv[0] == 10;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The work is Inv (R1): Safe's sums alone are not inductive. Start with Safe's lengths and
    its books clause, run StepInv, and add a conjunct wherever a related location names one a
    step breaks. The rest is the shape of the milestones: StepInv is a match with SumUpdate
    calls (R2), Sum3 and SumZeros are tail inductions (R3, R4), RunInv is the fold induction
    (R5), EscrowCorrect chains them (W1), RunAppend is a fold induction over a concatenation (R6),
    Refund is EscrowCorrect's opening plus a split, one StepInv call, a bound and a stepping stone
    (R6, R7, R8), and Exploit is one asserted witness (R9).
H2. Inv's per-bidder conjunct is a conservation law: every unit of k's deposit is owed,
    in flight or received. Begin(k) writes flight[k] := owed[k], so Inv must also say a bidder
    with a payment in flight is owed nothing. In StepInv the Begin case changes two summed
    sequences, the Finish case one. RunAppend needs two extensionality asserts: a + b == b in
    the empty case, (a + b)[1..] == a[1..] + b before the call. Refund: after sched and k's
    Begin, Finish's check is flight[k] <= Sum(flight) <= bal, which SumUpdate(s1.flight, k, 0)
    gives. The attack: bidder 0 re-enters during its own Begin(0).
H3. Inv:  && |s.owed| == |init| && |s.flight| == |init| && |s.recv| == |init|
          && (forall k :: 0 <= k < |init| ==> s.owed[k] + s.flight[k] + s.recv[k] == init[k])
          && (forall k :: 0 <= k < |init| ==> s.owed[k] == 0 || s.flight[k] == 0)
          && s.bal == Sum(s.owed) + Sum(s.flight)
    StepInv, Begin case:  if Has(s, p) && s.owed[p] != 0 { SumUpdate(s.owed, p, 0);
                            SumUpdate(s.flight, p, s.owed[p]); }
    RunInv:  if |sched| > 0 { StepInv(init, s, sched[0]); RunInv(init, Exec(s, sched[0]), sched[1..]); }
    RunAppend:  if |a| == 0 { assert a + b == b; }
                else { assert (a + b)[1..] == a[1..] + b; RunAppend(Exec(s, a[0]), a[1..], b); }
    Refund:  SumZeros(|init|); RunInv(init, Init(init), sched);
             RunAppend(Init(init), sched, [Begin(k), Finish(k)]);
             var s := Run(Init(init), sched); var s1 := Exec(s, Begin(k));
             StepInv(init, s, Begin(k)); SumUpdate(s1.flight, k, 0);
             assert Run(s1, [Finish(k)]) == Exec(s1, Finish(k));
    Exploit:  assert RunBad(Init([5, 5]), [Begin(0), Begin(0)]).recv[0] == 10;
*/
