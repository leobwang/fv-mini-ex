# H075 · 2PC with timeouts, any n: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there (R1 is the
predicate `DeskInv` and the lemma after it). Toggle its step and watch the same errors appear.
Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, datatypes and datatype update
`d.(f := v)`, sequence update `s[i := v]`, maps, sets, `exists` and `forall`; a protocol as a ghost
state machine (`Init`, named steps, `Next`), the three obligations of an inductive invariant and a
split on `Next` (M127, M130); a counterexample to induction (E109); the induction over a behavior
(E108). **New here:** designing the inductive invariant yourself, by strengthening it at each
counterexample to induction; facts quantified over a general `n`; a `forall` fact that does not
fire because the goal has no term matching its trigger; the case split of an `Option<Decision>`
packed in a lemma and applied at every index; and timeouts, which add unilateral steps that the
invariant must allow.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors it gives |

Error kinds are the messages under *Reading the verifier output*. The clause can be the line of a
related location, such as the conjunct of a predicate that failed. Every row is a result the
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny H075` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, in `InvStep` (+ related location "this proposition could not be proved" at one conjunct of `Inv`) | some step, from a state your `Inv` allows, breaks that conjunct. The state may be one no run reaches: a counterexample to induction | find the step and the bad old state; add a conjunct that rules the state out (R1) |
| the same error in `InvSafe` (+ related location at a conjunct of `Safety`) | `Inv` is too weak to give that safety fact, or a case split is missing | a conjunct that implies it, or the split of a decision (R3, R4) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for an arbitrary bound value | a step in the body: often a term that makes a known `forall` fact fire (R2) |
| a precondition for this call could not be proved (+ related location at a conjunct of `Inv`) | a lemma that requires `Inv` is called where `Inv` is not known, such as `InvStep` before the induction hypothesis | call the lemma that gives it first (R5) |
| index out of range, inside `Inv` or `Safety` | an index `s.partDec[i]` without `0 <= i < c.n`, or without `WF` (lengths) known | guard each quantifier with `0 <= i < c.n` and keep `WF` as the first conjunct |
| five errors, and more after fixing them | Dafny lists at most five errors per lemma | fix those, re-run, read the next ones |

---

## Part 1 · `Inv`

Statement: the constants `c` hold `n` (participants `0 .. n - 1`) and `prefs`, the vote each would
cast. A state has the coordinator's recorded votes `coordVotes` (a map) and decision `coordDec`,
each participant's decision `partDec[i]`, the flags `voted[i]` and `timedOut[i]` (ghost: it gave
up waiting), and `net`, the set of every message ever sent. A decision is an `Option<Decision>`:
`None` (not yet), `Some(Commit)` or `Some(Abort)`. Two timeout steps are new against M130: a
participant that has not voted may give up (abort, and send a No vote), and the coordinator may
abort at any time. A participant that voted Yes has no step of its own: it must wait.
`Inv` is yours: its body is `true` in the stub. `Safety` holds on every run but is not inductive,
so `Inv` is `Safety`'s facts plus the facts that make them inductive.

**R1 · a strengthening conjunct** changes the **context** and the **goal** of the step lemma. The
lemma may assume the conjunct of the old state (context), and must prove it again of the new state
(goal). A property that holds on every run can still fail the step lemma: from a state the
invariant allows but no run reaches, one step breaks it. That state is a counterexample to
induction, and the error's related location names the conjunct that broke. The fix is a fact about
the old state that rules the bad state out, written as a new conjunct; it must itself be kept by
every step. Placeholders: the guide's ticket `Desk(paid, queue, stamped)`, three sets of ticket
numbers, with steps `Pay`, `Line` (a paid ticket joins the queue), `Punch` (a queued ticket is
stamped) and `Refund` (a ticket neither queued nor stamped leaves `paid`); the wanted property is
`d.stamped <= d.paid`.

| Experiment | Verifier |
|---|---|
| off R1 `&& d.queue <= d.paid` | ✗ postcondition `&& d.stamped <= d.paid` |
| probe `assert Punch(Desk({}, {1}, {}), Desk({}, {1}, {1}), 1);` | ✓ known |
| probe `assert DeskInv(Desk({}, {1}, {}));` | ✗ assertion `&& d.queue <= d.paid` |

The first probe is the counterexample to induction: from `Desk({}, {1}, {})` (nothing stamped, so
"stamped ⊆ paid" holds) `Punch` stamps the unpaid ticket 1. The second shows that the strengthened
invariant excludes that state, at the new conjunct. In the exercise the same loop finds the roles
listed in the `Inv` SKELETON. For instance, `PartVote(i)` sends a Yes, and "a Yes vote message
means its sender never timed out" needs "a participant that timed out has decided" (the vote step
requires `partDec[i] == None`). `CoordCommit` needs "a Yes from every participant", which in turn
needs "a recorded vote was sent". With a good `Inv` the milestone `InitInv` needs no body.

## Part 2 · `InvStep`

Statement: from `Inv(c, s)` and one `Next` step, prove `Inv(c, s')`, for any `n`. `Next` is in the
`requires`, so the verifier names each step's parameters by itself (no `:|` needed here): with a
good `Inv`, six of the seven steps go through with an empty body. `CoordCommit` needs one forall
statement.

**R2 · `assert k in scores;` inside a forall statement** changes the **context**. A `forall` fact
(here the body of the named predicate `AllFull`) is used only at terms that match its trigger:
`k in scores` or `scores[k]`. The goal `Stamp(k, 10) in stamps` mentions neither, so the fact
never fires (the probe). Mentioning `k in scores` puts the term in: `AllFull` gives the score 10 at
`k`, and the second `requires` turns that into the stamp. The forall statement
`forall k | 0 <= k < n ensures … { … }` proves the goal for an arbitrary `k` in range.
Placeholders: `scores: map<int, int>`, `stamps: set<Stamp>` with `Stamp(q, score)`,
`AllFull(n, scores)` (every question below `n` has score 10).

| Experiment | Verifier |
|---|---|
| probe `assert Stamp(k, 10) in stamps;` | ✗ unknown |
| off R2 `assert k in scores;` | ✗ forall postcondition `forall k \| 0 <= k < n ensures Stamp(k, 10) in stamps {` |

### Worked combination

**W1 · R1 + R2:** `ExamStep` keeps `ExamInv`. The exam sheet `Exam(n, scores, stamps, cert)`:
`Mark` adds a stamp, `Record` copies a stamp into `scores`, `Certify` sets `cert` once `AllFull`
holds. `ExamInv`'s second conjunct (a certificate has a full stamp per question) is only inductive
with the first (a recorded score was stamped): R1's lesson. `Mark` and `Record` need no help.
`Certify` does: branch on it, then a forall statement whose body puts the term `k in e.scores` in
(R2).

| Experiment | Verifier |
|---|---|
| probe `assert AllFull(e.n, e.scores);` | ✓ known |
| probe `assert forall k :: 0 <= k < e.n ==> Stamp(k, 10) in e.stamps;` | ✗ unknown |
| off W1 `assert k in e.scores;` | ✗ forall postcondition `forall k \| 0 <= k < e.n ensures Stamp(k, 10) in e.stamps {` |

`AllFull` is known in the branch (the first probe), yet the goal is not (the second): the fact is
there, but nothing fires it. In the exercise, `AllRecordedYes` plays `AllFull`, "a recorded vote
was sent" plays the first conjunct, and the goal is a Yes vote message from every participant.

## Part 3 · `InvSafe`

Statement: from `Inv(c, s)`, prove `Safety(c, s)`. Its agreement conjuncts compare two decisions,
each `None`, `Some(Commit)` or `Some(Abort)`, and the verifier does not make that three-way split
by itself. The milestone `DecisionCases` makes it once; `InvSafe` calls it on every decision.

**R3 · `assert o.Just? ==> o.get == Red || o.get == Green;`** changes the **context**. The verifier
knows `o` is `Nothing` or `Just(o.get)` (the first probe), but it splits the value inside into
`Red` and `Green` only for a term `o.get` it sees in such a case split. Written through the
destructor, the three values of `o` follow. Kept in a small lemma, one call gives the split
anywhere. Placeholders: `Color = Red | Green`, `Maybe<T> = Nothing | Just(get: T)`.

| Experiment | Verifier |
|---|---|
| probe `assert o.Just? ==> o == Just(o.get);` | ✓ known |
| probe `assert o != Nothing ==> o == Just(Red) \|\| o == Just(Green);` | ✗ unknown |
| off R3 `assert o.Just? ==> o.get == Red \|\| o.get == Green;` | ✗ postcondition `ensures o == Nothing \|\| o == Just(Red) \|\| o == Just(Green)` |

**R4 · `forall i | 0 <= i < |s| { R3_cases(s[i]); }`** changes the **context**. A forall
statement whose body is one lemma call needs no `ensures`: it calls the lemma at every `i` in
range, and afterwards the lemma's `ensures` at `s[i]` is known for every such `i`. Here that is the
split of every element, which "two decided elements agree" needs. Placeholders:
`s: seq<Maybe<Color>>` with no `Just(Green)` in it.

| Experiment | Verifier |
|---|---|
| probe `assert forall i :: 0 <= i < \|s\| && s[i] != Nothing ==> s[i] == Just(Red);` | ✗ unknown |
| off R4 `forall i \| 0 <= i < \|s\| { R3_cases(s[i]); }` | ✗ postcondition `ensures forall i, j :: 0 <= i < \|s\| && 0 <= j < \|s\| && s[i] != Nothing && s[j] != Nothing ==> s[i] == s[j]` |

## Part 4 · `BehaviorSafe`

Statement: for every behavior `b` (`IsBehavior(c, b)`: `Init` at `b[0]`, `Next` between
neighbours), every state is safe. This is E108's proof with your `Inv`: the milestone `InvAt`
proves `Inv` at every index by induction, and `BehaviorSafe` turns it into `Safety` with `InvSafe`.

**R5 · a recursive lemma call on an index** changes the **context**: `R5_at(b, k - 1)` is the
induction hypothesis, the fact at `k - 1`, from which one more step gives the fact at `k`. Dafny's
automatic induction does not find it here. `R5_all` has the shape of `BehaviorSafe`: a forall
statement with an `ensures`, calling `R5_at` at every `k`. Placeholders: `b: seq<int>` with
`b[0] >= 0` and each element at most the next.

| Experiment | Verifier |
|---|---|
| probe `assert b[k - 1] <= b[k];` | ✓ known |
| off R5 `R5_at(b, k - 1);` | ✗ postcondition `ensures b[k] >= 0` |
| off R5 `R5_at(b, k);` | ✗ forall postcondition `forall k \| 0 <= k < \|b\| ensures b[k] >= 0 {` |

The probe is the step from `k - 1` to `k`: known from the `requires`. What is missing without the
call is the fact at `k - 1` itself.

## Traps

- **A Yes voter must not time out.** That is 2PC's blocking: once a participant has voted Yes, the
  coordinator may commit, so the participant may not abort alone. Drop `!s.voted[i]` from
  `ParticipantTimeout` in a scratch copy of the solution and `InvStep` fails at "a Yes vote is
  truthful, and its sender never timed out". No invariant can repair that: the protocol is then
  unsafe.
- **A timed-out participant sends a No it may not prefer.** Vote messages are no longer all
  truthful (M130's invariant said they were). Only Yes messages are, so state the conjunct for
  `VoteMsg(i, Yes)` alone.
- **Strengthen, do not weaken.** When `InvStep` fails at a conjunct, the fix is almost never to
  drop it: `InvSafe` needs `Safety`'s facts. Add the fact about the old state that the failing step
  needs (R1).
- **Every quantifier over participants needs `0 <= i < c.n`.** Without the range, `s.partDec[i]`
  is "index out of range", and `Inv` is not even well-formed. Keep `WF(c, s)` as the first
  conjunct, so that later conjuncts may index.
- **`AllRecordedYes` is known but does not fire** (R2). Its body triggers on `coordVotes`, and the
  goal is about `net`. Mention `i in s.coordVotes` inside a forall statement.
- **`o != None` does not split `o` into `Some(Commit)` and `Some(Abort)`** (R3). Write the fact
  through the destructor, `o.val`, in a lemma, and call it at every index with a forall statement
  (R4).
- **`InitInv` needs no body, and `InitInv` in `InvAt` needs no call.** With a good `Inv`, Init
  unfolds into it by itself. A failing `InitInv` means a conjunct is false at Init.
- **Five errors at a time.** Dafny reports at most five errors per lemma. After fixing them, the
  next ones appear.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. In `InvStep` the missing fact is usually a conjunct of `Inv`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a property that holds on every run but fails `InvStep` | find the step and the old state that break it; add a conjunct that rules the state out | R1 |
| read which conjunct broke | the related location of the `InvStep` error | R1 |
| a fact about every participant | `forall i :: 0 <= i < c.n && P(i) ==> Q(i)`, with `WF` first | R1 |
| a "never sent" fact | `VoteMsg(i, Yes) !in s.net` under a guard | R1 |
| make a known `forall` fact fire at `i` | mention its trigger term: `assert i in m;` | R2 |
| prove `forall i :: 0 <= i < n ==> G(i)` with a step per `i` | `forall i \| 0 <= i < n ensures G(i) { … }` | R2 |
| split an `Option<Decision>` into its three values | `assert o.Some? ==> o.val == Commit \|\| o.val == Abort;` in a lemma | R3 |
| a lemma's fact at every index | `forall i \| 0 <= i < n { L(s[i]); }` | R4 |
| `Inv` at every state of a behavior | `InvAt(c, b, k)`: `if k == 0 { InitInv(…); } else { InvAt(c, b, k - 1); InvStep(…); }` | R5 |
| `Safety` at every state | `forall k \| 0 <= k < \|b\| ensures Safety(c, b[k]) { InvAt(…); InvSafe(…); }` | R5 |
| a step lemma that needs help in one step only | `if CoordCommit(c, s, s') { … }`, nothing for the others | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
