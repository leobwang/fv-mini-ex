# H134 · mbarrier parity waits in a 4-stage async-copy pipeline: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma (or predicate) **Rn**
there. Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, datatypes and datatype update
`d.(f := v)`, sequences and `s[i := v]`, `forall` and `exists` in specs. From this topic: a
pipeline as a ghost state machine (`Init`, named actions, `Next`, `Safe`) checked by an inductive
invariant (M233). **New here:** designing the invariant yourself, phase counters that a wait sees
only by parity, counts per residue class as closed forms with a constant divisor, a window of at
most `STAGES` consecutive tiles, one lemma per action with a split on an action's parameter, and
the induction along a trace.

The model in short. An *mbarrier* is a shared-memory barrier object that counts completed
*phases*. The wait `mbarrier.try_wait.parity(P)` of PTX (NVIDIA's GPU assembly language) never
reads that count: it succeeds when the phase
with parity `P` has completed, which the spec writes `TryWaitParity(n, P)`, i.e.
`Parity(n) != P` for a barrier with `n` completed phases. Tile `k` goes to stage
`Stage(k) = k % 4` in round `Round(k) = k / 4`. Each stage `b` has a *full* barrier (a phase per
copy that lands in `b`, counted by `fullPhase[b]`) and an *empty* barrier (a phase per tile of `b`
the consumer releases, `emptyPhase[b]`). The producer may issue tile `kp` when
`TryWaitParity(emptyPhase[Stage(kp)], Parity(Round(kp) + 1))`, that is when
`Parity(emptyPhase[Stage(kp)]) == Parity(Round(kp))` (CUTLASS's producer starts with the phase
flipped: its state starts at phase 1 and it waits on that phase, the same test). The consumer may
read tile `kc` when `Parity(fullPhase[Stage(kc)]) != Parity(Round(kc))`.
A copy in flight into stage `b` carries tile `src[b]`; `Land(b)` writes it into `content[b]`, in
any order across stages. **Safe:** while the consumer reads (or may read) tile `kc`, its stage
holds `kc` and no copy into it is in flight; and while it reads, the producer cannot issue into
that stage. Simplified from CUTLASS: one arrival completes a phase. A landing copy is that one
arrival; in `PipelineTmaAsync` the full barrier really completes when the copy's transaction
bytes have arrived (`expect_tx`/`complete_tx`).

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H134` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, in `ParityExact`, at one of its `ensures` | `Inv` does not pin that barrier's phase count to within one of the round the wait compares it with | the missing count conjunct, or the "at most `STAGES` ahead" bound (R1, W1) |
| a postcondition could not be proved on this return path, in a step lemma or `InvSafe`, with "Related location: this proposition could not be proved" at a conjunct | that lemma could not prove that conjunct (of your `Inv`, or of `Safe`) from what it assumes | the SKELETON's checkpoints say which missing role gives which report |
| index out of range, in your `Inv` | the predicate's body is checked on its own, and a sequence is not known to have `STAGES` entries there | put `WF(s)` first |
| function precondition could not be proved, at `ParityExact`'s first `ensures`, related location `requires WF(s)` | `ProducerMayIssue` needs `WF(s)`, and `Inv` does not give it | put `WF(s)` into `Inv` |
| assertion might not hold, at a step lemma's assert | `Inv` lacks the fact the assert relies on (the bound, or where a copy in flight points) | the conjunct named in the checkpoints |
| Verification out of resource (InvNext), or on a step lemma | too much for one proof, not a false goal | split into one lemma per action (Part 5); in the Issue step, the two asserts |
| a precondition for this call could not be proved, at `InvNext(t[k - 1], t[k])` in your `InvAt` | `Inv(t[k - 1])` is not known there | the recursive call `InvAt(t, k - 1);` first (R6) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` | call `InvAt` and `InvSafe` inside it (W2) |

---

## Part 1 · `Count`

Statement: a milestone function. `Count(n, b)` is the number of tiles `k` in `0 .. n - 1` with
`Stage(k) == b`, for `n >= 0` and `0 <= b < STAGES`. `Inv` uses it twice: the empty barrier of
stage `b` has completed one phase per released tile of `b`, the full barrier one per landed tile.

**R2 · a count per residue class as one expression with a constant divisor**, `Tally(n, w) =
(n + WEEK - 1 - w) / WEEK`, changes the **context**: its step (one more day adds one to exactly
the weekday of that day), its start (`Tally(0, w) == 0`) and its value at a day's own weekday
(`Tally(n, Weekday(n)) == n / WEEK`, the number of full weeks) are all known with no step, but
only for a weekday `0 <= w < WEEK`. The recursive `RecTally` unfolds its step one day at a time,
but its value at a symbolic `n` needs an induction. Placeholders: a calendar with `WEEK = 7`, day
`d` on weekday `Weekday(d) = d % WEEK`.

| Experiment | Verifier |
|---|---|
| off R2 `requires 0 <= w < WEEK` | ✗ postcondition `ensures Tally(0, w) == 0` |
| probe `assert RecTally(n + 1, w) == RecTally(n, w) + (if Weekday(n) == w then 1 else 0);` | ✓ known |
| probe `assert RecTally(n, Weekday(n)) == n / WEEK;` | ✗ unknown |

`Count` is `Tally` with `STAGES` for `WEEK`. The value at a tile's own stage is its round,
`Count(k, Stage(k)) == Round(k)`: that is what the waits compare with. Written as a recursion,
`ParityExact` fails at both `ensures` (SKELETON checkpoints).

## Part 2 · `Inv`

Statement: none; `Inv(s)` is yours (a hole with body `true // TODO`). It must hold at `Init`
(Part 3), make both parity waits exact (Part 4), be kept by every action (Part 5), and give `Safe`
(Part 6). Its roles are named in its comment: the sequences, the counters, the tile being read,
the empty barriers, the full barriers, each copy in flight, and the landed tiles. Working out the
formula for each role is the problem.

`Safe` alone is not inductive: it talks about the stage of tile `kc` only, and only while the
consumer reads or may read. From a safe state where the consumer's wait fails, a `Land` into
`Stage(kc)` itself can make the wait succeed with any tile `src[Stage(kc)]` (one step); or a
`Land` into another stage can bring any tile, and the next `Release` makes that stage the one
being read (two steps). So `Inv` has to say what every stage holds and what every barrier has counted.

### A parity test that is exact

**R1 · a parity test is an exact test only inside a window of two** changes the **context**:
from `Bank(c) == Bank(r)` and `r - 1 <= c <= r`, `c == r` follows with no step. Parity alone
leaves `c = r - 2, r - 4, …` open; the window's lower end rules them out. With a constant modulus
the verifier does the `%` arithmetic by itself. Placeholders: a river ferry, `Bank(c) = c % 2`
after `c` crossings.

| Experiment | Verifier |
|---|---|
| off R1 `requires r - 1 <= c` | ✗ postcondition `ensures c == r` |
| probe `assert c != r - 1;` | ✓ known |

In the exercise, `r` is a round and `c` a phase count: `emptyPhase[Stage(kp)]` is `Round(kp)`
when tile `kp - 4` has been released or does not exist (`kp < 4`, where both are 0), and
`Round(kp) - 1` when it has not been released. That window of two is
there only because the producer is at most `STAGES` tiles ahead.

### Per-stage facts and a seq update

**R3 · a per-slot fact over a sequence**, `forall w :: 0 <= w < WEEK ==> board[w] == Tally(n, w)`,
survives a seq update at one slot, `board' == board[Weekday(n) := board[Weekday(n)] + 1]`: it
changes the **context**. The updated slot gets R2's step, and every other slot keeps its value and
its count. No step: every probe is known. In a larger proof the same facts can cost too much
search; then assert the per-slot step for all slots at once (the last probe), so that its
instances are there before the rest of the proof needs them. Placeholders: a tally board with one
entry per weekday, `board'` the board after day `n` is counted.

| Experiment | Verifier |
|---|---|
| probe `assert board'[Weekday(n)] == board[Weekday(n)] + 1;` | ✓ known |
| probe `assert Tally(n + 1, Weekday(n)) == Tally(n, Weekday(n)) + 1;` | ✓ known |
| probe `assert forall w :: 0 <= w < WEEK ==> Tally(n + 1, w) == Tally(n, w) + (if w == Weekday(n) then 1 else 0);` | ✓ known |

The exercise's `Issue` (counted by `Count(kp, b)`), `Land` (`fullPhase[b] + 1`) and `Release`
(`emptyPhase[Stage(kc)] + 1`) are such updates.

### At most one tile per stage

**R4 · fewer than `WEEK` consecutive days fall on different weekdays** changes the **context**:
inside a window `lo <= d < hi` with `hi <= lo + WEEK`, a day `x` is the only day of its weekday.
The verifier proves it with no step once the window's length bound is known. Placeholders: the
calendar of R2.

| Experiment | Verifier |
|---|---|
| off R4 `requires hi <= lo + WEEK` | ✗ postcondition `ensures forall d :: lo <= d < hi && Weekday(d) == Weekday(x) ==> d == x` |
| probe `assert Weekday(x + WEEK) == Weekday(x);` | ✓ known |

In the exercise the window is `kc .. kp - 1`, the issued tiles not yet released, and the bound is
"at most `STAGES` ahead". So each stage holds at most one of them: a copy in flight into stage `b`
carries *the* tile of the window with stage `b`, and a stage with no copy in flight holds its
tile.

### Worked combination

**W1 · R1 + R2 + R3:** a parity check made exact by an invariant, on a coat check with
`HOOKS = 3` hooks. Coat `k` goes on hook `Hook(k) = k % 3` in lap `Lap(k) = k / 3`; `hung` and
`gone` count coats hung and collected, and the bell of hook `h` has rung `rings[h]` times, once
per coat collected from it. A coat may be hung when its hook's bell has rung as often as its lap,
by parity (`MayHang`). `W1_Ok`: three bells; `0 <= gone <= hung <= gone + HOOKS` (with it the bell
of `Hook(hung)` has rung `Lap(hung)` times or one less, R1's window); and each bell's rings as a
closed-form count of the coats collected (R2, kept by `Collect`'s seq update as in R3).
`W1_exact` then says `MayHang` is the real test "fewer than `HOOKS` coats out", with an empty
body, and so do `W1_start` and `W1_keeps`.

| Experiment | Verifier |
|---|---|
| off W1 `&& 0 <= d.gone <= d.hung <= d.gone + HOOKS` | ✗ postcondition `ensures MayHang(d) <==> d.hung < d.gone + HOOKS` |
| off W1 `&& (forall h :: 0 <= h < HOOKS ==> d.rings[h] == Rang(d.gone, h))` | ✗ postcondition `ensures MayHang(d) <==> d.hung < d.gone + HOOKS` · ✗ postcondition `0 <= d.gone <= d.hung <= d.gone + HOOKS` |

W1 is the producer half of the exercise (bells are empty barriers). The consumer half needs the
same for the full barriers, whose count has to account for a copy that has been issued but has
not landed, plus where each tile sits (R4).

## Part 3 · `InvInit`

Statement: `Init(s)` gives `Inv(s)`. In the start state nothing is issued, in flight or counted,
so every conjunct of a sensible `Inv` holds by itself: once `Inv` is right, the body is empty.
With `Inv` still `true` it verifies already, which proves nothing yet.

## Part 4 · `ParityExact`

Statement: under `Inv`, `ProducerMayIssue(s)` holds exactly when `kp < kc + STAGES`, and
`ConsumerMayRead(s)` exactly when `kc < kp` and no copy into `Stage(kc)` is in flight. This is
the exercise's point: the hardware never compares counts, yet the waits behave as if it did. The
body is empty once `Inv` keeps each phase count the waits read within one of the round they
compare it with (R1). Prove it before the step lemmas: when it fails, `Inv` lacks a count or the
bound, and the report is more direct than a step lemma's.

## Part 5 · `InvNext`

Statement: one action keeps `Inv`. An empty body runs out of resource, and so does a split whose
branches call nothing: the four actions together are too much for one proof. Split `Next` and
write one lemma per action, with `requires Inv(s)` and that action, and `ensures Inv(s')`. Call
each in its branch.

**R5 · `if exists k :: Up(e, e', k) { k :| Up(e, e', k); } else { … }`** changes the **goal
list**: one goal per kind of step. A `:|` needs a known `exists`. Before the `if`, the step
relation is only a disjunction, so a `:|` for the `Up` parameter fails (the first probe). In the
first branch the condition is a known `exists`, so the `:|` names the step's parameter `k`, with
`Up(e, e', k)` known. In the `else` branch the first disjunct is false, so the other one is known.
With more kinds of step, nest the `if`s. Placeholders: an elevator that moves up `2 * k` floors
(`k > 0`) or down 2; the lemma returns the parameter of an `Up` step, and `k` starts at `0` only so
that the file resolves with the step commented out.

| Experiment | Verifier |
|---|---|
| probe `var k0 :\| Up(e, e', k0);` | ✗ unknown |
| off R5 `k :\| Up(e, e', k);` | ✗ postcondition `ensures Down(e, e') \|\| Up(e, e', k)` |
| probe `assert Down(e, e');` | ✓ known |

The step lemmas. **Issue:** call `ParityExact(s)` (the guard becomes "fewer than `STAGES`
ahead"), assert the count step for every stage at once (R3's last probe, with `Count` and `kp`),
and assert that the stage `Issue` writes has no copy in flight (R4). With only the call it runs
out of resource. **Land:** assert that `src[b]` is the only tile of `kc .. kp - 1` with stage `b`
(R4). **Consume:** call `ParityExact(s)`. **Release:** nothing to write.

## Part 6 · `InvSafe`

Statement: `Inv(s)` gives `Safe(s)`. `Safe` mentions both waits, so call `ParityExact(s)`; the
rest follows from the landed-tiles and tile-being-read conjuncts.

## Part 7 · `TraceSafe`

Statement (frozen): every state of every trace is `Safe`. `TraceSafe` carries `{:induction
false}`, which turns off Dafny's automatic induction; the induction is a lemma you write.

**R6 · `{:induction false}` with a recursive call** `R6_at(t, i - 1);` changes the **context**:
the lemma's `ensures` at `i - 1` becomes known (the induction hypothesis), and with
`LiftMove(t[i - 1], t[i])` from the trace (the probe) it gives the `ensures` at `i`.
Placeholders: the elevator of R5, `LiftTrace(t)`.

| Experiment | Verifier |
|---|---|
| probe `assert LiftMove(t[i - 1], t[i]);` | ✓ known |
| off R6 `R6_at(t, i - 1);` | ✗ postcondition `ensures t[i].floor % 2 == 0` |

Your `InvAt(t, k)` is the same shape: at `k == 0` call `InvInit`, otherwise the recursive call at
`k - 1` and then `InvNext` on the last step.

**W2 · R6 + a forall statement:** `forall i | 0 <= i < |t| ensures P(i) { … }` proves `P(i)` for
an arbitrary `i` (here by R6 at `i`), and afterwards the whole `forall i` is known. That is
`TraceSafe`'s body, with `InvAt` and `InvSafe` inside.

| Experiment | Verifier |
|---|---|
| off W2 `R6_at(t, i);` | ✗ forall postcondition `forall i \| 0 <= i < \|t\| ensures t[i].floor % 2 == 0 {` |

## Traps

- **Parity is not a count.** A wait sees `n % 2` only. Without "at most `STAGES` ahead" in `Inv`,
  `ParityExact` fails at both `ensures`: a producer `2 * STAGES` tiles ahead would pass the same
  parity test. That bound is why a 4-stage pipeline can run on 1-bit phases.
- **A full barrier completes on landing, not on issue.** Counting every issued tile of the stage
  breaks `ParityExact` and the Issue and Land steps (SKELETON checkpoints). Subtract the copy in
  flight.
- **Copies land in any order across stages.** No conjunct of the form "tiles below some index
  have landed" survives `Land(b)`; state the landed tiles per stage, through `inFlight`.
- **Tiles in flight are not in their stage yet.** "Every tile of `kc .. kp - 1` sits in its
  stage" is false right after `Issue`: the Issue step fails at it.
- **`Safe` is not inductive.** It says nothing about `src`, nothing about `Stage(kc)` while the
  consumer's wait fails, and nothing about the other stages (Part 2).
- **Index before value.** `WF(s)` goes first in `Inv`, or `Inv` itself is rejected with "index out
  of range" and `ParityExact` cannot even state its `ensures`.
- **A recursive `Count` unfolds one step only.** Its value at a symbolic `kp` needs an induction
  (R2's probe); the closed form needs none.
- **Out of resource is not false.** `InvNext` with an empty body runs out of resource even with a
  perfect `Inv`; split it (Part 5). The Issue step needs its two asserts. The Land step's assert
  is not needed at the checker's limit (10M), but without it that lemma runs out at the 5M limit
  solutions are checked at: keep it, so your proof has headroom.
- **Name an updated sequence before quantifying over it.**
  `forall w :: 0 <= w < WEEK ==> board[Weekday(n) := board[Weekday(n)] + 1][w] == Tally(n + 1, w)`
  gives "Could not find a trigger" (a warning, so an error here). Name the updated sequence, as
  R3 does with `board'`; in the exercise the action's `s'` is that name.
- **`{:induction false}` on `TraceSafe`.** The attribute turns off Dafny's own induction, so the
  stub's empty body fails, and the induction along the trace is your `InvAt` (R6).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** The verifier did not find a proof with what it
  knows; look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| parity equal means count equal | a window of two: `r - 1 <= c <= r` and `c % 2 == r % 2` | R1 |
| how many of `0 .. n - 1` have residue `w` mod a constant `M` | `(n + M - 1 - w) / M`, for `0 <= w < M` | R2 |
| the count at an element's own residue | `Tally(n, Weekday(n)) == n / WEEK` (known, no step) | R2 |
| a fact for every slot of a sequence | `forall b :: 0 <= b < STAGES ==> s.f[b] == …` | R3 |
| the per-slot step for all slots at once | `assert forall w :: 0 <= w < M ==> T(n + 1, w) == T(n, w) + (if w == n % M then 1 else 0);` | R3 |
| one element per residue class in a short window | `hi <= lo + M` gives `lo <= d < hi && d % M == x % M ==> d == x` | R4 |
| a parity guard made exact | an invariant with the closed-form count and the bound | W1 |
| one goal per action, naming its parameter | `if exists b :: Land(s, s', b) { var b :\| Land(s, s', b); … } else if …` | R5 |
| one step keeps `Inv`, too big for one proof | one lemma per action, called in its branch | Part 5 |
| a fact at every index of a trace | `lemma {:induction false} InvAt(t, k)` with `InvAt(t, k - 1);` | R6 |
| from "at k" to "for all k" | `forall k \| 0 <= k < \|t\| ensures P(k) { InvAt(t, k); … }` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
