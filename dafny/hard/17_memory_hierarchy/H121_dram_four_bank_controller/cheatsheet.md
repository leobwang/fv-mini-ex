# H121 · Four-bank DRAM controller timing: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma whose name starts with
**Rn** there (R1 is `R1_all` with its helper `R1_one`, R2 `R2_other`, R3 `R3_shift`, R4
`R4_literal`, R5 `R5_prefix`, R6 `R6_crowded`, W1 `W1_others`, W2 `W2_window`). Toggle its step
and watch the same errors appear (R4 has no step: uncomment its probes). Generic annotations are
in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** E046 (ghost predicates), E127 (raising `t` to each bound with an `if`; an optimality
postcondition), M205 (registers that summarize a ghost trace: bound lines and witness lines,
`Fits` against every earlier command), M206 (a register kept equal to the end of a ghost history
as a suffix slice; naming the broken pair to prove `!P`; a `forall` statement that calls a lemma)
and Dafny basics: lemmas with `{:induction false}` and a recursive call, datatypes, sequences and
slices, sets. **New here:** a summary predicate per bank under a `forall` over a subset type;
sequence equality after an append when a function is applied on top; induction on the size of a
set (`:|` then `A - {x}`); the size of a set literal; extensionality for set comprehensions; a
crowded window as the witness that a `forall` over windows fails; splitting a big proof into
lemmas that require only what they use; `{:isolate_assertions}` to find the goal that runs out of
resource.

**Symbols.** A DRAM **rank** is a set of chips that share one command bus. It has **banks**, and a
bank is an array of **rows**: **ACT**`(b, row)` (activate) opens a row of bank `b`, **RD**`(b)`
reads from the open row, **PRE**`(b)` (precharge) closes it. Time is a `nat` cycle counter, with at
most one command per cycle. **JEDEC**, the body that publishes the DRAM standards, sets many
timing rules; this problem keeps five, for `NB = 4` banks of `NR = 8` rows, in scaled-down cycle
counts (not real DDR4/HBM values; DDR4 is PC main memory, HBM the stacked memory on GPUs):

| Rule | Value | Says | Where |
|---|---|---|---|
| `tRCD` | 4 | an ACT to a later RD of the same bank | `Fits` |
| `tRAS` | 8 | an ACT to a later PRE of the same bank | `Fits` |
| `tRP` | 4 | a PRE to a later ACT of the same bank | `Fits` |
| `tRRD` | 2 | any two ACTs (JEDEC states it for different banks and uses tRC for one bank; here it applies to any two, which changes nothing: two ACTs to one bank are already `tRAS + tRP = 12` apart) | `RankOK`, pairwise line |
| `tFAW` | 10 | four-activate window: at most 4 ACTs in any `tFAW` consecutive cycles | `RankOK`, window line |

A **trace** is the sequence of commands issued so far, each `Issued(t, cmd)` stamped with its
cycle. `OpenAfter(tr, b)` is bank `b`'s open row after replaying `tr` (`Option`, defined in the
file). `Fits(tr, x)`: `x` is state-legal (`StateOK`: ACT needs a closed bank, RD and PRE an open
row), later than every command in `tr`, and obeys each per-bank rule against **every** earlier
command to its bank. `BanksLegal(tr)`: every command fits the ones before it. `ActTimes(tr)`: the
cycles of the ACTs, any bank, oldest first. `ActsIn(acts, w)`: the positions `k` with
`w <= acts[k] < w + tFAW`; `|S|` is the size of a set `S`. `RankOK(acts)`: the pairwise `tRRD`
line and `forall w: int :: |ActsIn(acts, w)| <= 4`. `Legal(tr)`: `BanksLegal(tr)` and
`RankOK(ActTimes(tr))`.

The controller `Ctl(banks, lastCmd, last4, trace)` has one register `Bank(lastAct, lastPre, open)`
per bank, the cycle of the last command, `last4` (up to four recent ACT cycles, oldest first) and
a **ghost** `trace`. At power-up every bank is `Bank(0, 0, None)`, `last4` and `trace` are empty
and `lastCmd` is `tRP`, so the first command comes at `tRP + 1` or later and the `tRP` bound from
`lastPre = 0` never delays it. You write `Valid(c)` (with its parts `BankSummary` and
`RankSummary`) and `Issue(c, cmd)`: the earliest `t > lastCmd` at which
`c.trace + [Issued(t, cmd)]` is `Legal`, and the new registers. Those come from a function you
also write, `Next(c, cmd, t)`. The five lemmas (`RankStep`, `SubCard`, `Window`,
`TooEarly`, `NextValid`) are milestones.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

A step can be a whole one-line `forall` statement or a lemma call. Error kinds are the messages
under *Reading the verifier output*. Every row is a result the verifier really gives on
`guide.dfy`; `tools/guide_sync.py dafny H121` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | a lemma call, an `assert`, or a missing line of `Valid` |
| Related location: this proposition could not be proved | points into a predicate's body (a line of `Legal`, `RankOK`, `Fits` or your `Valid`): the part that does not hold | ask which line of `Valid` would give it; it is often not the line named |
| a precondition for this call could not be proved | a lemma (`NextValid`, `SubCard`, `Window`, …) is called where one of its `requires` is not known; the related location names it | an `if` in `Issue` that raises `t`, a line of `Valid`, or an `assert` before the call |
| assertion might not hold | the asserted fact is not known there | the line of `Valid` or the call that would supply it |
| lower bound out of range | a slice `s[lo..]` where `0 <= lo` is not known | put the length line above the slice line |
| Verification out of resource (`L`) | the verifier gave up on `L` within the resource limit | see *When a lemma runs out of resource* below. In `Issue` it can also be a wrong bound in the code: the RD or PRE bound one cycle late gave this |
| Verification of `L` timed out after 30 seconds | the same, stopped by the clock first; also a missing piece: `Issue` without the tRP `if` gave this | as above |

### When a lemma runs out of resource

The message names only the lemma, not the goal that failed. Work in this order:

1. **Is a piece missing or wrong?** Check that every call in the SKELETON is there, and each bound
   in `Issue` against `NextValid`'s `requires` (not too early) and `TooEarly`'s (not too late).
2. **Find the goal.** On a copy, end the lemma with one `assert` per line of what it must prove (for
   `NextValid`, the six lines of `Valid` at the new state), put `{:isolate_assertions}` after the
   word `lemma`, and run `tools/check-file <copy>`. The attribute gives every goal a run of its own
   with its own limit, so the error now points at one `assert`. For `NextValid` without `BankFits`
   and `Bounds` it pointed at the `ActTimes` bound line. That line looks obvious, but there the
   verifier works at it with every quantifier of `Valid(c)` in the context.
3. **Move that goal into a small lemma.** It requires only the facts the goal uses, never
   `Valid(c)`, so few quantifiers are in play and its body can often stay empty. Call it early in
   the big lemma.
4. **Give each case its own lemma.** `TooEarly` has three unrelated arguments. With one lemma per
   case, each run holds the terms of one argument only.

Use `{:isolate_assertions}` to look, then take it out: some proofs that verify without it ran out of
resource with it. More `assert`s are not a cure by themselves either, since each one adds terms.

---

## Part 1 · `Valid`

Statement: `ghost predicate Valid(c: Ctl)` has a frozen signature and a body you write. `ValidInit`
(frozen, empty body) checks power-up. Two parts sit above it as holes of their own:
`BankSummary(tr, b, k)` (M205's `Valid` for one bank, every trace binder guarded by
`tr[i].cmd.b == b`) and `RankSummary(acts, l4)` (M206's `Valid` without `ActsOK`, plus the tFAW
index form). `Valid` itself is six lines: `Legal`, every bank's summary, the rank summary, two
bound lines for `lastCmd`, and one line about `lastCmd` alone.

### One fact per bank

**R1 · `forall r: Room ensures Q(r) { L(r); }`** changes the **context**: it proves `Q(r)` for an
arbitrary `r` (the body calls a lemma at `r`), and afterwards `forall r: Room :: Q(r)` is known.
The verifier never calls a lemma for every value by itself. The binder's type puts `0 <= r < 3`
in the body. In the exercise, `Valid` states the bank part as
`forall b: BankId :: BankSummary(c.trace, b, c.banks[b])`, and `NextValid` re-proves it with the
same shape of `forall` statement calling your `BankStep`. Type the binder `b: BankId`: the
type makes `c.banks[b]` a legal index. Placeholders:
`log: seq<Ev>`; `Ats(log, r)`, the cycles of the swipes into room `r`; the helper `R1_one` proves
the one-room fact by induction.

| Experiment | Verifier |
|---|---|
| off R1 `forall r: Room ensures \|Ats(log, r)\| <= \|log\| { R1_one(log, r); }` | ✗ postcondition `ensures forall r: Room :: \|Ats(log, r)\| <= \|log\|` |

## Part 2 · `Issue`

Statement: `method Issue(c: Ctl, cmd: Cmd) returns (c': Ctl, t: nat)` requires `Valid(c)` and
`StateOK(c.banks[cmd.b].open, cmd)`, and ensures: the trace gets `Issued(t, cmd)` appended; it is
`Legal`; `Valid(c')`; `c.lastCmd < t == c'.lastCmd`; every bank's open register is `OpenAfter` of
the new trace; and no `u` with `c.lastCmd < u < t` makes `c.trace + [Issued(u, cmd)]` `Legal`.
The code is E127's running maximum and your function `Next`; the proofs live in the milestones
`NextValid` (the new registers are `Valid`) and `TooEarly` (no earlier cycle is legal).

They call helper lemmas of your own that never mention `Valid(c)`. Their bodies can stay empty; the
statement is the work:

| Helper | From | It gives | Used in |
|---|---|---|---|
| `BankFits(tr, k, x)` | `BankSummary` of `x`'s bank, `StateOK`, `x` after all of `tr`, `x.t` at or above the bank's bounds | `Fits(tr, x)` | `NextValid`, first |
| `Bounds(tr, x, last)` | every command and every ACT of `tr` at or before `last`, `last < x.t` | the same two lines for `tr + [x]` and `x.t` | `NextValid`, second |
| `BankStep(tr, k, x, b)` | `BankSummary(tr, b, k)`, `x` after all of `tr` | bank `b`'s summary for `tr + [x]`, one `ensures` per kind of command | `NextValid`, for every bank (R1) |
| `BankLate(tr, k, x)` | `BankSummary` of `x`'s bank, `StateOK`, `tRP <= x.t`, one bound broken | `!Fits(tr, x)` | `TooEarly` |

### The new registers

**R2 · `assert Ats(log2, r) == Ats(log, r);`** changes the **context**: it compares two sequences
element by element, and afterwards every term built on `Ats(log, r)` (a window set and its size)
is the same term for `Ats(log2, r)`. Without it the verifier unfolds `Ats(log2, r)` to
`Ats(log, r) + []` (the second probe is known) and stops: a function applied to that is a
different term, and it compares sequences only when asked. In `NextValid`, the commands that are
not ACTs need `assert ActTimes(c'.trace) == ActTimes(c.trace);`: without it the window line of
`RankOK` fails for the new trace. On an ACT,
`assert ActTimes(c'.trace) == ActTimes(c.trace) + [t];` ties the new trace to what `RankStep`
proves. Placeholders: `log2 == log + [e]` with `e.room != r`; `Win(s, w)`, the positions of `s`
whose entry lies in `[w, w + 5)`.

| Experiment | Verifier |
|---|---|
| probe `assert log2[..\|log2\| - 1] == log;` | ✓ known |
| probe `assert Ats(log2, r) == Ats(log, r) + [];` | ✓ known |
| off R2 `assert Ats(log2, r) == Ats(log, r);` | ✗ postcondition `ensures \|Win(Ats(log2, r), w)\| <= 2` |

**W1 · R1 + R2:** a swipe `e` leaves every other room's windows as they were: a `forall`
statement over the rooms, restricted to `r != e.room`, calls R2 for each. This is `NextValid`'s
bank part in small: one fact per bank, kept by a command to another bank.

| Experiment | Verifier |
|---|---|
| off W1 `forall r: Room \| r != e.room ensures \|Win(Ats(log2, r), w)\| <= 2 { R2_other(log, log2, e, r, w); }` | ✗ postcondition `ensures forall r: Room :: r != e.room ==> \|Win(Ats(log2, r), w)\| <= 2` |

### Counting ACTs in a window

**R3 · `var x :| x in A;` then a recursive call on `A - {x}`** changes the **context**: an
induction on the size of a set. The call gives the claim for the smaller set; one element more on
each side gives it for `A`. `decreases |A|` is the measure, and `{:induction false}` keeps Dafny
from trying its own induction, so the call is needed. The milestone `SubCard` is this pattern
with `B - {x}` on the right. Subset size is **not** automatic: `A <= B` alone does not give
`|A| <= |B|`. Placeholders: `A B: set<int>`, every `x` in `A` has `x + 10` in `B`.

| Experiment | Verifier |
|---|---|
| off R3 `R3_shift(A - {x}, B - {x + 10});` | ✗ postcondition `ensures \|A\| <= \|B\|` |

**R4 · a set literal `{a, b, c}`** changes the **context**: its size is known as soon as its
elements are known to be different, and `m - 1 != m` is arithmetic the verifier does by itself.
For variables it does not know to be different, only an upper bound is known. So `Window` compares
`ActsIn(acts, w)` with `{m - 3, m - 2, m - 1, m}`, whose size is 4 with no step. Placeholders:
`m a b: int`.

| Experiment | Verifier |
|---|---|
| probe `assert \|{m - 2, m - 1, m}\| == 3;` | ✓ known |
| probe `assert \|{a, b}\| == 2;` | ✗ unknown |
| probe `assert \|{a, b}\| <= 2;` | ✓ known |

**R5 · `assert Win(s, w) == Win(s[..m], w);`** changes the **context**: the two set
comprehensions are compared element by element (extensionality), so a fact about the prefix's set,
from the recursive call, becomes a fact about the whole sequence's set. A size is a fact about the
set as one value: knowing that the members agree (the probe) does not give it. `Window` needs this
when the last ACT is outside the window. Placeholders: `s: seq<nat>` nonempty, its last entry
outside `[w, w + 5)`.

| Experiment | Verifier |
|---|---|
| probe `assert forall k :: k in Win(s, w) ==> k in Win(s[..\|s\| - 1], w);` | ✓ known |
| off R5 `assert Win(s, w) == Win(s[..\|s\| - 1], w);` | ✗ postcondition `ensures \|Win(s, w)\| == \|Win(s[..\|s\| - 1], w)\|` |

**W2 · R3 + R4 + R5:** in an increasing sequence where every entry is at least 5 after the entry
three places back, at most three entries lie in any window of 5 cycles. Increase alone would allow
five (a gap of 1 per step): the index fact carries the weight, as the tFAW index form does in
`Window`, where `tRRD = 2` alone allows `acts[i + 4] >= acts[i] + 8`, short of `tFAW = 10`.
Recurse from the last entry `s[m]`. If it is in the window, every hit is among the last three
positions: the index fact at `m - 3`, named in an `assert`, rules out the rest, and R3's lemma
compares the size with a literal set (R4). If it is not, the hits are the prefix's (R5). The
milestone `Window` is the same proof with 4 and `tFAW`.

| Experiment | Verifier |
|---|---|
| off W2 `if m >= 3 { assert s[m] >= s[m - 3] + 5; }` | ✗ precondition `requires forall x :: x in A ==> x + 10 in B` |
| off W2 `R3_shift(Win(s, w), {m + 8, m + 9, m + 10});` | ✗ postcondition `ensures \|Win(s, w)\| <= 3` |
| off W2 `assert Win(s, w) == Win(s[..m], w);` | ✗ postcondition `ensures \|Win(s, w)\| <= 3` |
| off W2 `W2_window(s[..m], w);` | ✗ postcondition `ensures \|Win(s, w)\| <= 3` |

### No earlier cycle is legal

**R6 · a size at one point refutes a `forall`.** `!(forall w :: |Win(s, w)| <= 2)` needs one
window `w` with three entries. The verifier never picks `w` by itself (the probe, which only states
the size, fails too: the size needs R3). A lemma call that mentions `Win(s, s[0])` and gives its
size makes that window the witness. In `TooEarly`, the tFAW case is this with the window starting
at the fourth-back ACT, `A[m - 4]`, which holds five positions of `A + [u]`. Placeholders: `s` of
length 3 with `s[0] < s[1] < s[2] < s[0] + 5`.

| Experiment | Verifier |
|---|---|
| probe `assert \|Win(s, s[0])\| >= 3;` | ✗ unknown |
| off R6 `R3_shift({-10, -9, -8}, Win(s, s[0]));` | ✗ postcondition `ensures !(forall w: int :: \|Win(s, w)\| <= 2)` |

The tRRD case of `TooEarly` is M206's R2 (an `assert` naming the broken pair), and the per-bank
cases are `BankLate`, which follows from `BankSummary`'s witness lines with an empty body. Put the
tFAW and tRRD cases in a lemma each, so `TooEarly` is only an `if` with three calls: with all
three cases in its own body and the `ActTimes` assert above the `if`, it ran out of resource. `Issue` ends with a `forall` statement over `u` that calls
`TooEarly`, the shape of R1.

## Traps

- **A lemma that requires `Valid(c)` is expensive.** It works with every quantifier in `Valid`, and a
  small change in how the code is written can then decide between passing and "out of resource".
  Prove each hard fact in a helper that requires only what it uses, and call it first:
  `BankFits` and `Bounds` called at the end of `NextValid` came too late for one way of writing
  `Next` (it timed out).
- **Keep `Next`'s `ensures`.** It names the new `lastCmd` and `trace` for every proof that uses
  `Next`.
- **Three wrong bounds in `Issue` give no clean error.** Without the tRP `if`, `Issue` timed out; the
  RD or the PRE bound one cycle late ran out of resource. The others give a clean precondition
  error: a missing or too-early bound at the `NextValid` call, a late ACT bound at the `TooEarly`
  call. Before splitting a proof, check each bound against both `requires`.
- **Keep `RankSummary` one line of `Valid`.** With its three lines written out in `Valid`,
  `NextValid` still verified but cost nine times as much.
- **The index form is safe as it is.** `forall i :: 0 <= i && i + 4 < |acts| ==> …` gives no trigger
  or matching-loop warning; there is no need for a second binder `j == i + 4`.
- **Subset size is not automatic** (R3): prove `SubCard` by induction on `|A|`, or with the one
  assert `B == A + (B - A)`.
- **The window form needs the index form.** `Legal` gives `forall w :: |ActsIn(acts, w)| <= 4`,
  but `last4` can only check `acts[i + 4] >= acts[i] + tFAW`; keep that in `RankSummary`, and
  turn it into the window form with `Window`.
- **`lastPre = 0` at power-up.** The PRE witness line needs `k.lastPre != 0`, or `ValidInit`
  fails; and a cycle `u > lastCmd` clears the `tRP` bound from `lastPre = 0` only because `Valid`
  says `lastCmd >= tRP`.
- **Length before suffix.** In `RankSummary`, `l4 == acts[|acts| - |l4|..]` above the length line
  gives "lower bound out of range".
- **`{:induction false}` on `SubCard` and `Window`.** Without it, Dafny tries its own induction;
  the recursive call is the proof you write.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact for every bank | `forall b: BankId :: P(c.trace, b, c.banks[b])` in `Valid` | R1 |
| re-prove it after one command | `forall b: BankId ensures P(…) { Step(…, b); }` | R1, W1 |
| a function of an appended trace that did not change | `assert F(tr + [x]) == F(tr);` | R2 |
| `\|A\| <= \|B\|` from `A <= B` | `if A != {} { var x :\| x in A; SubCard(A - {x}, B - {x}); }` | R3 |
| the size of a literal set | `{m - 3, m - 2, m - 1, m}`: known, its elements differ by arithmetic | R4 |
| a window set equals the prefix's | `assert ActsIn(acts, w) == ActsIn(acts[..m], w);` | R5 |
| index form to window form | recurse from the last ACT; `SubCard` into the last four positions | W2 |
| `!RankOK(acts + [u])` | `SubCard` from five positions into one window `ActsIn(acts + [u], w)` | R6 |
| the earliest cycle | `t := c.lastCmd + 1;` then one `if t < bound { t := bound; }` per rule | E127 |
| "no earlier `u`" | `forall u: nat \| c.lastCmd < u < t ensures … { TooEarly(c, cmd, u); }` | R1 |
| a proof too big for one method | a function for the new state (its `ensures` names the fields) and a lemma that it is `Valid` | |
| a lemma out of resource | on a copy: one `assert` per goal and `{:isolate_assertions}`; then a helper lemma without `Valid(c)` for the goal it names | |
| try a checkpoint | on a copy: `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
