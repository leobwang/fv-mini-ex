# H156 · Conservative parallel DES (Chandy-Misra-Bryant) never receives a straggler: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics (lemmas, `requires`/`ensures`, datatypes with update `s.(f := v)`,
sequences and slices `s[1..]`) and M275's inductive invariant: a fact that holds at the start and
that every step keeps. **New here:** a state machine whose `Next` is an `exists` over a datatype of
actions; FIFO channels as sequences (a send appends, a receive takes the head); an invariant that
connects two processes through the channel between them, also when that channel is empty; and
finding such an invariant from the steps that fail.

**The protocol.** A parallel discrete-event simulation splits the system into logical processes
that each run their own event loop. A process that runs ahead may later be sent an event in its
past, a *straggler*. Optimistic simulators undo work when that happens. The conservative protocol
of Chandy, Misra and Bryant avoids it: messages on a channel carry non-decreasing timestamps, so
the timestamp of the last message received is a promise that nothing earlier will come, and a
process only handles events up to that promise. A *null message* carries a promise and no event.
The *lookahead* `LOOK` lets a process promise more than its own time. Both exist so that processes
do not wait for each other forever. That is a progress property, and is not claimed here.

**Symbols.** `p` is a process (`Pid`: 0 or 1) and `Other(p) = 1 - p`. In state `s`, `s.lp[p]` is
`p`'s local state: `lvt`, its local virtual time; `inClock`, the timestamp of the last message it
received; `lastSent`, the timestamp of the last message it sent; `pending`, the set
of times of its waiting events (events that wait for the same time count as one); `trace`, the
times of the events it processed, in order. `s.ch[p]` is the channel
into `p` from `Other(p)`, head first, so its receiver is `p` and its sender is `Other(p)`.
`Msg(ts, isReal)` is a message with timestamp `ts`. `st` is a `Step`: an action with its
arguments. `Inv(s)` is your invariant.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H156` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, at an action lemma such as `SendInv` (+ related location "this proposition could not be proved" at a line of `Inv`) | usually: from some state that `Inv` allows, this action reaches a state where that line is false. Sometimes no such state exists, and the verifier needs a fact of `Inv` in another form | look at the state before the action: a fact is missing from `Inv` (R4, W1), rarely the line itself. If you find no bad state, look for a fact about a sequence that is stated only for neighbours, `i` and `i + 1` (R3) |
| the same at `InvSafe`, related location in `Safety` | `Inv` is too weak to give `Safety` | a fact of `Inv` that implies that part of `Safety` |
| the related location is a `forall p: Pid ::` with several facts under it | one of them failed, and Dafny does not say which | one `forall` per fact (R5) |
| a precondition for this call could not be proved, at the `NextInv` call in `InvAt` | `Inv(b[k - 1])` is not known. Reported five times, each with another line of `Inv`; Dafny stops after five errors per lemma, so further lines stay hidden. `WF` is not among them: `Next` already gives it | the recursive call at `k - 1` (R6) |
| the same at the `InvSafe` call in `NoStraggler` | `Inv(b[k])` is not known. Also five times, two of them for `WF(s)`, one for each half | the `InvAt` call at `k` (R7) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` | a lemma call at that `k` (R7) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `:\|` where the matching `exists` is not known | `Next(s, s')` in the `requires` supplies it (R1) |

---

## Part 1 · `NoStraggler` and its milestones

Statement: in every state of every run, both traces are non-decreasing and no message on its way
to a process is earlier than that process's own time. The proof has a fixed frame: `Inv` holds at
the start (`InitInv`), every action keeps it (`NextInv`, from one lemma per action), so it holds at
every index of a run (`InvAt`), and it implies `Safety` (`InvSafe`). The creative part is `Inv`.

### Taking a step apart

**R1 · `var a: Act :| Does(s, s', a);` then `match a`** changes the **context**, then the **goal
list**. The hypothesis `exists a: Act :: Does(s, s', a)` says that some action happened; `:|` gives
it the name `a`. `match a` makes one goal per constructor, with that action's arguments named, so
each case can call the lemma for its action. Placeholders: a basket `s` of apples with their total
weight on a label, `Act = Add(x) | Eat`, and `TotalAppend`, the lemma that an append adds `x` to
the total.

| Experiment | Verifier |
|---|---|
| probe `assert s'.apples == s.apples + [x];` | ✓ known |
| off R1 `TotalAppend(s.apples, x);` | ✗ postcondition `ensures Total(s'.apples) == s'.weight` |

In the exercise the action type is `Step`, and each of the four cases calls that action's lemma.

**R2 · updating one entry of two** changes the **context**. After `t' := t[i := v]` the verifier
knows entry `i` and also that the other entry is what it was. Placeholders: `t: seq<int>` with
`|t| == 2`, `i: Side` (0 or 1).

| Experiment | Verifier |
|---|---|
| probe `assert t'[i] == v;` | ✓ known |
| probe `assert t'[1 - i] == t[1 - i];` | ✓ known |

So a step of process `p` needs nothing from you about `Other(p)`'s own fields. A fact that mentions
both processes can still break when only one of them moves.

### The channel

**R3 · a fact about pairs of positions** changes the **context**. The verifier knows where each
element of `q + [x]` and of `q[1..]` comes from (the probes), so a fact about every element of `q`
survives a send at the back or a receive at the front. After a receive, though, the head has
become a value of its own, and you want to compare it with the elements that were behind it. That
follows only from a fact about pairs `i < j` of positions. Placeholders: `q: seq<int>`, all
elements different.

| Experiment | Verifier |
|---|---|
| probe `assert forall k :: 0 <= k < \|q[1..]\| ==> q[1..][k] == q[k + 1];` | ✓ known |
| probe `assert (q + [7])[\|q\|] == 7 && forall k :: 0 <= k < \|q\| ==> (q + [7])[k] == q[k];` | ✓ known |
| off R3 `requires forall i, j :: 0 <= i < j < \|q\| ==> q[i] != q[j]` | ✗ postcondition `ensures forall k :: 0 <= k < \|q[1..]\| ==> q[1..][k] != q[0]` |

**R4 · a fact about every element says nothing about an empty sequence**, so the relation between
the two ends is a fact of its own; stating it changes the **context**. A writer writes letters in
the colour `pen`; the reader wants every letter on the tray in the colour `lamp`. While a letter
lies on the tray, it tells you that `pen == lamp` (first probe). An empty tray tells you nothing
(second probe), and then the next letter may have the wrong colour. Placeholders: `tray: seq<int>`,
colours as numbers.

| Experiment | Verifier |
|---|---|
| off R4 `requires pen == lamp` | ✗ postcondition `ensures forall k :: 0 <= k < \|tray + [pen]\| ==> (tray + [pen])[k] == lamp` |
| probe `if \|tray\| > 0 { assert tray[0] == pen; assert pen == lamp; }` | ✓ known |
| probe `assert pen == lamp;` | ✗ unknown |

### Writing the invariant

**R5 · one `forall` per fact** changes no goal, only where an error **points**. The related location
of a failing predicate is a whole `forall`. Both lemmas below lack the same fact, that the numbers
are even. With one shared `forall` the error points at the line with both facts; with separate ones
it points at the fact that failed. Placeholders: `t: seq<int>` with `|t| == 2`.

| Experiment | Verifier |
|---|---|
| off R5 `requires t[0] % 2 == 0 && t[1] % 2 == 0` | ✗ postcondition `forall i: Side :: t[i] >= 0 && t[i] % 2 == 0` |
| off R5 `requires t[1] % 2 == 0 && t[0] % 2 == 0` | ✗ postcondition `(forall i: Side :: t[i] % 2 == 0)` |

`Safety` has the shared form, so an error in it does not say whether the trace or a message is to
blame. Write `Inv` in the separate form: `&& (forall p: Pid :: …)`, one line per fact.

### Along the run

**R6 · a recursive lemma call at `k - 1`** changes the **context**. It is induction along a run: the
call gives the fact at `b[k - 1]`, and one step carries it to `b[k]`. Placeholders: a run
`b: seq<int>` that starts at 0 and goes from `x` to `x + 2` or `3 * x`.

| Experiment | Verifier |
|---|---|
| probe `assert b[k - 1] % 2 == 0;` | ✗ unknown |
| off R6 `R6_at(b, k - 1);` | ✗ postcondition `ensures b[k] % 2 == 0` |

**R7 · a `forall` statement** changes the **context**. Its body proves the `ensures` for one
arbitrary `k`; afterwards the fact is known for every `k` in the range. Placeholders: as in R6.

| Experiment | Verifier |
|---|---|
| off R7 `R6_at(b, k);` | ✗ forall postcondition `ensures b[k] % 2 == 0` |

### Worked combinations

**W1 · R3 + R4 + R5: design an invariant.** A potter makes pots number 1, 2, 3, … and puts each at
the back of a plank; a painter takes the one at the front. `made` and `painted` are the numbers of
the last pot made and painted. Wanted: `Once`, the pot painted last is no longer on the plank.
`Once` alone is not kept by `Paint` (the probe): from a plank `[5, 5]`, painting the first 5 leaves
a 5 behind. No real run has such a plank, but `Once` allows it, so the invariant must exclude it.
`Fine` says which numbers are on the plank. Then `Make` fails: the new pot's number comes from
`made`, and nothing relates `made` to `painted`. That is the second line, which also covers an
empty plank.

| Experiment | Verifier |
|---|---|
| probe `assert Once(s');` | ✗ unknown |
| off W1 `&& (forall k :: 0 <= k < \|s.plank\| ==> s.plank[k] == s.painted + 1 + k)` | ✗ postcondition `&& s.made == s.painted + \|s.plank\|` · ✗ postcondition `forall k :: 0 <= k < \|s.plank\| ==> s.plank[k] != s.painted` |
| off W1 `&& s.made == s.painted + \|s.plank\|` | ✗ postcondition `&& (forall k :: 0 <= k < \|s.plank\| ==> s.plank[k] == s.painted + 1 + k)` |

Read the last row the way you will read the exercise's errors. The related location is the line
about the plank, and that line is right. What is missing is a fact about the state before `Make`.

**W2 · R6 + R7: from one step to every state.** Induction along a day `b` carries `Fine`, and `Once`
is read off from `Fine` at each index. Without either call, the lemma called next misses its
`requires`, once per line of `Fine`.

| Experiment | Verifier |
|---|---|
| off W2 `W2_at(b, k - 1);` | ✗ precondition `W1_make(b[k - 1], b[k]);` · ✗ precondition `W1_paint(b[k - 1], b[k]);` |
| off W2 `W2_at(b, k);` | ✗ precondition `W1_fine_once(b[k]);` |

The exercise has the same frame, with `InvAt` for `W2_at` and `NoStraggler` for `W2_all`.

## Traps

- **`Safety` is not inductive.** With `Inv` = `Safety(s)`, `SendInv` and `ProcessInv` fail.
  `Safety` allows states that no run reaches, such as an empty channel whose sender is far behind
  its receiver.
- **The failing line is usually not the wrong one.** An error at `SendInv` whose related location
  is a line about messages does not ask you to change that line. It asks for a fact about the state
  before the send.
- **Think of an empty channel.** Every fact of the form `forall i :: 0 <= i < |s.ch[p]| ==> …` is
  true when `ch[p]` is empty, and says nothing (R4).
- **The form of a fact matters, not only its meaning.** An order on a sequence, written only for
  neighbours (`i` and `i + 1`), allows exactly the same sequences as one written for any two
  positions. The verifier would need an induction to get from the first to the second, and does
  not do it here, so an action lemma can fail although no bad state exists (R3).
- **`Inv` as `true` passes most milestones.** With the stub's `true`, `InitInv`, the action lemmas,
  `NextInv` and `InvAt` verify with empty bodies. They are not done until `Inv` is.
- **`ch[p]` is the channel INTO `p`.** Its sender is `Other(p)`, so a line of `Inv` about `ch[p]`
  that needs the sender's side reads `s.lp[Other(p)]`.
- **Name the action with one `Step` variable.** `var p, m, t :| Send(s, s', p, m) || …` over all
  the actions at once does not verify but stops Dafny 4.11 with "Internal error occurred during
  verification" (undeclared identifier `$as#m0#0`). `var st: Step :| NextStep(s, s', st);` works.
- **Search before you read H2.** SKELETON step 4 gives only the kinds of facts. H2 in the hints
  lists them one by one, with the errors you see when one of them is missing.
- **Nothing here uses `LOOK`.** If your invariant mentions the lookahead, it has a fact it does not
  need.
- **Five errors at most.** Dafny stops after five errors per lemma, so a missing call can hide
  further failing lines.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Here the missing piece is nearly always a fact in `Inv`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| name the action behind `Next(s, s')` | `var st: Step :\| NextStep(s, s', st);` | R1 |
| one case per action | `match st case RecvStep(p) => RecvInv(s, s', p); …` | R1 |
| the other process is unchanged | nothing to write | R2 |
| a fact for both processes | `forall p: Pid :: … s.lp[p] …` | R5 |
| a fact for every message on a channel | `forall p: Pid, i :: 0 <= i < \|s.ch[p]\| ==> … s.ch[p][i].ts …` | R3 |
| compare the head with everything behind it | a fact for all pairs `0 <= i < j < \|q\|` | R3 |
| connect the two ends of an empty channel | a fact of its own, with no message in it | R4, W1 |
| see which fact fails | one `forall` per line of `Inv` | R5 |
| find a missing fact | read the failing action; ask what is wrong with the state before it | W1 |
| `Inv` at every index of a run | `if k == 0 { InitInv(b[0]); } else { InvAt(b, k - 1); NextInv(b[k - 1], b[k]); }` | R6, W2 |
| `Safety` at every index | `forall k \| 0 <= k < \|b\| ensures Safety(b[k]) { InvAt(b, k); InvSafe(b[k]); }` | R7, W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
