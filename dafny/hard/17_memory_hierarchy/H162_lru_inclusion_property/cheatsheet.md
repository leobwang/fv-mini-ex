# H162 · LRU inclusion: one more frame never misses more: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma whose name starts with
**Rn** there (R6 has two). Toggle its step and watch the same errors appear. Generic annotations
are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: `requires`/`ensures`, sequences and slices `s[..k]`, `s[k..]`, ghost
predicates (E046), lemmas by induction with a recursive call and `{:induction false}` (E017).
**New here:** a relation between two runs of the same machine, an induction over a trace stated for
every related pair of states, one lemma that carries a state claim and a counting claim together,
a front-peeling function on a list extended at the end, and a counterexample proved by writing its
run out.

**The model.** Memory has room for `k` pages (`k` **frames**). A request for a **resident** page (one
in memory) is a **hit**, any other request a **miss**. The state `s: seq<int>` lists the resident
pages. Under **LRU** (least recently used) it is ordered by last use, most recent first, so the last
page is the one to drop. Under **FIFO** (first in, first out) it is ordered by loading time, latest
first.

- `NoDup(s)`: no page occurs twice in `s`. `Without(s, x)`: `s` with every `x` removed.
  `Top(s, n)`: the first `n` entries of `s`, or all of `s` if it is shorter.
- `Step(s, x, k)`: one LRU request. `Run(t, k, s)`: the state after the trace `t`, from `s`.
  `Misses(t, k, s)`: how many requests of `t` miss on the way.
- `FifoStep`, `FifoRun`: the same for FIFO; a hit changes nothing.
- `k` may be 0. Then no page can be loaded: from `[]` every request misses and the state stays `[]`.
  The lemmas cover this case too, and it needs no step of its own.

An example, the trace `[1, 2, 3, 2, 1]`. The LRU states with 2 frames are `[1]`, `[2, 1]`, `[3, 2]`,
`[2, 3]`, `[1, 2]` (4 misses); with 3 frames `[1]`, `[2, 1]`, `[3, 2, 1]`, `[2, 3, 1]`, `[1, 2, 3]`
(3 misses). At every
point the first list is the first two entries of the second: that is **inclusion**. It gives the
miss count: whatever hits in the smaller memory also hits in the larger one.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H162` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path the known facts do not give that `ensures` | the lemma call, recursive call or `assert` that supplies the missing fact |
| Related location: this proposition could not be proved | points into `Rel` or `NoDup`, at the line that fails | in `StepRel`: a step for that line, or another line of `Rel` that is missing (R5) |
| a precondition for this call could not be proved | a lemma's `requires` is not known at the call: `NoDup(s)`, or `Rel` at the stepped states | a line of `Rel`, or the `StepRel` call before the recursive call |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| index out of range; upper bound below lower bound or above length of sequence | `big[k]` or `big[..k]` where `\|big\| > k` is not known | do the split of `big` inside `if \|big\| == k + 1 { … }` |
| out-parameter 't', which is subject to definite-assignment rules, might be uninitialized at this return point | the stub of `FifoIsNotAStack` returns no witness. It gives five errors: this one for each of `t`, `k` and `x`, and a postcondition error at each half of the `ensures` | assign `t`, `k` and `x`; the two postcondition errors then stay until the calls of R7 are there |

---

## Part 1 · `Inclusion` (`Rel` and the milestones `WithoutFacts`, `WithoutSnoc`, `StepRel`, `RunRel`)

Statement: for every trace `t` and every `k`, the LRU state with `k` frames is the first `k` entries
of the LRU state with `k + 1` frames, both started at `[]`. The work is in `Rel(small, big, k)`, the
pairs of states the two runs can be in at the same moment, and in the milestones over it.

### What a filter does to a list

**R1 · a recursive call at the tail, `L(s[1..], …);`** changes the **context**: the lemma's
`ensures` at the tail (the induction hypothesis) becomes known. With `{:induction false}` the
verifier assumes nothing about smaller arguments until you make the call. Use the tail because the
function (`Below` in the guide, `Without` in the exercise) peels the first element. State what the
result contains per element, `forall y :: y in F(s) <==> …`. Placeholders: `s: seq<int>`, the bound
`b: int`.

| Experiment | Verifier |
|---|---|
| off R1 `R1_members(s[1..], b);` | ✗ postcondition `ensures forall y :: y in Below(s, b) <==> y in s && y < b` |

**R2 · `assert s[0] !in s[1..];`** changes the **context**. When the filter keeps the head, the
result is the head in front of the filtered tail. The recursive call gives that the filtered tail
has no duplicates and which values it holds. What is missing is that the head is not one of them.
Placeholders: `s: seq<int>` with `Uniq(s)` (no value twice).

| Experiment | Verifier |
|---|---|
| probe `assert Uniq(s[1..]);` | ✓ known |
| probe `assert Uniq([s[0]] + Below(s[1..], b));` | ✗ unknown |
| off R2 `assert s[0] !in s[1..];` | ✗ postcondition `ensures Uniq(Below(s, b))` |

### The last element, for a function that peels the first

**R3 · `assert (s + [y])[1..] == s[1..] + [y];`** changes the **context**. `Below(s + [y], b)`
unfolds to the head and `Below((s + [y])[1..], b)`. The induction hypothesis is about
`Below(s[1..] + [y], b)`. The assert compares the two sequences element by element (extensionality)
and connects them. The head needs no step. Placeholders: `s: seq<int>`, `y b: int`.

| Experiment | Verifier |
|---|---|
| probe `assert (s + [y])[0] == s[0];` | ✓ known |
| off R3 `assert (s + [y])[1..] == s[1..] + [y];` | ✗ postcondition `ensures Below(s + [y], b) == Below(s, b) + (if y < b then [y] else [])` |

**R4 · `assert s == s[..n] + [s[n]];`** changes the **context**. A lemma about `u + [y]` says nothing
about `s` until `s` is written in that form. The call, at `s[..n]` and `s[n]`, gives the fact about
the text `s[..n] + [s[n]]`, and the assert says that this is `s`. Both lines are needed.
Placeholders: `s: seq<int>` with `|s| == n + 1`.

| Experiment | Verifier |
|---|---|
| off R4 `assert s == s[..n] + [s[n]];` | ✗ postcondition `ensures Below(s, b) == Below(s[..n], b)` |
| probe `assert Below(s[..n] + [s[n]], b) == Below(s[..n], b);` | ✗ unknown |
| off R4 `R3_append(s[..n], s[n], b);` | ✗ postcondition `ensures Below(s, b) == Below(s[..n], b)` |

(The probe stands before the call, so it shows what the call adds.)

### The relation

**R5 · a second line in a relation** changes the **context** (it is known before the step) and the
**goal list** (the step must keep it too). `n == |s|` is the line we want, and it is true at the
start. It is also true of pairs that no run reaches, such as `|s| == 5` on a shelf with 4 places,
and from there one step breaks it. The line `|s| <= 4` rules those pairs out. The error appears at
the line you wanted, not at the one that is missing. So look for a pair that satisfies your relation
and goes wrong in one step, and ask why no run reaches it. Placeholders: `Put` adds to the list,
`Tally` only counts.

| Experiment | Verifier |
|---|---|
| off R5 `requires \|s\| <= 4` | ✗ postcondition `ensures Tally(n) == \|Put(s, x)\|` |
| probe `assert \|s\| < 4 ==> Tally(n) == \|Put(s, x)\|;` | ✓ known |

### The run

**R6 · step lemma, then the recursive call at the stepped states,** changes the **context** twice. The
same inputs go through one machine with two parameters. The step lemma gives that the two next
states are related again. The recursive call requires exactly that, and gives every `ensures` for the
rest of the inputs: the claim about the states and the claim about the counts. The lemma is stated
for any related pair, because the states change along the run. Placeholders: `t: seq<int>` the
inputs, `a` and `c` the logs with limits 10 and 100, `Agree(a, c)` the relation.

| Experiment | Verifier |
|---|---|
| off R6 `R3_append(c, x, 10);` | ✗ postcondition `ensures Agree(Add(a, x, 10), Add(c, x, 100))` |
| off R6 `R6_step(a, c, t[0]);` | ✗ precondition `R6_run(t[1..], Add(a, t[0], 10), Add(c, t[0], 100));` |
| off R6 `R6_run(t[1..], Add(a, t[0], 10), Add(c, t[0], 100));` | ✗ postcondition `ensures Log(t, 10, a) == Below(Log(t, 100, c), 10)` · ✗ postcondition `ensures Refused(t, 100) <= Refused(t, 10)` |

## Part 2 · `MoreFramesNeverMissMore`

Statement: on every trace, the run with `k + 1` frames has at most as many misses as the run with `k`
frames, both started at `[]`. A single request that hits in `small` hits in `big`, since `small` is
the front part of `big`. That holds at every request only while the states stay related, so the count
is the second `ensures` of the same run lemma (R6).

**W1 · R6 used at the start states:** a statement about runs from the empty log is the run lemma at
that one pair, and the relation holds there with no step. An induction on `t` stated at `[]` would not
work: after one input the run continues from `Add([], t[0], b)`, and the hypothesis speaks only about
runs from `[]`. Both main lemmas of the exercise have this shape.

| Experiment | Verifier |
|---|---|
| probe `assert Agree([], []);` | ✓ known |
| probe `assert \|t\| > 0 ==> Log(t, 10, []) == Log(t[1..], 10, Add([], t[0], 10));` | ✓ known |
| off W1 `R6_run(t, [], []);` | ✗ postcondition `ensures Log(t, 10, []) == Below(Log(t, 100, []), 10)` |

## Part 3 · `FifoIsNotAStack`

Statement: return a trace `t`, a number of frames `k` and a page `x` such that FIFO ends with `x`
resident with `k` frames and not resident with `k + 1`. So inclusion is a property of LRU, not of
paging in general.

**R7 · one call per input of a concrete run** changes the **context**. The verifier unfolds a recursive
function on a concrete input only a few levels by itself. A lemma for one input, with an empty body,
takes the next state as a parameter and requires that it is right. Each call moves the run one input
further, and the calls chain from `t[0..]` to the end. Leaving out one call may do no harm, since the
verifier bridges a short gap; leaving out the last three of five does. Placeholders:
`t := [5, 6, 7, 8, 9]`, `Batches` the run, `OneBatch` the lemma for one input.

| Experiment | Verifier |
|---|---|
| probe `assert Batches(t, []) == [9];` | ✗ unknown |
| off R7 `OneBatch(t[2..], [5, 6], [7]); OneBatch(t[3..], [7], [7, 8]); OneBatch(t[4..], [7, 8], [9]);` | ✗ postcondition `7 !in Batches(t, [])` · ✗ postcondition `9 in Batches(t, [])` |

## Traps

- **Do not start the induction at `[]`.** `Inclusion(t[1..], k)` inside `Inclusion` is accepted, but it
  is about runs from `[]`, while the rest of this run starts after the first request. The
  postcondition error stays. Generalize over both states (R6).
- **An error in StepRel can point at a line of `Rel` that is right.** Without either of `Rel`'s two
  lines about `big`, there is a postcondition error at the line that ties `small` to `big`. That line
  is right; it needs the others (R5). Without the line about the number of pages this is the only
  error. Without the line about repeated pages another error comes first and does show what is
  missing: a precondition error at the `WithoutFacts` call for `big`, pointing into `NoDup`.
- **`{:induction false}`.** It turns off Dafny's automatic induction, so every induction hypothesis is a
  recursive call you write (R1). Without it, `WithoutFacts` and `WithoutSnoc` verify with only their
  `assert` (R2, R3) and no recursive call; with empty bodies they still fail. `RunRel` without its
  recursive call fails either way.
- **`Without` peels the front, LRU drops the back.** The dropped page is at the end of the list, so
  `StepRel` needs `WithoutSnoc` (R3), and only when `|big| == k + 1`. Outside that case `big[k]` is out
  of range: keep the split inside the `if`.
- **Prove the count with the states.** `RunRel` without the `Misses` line still proves `Inclusion`, but
  `MoreFramesNeverMissMore` then fails.
- **FIFO's failure of inclusion is not yet Belady's anomaly.** On the five-request
  trace of the SKELETON, 2 frames still miss more often than 3 (5 times against 4). The anomaly (more
  misses with more frames) needs a longer trace, such as the one in the GOAL.
- **An `assert` of the final state is not a proof.** `assert FifoRun(t, 2, []) == …;` with the right
  state of your paper run is true and it fails: five requests are too many to unfold (R7).
- **A failed `ensures` is assumed afterwards.** The first error can hide later ones; fix it first.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a list whose function peels the front | `if \|s\| > 0 { L(s[1..], …); … }` with `{:induction false}` | R1 |
| no duplicates after a filter | after the recursive call: `assert s[0] !in s[1..];` | R2 |
| a front-peeling function on `s + [y]` | recursive call at `s[1..]`, then `assert (s + [y])[1..] == s[1..] + [y];` | R3 |
| use a lemma about `u + [y]` on `s` | `assert s == s[..n] + [s[n]];` and the call at `s[..n]`, `s[n]` | R4 |
| a relation that one step does not keep | find a related pair that goes wrong, add the line that rules it out | R5 |
| two runs of one machine | `requires` the relation; step lemma, then the recursive call at `t[1..]` and both stepped states | R6 |
| a count that depends on the states | a second `ensures` of the same run lemma | R6 |
| the result from the start states | one call of the run lemma at `[]`, `[]` | W1 |
| a concrete run | one call per input of a one-step lemma, with the next state written out | R7 |
| the lines of `Rel` | their roles are in Inclusion's SKELETON, the lines themselves in hint H3 at the end of `problem.dfy` | |
| try a checkpoint | copy the file, undo one step, `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
