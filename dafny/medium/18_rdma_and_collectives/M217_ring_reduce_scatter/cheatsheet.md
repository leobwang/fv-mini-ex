# M217 · Ring reduce-scatter: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, sequences and sequences of sequences,
`forall`, recursive functions. **New here:** a spec function defined by recursion on a step count
whose step is a `seq(n, i => …)` comprehension, induction on the step count with
`{:induction false}`, strengthening an induction hypothesis with a second clause, an induction
hypothesis needed at a neighbouring position (not only at the one being proved), and wrap-around
index helpers written with one `if`.

**The domain in one paragraph.** All-reduce leaves on every GPU the sum, over all GPUs, of their
input vectors; it is how data-parallel training averages gradients. NCCL's (the NVIDIA Collective
Communications Library's) ring algorithm splits
each vector into N chunks and runs two phases round a ring of N nodes: reduce-scatter (N - 1
steps; afterwards each node owns the full sum of one chunk) and all-gather (N - 1 more steps that
copy those sums round the ring). In every step each node sends one chunk to its successor and
receives one from its predecessor, so each link carries 1/N of the vector per step. This exercise
is the reduce-scatter phase: in step k node i receives chunk `Back(i, k + 1)` from node
`Back(i, 1)` and adds it into its own copy. A rank's chunk therefore travels forward, collecting
one more addend per hop, and after N - 1 steps node i holds chunk `Fwd(i, 1)` summed over all N
ranks. The transport is InfiniBand RC (Reliable Connected), which is reliable and in order, so the
channel is abstracted away: each hop is delivered within its own step, there is no loss,
duplication or reordering, and the spec has no packets or queues. Each ring link is one queue pair
(QP). The QP state machine (RESET, INIT, RTR = Ready To Receive, RTS = Ready To Send, ERR = error;
SQD and SQE, Send Queue Drained and Send Queue Error, omitted; the seven ModifyQP edges
RESET->INIT, INIT->INIT, INIT->RTR, RTR->RTS, RTS->RTS, any->RESET, any->ERR) is assumed to have
reached RTS on every link and is not modeled.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M217` checks that. To try a step on the
exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: an `ensures` of your helper), pointing at the `if k > 0 {` line | the induction step fails: what the recursive call gives at `k - 1`, plus one unfolding of `RS`, does not give that `ensures` at `k` | the recursive call (R2); if it is there, the hypothesis is too weak: add the clause that says what the updated chunk held before (R3), and make the hypothesis at `k - 1` available at the predecessor `Back(i, 1, N)` too (W1) |
| a postcondition could not be proved on this return path (+ related location: `ReduceScatter`'s `ensures`), pointing at its `{` | nothing about step `N - 1` is known | call your helper at `k = N - 1` (W2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it; for a fact about all earlier steps, an induction (R1) |

---

## Part 1 · `ReduceScatter`

Statement: after the `N - 1` steps of `RS`, node `i`'s chunk `Fwd(i, 1, N)` equals
`WindowSum(data, N, Fwd(i, 1, N), i, N - 1)`, the sum of that chunk over the `N` ranks
`i, Back(i, 1), …, Back(i, N - 1)`, which is every rank once. `RS(data, N, k)` is defined by
recursion on `k`, one `RSStep` per level, and `WindowSum` by recursion on `k`, one rank per level,
starting at rank `i` and going back. `WindowSum` is ghost: specs and lemmas may use it, code may
not. The verifier cannot prove the statement directly: the work is a helper lemma about every step
count `k`, written outside the spec regions.

### The step function

**R1 · a function over steps (recursion on `k`, each step a `seq(n, j => …)`)** changes the
**context**. On a symbolic `k > 0` the verifier unfolds `Brigade(c, k)` one level by itself, to
`Pour(Brigade(c, k - 1), k - 1)`, and it knows every element of the comprehension `Pour` builds.
It does not unfold all `k` levels, so a fact that depends on every earlier step needs an induction.
In the exercise, `RS(data, N, k)` unfolds to `RSStep(RS(data, N, k - 1), N, k - 1)` the same way.
Placeholders: cups `c: seq<int>`, round count `k` with `0 < k < |c|`, `Total(c, k) = c[0] + … + c[k]`.

| Experiment | Verifier |
|---|---|
| probe `assert Brigade(c, k) == Pour(Brigade(c, k - 1), k - 1);` | ✓ known |
| probe `assert Brigade(c, k)[k] == Brigade(c, k - 1)[k] + Brigade(c, k - 1)[k - 1];` | ✓ known |
| probe `assert Brigade(c, k)[k] == c[k] + Total(c, k - 1);` | ✗ unknown |

### Induction on the step count

**R2 · `{:induction false}` plus a recursive call `L(c, k - 1, t);`** changes the **context**.
With `{:induction false}` Dafny assumes nothing about smaller `k` by itself. The call is the
induction hypothesis: `L`'s `ensures` at `k - 1` becomes known. Put it under `if k > 0`; `k == 0`
is the base case, where `Brigade(c, 0)` unfolds to `c` and no hypothesis is needed. Placeholders: a cup `t` that no round
has reached yet (`k < t`).

| Experiment | Verifier |
|---|---|
| off R2 `R2_untouched(c, k - 1, t);` | ✗ postcondition `ensures Brigade(c, k)[t] == c[t]` |

**R3 · a second `ensures` that strengthens the hypothesis** changes the **goal list** (one more
clause to prove at `k`) and, at the recursive call, the **context** (one more clause known at
`k - 1`). "Cup `k` holds `Total(c, k)`" alone is not inductive: round `k - 1` adds cup `k - 1`
into cup `k`, and the hypothesis says nothing about what cup `k` held before. The second clause
says it was still untouched. The same happens in the exercise: step `k - 1` adds into chunk
`Back(i, k)`, and only an "untouched chunks" clause says that chunk still held `data[i][…]`.

| Experiment | Verifier |
|---|---|
| off R3 `ensures forall t :: k < t < \|c\| ==> Brigade(c, k)[t] == c[t]` | ✗ postcondition `ensures Brigade(c, k)[k] == Total(c, k)` |

### Ring indices

**R4 · index helpers with one `if` (`Ahead`, `Behind`)** change the **context**. A non-recursive
function's body is known wherever it is applied. These bodies are linear arithmetic with one case
split, so facts that combine them are known with no step: one hour back and then `k - 1` more is
`k` back, `n - 1` back is one forward, different offsets give different hours. The exercise's
`Fwd` and `Back` are the same kind of helper, and the facts your induction step needs about them
(`Back(Back(i, 1), k - 1)` is `Back(i, k)`; `Back(i, t) != Back(i, k)` for `t != k`;
`Back(i, N - 1)` is `Fwd(i, 1)`) need no asserts. What is not known is a formula that ignores the
wrap-around. Placeholders: a dial of `n` hours, hour `h`, offset `0 < k < n`.

| Experiment | Verifier |
|---|---|
| probe `assert Behind(Behind(h, 1, n), k - 1, n) == Behind(h, k, n);` | ✓ known |
| probe `assert Behind(h, n - 1, n) == Ahead(h, 1, n);` | ✓ known |
| probe `assert forall t :: 0 <= t < n && t != k ==> Behind(h, t, n) != Behind(h, k, n);` | ✓ known |
| probe `assert Behind(h, k, n) == h - k;` | ✗ unknown |

### Worked combinations

**W1 · R2 + R4 on a round table: the hypothesis at a neighbour.** In every round each seat takes
the coins of the seat one place `Behind` it, all seats at once. After `k` rounds seat `h` holds what
seat `Behind(h, k)` started with. Round `k` gives seat `h` what seat `Behind(h, 1)` held after
`k - 1` rounds, so the hypothesis at `k - 1` is needed at that seat, not at `h`. `W1_spin` speaks
about one seat `h`, and its step is the recursive call at `Behind(h, 1, |c|)`. The call on `h`
itself stays in the guide: turning the step off leaves only that call, and the `ensures` fails. So
a one-seat induction that recurses on the same seat does not go through. There are two ways to
reach the neighbour: a recursive call at that seat (as here), or a `forall h` in the `ensures`,
so that one call at `k - 1` gives the hypothesis at every seat. The exercise's helper has the same
need: node `i` reads node `Back(i, 1)`. Its untouched-chunks part is also needed at `i` itself, so
a one-node helper needs two calls (at `i` and at `Back(i, 1, N)`), and a `forall i` helper needs
one.

| Experiment | Verifier |
|---|---|
| off W1 `W1_spin(c, k - 1, Behind(h, 1, \|c\|));` | ✗ postcondition `ensures Spin(c, k)[h] == c[Behind(h, k, \|c\|)]` |

**W2 · R3 at the last round:** the strengthened lemma, called once at `k = |c| - 1`, gives the fact
about the end of the brigade. The second clause is not needed there; it was needed only to make
the induction go through.

| Experiment | Verifier |
|---|---|
| off W2 `R3_strengthen(c, \|c\| - 1);` | ✗ postcondition `ensures Brigade(c, \|c\| - 1)[\|c\| - 1] == Total(c, \|c\| - 1)` |

The exercise combines them: an induction on `k` (R2) whose hypothesis is available at the
predecessor node as well as at node `i` (W1) and has two clauses (R3), with the ring index facts for free (R4), used once at `k = N - 1` (W2).

## Traps

- **The last step alone is not provable.** An empty `ReduceScatter`, or one full of asserts about
  step `N - 1`, fails: `RS` unfolds one level at a time. State the fact for every `k`.
- **Which chunk is "the reduced one".** After `k` steps node `i` has just added into chunk
  `Back(i, k, N)` (for `k = 0`, its own chunk `i`). It holds the window sum over `k + 1` ranks,
  `WindowSum(…, Back(i, k, N), i, k)`. At `k = N - 1` that chunk is `Fwd(i, 1, N)`.
- **"Untouched" means not reached yet, not "every other chunk".** Chunks `Back(i, t)` with
  `1 <= t < k` were updated in earlier steps, and chunk `Back(i, k)` in the last one. The clause
  "every chunk other than `Back(i, k)` is still the input" is false from `k = 2` on, and so is a
  range that includes `t = k`: both fail with a postcondition error on the untouched clause. Count
  only the chunks a later step will reach: step `j` adds into `Back(i, j + 1)`, and the steps
  still to come are `k, …, N - 2`.
- **The hypothesis at node `i` alone is not enough.** Node `i`'s step reads node `Back(i, 1)`, so
  a helper with `i` as a parameter whose only recursive call is on the same `i` fails on the
  reduced-chunk clause. Either give the helper's `ensures` a `forall i` (one call covers every
  node), or call it at both `i` and `Back(i, 1, N)` (W1). A call at `Back(i, 1, N)` alone fails
  too: the untouched-chunks clause is needed at `i`.
- **`{:induction false}` is optional here, but write it.** Without the attribute, Dafny's automatic
  induction on `k` supplies the recursive call by itself, and the helper verifies with an empty
  body. With it, the call is yours (R2) and you see the induction.
- **Indices use `Fwd`/`Back`, never `%` by `N`.** This topic writes ring arithmetic with the
  one-`if` helpers so that every index fact is linear (R4).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows: for an induction, usually a hypothesis that is too weak.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| see how one step unfolds | `assert F(c, k) == Step(F(c, k - 1), k - 1);` (known by itself) | R1 |
| induction on a step count | `lemma {:induction false} L(…, k) … { if k > 0 { L(…, k - 1); } }` | R2 |
| a hypothesis that is not inductive | add an `ensures` that says what the next step reads (here: chunks not reached yet are the input) | R3 |
| positions no step has reached yet | `ensures forall t :: k < t < \|c\| ==> Brigade(c, k)[t] == c[t]` (in the exercise: which chunks `Back(i, t, N)` are these?) | R3 |
| ring index facts | nothing: `Back(Back(i, 1, N), k - 1, N) == Back(i, k, N)` and `Back(i, N - 1, N) == Fwd(i, 1, N)` are known | R4 |
| a step that reads a neighbour | the hypothesis at the neighbour: `ensures forall h :: …` and one call, or a call at `Behind(h, 1, n)` (plus one at `h` if a clause is needed there too) | W1 |
| the final fact | one call of the helper at `k = N - 1` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
