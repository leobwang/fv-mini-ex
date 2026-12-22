# M244 · Wait queue never loses a wakeup: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn_…** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes and the update syntax `d.(f := v)`, ghost predicates, lemmas
with `requires`/`ensures`, recursive lemma calls, sequences and sequence literals `[a, b, c]`.
**New here:** a state machine given as `Init`/`Next`/`IsTrace` predicates, an inductive invariant
stronger than the safety property, facts that depend on a program counter (pc), induction along a
run, a `forall` statement that collects a per-index lemma, and a run written out as the witness of
an `exists`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M244` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | a lemma call or `assert` that supplies the missing fact |
| … + Related location: this proposition could not be proved (inside a predicate's body) | the part of the predicate that fails. For an invariant step it is the conjunct some step BROKE, not the conjunct that is missing | ask which step breaks it from which state; add the fact that rules that state out (R1) |
| … one error per conjunct of the invariant, in the trace lemma | the lemma knows nothing about `t[k - 1]` | the recursive call (R2) |
| assertion might not hold (+ related location: the `forall` of a trace predicate) | some link of the written run is not one step | fix the state that is wrong; probe `assert Next(a, b);` link by link (R4) |
| Warning: Could not find a trigger for this quantifier (on a `forall` statement) | the statement has an empty body and concludes nothing; warnings fail the checker | put the lemma call in its body (R3) |

---

## Part 1 · `Inv`

Statement: yours to write. A predicate on one state that holds at `Init`, is kept by every `Next`
step, and gives `Safety`. `Safety` (the waker is never done while the sleeper is asleep) is not kept
by the steps on its own, so `Inv` must say more: which states no run can reach.

**R1 · a fact about the pc** changes the **context**. A safety property often fails to survive one
step only from states that no run reaches. Dafny does not know which states are reachable: it
checks the step from every state that satisfies the hypothesis. A fact about the program counter
(`k.pc == Filled ==> k.water`: "in this phase, this holds") rules out the unreachable states, and
then every step keeps the property. Dafny splits `KNext` into its three steps and checks each one by
itself. When such a fact is missing, the related location is the body of the property a step
BROKE (`Dry`), not the fact that is missing. Placeholders: the kettle `K`, the steps `Fill`,
`Heat`, `Pour`, the safety property `Dry`.

| Experiment | Verifier |
|---|---|
| off R1 `requires k.pc == Filled ==> k.water` | ✗ postcondition `ensures Dry(k')` |
| probe `assert Heat(k, k') ==> k'.hot;` | ✓ known |
| probe `assert k.water;` | ✗ unknown |

The second probe is the point: the step lemma may start from any state, even an Empty kettle with
no water. The R1 fact is needed exactly at `Filled`, the phase before the step that switches the
element on. In the exercise, ask the same question twice: what must already hold when `Schedule`
puts the sleeper to sleep, and when `WakeUp` runs?

## Part 2 · `Safe`

Statement: every state of every trace satisfies `Safety`. Prove it through `Inv`: `Inv` holds at
every index of the trace (a helper lemma, by induction on the index), and `Inv` gives `Safety`.

**R2 · a recursive call on `k - 1`** changes the **context**: it is the induction hypothesis,
`KInv(t[k - 1])`. `KTrace` already links `t[k - 1]` to `t[k]` by `KNext`, so with the hypothesis
Dafny checks the last step by itself (R1's argument). At `k == 0`, `KInit` gives `KInv` with no
step. Dafny does not do this induction on its own: without the call, every conjunct of `KInv`
fails, one error each. Placeholders: `t: seq<K>`, `k: nat`, the invariant `KInv`.

| Experiment | Verifier |
|---|---|
| off R2 `R2_trace(t, k - 1);` | ✗ postcondition `ensures KInv(t[k])` |
| probe `assert KNext(t[k - 1], t[k]);` | ✓ known |

The row is two errors, one for each conjunct of `KInv`. The probe shows the link is already known:
the missing piece is the hypothesis, not the step.

**R3 · `forall k | R(k) { L(k); }`** changes the **context**: `L`'s `ensures` at every `k` with
`R(k)` becomes known. The body is a single lemma call, so the statement needs no `ensures` of its
own. With an empty body it concludes nothing, and Dafny also warns "Could not find a trigger for
this quantifier" on the `forall` line, which fails the checker. Placeholders: `t: seq<K>`, the
per-index lemma `R2_trace`.

| Experiment | Verifier |
|---|---|
| off R3 `R2_trace(t, k);` | ✗ postcondition `ensures forall k :: 0 <= k < \|t\| ==> Dry(t[k])` |

`KInv(t[k])` gives `Dry(t[k])` with no step: Dafny unfolds `KInv` by itself.

### Worked combination

**W1 · R2 + R3** for a count along a run instead of an invariant: after `k` steps the kettle has
boiled at most `k` times. The induction carries the bound from index `k - 1` to `k` (R2), and the
forall statement collects it over every index (R3).

| Experiment | Verifier |
|---|---|
| off W1 `W1_bound(t, k - 1);` | ✗ postcondition `ensures t[k].boils <= k` |
| off W1 `W1_bound(t, k);` | ✗ postcondition `ensures forall k :: 0 <= k < \|t\| ==> t[k].boils <= k` |

The exercise's `Safe` has the same two parts, with the invariant in place of the bound.

## Part 3 · `BugTrace`

Statement: in the buggy order (`TestFirst`, then `PrepareLate`) some trace from `Init` ends in a
lost wakeup. An `exists` over traces: write the trace down.

**R4 · `assert P(t);` at a concrete `t`** changes the **context**: it puts a witness of
`exists t :: P(t) && …` into the proof. Dafny never invents the run itself. With the states written
as datatype literals, it checks each link by itself, since `KNext` is a plain disjunction of steps
with no hidden parameter. A run that skips a step fails, with the related location the `forall` of
`KTrace`. Placeholders: the states `k0`, `k1`, `k2`.

| Experiment | Verifier |
|---|---|
| off R4 `assert KTrace([k0, k1, k2]);` | ✗ postcondition `ensures exists t: seq<K> :: KTrace(t) && t[\|t\| - 1].hot` |
| probe `assert KNext(k1, k2);` | ✓ known |
| probe `assert KTrace([k0, k2]);` | ✗ unknown |

To find a wrong state in a longer run, probe the links one at a time: `assert NextBad(s2, s3);`.

## Traps

- **`Inv := Safety` does not work.** Safety is not inductive: `WakeUp` from "asleep but not on the
  queue" breaks it, and so does one more step from another unreachable state. `Inv` must say why
  no run reaches those states.
- **The related location is the broken conjunct, not the missing one.** Leave out the solution's
  conjunct 2 or 5 and Dafny points at `Inv`'s `Safety` line and `Safety`'s body; leave out
  conjunct 3 and it points at conjunct 5. Read it as "some step breaks this conjunct from a state
  your `Inv` still allows", and find that state.
- **Do not leave `Safety` out of `Inv`.** The other conjuncts do not imply it; the error then moves
  to `Safe`.
- **The trace lemma needs its recursive call.** Dafny does not do this induction by itself: an empty
  body gives one error per conjunct of `Inv`.
- **An empty `forall` statement** gives a trigger warning, and warnings fail the checker.
- **The witness needs the assert.** Writing the states as `var`s is not enough: until
  `IsTraceBad([...])` is asserted, the `exists` has no witness term.
- **Every field of every state.** A state that differs from the step's result in one field (the last
  state with `queued` false) gives "assertion might not hold" at the assert.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a property the steps keep | `ghost predicate Inv(s) { && Safety(s) && (pc fact) && … }` | R1 |
| a fact that holds only in some phases | `&& (s.pc == P ==> fact)` or `&& (s.pc == P \|\| s.pc == Q ==> fact)` | R1 |
| find a missing conjunct | read the related location as "a step broke this"; find the state | R1 |
| the invariant at every index of a run | `lemma L(t, k) requires IsTrace(t) && k < \|t\| ensures Inv(t[k]) { if k > 0 { L(t, k - 1); } }` | R2 |
| a per-index lemma for every index | `forall k \| 0 <= k < \|t\| { L(t, k); }` | R3 |
| a run as the witness of `exists` | states as `var`s, then `assert IsTrace([s0, s1, …]);` | R4 |
| check one link of a run | `assert Next(s1, s2);` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
