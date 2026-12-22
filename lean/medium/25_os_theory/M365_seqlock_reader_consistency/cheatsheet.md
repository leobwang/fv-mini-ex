# M365 · A seqlock reader never accepts a torn snapshot: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** two threads as one *step relation*, "reachable" as
`Relation.ReflTransGen`, an *inductive invariant* (a property that holds at the start and that every step keeps),
and the *seqlock*.

A seqlock protects data that is read often and written rarely; Linux uses one for the system time. The reader takes
no lock and never delays the writer. It copies the data while they may be changing, and then checks whether the copy
can be trusted. This is *optimistic* reading: a bad copy may be made, but it is not accepted. The check uses
only the counter `seq`, so the proof has to connect `seq` with what the words hold.

## How to read an entry

Each entry is one tactic or one way to use a library name. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`.
- Placeholders are written as Lean binders. `{α : Type} (S : α → α → Prop)` is any type with any step relation on it.
- The guide's own example is a swimmer in a 25 m pool, `Swim`, with fields `side` (0 or 1: which wall), `meters` and
  `laps`. `Leg p q` is one step: `out` (from wall 0 to wall 1) or `back` (from 1 to 0, which completes a lap).
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Relation.ReflTransGen Step (init a) s` | `s` is reached from the start by zero or more steps, of either thread |
| `Step b✝ c✝` | one step leads from state `b✝` to state `c✝`; the `✝` marks names that Lean made up |
| `{ s with wpc := 1, seq := s.seq + 1 }` | the state `s`, except for these two fields |
| `{ seq := b✝.seq + 1, x := b✝.x, … }` | the same, printed with all eight fields |
| `⟨1, a + 1, …⟩` | a state given by its fields in the order of the `structure` |
| `case tail.wEnd` | the goal for the step `wEnd` in the `tail` part of the induction |
| `h✝ : b✝.wpc = 3` | the condition under which that step is possible |
| `↑s.seq / 2` | `s.seq` as an integer, divided by 2 and rounded down |
| `s.seq % 2 = 0` | `s.seq` is even |

---

## Part 1 · `writer_inv`

Statement: `WriterInv a s` holds in every reachable state `s`. `WriterInv` is given. It says what `x` and `y` hold in
each phase of the writer. In phase 0, and only there, `seq` is even, and both words belong to version `seq / 2`.

**R1 · `induction h with | refl => … | tail hr hs ih => …`** changes the **goal list and the context**: a claim about
the end of a run becomes two goals. `refl`: no step was made, so prove the claim for the start. `tail`: after a run
`hr` for which the claim `ih` holds, there is one more step `hs`. Write `_` for a name you do not use.
Placeholders: `{α : Type} (S : α → α → Prop) (Q : α → Prop) (a b : α)`.

| Before | After, `refl` | After, `tail` |
|---|---|---|
| `h : Relation.ReflTransGen S a b ⊢ Q b` | `⊢ Q a` | `hr : Relation.ReflTransGen S a b✝, hs : S b✝ c✝, ih : Q b✝ ⊢ Q c✝` |

**R2 · `cases hs`** changes the **goal list and the context**: one goal per action that the step `hs` can be. The
state after the step is replaced by the one the action builds, and its condition joins the context as `h✝`.
Placeholders: `(P : Swim → Prop) (p q : Swim)`.

| Before | After, `out` | After, `back` |
|---|---|---|
| `hs : Leg p q ⊢ P q` | `h✝ : p.side = 0 ⊢ P { side := 1, meters := p.meters + 25, laps := p.laps }` | `h✝ : p.side = 1 ⊢ P { side := 0, meters := p.meters + 25, laps := p.laps + 1 }` |

**R3 · `grind [D]`** **closes** a goal or fails. It unfolds the definition `D`, uses the whole context, tries the cases of
`→`, `∧` and `↔`, and does linear arithmetic with `/` and `%` by numerals. Several names: `grind [D, E]`. It does not find
the induction, and it unfolds only the names you list. Placeholders: `(p : Swim)`, and `Pool` from W2; the example closes
this goal:

| Before |
|---|
| `h : p.side = 0, ih : Pool p ⊢ Pool { side := 1, meters := p.meters + 25, laps := p.laps }` |

**W2: an invariant of the swimmer.** `Pool p` says: `side ≤ 1`; at wall 0, `meters = 50 * laps`; at wall 1,
`meters = 50 * laps + 25`. For every `p` reached from `fresh`, R1 gives two goals. `grind [Pool, fresh]` closes the
first, and `cases hs <;> grind [Pool]` closes the second.

---

## Part 2 · `ReaderInv` and `reader_inv` (milestones)

Statement: `ReaderInv a s` holds in every reachable state. Here you write the invariant yourself. The claim that you
need in Part 3 is about accepted copies only, and it is not inductive: nothing connects `rx` with a version while the
copy is being made. The SKELETON lists what to add.

**R6 · `have hw := thm hr`** changes the **context**: it adds what the theorem `thm` says about the run `hr`. In the
`tail` case, `hr` is the run to the state before the last step. Placeholders:
`{α : Type} (S : α → α → Prop) (Q : α → Prop) (G : Prop) (a b : α)`.

| Before | After |
|---|---|
| `hr : Relation.ReflTransGen S a b ⊢ G` | `hw : Q b ⊢ G` |

**R5 · `t <;> try u`** changes the **goal list**: `u` runs on every goal that `t` makes, and a goal where `u` fails
stays open. Without `try` you get an error message instead of the goal. Placeholders: `(A B : Prop)`; here `t` is
`constructor`, and `u` closes only the goal `A`:

| Before | After |
|---|---|
| `ha : A ⊢ A ∧ B` | `⊢ B` |

**R4 · `simp only [D] at h ⊢`** changes the **context and the goal**: the name `D` becomes its body, and a field of a
written-out state becomes its value. `at h ⊢` means "in `h` and in the goal"; `at h` changes only `h`. Placeholders:
`(p : Swim) (P : Prop → Prop)`, and `Home p`, defined as `p.side = 0 → p.meters = 50 * p.laps`.

| Before | After |
|---|---|
| `h : Home p ⊢ P (Home { side := 1, meters := p.meters + 25, laps := p.laps })` | `h : p.side = 0 → p.meters = 50 * p.laps ⊢ P (1 = 0 → p.meters + 25 = 50 * p.laps)` |

**W1: an invariant that is too weak, and how to see it.** Does every leg keep `Home`? `cases hs <;> try grind [Home]`
leaves one goal, and its name says which action breaks the claim: `case back`. Unfolding `Home` shows why:

| Left open | After `simp only [Home]`, at `ih` and the goal |
|---|---|
| `ih : Home p, h✝ : p.side = 1 ⊢ Home { side := 0, meters := p.meters + 25, laps := p.laps + 1 }` | `ih : p.side = 0 → p.meters = 50 * p.laps, h✝ : p.side = 1 ⊢ True → p.meters + 25 = 50 * (p.laps + 1)` |

The swimmer is at wall 1, and `ih` speaks only about wall 0. The missing fact is what holds at wall 1. With it,
`Home` becomes `Pool`, and W2 works.

Do the same with your `ReaderInv`: read the name of the open case, then ask what `ih` would have to say.

---

## Part 3 · `accepted_published`

Statement: if a reachable state has `rpc = 4`, there is a number `n` with `2 * n ≤ seq` (version `n` was published),
`rx = a + n` and `ry = a + n`. So the two copies belong to the same version. The entries are R6 and R4 from Part 2,
and two more.

**R7 · `refine ⟨e, ?_, ?_⟩`** changes the **goal list**: you name the number that exists, and prove each part for it.
One `?_` per part of the `∧`. Placeholders: `(A B : ℕ → Prop) (m : ℕ)`; here `e` is `m / 3`.

| Before | After |
|---|---|
| `⊢ ∃ n, A n ∧ B n` | `⊢ A (m / 3)`, `⊢ B (m / 3)` |

**R8 · `omega`** **closes** linear arithmetic over `ℕ` and `ℤ`, with `/` and `%` by numerals. It uses the hypotheses, also
those with `→` and `∧` between arithmetic facts. It does not unfold definitions, so apply R4 to a hypothesis first.
Placeholders: `(m k : ℕ) (z : ℤ)`; the example closes this goal:

| Before |
|---|
| `h : m ≤ k, g : m % 3 = 0 → z = ↑m / 3, e : m % 3 = 0 ⊢ 3 * z ≤ ↑k` |

**W3: from an invariant to a claim with `∃`.** A swimmer at wall 1 has swum a whole number of 25 m legs. `have hi :=`
(R6), `simp only [Pool] at hi` (R4) and `refine ⟨p.meters / 25, ?_, ?_⟩` (R7) lead to two goals for `omega`:

```lean-goal
⊢ p.meters / 25 ≤ p.meters
⊢ p.meters = 25 * (p.meters / 25)
```

---

## Part 4 · `bug_accepts_torn`

Statement: with the buggy reader there is a reachable state with `rpc = 4` and `rx ≠ ry`. You prove this by giving a
run. Finding the order of the steps is the work; do it on paper first.

**R9 · `refine ⟨t, ?_, rfl, ?_⟩`** changes the **goal list**: `t` is the state that exists, and `rfl` proves an equation
that holds by computing. Placeholders: `(A B : Swim → Prop)`; here `t` is `⟨1, 25, 0⟩`.

| Before | After |
|---|---|
| `⊢ ∃ p, A p ∧ p.side = 1 ∧ B p` | `⊢ A { side := 1, meters := 25, laps := 0 }`, `⊢ B { side := 1, meters := 25, laps := 0 }` |

**R10 · `refine .head hs ?_`** changes the **goal**: with a first step `hs : S a b`, the run still to be made starts at `b`.
`.head` is short for `Relation.ReflTransGen.head`. Placeholders: `{α : Type} (S : α → α → Prop) (a b c : α)`.

| Before | After |
|---|---|
| `⊢ Relation.ReflTransGen S a c` | `⊢ Relation.ReflTransGen S b c` |

In a longer run, name the next state: `refine .head (b := t) hs ?_`. Lean checks that the step leads to `t`, and prints
`t` in the goal. Without `(b := t)` it prints the update, and each later update is written around the earlier ones.
Placeholders: `(p : Swim)`; here `t` is `⟨1, 25, 0⟩` and `hs` is `.out rfl` (R11).

| Before | After |
|---|---|
| `⊢ Relation.ReflTransGen Leg fresh p` | `⊢ Relation.ReflTransGen Leg { side := 1, meters := 25, laps := 0 } p` |

**R11 · `.out rfl`** **closes** a goal that is one step. Name the action with a dot in front, then prove its conditions:
`rfl` proves `fresh.side = 0` by computing. An action with two conditions takes two arguments. In R10, write it in
place of `hs`: `refine .head (.out rfl) ?_`. Placeholders: none; the example closes this goal:

| Before |
|---|
| `⊢ Leg fresh { side := 1, meters := 25, laps := 0 }` |

**R12 · `exact .refl`** **closes** a run of zero steps. The two states may look different if they are equal by computing;
the example closes this goal:

| Before |
|---|
| `⊢ Relation.ReflTransGen Leg { side := 0 + 1, meters := 0, laps := 0 } { side := 1, meters := 0, laps := 0 }` |

**R13 · `simp only [ne_eq]`** changes the **goal**: fields of a written-out state become their values, and `a ≠ b` becomes
`¬a = b`. Placeholders: `(z : ℕ)`.

| Before | After |
|---|---|
| `⊢ { side := 0, meters := z + 1, laps := z }.meters ≠ { side := 0, meters := z + 1, laps := z }.laps` | `⊢ ¬z + 1 = z` |

**W4: a run to a chosen state.** The claim: some reachable swimmer has `laps = 1` and `meters ≠ 50 * laps`. On paper: out,
back, out. That ends in `⟨1, 75, 1⟩`. R9 leaves

```lean-goal
⊢ Relation.ReflTransGen Leg fresh { side := 1, meters := 75, laps := 1 }
⊢ { side := 1, meters := 75, laps := 1 }.meters ≠ 50 * { side := 1, meters := 75, laps := 1 }.laps
```

The first needs R10 with R11 three times, then R12. With the states named, `⟨1, 25, 0⟩`, `⟨0, 50, 1⟩` and `⟨1, 75, 1⟩`,
the goal before R12 is a run from `⟨1, 75, 1⟩` to `⟨1, 75, 1⟩`. The second needs R13, then `omega`.

---

## Traps

- Write the last state of a run in full. With `refine ⟨_, ?_, ?_, ?_⟩` Lean reports "don't know how to synthesize
  placeholder for argument `w`".
- In a run without named states, the goal explodes: every update is copied into all eight fields of the next one. In
  `bug_accepts_torn` it has about 25 lines after two steps, 180 after three and 720 after six. It is still the state you
  expect, but do not read it. Use `(b := …)` (R10), and the goal stays a few lines long.
- A wrong action shows up at once: its `rfl` fails with "Application type mismatch". So does a wrong named state. A wrong
  last state shows up only at `exact .refl`, and without named states that error, too, is over 700 lines long.
- `grind [ReaderInv]` without `WriterInv` in the list, or without the fact `hw`, fails in the cases `rX` and `rY`: the
  copy is as good as what `x` and `y` hold at that moment.
- `omega` right after `cases hs` fails, because it does not see through `WriterInv`. In `writer_inv` it also fails in the
  case `wEnd` after `simp only [WriterInv] at ih ⊢`, where a part of the goal reads `True ↔ …`. `grind` closes that case.
- "The last check would succeed" has two halves, `s1` even and `seq = s1`. If your clause about `rx` drops either half, it
  is false, and the case `rX` stays open.
- The theorem does not say that the copy is still current: after the last check the writer may go on at once. It does
  not say either that the reader ever finishes: a busy writer can make it start over again and again.
- `reader_can_accept` is there because a reader that never accepts would satisfy `accepted_published` too.
- `BugStep` is not the Linux reader, although its last check, like the one in Linux, only compares `seq` with `s1`. Linux
  makes sure of the parity at the first look: it waits until `seq` is even. `BugStep` never checks it.
- In the model every step sees the latest value of a variable. Real processors may reorder memory accesses, and a real
  seqlock needs memory barriers to get the order used here.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about every reachable state | `induction hr with \| refl => … \| tail hr hs ih => …` | R1 |
| which action was the step? | `cases hs` | R2 |
| close a case from the invariant | `grind [Inv]` | R3 |
| read what a definition says | `simp only [D] at h`; without `at h`, in the goal | R4 |
| see only the cases that stay open | `cases hs <;> try grind [Inv]` | R5 |
| use an earlier theorem about the run | `have hw := thm hr` | R6 |
| prove `∃ n, …` | `refine ⟨e, ?_, ?_⟩` | R7 |
| close arithmetic | `omega` | R8 |
| prove "some reachable state has …" | `refine ⟨t, ?_, rfl, ?_⟩` | R9 |
| make one step of a run | `refine .head (b := ⟨…⟩) (.action rfl) ?_` | R10, R11 |
| end the run | `exact .refl` | R12 |
| compare two fields of a written-out state | `simp only [ne_eq]`, then `omega` | R13, R8 |
