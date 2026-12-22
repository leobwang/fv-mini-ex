# M307 · A hysteresis thermostat: safety band and eventual entry: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** safety and liveness of a controlled system.

- The *state* is a pair `s = (on, T)`: `s.1` is the heater flag, `s.2` the temperature. A *run* is the sequence of
  states that repeated steps produce from a start state `s0`.
- *Hysteresis* means two thresholds. Between `lo` and `hi` the heater keeps doing what it did before. This saves
  switching only if the gap `hi - lo` is large compared with `h` and `c`: with `lo = 0`, `hi = 1`, `h = c = 5`, a run
  from `(false, 0)` switches at every step.
- The temperature moves a whole step (`h` or `c`) at a time, so it can overshoot a threshold. That is why the band
  is `[lo - c, hi + h]` and not `[lo, hi]`.
- *Safety* is "at every time": `∀ k`. You prove it with an *invariant*, a property that one step preserves.
- *Liveness* is "at some time": `∃ k`. You prove it with a *measure*, a natural number that goes down in every step
  until the target is reached. A natural number cannot go down forever.
- Model assumptions: exact measurements, whole-number temperatures, no outside disturbance. `0 < h` and `0 < c`
  matter for liveness: without them the temperature could stand still.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P (…)` is "the rest of your goal". The step changes only the part inside `P (…)`, wherever it sits in a larger
  goal. `Q : Prop` is a goal that the step leaves alone.
- In the guide, a hypothesis `h` only finishes the example. In the exercise, `h` is a number, the heating per step.
- The examples use a tank: `drain d x` removes `d` litres from level `x` while `x` is above 10, and `level d x k` is
  the level after `k` steps. `next` is one step of a meter with a flag: it counts up, or resets to 0.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `s : Bool × ℤ`, `s.1`, `s.2` | a pair, its first component (heater flag), its second (temperature) |
| `(true, T + h).2` | the second component of a written-out pair, so `T + h`. `omega` reads it as it is |
| `x ∈ Set.Icc a b` | `a ≤ x ∧ x ≤ b` (closed interval) |
| `x ∉ Set.Icc a b` | `¬(x ∈ Set.Icc a b)` |
| `decide (T < hi)` | the `Bool` that is `true` exactly when `T < hi` |
| `(x - a).toNat` | the integer `x - a` as a natural number, and `0` if it is negative (R9) |
| `k.succ` | `k + 1`, as `rw [← f]` can print it |
| `case neg.refine_2`, `case false` | names of goals; you can ignore them |

---

## Part 1 · `stays_in_band`

Statement: if `s0.2` is in the band, then `(run lo hi h c s0 k).2` is in the band, for every `k`. First prove that
one step keeps the band (R3–R8), then repeat it by induction (R1, R2).

### Recursion on time

**R1 · `induction k with | zero => … | succ k ih => …`** changes the **goal list**: one goal for time 0, and one for
time `k + 1` with the claim for time `k` in the context as `ih`. Placeholders: `(P : ℕ → Prop) (k : ℕ)`.

| Before | After |
|---|---|
| `k : ℕ ⊢ P k` | `⊢ P 0`, `ih : P k ⊢ P (k + 1)` |

**R2 · `rw [f]`, `rw [← f]`** for a recursive `f` change the **goal**. At time `k + 1`, `rw [f]` shows the last step
as "one step after time `k`", and `rw [← f]` folds it back. `exact` sees through `f` without this step, at time 0 and
at time `k + 1`, so there `rw` only makes the goal easier to read. Placeholders: `(d x : ℤ) (k : ℕ) (P : ℤ → Prop)`.

| Tactic | Before | After |
|---|---|---|
| `rw [level]` | `⊢ P (level d x (k + 1))` | `⊢ P (drain d (level d x k))` |
| `rw [← level]` | `⊢ P (drain d (level d x k))` | `⊢ P (level d x k.succ)` |

### One step of a state machine

**R3 · `Set.mem_Icc`** changes the **goal**, or the **context** with `at`: membership becomes two inequalities. The
lemma is `x ∈ Set.Icc a b ↔ a ≤ x ∧ x ≤ b`. `rw [Set.mem_Icc] at hx ⊢` does both. Placeholders: `(a b x : ℤ)`.

| Tactic | Before | After |
|---|---|---|
| `rw [Set.mem_Icc]` | `⊢ x ∈ Set.Icc a b` | `⊢ a ≤ x ∧ x ≤ b` |
| `rw [Set.mem_Icc] at hx` | `hx : x ∈ Set.Icc a b ⊢ Q` | `hx : a ≤ x ∧ x ≤ b ⊢ Q` |

**R4 · `obtain ⟨b, x⟩ := s`** changes the **context**: the pair `s` is replaced by its two components, in every
hypothesis and in the goal. Placeholders: `(P : Bool × ℤ → Prop) (s : Bool × ℤ)`.

| Before | After |
|---|---|
| `s : Bool × ℤ ⊢ P s` | `b : Bool, x : ℤ ⊢ P (b, x)` |

**R5 · `cases b`** for `b : Bool` changes the **goal list**: one goal for each value. Placeholders:
`(P : Bool → Prop) (b : Bool)`.

| Before | After |
|---|---|
| `b : Bool ⊢ P b` | `⊢ P false`, `⊢ P true` |

**R6 · `simp [f]`** on a step with a known flag changes the **goal**: it unfolds `f`, picks the test that belongs to
the flag, and turns `decide (…) = true` into the comparison itself. Name every definition in between (`next` is one;
a step that calls a controller needs both names). Placeholders: `(x : ℤ) (P : Bool × ℤ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (next (true, x))` | `⊢ P (if x < 5 then (true, x + 1) else (false, 0))` |

**R7 · `split_ifs with hq`** changes the **goal list and the context**: one goal where the test holds and one where
it fails. Without `with`, the new hypothesis has an unusable name, but `omega` still sees it. Placeholders:
`(q : Prop) [Decidable q] (a b : ℤ) (P : ℤ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (if q then a else b)` | `hq : q ⊢ P a`, `hq : ¬q ⊢ P b` |

**R8 · `omega`** **closes** a goal that follows from the context by linear arithmetic over `ℤ` and `ℕ`: `+`, `-`,
multiplication by numerals, `=`, `<`, `≤`, `∧`, `∨`, `¬`, `→`, components of written-out pairs, and `Int.toNat`.
It does not read `∈ Set.Icc`. Placeholders: `(x u : ℤ)`.

| Before | After |
|---|---|
| `hx : ¬(0 ≤ x ∧ x ≤ u), hx' : 0 ≤ x ⊢ u < (true, x + 1).2` | no goals |

### Worked combination

**W1: one step of `next` keeps the number `≥ 0`.** For the flag `true`, `simp [next]`, then `split_ifs with hq`,
then `omega` twice:

```lean-goal
⊢ 0 ≤ (next (true, x)).2
⊢ 0 ≤ (if x < 5 then (true, x + 1) else (false, 0)).2
⊢ 0 ≤ (true, x + 1).2
⊢ 0 ≤ (false, 0).2
```

For an unknown state `s`, use R4 first and then do both flags in one line:
`cases b <;> simp [next] <;> split_ifs <;> omega`.

---

## Part 2 · `enters_band`

Statement: `∃ k, (run lo hi h c s0 k).2 ∈ Set.Icc (lo - c) (hi + h)`, from any `s0`. If `s0` is outside the band, one
step brings the temperature closer. Repeat from the new state: that is strong induction on the distance (R9–R13). The
step itself is handled with R3–R8 as in Part 1.

**R9 · `Int.toNat`** turns an integer into a natural number, which induction needs. `(x - a).toNat` is how far `x` is
*above* `a`, and `0` when `x ≤ a`; for "below `a`" use `(a - x).toNat`. `omega` knows all of this. Placeholders:
`(x a : ℤ)`.

| Before | After `omega` |
|---|---|
| `hx : x ≤ a ⊢ (x - a).toNat = 0` | no goals |
| `hx : a < x ⊢ (x - 1 - a).toNat < (x - a).toNat` | no goals |

**R10 · `induction hn : m x using Nat.strong_induction_on generalizing x with | _ n ih => …`** changes the
**context**: `n` is the number `m x`, and `ih` gives the claim for *every* `x` whose number is smaller than `n`. The
goal keeps its shape. You choose the expression `m x`. Placeholders: `{α : Type} (m : α → ℕ) (P : α → Prop) (x : α)`.
(Lean renames the bound number to `m_1` below, because `m` is taken.)

| Before | After |
|---|---|
| `x : α ⊢ P x` | `ih : ∀ m_1 < n, ∀ (x : α), m x = m_1 → P x, hn : m x = n ⊢ P x` |

**R11 · `by_cases hq : q`** changes the **goal list and the context**: the same goal twice, once with `q` and once
with `¬q`. Placeholders: `(q Q : Prop)`.

| Before | After |
|---|---|
| `⊢ Q` | `hq : q ⊢ Q`, `hq : ¬q ⊢ Q` |

**R12 · `exact ⟨k, hk⟩`** **closes** `∃ k, P k` with a time `k` and a proof about it.
**`obtain ⟨k, hk⟩ := hnext`** goes the other way and changes the **context**. Placeholders: `(P : ℕ → Prop) (Q : Prop)`.

| Tactic | Before | After |
|---|---|---|
| `exact ⟨k, hk⟩` | `hk : P k ⊢ ∃ k, P k` | no goals |
| `obtain ⟨k, hk⟩ := hnext` | `hnext : ∃ k, P k ⊢ Q` | `hk : P k ⊢ Q` |

**R13 · `have hnext := ih _ ?_ y rfl`** changes the **goal list and the context**. It applies the `ih` of R10 to the
object `y`. `_` is the number of `y`, which Lean works out from `rfl`. `?_` asks you to prove, in a second goal, that
this number is smaller. Placeholders: `(m : α → ℕ) (P : α → Prop) (Q : Prop) (n : ℕ) (y : α)`.

| Before | After |
|---|---|
| `ih : ∀ i < n, ∀ (x : α), m x = i → P x ⊢ Q` | `hnext : P y ⊢ Q`, `⊢ m y < n` |

### Worked combinations (the tank)

**W2: a run from the next state is the same run, one step ahead.** Induction on `k` (R1). Time 0 is `rfl`. At time
`k + 1`, use `rw [level]`, `rw [ih]`, `rw [← level]`; the last one closes the goal:

```lean-goal
⊢ level d (drain d x) (k + 1) = level d x (k + 1 + 1)
⊢ drain d (level d (drain d x) k) = level d x (k + 1 + 1)
⊢ drain d (level d x (k + 1)) = level d x (k + 1 + 1)
```

**W3: the tank gets down to 10.** The measure is how far the level is above 10, `(x - 10).toNat`. The tank has only
one side to come from. A band has two.

| Step | State after it |
|---|---|
| R10 | `ih : ∀ m < n, ∀ (x : ℤ), (x - 10).toNat = m → ∃ k, level d x k ≤ 10 ⊢ ∃ k, level d x k ≤ 10` |
| R11, outside the target | `hb : ¬x ≤ 10 ⊢ ∃ k, level d x k ≤ 10` |
| R13 | `hnext : ∃ k, level d (drain d x) k ≤ 10 ⊢ ∃ k, level d x k ≤ 10`, `⊢ (drain d x - 10).toNat < n` |
| first goal: `obtain ⟨k, hk⟩ := hnext` | `hk : level d (drain d x) k ≤ 10 ⊢ ∃ k, level d x k ≤ 10` |
| W2: `rw [level_shift] at hk` | `hk : level d x (k + 1) ≤ 10 ⊢ ∃ k, level d x k ≤ 10` |
| second goal: `unfold drain` | `⊢ ((if 10 < x then x - d else x) - 10).toNat < n` |

The first goal ends with `exact ⟨k + 1, hk⟩`, the second with `split_ifs` and `omega` (which uses `hn` and `hb`).

---

## Traps

- **The wrong distance.** `omega` failing on the "number went down" goal usually means the measure is wrong, not the
  tactic. The distance to one point, such as `(s0.2 - lo).natAbs`, fails: with `lo = hi = 0`, `c = 1`, `h = 100`, a step
  from `-2` lands on `98`. Measuring only one side of the band fails too.
- **Forgetting `generalizing s0`.** Then `ih` speaks only about `s0` itself, and `ih _ ?_ (step …) rfl` gives
  "Application type mismatch".
- **`obtain ⟨k, hk⟩ := ih _ ?_ y rfl` in one go.** `obtain` does not turn `?_` into a goal. Lean reports "don't know
  how to synthesize placeholder". Use `have` first, then `obtain` (R13, R12).
- `omega` does not look inside `∈ Set.Icc`. Use R3 on the hypothesis as well as on the goal.
- `unfold` followed by `split_ifs` leaves tests such as `decide (T < hi) = true`, which `omega` ignores. `simp` with
  the definitions removes the `decide` (R6).
- The shift fact in Part 2 is not true by `rfl` for a variable `k`. It needs induction (W2).
- Use `obtain` on a state variable `s`, not on `run lo hi h c s0 k`: that forgets where the pair came from, and `ih`
  no longer speaks about it. This is why `one_step` is stated for every `s`.
- `cases on` (R5) is optional. Without it, `simp` leaves `if on = true then … else …` as the test, and `split_ifs`
  splits on the flag as well. The states are longer, and `omega` still closes them.
- Shortcut: `grind [step, heater]` proves the one-step goals in both parts, and `induction k <;> grind [run, step, heater]`
  or `fun_induction run <;> grind [step, heater]` proves all of Part 1. None of them finds the measure in Part 2.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a claim for every time `k` | `induction k with \| zero => … \| succ k ih => …` | R1 |
| time `k + 1` ↔ one step after time `k` | `rw [run]` / `rw [← run]` | R2 |
| interval → inequalities, goal / hypothesis | `rw [Set.mem_Icc]` / `rw [Set.mem_Icc] at hs` | R3 |
| state → components | `obtain ⟨on, T⟩ := s` | R4 |
| heater on / off | `cases on` | R5 |
| evaluate one step | `simp [definitions]` | R6 |
| `if` in the goal | `split_ifs` | R7 |
| linear arithmetic, `toNat` included | `omega` | R8 |
| all of R5–R8 | `cases b <;> simp [names] <;> split_ifs <;> omega` | W1 |
| how far `x` is above `a` / below `a` | `(x - a).toNat` / `(a - x).toNat` | R9 |
| "a number goes down until …" | `induction hn : m x using Nat.strong_induction_on generalizing x with \| _ n ih => …` | R10 |
| already at the target? | `by_cases hb : …` | R11 |
| give a time / take out a time | `exact ⟨k, hk⟩` / `obtain ⟨k, hk⟩ := hnext` | R12 |
| use `ih` on the next state | `have hnext := ih _ ?_ y rfl` | R13 |
| see the state | infoview | |
