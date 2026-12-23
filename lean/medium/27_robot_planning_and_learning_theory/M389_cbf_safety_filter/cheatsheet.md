# M389 · A discrete control barrier function keeps a robot off the wall: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** control barrier functions and safety filters, and
Mathlib's inequality lemmas for natural-number powers of real numbers, division, `min` and absolute value.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- `G` alone is a goal that the step leaves as it was.
- Placeholders are written as Lean binders, such as `(a b : ℝ)`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `h (x k)` | the barrier value of the state after `k` steps; the state is safe when it is `≥ 0` |
| `α` | the rate: one step may use up at most the fraction `α` of the barrier value |
| `(1 - α) * h (x k) ≤ h (x (k + 1))` | the discrete barrier condition for step `k` |
| `d - x` | the distance from position `x` to the wall at `d`; negative means past the wall |
| `dt` | the length of one time step |
| `unom k` | the velocity the planner asks for at step `k` (the *nominal* input); it can be any number |
| `α * (d - x) / dt` | the cap: the largest velocity that satisfies the barrier condition at `x` |
| `filt d α dt x u` | the filter's output at `x` for the request `u`: `min u cap` |
| `run d α dt unom x0 k` | the position after `k` filtered steps from `x0` |
| `min a b` | the smaller of `a` and `b` |
| `\|a\|` | the absolute value of `a` |

---

## Part 1 · `barrier_lower_bound`

Statement: if `α ≤ 1`, every step satisfies the barrier condition, and `0 ≤ h (x 0)`, then for every `k`
`(1 - α) ^ k * h (x 0) ≤ h (x k)` and `0 ≤ h (x k)`. The barrier value may shrink, but only geometrically, so it
never becomes negative.

**R1 · `rw [sub_nonneg]`** changes the **goal**. The lemma is `0 ≤ a - b ↔ b ≤ a`. As a term it changes the
**context**: `sub_nonneg.mpr hab` turns `hab : b ≤ a` into `0 ≤ a - b`, and `sub_nonneg.mp` goes back.
Placeholders: `(a b : ℝ)`.

| Step | Before | After |
|---|---|---|
| `rw [sub_nonneg]` | `⊢ 0 ≤ a - b` | `⊢ b ≤ a` |
| `have h := sub_nonneg.mpr hab` | `⊢ G` | `h : 0 ≤ a - b ⊢ G` |

**R2 · `induction k with`** changes the **goal list and the context**: one goal for `0`, and one for `k + 1` with
the induction hypothesis `ih`. Write the cases as `| zero => …` and `| succ k ih => …`, with the
tactics after each `=>` (the guide's entry writes `=> ?_` only to show both goals). Placeholders:
`(Q : ℕ → Prop) (k : ℕ)`.

| Before | After |
|---|---|
| `k : ℕ ⊢ Q k` | `⊢ Q 0`, `k : ℕ, ih : Q k ⊢ Q (k + 1)` |

**R3 · `rw [pow_zero]`, then `rw [one_mul]`** changes the **goal**: a zeroth power is `1`, and the `1` disappears.
If the goal is then `a ≤ a`, `rw` closes it. Placeholders: `(r a : ℝ)`.

| Before | After `rw [pow_zero]` | After `rw [one_mul]` |
|---|---|---|
| `⊢ P (r ^ 0 * a)` | `⊢ P (1 * a)` | `⊢ P a` |

**R4 · `calc`** changes the **goal list**: one goal per link. Write `calc a ≤ b := proof`, then
`_ ≤ c := proof` on the next line, where `_` is the previous right side. A link may also be `a = b`. A proof
written `?_` (under `refine calc …`) is left as a goal. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ a ≤ c` | `⊢ a ≤ b`, `⊢ b ≤ c` |

**R5 · `rw [pow_succ]`** changes the **goal**. The lemma is `r ^ (n + 1) = r ^ n * r`: the new factor is on the
right. Placeholders: `(r : ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (r ^ (n + 1))` | `⊢ P (r ^ n * r)` |

**R6 · `ring`** **closes** an equation that holds in every commutative ring, such as
`p * r * a = r * (p * a)`. It does not use hypotheses.

**R7 · `refine mul_le_mul_of_nonneg_left ?_ hc`** changes the **goal**: it cancels the common left factor `c`. As a
term, `mul_le_mul_of_nonneg_left h hc` proves `c * a ≤ c * b` from `h : a ≤ b`. Placeholders:
`(a b c : ℝ) (hc : 0 ≤ c)`.

| Before | After |
|---|---|
| `⊢ c * a ≤ c * b` | `⊢ a ≤ b` |

**R8 · `have h := pow_nonneg hr n`** changes the **context**: a power of a nonnegative number is nonnegative.
Placeholders: `(r : ℝ) (hr : 0 ≤ r) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : 0 ≤ r ^ n ⊢ G` |

**R9 · `refine mul_nonneg ?_ ?_`** changes the **goal list**: one goal per factor. As a term, `mul_nonneg ha hb`
proves `0 ≤ a * b`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ 0 ≤ a * b` | `⊢ 0 ≤ a`, `⊢ 0 ≤ b` |

**R10 · `refine h1.trans ?_`** changes the **goal**: it uses `h1 : a ≤ b` and leaves the rest. As a term,
`h1.trans h2` proves `a ≤ c` from `h2 : b ≤ c`. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ a ≤ c` | `⊢ b ≤ c` |

### Worked combination

**W1** in the guide proves `a ^ n ≤ 1` for `0 ≤ a ≤ 1`: induction (R2), then in the successor case a `calc` whose
first link regroups the power (R5, R6) and whose second link multiplies `ih` by `a` (R7).

---

## Part 2 · `filter_keeps_barrier`

Statement: if `0 < dt`, then for every position `x` and every request `u`, moving with the filter's output for one
step satisfies the barrier condition for `h x = d - x`. The new position is `x + filt d α dt x u * dt`.

**R11 · `have h := min_le_right a b`** changes the **context**. When you state the type yourself, the proof is
`min_le_right _ _`; Lean accepts it for `filt … ≤ …` too, because `filt` is a `min` by definition.
Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : min a b ≤ b ⊢ G` |

**R12 · `rw [le_div_iff₀ hc]`** changes the **goal**, or the **context** with `at h`. The lemma is
`0 < c → (a ≤ b / c ↔ a * c ≤ b)`: it clears a positive denominator. Placeholders: `(a b c : ℝ) (hc : 0 < c)`.

| Step | Before | After |
|---|---|---|
| `rw [le_div_iff₀ hc]` | `⊢ a ≤ b / c` | `⊢ a * c ≤ b` |
| `rw [le_div_iff₀ hc] at h` | `h : a ≤ b / c ⊢ G` | `h : a * c ≤ b ⊢ G` |

**R13 · `linarith`** **closes** an inequality that follows from the context by adding hypotheses and scaling them
by numbers. It multiplies out first and then treats a product such as `v * t` as one unknown. So it proves
`(2 - r) * y ≤ 2 * y - v * t` from `h : v * t ≤ r * y`.

### Worked combination

**W2: a capped rate times the time step**, by R11, R12 (at `h`) and R13:

| After R11 | After R12 |
|---|---|
| `h : min q (c / t) ≤ c / t ⊢ y + min q (c / t) * t ≤ y + c` | `h : min q (c / t) * t ≤ c ⊢ y + min q (c / t) * t ≤ y + c` |

---

## Part 3 · `filtered_run_safe`

Statement: if `α ≤ 1`, `0 < dt` and `x0 ≤ d`, then `run d α dt unom x0 k ≤ d` for every `k`, whatever velocities
`unom` the planner asks for. Part 2 gives the barrier condition for every step, and Part 1 turns it into safety.
Also uses R1.

**R14 · `rw [f]`** changes the **goal**: for a recursive `f`, it replaces `f (k + 1)` by the body of its second
equation. Placeholders: `(k : ℕ)`, with `grow` defined by `grow 0 = 1` and `grow (k + 1) = grow k + 3`.

| Before | After |
|---|---|
| `⊢ P (grow (k + 1))` | `⊢ P (grow k + 3)` |

**R15 · `have h := gen (fun z => c - z)`** changes the **context**: it uses a general fact with a function you
choose. Here `gen : ∀ f : ℝ → ℝ, f a ≤ f b`. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : c - a ≤ c - b ⊢ G` |

A theorem's explicit arguments go in the order of its statement. For `barrier_lower_bound` that is `h`, `x`, `hα`,
`hstep`, `h0`, `k`. The result is an `∧`; `.1` and `.2` are its halves.

`filter_keeps_barrier` takes `hdt`, `x`, `u`. With `exact filter_keeps_barrier hdt _ _`, Lean reads `x` and `u` off
the goal. Doing `rw [run]` first makes the goal look like that statement. `exact` also works without it, because
`run … (k + 1)` equals its body by definition.

---

## Part 4 · `filter_least_change`

Statement: a request `u` under the cap passes unchanged; and for every velocity `v` that satisfies the barrier
condition at `x`, the filter's output is at least as close to `u` as `v` is. By Part 2 the output is itself such a
velocity, so no allowed velocity is closer to `u`. Also uses R12 and R13.

**R16 · `unfold f`** changes the **goal**: a defined name becomes its body. Placeholders: `(a b : ℝ)`, with
`lower a b` defined as `a - 2 * b`.

| Before | After |
|---|---|
| `⊢ P (lower a b)` | `⊢ P (a - 2 * b)` |

**R17 · `rw [min_eq_left hab]`, `rw [min_eq_right hba]`** change the **goal**: a `min` becomes its smaller
argument. Placeholders: `(a b : ℝ)`, with `hab : a ≤ b` for the first and `hba : b ≤ a` for the second.

| Step | Before | After |
|---|---|---|
| `rw [min_eq_left hab]` | `⊢ P (min a b)` | `⊢ P a` |
| `rw [min_eq_right hba]` | `⊢ P (min a b)` | `⊢ P b` |

**R18 · `rcases le_total a b with h | h`** changes the **goal list and the context**: two goals, one for each order
of `a` and `b`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : a ≤ b ⊢ G`, `h : b ≤ a ⊢ G` |

**R19 · `rw [sub_self]`, then `rw [abs_zero]`** changes the **goal**: the absolute value of `a - a` is `0`. Then
`exact abs_nonneg _` closes `0 ≤ |x|`. Placeholders: `(a x : ℝ)`.

| Before | After `rw [sub_self]` | After `rw [abs_zero]` |
|---|---|---|
| `⊢ \|a - a\| ≤ \|x\|` | `⊢ \|0\| ≤ \|x\|` | `⊢ 0 ≤ \|x\|` |

**R20 · `rw [abs_of_nonpos ha]`** changes the **goal**. The lemma is `a ≤ 0 → |a| = -a`. When `a ≤ 0` follows from
the context, write `rw [abs_of_nonpos (by linarith)]`. Placeholders: `(a : ℝ) (ha : a ≤ 0)`.

| Before | After |
|---|---|
| `⊢ P \|a\|` | `⊢ P (-a)` |

### Worked combinations

**W3** in the guide proves `|min a 0| ≤ |a|` by cases, with R18, R17 and R19.

**W4: two absolute values with known signs**, by R20 twice, then R13 (here `b ≤ a` and `a ≤ 3`):

```lean-goal
⊢ |a - 3| ≤ |b - 3|
⊢ -(a - 3) ≤ |b - 3|
⊢ -(a - 3) ≤ -(b - 3)
```

---

## Traps

- `linarith` does not multiply a hypothesis by a variable. With `hcap : … ≤ … / dt` in the context it fails; clear
  the denominator first (R12).
- `linarith` cannot multiply `ih` by `1 - α` either. That is the middle link of the `calc` (R7).
- `rw [run]` turns `run … (k + 1)` into its body. It cannot open `run … k`: Lean does not know whether the variable
  `k` is `0` or a successor.
- In Part 3, prove `hstep` before you introduce the final `k`: `barrier_lower_bound` needs it for every step.
- `α ≤ 1` is needed. With `α = 2`, the cap lets the robot at distance 1 move by 2, past the wall.
- The usual definition also asks for `0 ≤ α`. The proofs here do not need it, so the statements leave it out.
- `min_eq_left` needs `a ≤ b`, `min_eq_right` needs `b ≤ a`. After R18 each case has exactly one of them.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `b ≤ a` ↔ `0 ≤ a - b` | `sub_nonneg.mpr h` / `sub_nonneg.mp h` | R1 |
| a claim for every `k` | `induction k with` | R2 |
| `r ^ 0 * a` → `a` | `rw [pow_zero, one_mul]` | R3 |
| chain inequalities | `calc a ≤ b := …` then `_ ≤ c := …` | R4 |
| regroup `r ^ (n + 1) * a` | `rw [pow_succ]; ring` | R5, R6 |
| multiply `h : a ≤ b` by `c ≥ 0` | `mul_le_mul_of_nonneg_left h hc` | R7 |
| `0 ≤ r ^ n * a` | `mul_nonneg (pow_nonneg hr n) ha` | R8, R9 |
| join two inequalities | `h1.trans h2` | R10 |
| the filter is under the cap | `min_le_right _ _` | R11 |
| clear a positive denominator | `rw [le_div_iff₀ hdt]` (`at hcap`) | R12 |
| linear finish | `linarith` | R13 |
| one step of a recursive function | `rw [run]` | R14 |
| the barrier condition for one filtered step | `filter_keeps_barrier hdt _ _` | Part 2 |
| choose the barrier function | `barrier_lower_bound (fun x => d - x) …` | R15 |
| open the filter | `unfold filt` | R16 |
| evaluate a `min` | `rw [min_eq_left h]` / `rw [min_eq_right h]` | R17 |
| two cases by order | `rcases le_total a b with h \| h` | R18 |
| `\|a - a\| ≤ \|x\|` | `rw [sub_self, abs_zero]; exact abs_nonneg _` | R19 |
| absolute value of a number `≤ 0` | `rw [abs_of_nonpos (by linarith)]` | R20 |
