# E191 · A single contact is a complementarity problem solved by a projection: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** contact as complementarity, and `max` on real
numbers.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal. `Q` is any goal.
- Placeholders are written as Lean binders, such as `(x y : ℝ)`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `a` | the normal velocity before the impulse; `a < 0` means moving into the ground |
| `z` | the contact impulse. The mass is 1, so `z` is also the change of velocity |
| `a + z` | the normal velocity after the impulse, called `w` in the definition of `Comp` |
| `Comp z w` | `0 ≤ z ∧ 0 ≤ w ∧ z * w = 0`: `z` and `w` are nonnegative and at least one of them is 0 |
| `max 0 (-a)` | the larger of `0` and `-a`, which is the point of `[0, ∞)` closest to `-a` (its projection) |

Finding `z` with `Comp z (a + z)` is a *linear complementarity problem* (LCP) with one unknown. Its two cases:

| Before the impulse | `z = max 0 (-a)` | Velocity after, `a + z` |
|---|---|---|
| moving in, `a ≤ 0` | `-a` | `0`: the body stops at the ground |
| moving away, `0 ≤ a` | `0` | `a`: the ground does nothing |

---

## Part 1 · `contact_iff_projection`

Statement: `Comp z (a + z)` holds exactly when `z = max 0 (-a)`. Route: open the definition and split the `↔`
(R1, R2). From left to right, split on which factor is 0 (R3, R4). From right to left, split on the sign of `a`
(R7). In every case the `max` has a known value (R5, R6), and what is left is linear (R8).

### Opening the statement

**R1 · `unfold D`** changes the **goal**: it replaces a defined name by its body. Placeholders: `(x y : ℝ)`, and
`Between` defined by `def Between (x y : ℝ) : Prop := 0 ≤ x ∧ x ≤ y`.

| Before | After `unfold Between` |
|---|---|
| `⊢ Between x y` | `⊢ 0 ≤ x ∧ x ≤ y` |

**R2 · `constructor`** changes the **goal list**: an `↔` becomes one goal per direction. Placeholders:
`(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R3 · `rintro ⟨ha, hb, hc⟩`** changes the **goal and the context**: it introduces the hypothesis of an
implication and splits its `∧` into named parts. `intro h` introduces it in one piece. Placeholders:
`(A B C G : Prop)`.

| Step | Before | After |
|---|---|---|
| `rintro ⟨ha, hb, hc⟩` | `⊢ A ∧ B ∧ C → G` | `ha : A, hb : B, hc : C ⊢ G` |
| `intro h` | `⊢ A → G` | `h : A ⊢ G` |

### Case splits

**R4 · `rcases mul_eq_zero.mp h with h0 | h0`** changes the **goal list**. The lemma is
`mul_eq_zero : a * b = 0 ↔ a = 0 ∨ b = 0`, and `.mp` uses it from left to right. `rcases … with h0 | h0` then
gives one goal per side of the `∨`. Placeholders: `(x y : ℝ) (Q : Prop) (h : x * y = 0)`.

| Before | After |
|---|---|
| `h : x * y = 0 ⊢ Q` | `h0 : x = 0 ⊢ Q`, `h0 : y = 0 ⊢ Q` |

**R7 · `rcases le_total x y with hxy | hxy`** changes the **goal list**. The lemma is
`le_total x y : x ≤ y ∨ y ≤ x`. Use it with `0` for one of the two to split on a sign. Placeholders:
`(x y : ℝ) (Q : Prop)`.

| Before | After |
|---|---|
| `⊢ Q` | `hxy : x ≤ y ⊢ Q`, `hxy : y ≤ x ⊢ Q` |

### Evaluating a `max`

**R5 · `rw [max_eq_left hyx]`** changes the **goal**. The lemma is `y ≤ x → max x y = x`: the left one is the
larger. Placeholders: `(x y : ℝ) (hyx : y ≤ x)`.

| Before | After |
|---|---|
| `⊢ P (max x y)` | `⊢ P x` |

**R6 · `rw [max_eq_right hxy]`** changes the **goal**, or with `at h` the **context**. The lemma is
`x ≤ y → max x y = y`: the right one is the larger. Placeholders: `(x y : ℝ) (hxy : x ≤ y)`.

| Step | Before | After |
|---|---|---|
| `rw [max_eq_right hxy]` | `⊢ P (max x y)` | `⊢ P y` |
| `rw [max_eq_right hxy] at h` | `h : P (max x y) ⊢ Q` | `h : P y ⊢ Q` |

In both, `(by linarith)` can stand in place of the hypothesis: `rw [max_eq_right (by linarith)]` (W1).

### Closing

**R8 · `linarith`** **closes** a goal `s ≤ t`, `s < t` or `s = t` that follows from the hypotheses by adding them
and scaling them by numbers. Placeholders: `(x y : ℝ)`.

| Before | After |
|---|---|
| `h1 : x + y = 0, h2 : 0 ≤ y ⊢ x ≤ 0` | no goals |

### Worked combinations (W1, W2, on other statements)

**W1: evaluate two `max` in one case.** `max 0 x - max 0 (-x) = x` when `hx : x ≤ 0`: R5, then R6 with
`(by linarith)` proving `0 ≤ -x`. `ring` closes the last state. For `0 ≤ x`, swap R5 and R6; R7 gives both cases.

```lean-goal
⊢ max 0 x - max 0 (-x) = x
⊢ 0 - max 0 (-x) = x
⊢ 0 - -x = x
```

**W2: a product that is 0, plus a sign.** From `1 ≤ x` and `x * (x - 3) = 0`, R4 gives two cases. In the first,
`x = 0` contradicts `1 ≤ x`. In the second, `x - 3 = 0` gives the answer. `linarith` closes both:

| Before R4 | After R4 |
|---|---|
| `hx : 1 ≤ x, h : x * (x - 3) = 0 ⊢ x = 3` | `hx : 1 ≤ x, h0 : x = 0 ⊢ x = 3`, `hx : 1 ≤ x, h0 : x - 3 = 0 ⊢ x = 3` |

---

## Traps

- `linarith` does not evaluate `max`: it treats `max 0 (-a)` as an unknown number. Use R5 or R6 first.
- `linarith` does not split a product either: `h : z * (a + z) = 0` is of no use to it before R4.
- If `rw [max_eq_left (by linarith)]` reports "linarith failed", the `max` is probably the other side in this case.
  Try `max_eq_right`.
- `rw [max_eq_right]` without a hypothesis works, but adds the goal `0 ≤ -a`.
- In the second direction, `h` is an equation about `z`. Evaluate the `max` in `h` before `rw [h]`, or the `max`
  is copied to every `z` in the goal.
- `unfold Comp; grind` proves the theorem in one step. Do it by hand first: the two case splits are the point of
  the exercise.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| open a definition | `unfold D` | R1 |
| `A ↔ B` → two implications | `constructor` | R2 |
| `A ∧ B ∧ C → G` → named parts | `rintro ⟨ha, hb, hc⟩` | R3 |
| `x * y = 0` → two cases | `rcases mul_eq_zero.mp h with h0 \| h0` | R4 |
| `max x y` → `x` | `rw [max_eq_left hyx]` | R5 |
| `max x y` → `y` | `rw [max_eq_right hxy]` | R6 |
| split on the sign of `x` | `rcases le_total x 0 with hx \| hx` | R7 |
| linear goal | `linarith` | R8 |
