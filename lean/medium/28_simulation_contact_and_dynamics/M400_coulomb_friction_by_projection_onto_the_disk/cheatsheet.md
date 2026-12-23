# M400 · Coulomb friction as projection onto the friction disk: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** vectors in the plane as
`EuclideanSpace ℝ (Fin 2)`, the length `‖a‖` of a scaled vector, equations between vectors
(`match_scalars`), and the reverse triangle inequality.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop` or `P : E → Prop`). The step changes only the part inside
  `P (…)`.
- `G` is any goal: the step changes a hypothesis and leaves the goal alone.
- Placeholders are written as Lean binders. `E` with `[NormedAddCommGroup E] [NormedSpace ℝ E]` is any real
  vector space with a length. `V2` qualifies.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

To start a proof, replace the final `sorry` by `by` and write the tactics on the lines below it.

## Reading the goals

| You see | It means |
|---|---|
| `V2` | short for `EuclideanSpace ℝ (Fin 2)`: vectors in the plane, with the usual length |
| `‖v‖` | the length of the vector `v`; for a velocity, the speed |
| `‖r‖` with `r : ℝ` | the absolute value of the number `r` |
| `r • v` | the number `r` times the vector `v` |
| `m • v` | the momentum of the body; `-(m • v)` is the impulse that stops it |
| `c` | the largest impulse friction can apply, the radius of the friction disk |
| `(c / ‖v‖) • v` | a vector in the direction of `v`, of length `c` |
| `fric m c v` | the friction impulse |
| `post m c v` | the velocity after friction has acted: `v + (1 / m) • fric m c v` |

**Sticking** means `m * ‖v‖ ≤ c`: friction is strong enough to stop the body. Otherwise the body is **sliding**.

**Why "projection".** `m * ‖v + (1 / m) • g‖` is the distance from `g` to the stopping impulse `-(m • v)`. So
the third theorem says that `fric m c v` is the point of the disk nearest to `-(m • v)`: its projection onto the
disk. With `g = 0` it says that friction never speeds the body up.

**What the model leaves out.** `c` is a given number. In a simulator it is `μ` (the friction coefficient) times
the normal impulse of the contact, which another part of the solver computes. Textbooks state the sliding law
with the final velocity: the impulse is `-(c / ‖post m c v‖) • post m c v`. That agrees with this definition,
because a sliding body keeps its direction, but the exercise does not prove it.

---

## Part 1 · `speed_pos` (milestone) and `fric_norm_le`

`speed_pos`: a sliding body moves, that is, `0 < ‖v‖`. Its statement is given and its proof is yours: R7, R20, R8
and R10. All three theorems use it. In a sliding branch, where `h : ¬m * ‖v‖ ≤ c`, write
`have hv := speed_pos hm hc h`.

`fric_norm_le`: the friction impulse has length at most `c`. Split the `if`, then compute one length per branch.
The sliding branch divides by `‖v‖`, so there you need `speed_pos`.

### Definitions with an `if`

**R1 · `unfold f`** changes the **goal**: it replaces the name `f` by its body. `unfold f g` does two names.
Placeholders: `(x y : ℝ)`, and `f` defined by `def f (x y : ℝ) : ℝ := if x ≤ y then x else y / 2`.

| Before | After |
|---|---|
| `⊢ P (f x y)` | `⊢ P (if x ≤ y then x else y / 2)` |

**R2 · `split_ifs with h`** changes the **goal list**: one goal per branch, each with its condition `h` in the
context. Placeholders: `(A : Prop) (a b : E)`.

| Before | After |
|---|---|
| `⊢ P (if A then a else b)` | `h : A ⊢ P a`, `h : ¬A ⊢ P b` |

### Lengths of scaled vectors

**R3 · `rw [norm_neg]`** changes the **goal**. The lemma is `‖-a‖ = ‖a‖`. Placeholders: `(a : E)`.

| Before | After |
|---|---|
| `⊢ P ‖-a‖` | `⊢ P ‖a‖` |

**R4 · `rw [norm_smul]`** changes the **goal**. The lemma is `‖r • a‖ = ‖r‖ * ‖a‖`: `•` (number times vector)
becomes `*` (number times number). Placeholders: `(r : ℝ) (a : E)`.

| Before | After |
|---|---|
| `⊢ P ‖r • a‖` | `⊢ P (‖r‖ * ‖a‖)` |

**R5 · `rw [Real.norm_of_nonneg hr]`** changes the **goal**. The lemma is `0 ≤ r → ‖r‖ = r`. Instead of `hr` you
can write a proof on the spot, `(by positivity)` or `(by linarith)`. Placeholders: `(r : ℝ) (hr : 0 ≤ r)`.

| Before | After |
|---|---|
| `⊢ P ‖r‖` | `⊢ P r` |

### Signs and division

**R6 · `positivity`** **closes** `0 ≤ X`, `0 < X` and `X ≠ 0`. It reads `X` factor by factor. It knows
`0 ≤ ‖a‖`, but for `0 < ‖a‖` it needs that fact in the context. Placeholders: `(r : ℝ) (a : E)`.

| Before | After |
|---|---|
| `hr : 0 ≤ r ⊢ 0 ≤ r / ‖a‖` | no goals |
| `hr : 0 < r, ha : 0 < ‖a‖ ⊢ 0 < r * ‖a‖` | no goals |

**R7 · `have h' := not_le.mp h`** changes the **context**. The lemma is `¬x ≤ y ↔ y < x`, and `.mp` uses it left
to right. Placeholders: `(x y : ℝ)`.

| Before | After |
|---|---|
| `h : ¬x ≤ y ⊢ G` | `h : ¬x ≤ y, h' : y < x ⊢ G` |

**R8 · `have hy := pos_of_mul_pos_right h hx`** changes the **context**. The lemma is
`0 < x * y → 0 ≤ x → 0 < y`. Placeholders: `(x y : ℝ)`.

| Before | After |
|---|---|
| `h : 0 < x * y, hx : 0 ≤ x ⊢ G` | `hy : 0 < y ⊢ G` |

**R9 · `rw [div_mul_cancel₀ x hy]`** changes the **goal**. The lemma is `y ≠ 0 → x / y * y = x`. Placeholders:
`(x y : ℝ) (hy : y ≠ 0)`.

| Before | After |
|---|---|
| `⊢ P (x / y * y)` | `⊢ P x` |

**R10 · `hx.le`, `hx.ne'`** are proofs you can pass to a lemma: from `hx : 0 < x`, `hx.le` proves `0 ≤ x` and
`hx.ne'` proves `x ≠ 0`. Here they are added to the **context**. Placeholders: `(x : ℝ)`.

| Before | After `have h1 := hx.le` | After `have h2 := hx.ne'` |
|---|---|---|
| `hx : 0 < x ⊢ G` | `h1 : 0 ≤ x ⊢ G` | `h2 : x ≠ 0 ⊢ G` |

**W1: an `if` between two vectors.** `stretch r a` is `r • a` if `1 ≤ r`, and `-a` otherwise. The vector `a` has
length 2: `ha : ‖a‖ = 2`. To prove `2 ≤ ‖stretch r a‖`, use R1 and R2. The first branch, with `h : 1 ≤ r`, then
goes through R4, R5 and `rw [ha]`:

```lean-goal
⊢ 2 ≤ ‖r • a‖
⊢ 2 ≤ ‖r‖ * ‖a‖
⊢ 2 ≤ r * ‖a‖
⊢ 2 ≤ r * 2
```

`linarith` (R20) closes the last goal from `h`. In the second branch the goal is `2 ≤ ‖-a‖`. R3 and `rw [ha]` turn
it into `2 ≤ 2`, which `rw` closes itself.

---

## Part 2 · `post_eq_zero_iff`

Statement: the velocity afterwards is 0 exactly when `m * ‖v‖ ≤ c`. In both branches `post m c v` is a number
times `v`. State the sliding case as a lemma of your own, with the hypotheses `0 < m`, `0 ≤ c` and
`¬ m * ‖v‖ ≤ c`: Part 3 uses it too.

**R11 · `constructor`** changes the **goal list**: `↔` becomes its two directions. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

### Equations between vectors

**R12 · `rw [if_pos hA]`, `rw [if_neg hA]`** changes the **goal**: when the condition is already decided in the
context, the `if` becomes that branch. Placeholders: `(A : Prop) (a b : E)`.

| Before | After |
|---|---|
| `hA : A ⊢ P (if A then a else b)` | `hA : A ⊢ P a` |
| `hA : ¬A ⊢ P (if A then a else b)` | `hA : ¬A ⊢ P b` |

**R13 · `match_scalars`** changes the **goal list**: an equation between sums of scaled vectors becomes one
equation of numbers for each vector, comparing its coefficients. It leaves factors `* 1`, which `field_simp`,
`ring` and `linarith` remove. Placeholders: `(r s t : ℝ) (a : E)`.

| Before | After |
|---|---|
| `⊢ r • a + s • a = t • a` | `⊢ r * 1 + s * 1 = t * 1` |

**R14 · `field_simp`** changes the **goal**: it multiplies an equation out to remove the `/` signs. It removes a
denominator only if it can prove that the denominator is not 0; `0 < x` in the context is enough. Other
denominators stay, merged into one quotient, as in the second row. If you see that, add the missing fact before
`field_simp`. Placeholders: `(x y z w : ℝ)`.

| Before | After |
|---|---|
| `hx : 0 < x ⊢ y / x = z` | `hx : 0 < x ⊢ y = x * z` |
| `⊢ y / x / z = w` | `⊢ y / (x * z) = w` |

### Reaching a contradiction

**R15 · `by_contra h`** changes the **goal and the context**: you assume the opposite of the goal and must prove
`False`. Placeholders: `(x y : ℝ)`.

| Before | After |
|---|---|
| `⊢ x ≤ y` | `h : ¬x ≤ y ⊢ False` |

**R16 · `rw [smul_eq_zero] at h`** changes the **context**. The lemma is `r • a = 0 ↔ r = 0 ∨ a = 0`.
Placeholders: `(r : ℝ) (a : E)`.

| Before | After |
|---|---|
| `h : r • a = 0 ⊢ G` | `h : r = 0 ∨ a = 0 ⊢ G` |

**R17 · `rcases h with ha | hb`** changes the **goal list**: one goal per case. Placeholders: `(A B G : Prop)`.

| Before | After |
|---|---|
| `h : A ∨ B ⊢ G` | `ha : A ⊢ G`, `hb : B ⊢ G` |

**R18 · `have h' := norm_pos_iff.mp h`** changes the **context**. The lemma is `0 < ‖a‖ ↔ a ≠ 0`. `a ≠ 0` is the
function `a = 0 → False`, so with `h : a ≠ 0` and `h0 : a = 0`, `exact h h0` closes the goal `False`.
Placeholders: `(a : E)`.

| Before | After |
|---|---|
| `h : 0 < ‖a‖ ⊢ G` | `h' : a ≠ 0 ⊢ G` |
| `h : a ≠ 0, h0 : a = 0 ⊢ False` | no goals |

**R19 · `rw [div_lt_one hy]`** changes the **goal**. The lemma is `0 < y → (x / y < 1 ↔ x < y)`. As a term,
`(div_lt_one hy).mpr h` turns `h : x < y` into a proof of `x / y < 1`. Placeholders: `(x y : ℝ) (hy : 0 < y)`.

| Before | After |
|---|---|
| `⊢ x / y < 1` | `⊢ x < y` |

**R20 · `linarith`** **closes** a goal that is a linear combination of hypotheses: it adds them and multiplies
them by numbers. It also closes `False` when the hypotheses contradict each other. A length `‖a‖` or a quotient
`c / x` is one unknown number to it. Placeholders: `(A B C L x : ℝ)`, where each may stand for a long expression.

| Before | After |
|---|---|
| `h1 : A = B - L, h2 : B - L ≤ C ⊢ A ≤ C` | no goals |
| `h : x < 1, h0 : 1 - x = 0 ⊢ False` | no goals |

**W2: an equation with two vectors.** For `a + (1 / r) • (b - r • a) = (3 / r) • b - (2 / r) • b` with `0 < r`,
`match_scalars` (R13) gives one goal for the coefficients of `a` and one for those of `b`:

```lean-goal
⊢ 1 + 1 / r * -(r * 1) = 0
⊢ 1 / r * 1 = 3 / r * 1 - 2 / r * 1
```

Each closes by `field_simp` (R14), then `ring`.

---

## Part 3 · `post_norm_le`

Statement: every impulse `g` in the disk leaves at least the speed that friction leaves. If the body sticks,
that speed is 0. If it slides, compare how much speed each impulse removes.

**R21 · `by_cases h : A`** changes the **goal list**: the same goal twice, once with `h : A` and once with
`h : ¬A`. Placeholders: `(A G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : A ⊢ G`, `h : ¬A ⊢ G` |

**R22 · `rw [norm_zero]`, then `exact norm_nonneg a`** changes the **goal**, then closes it. The lemmas are
`‖0‖ = 0` and `0 ≤ ‖a‖`. Placeholders: `(a : E)`.

| Before | After `rw [norm_zero]` | After `exact norm_nonneg a` |
|---|---|---|
| `⊢ ‖0‖ ≤ ‖a‖` | `⊢ 0 ≤ ‖a‖` | no goals |

**R23 · `gcongr`** changes the **goal**: when both sides have the same shape, it leaves only the parts that
differ. It proves `0 ≤ r` itself, by `positivity`. If `x ≤ y` is a hypothesis, `gcongr` uses it and closes the
goal. Placeholders: `(r x y : ℝ) (hr : 0 < r)`.

| Before | After |
|---|---|
| `⊢ r * x ≤ r * y` | `⊢ x ≤ y` |

**R24 · `have h := norm_sub_le_norm_add a b`** changes the **context**. The lemma is the reverse triangle
inequality: adding `b` shortens `a` by at most `‖b‖`. Placeholders: `(a b : E)`.

| Before | After |
|---|---|
| `⊢ G` | `h : ‖a‖ - ‖b‖ ≤ ‖a + b‖ ⊢ G` |

**W3: a bird in the wind.** The bird flies with velocity `a` at speed 5, and the wind `b` has speed at most 2. To
prove `3 ≤ ‖a + b‖`, add R24 for `a` and `b`; `linarith` (R20) combines it with `‖a‖ = 5` and `‖b‖ ≤ 2`.

---

## Traps

- `¬ m * ‖v‖ ≤ c` alone does not give `0 < ‖v‖`. You also need `0 ≤ c`: for `c < 0` a body at rest satisfies it.
- In Lean `c / 0 = 0`, so nothing stops you from writing `c / ‖v‖` with `v = 0`. You need `‖v‖ ≠ 0` only when
  you cancel it (R9).
- Because `c / 0 = 0`, two ways to write one number can differ at 0: `(x - y) / x = 1 - y / x` is false for `x = 0`.
  So give your own lemma the hypotheses `0 < m` and `0 ≤ c` too, not only `¬ m * ‖v‖ ≤ c`.
- `linarith` does not know that `c / (m * ‖v‖) < 1` follows from `c < m * ‖v‖`: the quotient is an unknown to
  it. Prove that fact first (R19).
- `rw [norm_smul]` leaves `‖m‖`, not `m`, because the lemma allows negative numbers. Remove the bars with R5.
- `ring` does not prove equations between vectors. Use `match_scalars` first (R13).
- `gcongr` needs the same shape on both sides. `1 / m * ‖g‖ ≤ 1 / m * c` works; with `c / m` on the right the two
  shapes differ.
- Mathlib also has `norm_sub_norm_le`, with `‖a - b‖` on the right side. Here the vectors are added, so use R24.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| definition → body | `unfold f` | R1 |
| one goal per `if` branch | `split_ifs with h` | R2 |
| the branch is already known | `rw [if_pos h]` or `rw [if_neg h]` | R12 |
| length of `-a` | `rw [norm_neg]` | R3 |
| length of `r • a` | `rw [norm_smul, Real.norm_of_nonneg hr]` | R4, R5 |
| sign of a product or quotient | `positivity` | R6 |
| `¬x ≤ y` → `y < x` | `not_le.mp h` | R7 |
| `0 < x * y` → `0 < y` | `pos_of_mul_pos_right h hx` | R8 |
| `x / y * y` → `x` | `rw [div_mul_cancel₀ x hy]` | R9 |
| `0 < x` → `0 ≤ x`, `x ≠ 0` | `hx.le`, `hx.ne'` | R10 |
| prove `A ↔ B` | `constructor` | R11 |
| vector equation → number equations | `match_scalars` | R13 |
| an equation with `/` | `field_simp`, then `ring`; needs `0 < x` for each denominator `x` | R14 |
| assume the opposite | `by_contra h` | R15 |
| `r • a = 0` → which factor is 0 | `rw [smul_eq_zero] at h`, then `rcases h with ha \| hb` | R16, R17 |
| `0 < ‖a‖` → `a ≠ 0` | `norm_pos_iff.mp h` | R18 |
| `x / y < 1` | `(div_lt_one hy).mpr h` | R19 |
| combine equations and inequalities | `linarith` | R20 |
| split on a condition | `by_cases h : A` | R21 |
| length of the zero vector; a length is ≥ 0 | `rw [norm_zero]`; `norm_nonneg a` | R22 |
| `r * x ≤ r * y` from `x ≤ y` | `gcongr` | R23 |
| lower bound for `‖a + b‖` | `norm_sub_le_norm_add a b` | R24 |
