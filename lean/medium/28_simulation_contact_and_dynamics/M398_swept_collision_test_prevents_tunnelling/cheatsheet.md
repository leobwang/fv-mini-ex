# M398 · Swept collision detection: continuous-time overlap and tunnelling: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** proving an `∃` over the reals by naming a
quotient, inequalities with `/` and with a negative divisor, `min`/`max` as `∨`, and products of two unknowns.

## How to read an entry

Each entry is one tactic or one lemma used with `rw` or `have`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : Prop → Prop`). The step changes only the part inside `P (…)`.
- `G` is any goal: the step changes the context and leaves the goal alone.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

Each `sorry` in the exercise is replaced by `by` and your tactics.

## Reading the goals

| You see | It means |
|---|---|
| `x`, `v`, `h` | the start of the step, the velocity (positive to the right), the length of the step in time |
| `s` | a time inside the step, `0 ≤ s ≤ h` |
| `x + s * v` | where the particle is at time `s`; `x + h * v` is the end of the step |
| `a`, `b` | the left and right faces of the wall; the wall is every point from `a` to `b` |
| `Swept x v h a b` | the particle is in the wall at some time of the step (what a *swept* collision test asks) |
| `InSlab a b p` | the point `p` is in the wall. A simulator that tests only `p = x` and `p = x + h * v` runs a *discrete* test |
| `min x (x + h * v)`, `max x (x + h * v)` | the left and right ends of the path, whichever way the particle moves |
| `\|v\|` | the speed; `h * \|v\|` is the length of the path |

The model is one particle on a line with constant velocity during the step. It has no particle radius, no moving
wall, and no response to the collision.

---

## Part 1 · `swept_iff_overlap`

Statement: for `0 ≤ h` and `a ≤ b`, the particle meets the wall at some time of the step exactly when the path and
the wall overlap: the left end of the path is at most `b`, and the right end is at least `a`. The right side has no
`∃`, so a program can compute it.

### Reading the statement

**R1 · `unfold D`** changes the **goal**: it replaces the name `D` by its body. Placeholders: `(y : ℝ)`, and `Big`
defined by `def Big (y : ℝ) : Prop := 10 ≤ y`.

| Before | After |
|---|---|
| `⊢ Big y` | `⊢ 10 ≤ y` |

**R2 · `rw [min_le_iff]`** changes the **goal**. The lemma is `min y z ≤ c ↔ y ≤ c ∨ z ≤ c`. Placeholders:
`(y z c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (min y z ≤ c)` | `⊢ P (y ≤ c ∨ z ≤ c)` |

**R3 · `rw [le_max_iff]`** changes the **goal**. The lemma is `c ≤ max y z ↔ c ≤ y ∨ c ≤ z`. Placeholders:
`(y z c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (c ≤ max y z)` | `⊢ P (c ≤ y ∨ c ≤ z)` |

**R4 · `constructor`** changes the **goal list**: `↔` becomes its two directions, and `∧` its two parts.
Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |
| `⊢ A ∧ B` | `⊢ A`, `⊢ B` |

**R5 · `rintro ⟨t, h0, h1⟩`** changes the **goal and the context**: it assumes the left side of `→` and takes it
apart. Give one name per part; `∃ t, A ∧ B ∧ C ∧ D` needs five names. Placeholders: `(A B : ℝ → Prop)` in the first
row, `(A B : Prop)` in the second.

| Before | After |
|---|---|
| `⊢ (∃ t, A t ∧ B t) → G` | `t : ℝ, h0 : A t, h1 : B t ⊢ G` |
| `⊢ A ∧ B → G` | `ha : A, hb : B ⊢ G` |

### Case splits

**R6 · `rcases h with h' | h'`** changes the **goal list**: one goal per case of the `∨`. `h` can be a hypothesis or
a library fact that holds for any two real numbers: `le_total`, `lt_or_ge`, `le_or_gt`. Placeholders:
`(A B : Prop) (r y c : ℝ)`.

| Tactic | Before | After |
|---|---|---|
| `rcases h with h' \| h'` | `h : A ∨ B ⊢ G` | `h' : A ⊢ G`, `h' : B ⊢ G` |
| `rcases le_total 0 r with hr \| hr` | `⊢ G` | `hr : 0 ≤ r ⊢ G`, `hr : r ≤ 0 ⊢ G` |
| `rcases lt_or_ge y c with hy \| hy` | `⊢ G` | `hy : y < c ⊢ G`, `hy : c ≤ y ⊢ G` |
| `rcases le_or_gt y c with hy \| hy` | `⊢ G` | `hy : y ≤ c ⊢ G`, `hy : c < y ⊢ G` |

### Products of two unknowns

**R7 · `mul_nonneg ht hr`, `mul_nonpos_of_nonneg_of_nonpos ht hr`** change the **context**, used as
`have e := …`: they give the sign of a product. Placeholders: `(t r : ℝ)`.

| Before | After |
|---|---|
| `ht : 0 ≤ t, hr : 0 ≤ r ⊢ G` | `e : 0 ≤ t * r ⊢ G` |
| `ht : 0 ≤ t, hr : r ≤ 0 ⊢ G` | `e : t * r ≤ 0 ⊢ G` |

**R8 · `mul_le_mul_of_nonneg_right ht hr`, `mul_le_mul_of_nonpos_right ht hr`** change the **context**, used as
`have e := …`: they multiply `t ≤ T` by `r` on the right. A factor `r ≤ 0` turns the inequality around.
Placeholders: `(t T r : ℝ)`.

| Before | After |
|---|---|
| `ht : t ≤ T, hr : 0 ≤ r ⊢ G` | `e : t * r ≤ T * r ⊢ G` |
| `ht : t ≤ T, hr : r ≤ 0 ⊢ G` | `e : T * r ≤ t * r ⊢ G` |

### Finishing

**R9 · `left`, `right`** change the **goal**: `A ∨ B` becomes the side you will prove. Placeholders: `(A B : Prop)`.

| Before | After `left` | After `right` |
|---|---|---|
| `⊢ A ∨ B` | `⊢ A` | `⊢ B` |

**R10 · `linarith`** **closes** a goal that is a linear combination of hypotheses. It treats a product such as
`t * r` as one unknown, so put the facts about products in the context first (R7, R8, R13). When the hypotheses
contradict each other it closes any goal `G`. Placeholders: `(c L t r y : ℝ)`.

| Before | After |
|---|---|
| `h1 : L ≤ c + t * r, h2 : t * r ≤ 0 ⊢ L ≤ c` | no goals |
| `h1 : y < c, h2 : c ≤ y ⊢ G` | no goals |

### Naming a witness

**R11 · `refine ⟨w, ?_, ?_⟩`** changes the **goal list**: you name the value `w`, and each part of the `∧` becomes a
goal with `w` in place of `t`. Use one `?_` per part. Placeholders: `(A B : ℝ → Prop) (w : ℝ)`.

| Before | After |
|---|---|
| `⊢ ∃ t, A t ∧ B t` | `⊢ A w`, `⊢ B w` |

**R12 · `nlinarith`** **closes** a goal that follows by multiplying hypotheses together. Here it finds the sign of a
factor from the sign of a product. In the last row the sign of `t * r` is spread over two linear facts; with both
turned around (`c < y` and `y + t * r ≤ c`) it proves `r < 0`. Placeholders: `(t r y c : ℝ)`.

| Before | After |
|---|---|
| `ht : 0 ≤ t, h : 0 < t * r ⊢ 0 < r` | no goals |
| `ht : 0 ≤ t, h : t * r < 0 ⊢ r < 0` | no goals |
| `ht : 0 ≤ t, h2 : y < c, h3 : c ≤ y + t * r ⊢ 0 < r` | no goals |

**R13 · `div_mul_cancel₀ y h`** changes the **context**, used as `have e := …`. The lemma is `y / r * r = y`, and it
needs `h : r ≠ 0`: write `hr.ne'` when `hr : 0 < r`, and `hr.ne` when `hr : r < 0`. Placeholders: `(y r : ℝ)`.

| Before | After |
|---|---|
| `hr : 0 < r ⊢ G` | `e : y / r * r = y ⊢ G` |
| `hr : r < 0 ⊢ G` | `e : y / r * r = y ⊢ G` |

**R14 · `div_nonneg`, `div_nonneg_of_nonpos`** change the **goal list**: `0 ≤ y / r` holds when `y` and `r` have the
same sign. `exact div_nonneg hy hr` does it in one line. From `hr : 0 < r`, `hr.le` is `0 ≤ r`; from `hr : r < 0`,
`hr.le` is `r ≤ 0`. Placeholders: `(y r : ℝ)`.

| Before | After `apply div_nonneg` | After `apply div_nonneg_of_nonpos` |
|---|---|---|
| `⊢ 0 ≤ y / r` | `⊢ 0 ≤ y`, `⊢ 0 ≤ r` | `⊢ y ≤ 0`, `⊢ r ≤ 0` |

**R15 · `rw [div_le_iff₀ hr]`, `rw [div_le_iff_of_neg hr]`** change the **goal**: they move the divisor to the other
side. The first needs `hr : 0 < r`. The second needs `hr : r < 0`, and the inequality turns around. Placeholders:
`(y r T : ℝ)`.

| Before | After |
|---|---|
| `hr : 0 < r ⊢ y / r ≤ T` | `⊢ y ≤ T * r` |
| `hr : r < 0 ⊢ y / r ≤ T` | `⊢ T * r ≤ y` |

### Worked combinations

**W1: a witness that is a quotient.** A tank fills at rate `r > 0`; at some time `t ≤ T` it has received exactly `L`
litres. After `refine ⟨L / r, ?_, ?_, ?_⟩` (R11) the three goals close by R14, R15 and R13:

```lean-goal
⊢ ∃ t, 0 ≤ t ∧ t ≤ T ∧ t * r = L
⊢ 0 ≤ L / r
⊢ L / r ≤ T
⊢ L / r * r = L
```

**W2: the sign of the rate from the level.** The level of the tank at time `t` is `c + t * r`, and it is above `c`.
R12 gives `hr : 0 < r`, R8 gives `e : t * r ≤ T * r`, and R10 closes

```lean-goal
⊢ c + t * r ≤ c + T * r
```

**W3: three places, three witnesses.** The point of a shelf from `lo` to `hi` nearest to a mark `m` is `lo`, `m` or
`hi`. Two nested case splits (R6) separate the places, and each case names its own point (R11).

---

## Part 2 · `short_step_no_tunnel`

Statement: if the path is no longer than the wall is thick (`h * |v| ≤ b - a`) and the particle meets the wall during
the step, then the start or the end of the step is in the wall. So the discrete test misses nothing. The theorem has
no `0 ≤ h`, because `0 ≤ s` and `s ≤ h` give it. Use R6, R8, R9, R10 and R12 again, plus these.

**R16 · `obtain ⟨t, h0, h1⟩ := h`** changes the **context**: it takes an `∃` or `∧` hypothesis apart. It looks through a
definition by itself, so no `unfold` is needed. Placeholders: `(A B : ℝ → Prop)`.

| Before | After |
|---|---|
| `h : ∃ t, A t ∧ B t ⊢ G` | `t : ℝ, h0 : A t, h1 : B t ⊢ G` |

**R17 · `rw [abs_of_pos hr] at h`, `rw [abs_of_neg hr] at h`** change the **context**: `|r|` becomes `r` when
`hr : 0 < r`, and `-r` when `hr : r < 0`. Placeholders: `(T r c : ℝ)`.

| Before | After |
|---|---|
| `hr : 0 < r, h : T * \|r\| ≤ c ⊢ G` | `h : T * r ≤ c ⊢ G` |
| `hr : r < 0, h : T * \|r\| ≤ c ⊢ G` | `h : T * -r ≤ c ⊢ G` |

**R18 · `constructor` on a definition** changes the **goal list**: it opens the definition by itself and splits the `∧`
inside (as in R4), so no `unfold` is needed.
Placeholders: `(y : ℝ)`, and `Mid` defined by `def Mid (y : ℝ) : Prop := 2 ≤ y ∧ y ≤ 5`.

| Before | After |
|---|---|
| `⊢ Mid y` | `⊢ 2 ≤ y`, `⊢ y ≤ 5` |

---

## Part 3 · `long_step_tunnels`

Statement: with a step of length 1 and the wall `[0, 1]`, some start `x` and velocity `v` make the particle meet the
wall while neither endpoint is in it. By Part 2 the speed must be greater than 1. Name the numbers with R11; an `∃`
inside the statement takes its own brackets, as in `⟨x, v, ⟨s, ?_⟩, ?_, ?_⟩`.

**R19 · `norm_num [D]`** **closes** a statement about numbers after unfolding `D`. It evaluates `¬`, `∧`, `≤` and `<`
on numerals. Placeholder: `Mid` from R18.

| Before | After |
|---|---|
| `⊢ ¬Mid (4 + 3)` | no goals |
| `⊢ 0 ≤ 1 / 4 ∧ 2 ≤ 1 + 1 / 4 * 8` | no goals |

---

## Traps

- `linarith` does not know that `(a - x) / v * v` is `a - x`: it treats the whole product as an unknown. Add the
  equation as a fact first (R13).
- `linarith` proves neither an `∨` nor a goal hidden behind a definition. Use `left`/`right` (R9) and `constructor`
  (R4, R18) first. It does not read a hypothesis of the form `A ∨ B` either: split it (R6).
- `nlinarith` does not find the sign of `v` while the fact about the far endpoint is still inside an `∨`. Split the `∨`
  first, and use R10 to drop the impossible case.
- `div_le_iff₀` needs a positive divisor. With `hv : v < 0`, `rw [div_le_iff₀ hv]` fails with `Application type
  mismatch`; use `div_le_iff_of_neg`.
- `hv.ne` for `hv : 0 < v` is `0 ≠ v`, the wrong way round for `div_mul_cancel₀`. Write `hv.ne'`.
- `linarith` does not connect `|v|` with `v`. Rewrite the absolute value first (R17).
- Both hypotheses of Part 1 matter. With `h = -1` there is no time in the step, and with `b < a` there is no wall, but
  the min/max test can still answer yes.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| definition → its body | `unfold D` | R1 |
| `min y z ≤ c`, `c ≤ max y z` → `∨` | `rw [min_le_iff, le_max_iff]` | R2, R3 |
| prove `A ↔ B`, or `A ∧ B` | `constructor` | R4, R18 |
| assume an `∃` or `∧` in parts | `rintro ⟨t, h0, h1⟩` | R5 |
| take a hypothesis `h` apart | `obtain ⟨t, h0, h1⟩ := h` | R16 |
| split on the sign of `r` | `rcases le_total 0 r with hr \| hr` | R6 |
| split on `y < c` or `c ≤ y` | `rcases lt_or_ge y c with hy \| hy` | R6 |
| sign of `t * r` | `mul_nonneg`, `mul_nonpos_of_nonneg_of_nonpos` | R7 |
| `t ≤ T` → compare `t * r` and `T * r` | `mul_le_mul_of_nonneg_right`, `mul_le_mul_of_nonpos_right` | R8 |
| prove `A ∨ B` by proving one side | `left` or `right` | R9 |
| combine linear facts, or use a contradiction | `linarith` | R10 |
| prove `∃ t, …` | `refine ⟨w, ?_, ?_⟩` | R11 |
| sign of `r` from the sign of `t * r` | `nlinarith` | R12 |
| `y / r * r = y` | `div_mul_cancel₀ y hr.ne'` (or `hr.ne`) | R13 |
| `0 ≤ y / r` | `div_nonneg`, `div_nonneg_of_nonpos` | R14 |
| `y / r ≤ T` | `rw [div_le_iff₀ hr]`, `rw [div_le_iff_of_neg hr]` | R15 |
| remove `\|r\|` | `rw [abs_of_pos hr] at h`, `rw [abs_of_neg hr] at h` | R17 |
| a statement about numbers | `norm_num [D]` | R19 |
