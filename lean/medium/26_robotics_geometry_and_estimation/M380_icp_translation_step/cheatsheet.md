# M380 · One translation-only ICP step does not increase the error: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** rewriting and comparing `Finset` sums, the
squared norm in `ℂ`, and the mean as the point with the least total squared distance.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop` or `P : ℂ → Prop`). The step changes only the part inside
  `P (…)`, wherever it sits in a larger goal.
- `G` is a whole goal that the step leaves alone (`G : Prop`).
- In entries with a sum, `n : ℕ` and the index `i` runs over `Fin n`, the numbers `0, …, n - 1`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `p i`, `q j` | a scan point and a map point, as complex numbers |
| `c i` | the index of the map point matched to scan point `i`; `q (c i)` is that map point |
| `p i + t - q (c i)` | the vector from the match to the moved scan point |
| `‖z‖` | the length of `z : ℂ`, a real number |
| `Complex.normSq z` | the squared length `re² + im²`, a real number, equal to `‖z‖ ^ 2` |
| `(starRingEnd ℂ) w` | the complex conjugate `conj w` |
| `(z * (starRingEnd ℂ) w).re` | the dot product of `z` and `w` as vectors in the plane |
| `∑ i, f i`, `∑ x, f x` | the same sum. Lean renames the bound index after some rewrites |
| `i ∈ Finset.univ` | "`i` is one of all the indices": always true |
| `↑N` | the number of points as a complex or a real number, depending on what surrounds it |

---

## Part 1 · `err_match_le`

Statement: if `c'` matches every moved point to a nearest map point, then `err p q c' t ≤ err p q c t` for any
other matching `c`. The translation `t` is the same on both sides, and every single term gets no larger.

**R2 · `simp only [D]`** changes the **goal**: it replaces a defined name by its body, everywhere.
Placeholders: `(a b : ℂ)`, and `D` defined by `def D (a b : ℂ) : ℝ := ‖a - 3 * b‖`.

| Before | After |
|---|---|
| `⊢ P (D a b)` | `⊢ P ‖a - 3 * b‖` |

**R3 · `apply Finset.sum_le_sum`, then `intro i _`** changes the **goal**, then the **context**. The lemma is
`(∀ i ∈ s, f i ≤ g i) → ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i`. The `_` drops the fact `i ∈ Finset.univ`, which you do
not need. Placeholders: `(f g : Fin n → ℝ)`.

| Before | After `apply Finset.sum_le_sum` | After `intro i _` |
|---|---|---|
| `⊢ ∑ i, f i ≤ ∑ i, g i` | `⊢ ∀ i ∈ Finset.univ, f i ≤ g i` | `i : Fin n ⊢ f i ≤ g i` |

**R4 · `apply pow_le_pow_left₀ (norm_nonneg _)`** changes the **goal**: equal powers disappear from both sides.
The lemma is `0 ≤ a → a ≤ b → ∀ n, a ^ n ≤ b ^ n`, and `norm_nonneg z : 0 ≤ ‖z‖` proves its first
hypothesis. Placeholders: `(z w : ℂ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ ‖z‖ ^ n ≤ ‖w‖ ^ n` | `⊢ ‖z‖ ≤ ‖w‖` |

**R5 · `h k`** changes the **context**. When a definition is a `∀`, a proof `h` of it can be applied like a
function, without unfolding the name. If the result is the goal itself, write `exact h k`. A definition with
two `∀` takes two arguments. Placeholders: `(f : Fin n → ℝ) (b : ℝ) (k : Fin n)`, and `Below` defined by
`def Below (f : Fin n → ℝ) (b : ℝ) : Prop := ∀ i, f i ≤ b`.

| Before | After `have hk : f k ≤ b := h k` |
|---|---|
| `h : Below f b ⊢ G` | `h : Below f b, hk : f k ≤ b ⊢ G` |

**Shortcut.** After R2, `gcongr with i` does R3 and R4 in one step and leaves the inequality between the two
norms for index `i`. Doing it by hand once shows which two lemmas it uses.

**W1: the same route for cubes.** `Shorter x y` is defined as `∀ i, ‖x i‖ ≤ ‖y i‖`. Then R3, R4, R5:

```lean-goal
⊢ ∑ i, ‖x i‖ ^ 3 ≤ ∑ i, ‖y i‖ ^ 3
⊢ ‖x i‖ ^ 3 ≤ ‖y i‖ ^ 3
⊢ ‖x i‖ ≤ ‖y i‖
```

---

## Part 2 · `sum_residual_align`

Statement: with the translation `align p q c`, the leftover vectors `p i + align p q c - q (c i)` add up to 0.
In formulas, with offsets $d_i = q_{c(i)} - p_i$ and mean $a = \frac1N \sum_i d_i$:
$\sum_i (a - d_i) = N a - \sum_i d_i = 0$.

**R1 · `have h : T := proof`** changes the **context**: it adds `h`. The goal stays the same. Placeholders:
`(T G : Prop)`. If you write it as `have h : T := by …`, indent the proof lines further than `have`.

| Before | After |
|---|---|
| `⊢ G` | `h : T ⊢ G` |

**R6 · `rw [Nat.cast_ne_zero]`** changes the **goal**: "not zero in `ℂ`" becomes "not zero in `ℕ`".
Then `exact hn.ne'` closes it: from `hn : 0 < n`, `hn.ne'` is a proof of `n ≠ 0`. Placeholders:
`(n : ℕ) (hn : 0 < n)`.

| Before | After |
|---|---|
| `⊢ ↑n ≠ 0` | `⊢ n ≠ 0` |

**R7 · `simp only [hfg]`** changes the **goal**: it rewrites with `hfg : ∀ i, f i = g i` inside a sum. `rw`
cannot do this, because the `i` of the sum is bound. Placeholders: `(f g : Fin n → ℂ)`.

| Before | After |
|---|---|
| `hfg : ∀ (i : Fin n), f i = g i ⊢ P (∑ i, f i)` | `⊢ P (∑ x, g x)` |

**R8 · `rw [Finset.sum_sub_distrib]`** changes the **goal**: the sum of a difference becomes the difference of
two sums. Placeholders: `(f g : Fin n → ℂ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, (f i - g i))` | `⊢ P (∑ x, f x - ∑ x, g x)` |

**R9 · `rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]`** changes the **goal**: a sum
of `n` equal terms becomes `n * a`. `Finset.univ.card` is the number of indices, and `n • a` is `a` added
`n` times. Placeholders: `(a : ℂ)`; `ℝ` works too.

| Before | After `Finset.sum_const` | After `Finset.card_univ, Fintype.card_fin` | After `nsmul_eq_mul` |
|---|---|---|---|
| `⊢ P (∑ _i, a)` | `⊢ P (Finset.univ.card • a)` | `⊢ P (n • a)` | `⊢ P (↑n * a)` |

**R10 · `rw [mul_div_cancel₀ _ hb]`** changes the **goal**. The lemma is `b ≠ 0 → b * (a / b) = a`; the `_` is
`a`, which Lean finds. Placeholders: `(a b : ℂ) (hb : b ≠ 0)`.

| Before | After |
|---|---|
| `⊢ P (b * (a / b))` | `⊢ P a` |

**R11 · `rw [sub_self]`** changes the **goal**. The lemma is `a - a = 0`. When the goal becomes `0 = 0`, `rw`
closes it by itself. Placeholders: `(a : ℂ)`.

| Before | After |
|---|---|
| `⊢ P (a - a)` | `⊢ P 0` |

**W2: regroup, then split.** `hr` (by `intro i`, `ring`) puts each term in the form "constant minus the rest".
Then R7, R8, R9; the last `rw` closes the goal:

```lean-goal
⊢ ∑ i, (5 - x i + a) = ↑n * (5 + a) - ∑ i, x i
⊢ ∑ x_1, (5 + a - x x_1) = ↑n * (5 + a) - ∑ i, x i
⊢ ∑ x, (5 + a) - ∑ x_1, x x_1 = ↑n * (5 + a) - ∑ i, x i
```

---

## Part 3 · `err_eq_align_add`

Statement: `err p q c t = err p q c (align p q c) + N * ‖t - align p q c‖ ^ 2`. The matches `c` are fixed. So
`align p q c` is the best translation for `c`, and the formula says how much worse any other `t` is. With
leftover vectors $z_i = p_i + a - q_{c(i)}$ and $w = t - a$:
$\sum_i \|z_i + w\|^2 = \sum_i \|z_i\|^2 + N\|w\|^2 + 2\,\mathrm{Re}\big((\sum_i z_i)\,\overline{w}\big)$, and
$\sum_i z_i = 0$ by Part 2. It uses R1, R2, R7 and R9 again.

### Expanding one square

**R12 · `rw [Complex.sq_norm]`** changes the **goal**. The lemma is `‖z‖ ^ 2 = Complex.normSq z`. One `rw`
treats one `z`, so repeat it for each different vector. Placeholders: `(z : ℂ)`.

| Before | After |
|---|---|
| `⊢ P (‖z‖ ^ 2)` | `⊢ P (Complex.normSq z)` |

**R13 · `rw [Complex.normSq_add]`** changes the **goal**: the squared length of a sum becomes two squared
lengths and a cross term. Placeholders: `(z w : ℂ)`.

| Before | After |
|---|---|
| `⊢ P (Complex.normSq (z + w))` | `⊢ P (Complex.normSq z + Complex.normSq w + 2 * (z * (starRingEnd ℂ) w).re)` |

**W4: the square of a difference.** Rewrite the vector as a sum (`h1`, by `ring`), then R12 three times. R13
makes both sides the same, and `rw` closes the goal:

```lean-goal
⊢ ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖-w‖ ^ 2 + 2 * (z * (starRingEnd ℂ) (-w)).re
⊢ ‖z + -w‖ ^ 2 = ‖z‖ ^ 2 + ‖-w‖ ^ 2 + 2 * (z * (starRingEnd ℂ) (-w)).re
⊢ Complex.normSq (z + -w) = Complex.normSq z + Complex.normSq (-w) + 2 * (z * (starRingEnd ℂ) (-w)).re
```

### Collecting the cross terms

**R14 · `rw [Finset.sum_add_distrib]`** changes the **goal**: the sum of `f i + g i` becomes two sums. Three
summands need it twice. Placeholders: `(f g : Fin n → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, (f i + g i))` | `⊢ P (∑ x, f x + ∑ x, g x)` |

**R15 · `rw [← Finset.mul_sum]`** changes the **goal**: a left factor that does not depend on `i` leaves the
sum. Placeholders: `(a : ℝ) (f : Fin n → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, a * f i)` | `⊢ P (a * ∑ i, f i)` |

**R16 · `rw [← Complex.re_sum]`** changes the **goal**: a sum of real parts becomes the real part of one sum.
Placeholders: `(f : Fin n → ℂ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, (f i).re)` | `⊢ P (∑ i, f i).re` |

**R17 · `rw [← Finset.sum_mul]`** changes the **goal**: a right factor that does not depend on `i` leaves the
sum. Placeholders: `(f : Fin n → ℂ) (w : ℂ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i * w)` | `⊢ P ((∑ i, f i) * w)` |

**R18 · `rw [zero_mul, Complex.zero_re, mul_zero, add_zero]`** changes the **goal**: a cross term with a zero
factor disappears. Plain `simp` does all four. Placeholders: `(a : ℝ) (w : ℂ)`.

| Before | After `zero_mul` | After `Complex.zero_re` | After `mul_zero, add_zero` |
|---|---|---|---|
| `⊢ P (a + 2 * (0 * w).re)` | `⊢ P (a + 2 * Complex.re 0)` | `⊢ P (a + 2 * 0)` | `⊢ P a` |

**W3: a cross term that sums to zero.** Given `hx : ∑ i, x i = 0`, apply R14, R15, R16, R17 and `rw [hx]`.
R18 closes the last goal. Watch the brackets: R16 and R17 change only where the sum stops.

```lean-goal
⊢ ∑ i, (u i + 7 * (x i * w).re) = ∑ i, u i
⊢ ∑ x, u x + ∑ x_1, 7 * (x x_1 * w).re = ∑ i, u i
⊢ ∑ x, u x + 7 * ∑ i, (x i * w).re = ∑ i, u i
⊢ ∑ x, u x + 7 * (∑ i, x i * w).re = ∑ i, u i
⊢ ∑ x, u x + 7 * ((∑ i, x i) * w).re = ∑ i, u i
⊢ ∑ x, u x + 7 * (0 * w).re = ∑ i, u i
```

---

## Part 4 · `icp_step_le`

Statement: `err p q c' (align p q c') ≤ err p q c t`. This is one whole ICP step: match at the old translation
`t`, then align to the new matches `c'`. Part 1 changes the matches, Part 3 changes the translation, and the
two results meet at `err p q c' t`.

**R19 · `positivity`** **closes** goals of the form `0 ≤ e`, `0 < e` or `e ≠ 0` when it can read the sign off
the parts of `e`: a cast from `ℕ`, a norm and an even power are never negative. It closes this goal
(placeholders `(n : ℕ) (z : ℂ)`):

```lean-goal
⊢ 0 ≤ ↑n * ‖z‖ ^ 4
```

**R20 · `linarith`** **closes** an equation or inequality that follows from the hypotheses by adding them up,
with constant factors. It treats terms such as `err p q c t` as unknown numbers. It closes this goal
(placeholders `(a b c s : ℝ)`):

| Before |
|---|
| `h1 : b ≤ c, h2 : b = a + s, h3 : 0 ≤ s ⊢ a ≤ c` |

---

## Traps

- Replace `sorry` with `by …` on its own line; leave the `-- END SPEC` line alone. A `by` typed on the marker
  line becomes part of the comment.
- `rw [hr]` and `rw [hsq]` fail inside a sum with `Did not find an occurrence of the pattern`: the pattern
  contains `?i`, but the `i` in the sum is bound. Use `simp only` (R7).
- `rw [err]` unfolds only the first `err`; the other side stays folded. Use `simp only [err]`.
- `Finset.sum_sub_distrib` without regrouping gives `∑ x, (p x + align p q c) - ∑ x, q (c x)`, and
  `Finset.sum_const` then finds no constant sum. Use `hr` first.
- `apply pow_le_pow_left₀` without `(norm_nonneg _)` leaves two goals. The first is `0 ≤ ‖…‖`.
- `rw [Complex.normSq_add]` finds nothing in `‖z + w‖ ^ 2`. Do R12 first, once for each of the three squares:
  after a single R12 the right side still has `‖z‖ ^ 2`, and the two sides do not match.
- The order R15, R16, R17 matters. `← Complex.re_sum` does not match while the `2 *` is still inside the sum.
- `field_simp` without `hN'` in the context cannot cancel: a factor `↑N / ↑N - 1` is left over.
- `linarith` does not find `0 ≤ N * ‖…‖ ^ 2` by itself, because it is a product. Supply `h3`.
- `0 < N` says that the scan is not empty, so the mean is a real mean. In Lean `a / 0 = 0`.
- The error need not strictly decrease: it never goes up, but it can stay the same (the theorem says `≤`, not
  `<`). ICP can also stop at a matching that is not the best one.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| add a fact | `have h : T := by …` | R1 |
| unfold a definition everywhere | `simp only [name]` | R2 |
| `∑ ≤ ∑` → one inequality per index | `apply Finset.sum_le_sum`, `intro i _` | R3 |
| `‖z‖ ^ n ≤ ‖w‖ ^ n → ‖z‖ ≤ ‖w‖` | `apply pow_le_pow_left₀ (norm_nonneg _)` | R4 |
| use a definition that is a `∀` | `h i j` | R5 |
| `(n : ℂ) ≠ 0` from `hn : 0 < n` | `rw [Nat.cast_ne_zero]; exact hn.ne'` | R6 |
| rewrite inside a sum | `simp only [h]` | R7 |
| split `∑ (f - g)` / `∑ (f + g)` | `rw [Finset.sum_sub_distrib]` / `rw [Finset.sum_add_distrib]` | R8, R14 |
| sum of a constant → `n * a` | `rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]` | R9 |
| `b * (a / b) → a` | `rw [mul_div_cancel₀ _ hb]` | R10 |
| `a - a → 0` | `rw [sub_self]` | R11 |
| `‖z + w‖ ^ 2` → squares and cross term | `rw [Complex.sq_norm, …, Complex.normSq_add]` | R12, R13 |
| move a factor out of a sum | `rw [← Finset.mul_sum]` / `rw [← Finset.sum_mul]` | R15, R17 |
| sum of real parts → real part of a sum | `rw [← Complex.re_sum]` | R16 |
| drop a zero cross term | `simp`, or `rw [zero_mul, Complex.zero_re, mul_zero, add_zero]` | R18 |
| `0 ≤ e` | `positivity` | R19 |
| combine linear facts | `linarith` | R20 |
| see the state | infoview | |
