# H219 · Closed-form 2-D rigid registration (Kabsch in the plane): cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). M380 (one ICP step with translation only) is a good
warm-up: its align half is this problem without the rotation, and the centring argument comes back here as
milestones 2 and 3. **New here:** complex numbers as points of the plane, a definition
with an `if`, and the rotation part of registration:

- A *rotation* about the origin is multiplication by a complex number `u` with `‖u‖ = 1`. It keeps every norm:
  `‖u * z‖ = ‖z‖`.
- The *centroid* of a point set is its mean. *Centring* subtracts it, so centred points sum to 0.
- For two vectors `z w : ℂ`, the real part of `z * conj w` is their dot product. So `(u * corr p q).re` adds up the
  dot products of the rotated centred points with their centred partners. The best rotation makes it as large as possible.
- *Kabsch's algorithm* does this in any dimension with a singular value decomposition. In the plane, one complex
  division is enough.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp only`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change or matter.
- `P (…)` is "the rest of your goal". The step changes only the part inside `P (…)`, wherever it sits in a
  larger goal.
- `G : Prop` is a goal that the step leaves alone.
- Placeholders are written as Lean binders. Unless an entry says otherwise, `a b c z w : ℂ`, `r : ℝ` and `n : ℕ`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `x : Fin N → ℂ` | `N` points of the plane, `x 0`, `x 1`, … |
| `∑ i, f i` | the sum over all `i : Fin N`; Lean may rename `i` to `x` or `x_1` |
| `‖z‖` | the length of `z`, a real number |
| `(starRingEnd ℂ) z` | the complex conjugate `conj z` |
| `↑N` | the number of points, cast into `ℂ` or `ℝ` |
| `↑‖z‖` | the real number `‖z‖`, cast into `ℂ` |
| `(z * w).re` | the real part of `z * w` |
| `Complex.normSq z` | the squared length `‖z‖ ^ 2` under another name (R18) |
| `¬z = 0` | the same as `z ≠ 0` |

---

## Part 1 · `norm_uOpt` (milestone 1)

Statement: `‖uOpt p q‖ = 1`, so the closed form really is a rotation. This holds for all points, also when
`corr p q = 0`. To start a milestone, replace `sorry` with your tactics.

**R1 · `rw [D]`** changes the **goal**: it replaces a defined name by its body. `simp only [D]` does it for every copy,
also under a `∑`. Placeholders: `D` defined by `def D (z : ℂ) : ℂ := if z = 3 then 5 else z / 2`.

| Before | After |
|---|---|
| `⊢ P (D z)` | `⊢ P (if z = 3 then 5 else z / 2)` |

**R2 · `split_ifs with h`** changes the **goal list and the context**: one goal for each branch, with the condition or its
negation as `h`. Work on each goal after a `·`.

| Before | After |
|---|---|
| `⊢ P (if z = 3 then a else b)` | `h : z = 3 ⊢ P a`, `h : ¬z = 3 ⊢ P b` |

**R3 · `rw [norm_div]`, `rw [norm_mul]`** change the **goal**: the norm of a quotient is the quotient of the norms, and
the same for a product.

| Before | After |
|---|---|
| `⊢ P ‖z / w‖` | `⊢ P (‖z‖ / ‖w‖)` |
| `⊢ P ‖z * w‖` | `⊢ P (‖z‖ * ‖w‖)` |

**R4 · `rw [Complex.norm_conj]`** changes the **goal**: conjugation keeps the length.

| Before | After |
|---|---|
| `⊢ P ‖(starRingEnd ℂ) z‖` | `⊢ P ‖z‖` |

**R5 · `rw [Complex.norm_real, norm_norm]`** changes the **goal**: the norm of a norm that was cast into `ℂ` is the
norm itself. The first lemma removes the cast, the second one the doubled norm.

| Before | After `Complex.norm_real` | After `norm_norm` |
|---|---|---|
| `⊢ P ‖↑‖z‖‖` | `⊢ P ‖‖z‖‖` | `⊢ P ‖z‖` |

**R6 · `apply div_self`, then `rw [norm_ne_zero_iff]`** changes the **goal**. `div_self : a ≠ 0 → a / a = 1`, and a norm
is nonzero exactly when the number is.

| Before | After `apply div_self` | After `rw [norm_ne_zero_iff]` |
|---|---|---|
| `⊢ ‖z‖ / ‖z‖ = 1` | `⊢ ‖z‖ ≠ 0` | `⊢ z ≠ 0` |

**R7 · `rw [norm_one]`, `rw [norm_zero]`** change the **goal**: the norms of 1 and 0. Here `P : ℝ → ℝ → Prop`.

| Before | After |
|---|---|
| `⊢ P ‖1‖ ‖0‖` | `⊢ P 1 0` |

---

## Part 2 · `sum_ctr` (milestone 2)

Statement: `∑ i, ctr x i = 0`: the points seen from their centroid balance out.

**R8 · `rw [Nat.cast_ne_zero]`** changes the **goal**: a cast is nonzero when the natural number is. Then
`exact hn.ne'` closes it, for `hn : 0 < n`.

| Before | After |
|---|---|
| `⊢ ↑n ≠ 0` | `⊢ n ≠ 0` |

**R9 · `simp only [hfg]`** changes the **goal**: it rewrites with `hfg : ∀ i, f i = g i` under the sum, where `rw`
fails. The name of a definition works in the same place. Placeholders: `(f g : Fin n → ℂ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i)` | `⊢ P (∑ x, g x)` |

**R10 · `rw [Finset.sum_sub_distrib]`, `rw [Finset.sum_add_distrib]`** change the **goal**: the sum of a difference (or of a
sum) becomes two sums. Three summands need it twice. Placeholders: `(f g : Fin n → ℂ)`, or `ℝ`.

| Before | After |
|---|---|
| `⊢ P (∑ i, (f i - g i))` | `⊢ P (∑ x, f x - ∑ x, g x)` |
| `⊢ P (∑ i, (f i + g i))` | `⊢ P (∑ x, f x + ∑ x, g x)` |

**R11 · `rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]`** changes the **goal**: a sum of `n`
equal terms becomes `n * a`. The number of terms first appears as the size of the index set, then as `n`.

| Before | After `Finset.sum_const` | After the two `card` lemmas | After `nsmul_eq_mul` |
|---|---|---|---|
| `⊢ P (∑ _i, a)` | `⊢ P (Finset.univ.card • a)` | `⊢ P (n • a)` | `⊢ P (↑n * a)` |

**R12 · `rw [mul_div_cancel₀ _ hb]`** changes the **goal**: `b * (a / b)` is `a`, given `hb : b ≠ 0`.

| Before | After |
|---|---|
| `⊢ P (b * (a / b))` | `⊢ P a` |

**R13 · `rw [sub_self]`** changes the **goal**: `a - a` is 0. If the goal becomes `0 = 0`, `rw` closes it.

| Before | After |
|---|---|
| `⊢ P (a - a)` | `⊢ P 0` |

---

## Part 3 · `err_split` (milestone 3)

Statement: the error is the error of the centred points, plus `N * ‖u * mean p + t - mean q‖ ^ 2`. That second part
is `N` times the squared distance between the moved centroid of `p` and the centroid of `q`.
Only the second part contains `t`. It uses R9–R11 and R13 too.

### Moving things out of a sum

**R14 · `rw [← Finset.mul_sum]`** changes the **goal**: a left factor that does not depend on `i` leaves the sum. It
works in `ℝ` and in `ℂ`. Placeholders: `(f : Fin n → ℂ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, a * f i)` | `⊢ P (a * ∑ i, f i)` |

**R15 · `rw [← Finset.sum_mul]`** changes the **goal**: the same for a right factor.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i * w)` | `⊢ P ((∑ i, f i) * w)` |

**R16 · `rw [← Complex.re_sum]`** changes the **goal**: a sum of real parts becomes the real part of one sum.

| Before | After |
|---|---|
| `⊢ P (∑ i, (f i).re)` | `⊢ P (∑ i, f i).re` |

**R17 · `rw [zero_mul, Complex.zero_re, mul_zero, add_zero]`** changes the **goal**: a cross term with a zero factor
disappears. Placeholders: `(a : ℝ) (w z : ℂ)`.

| Before | After `zero_mul` | After `Complex.zero_re` | After `mul_zero, add_zero` |
|---|---|---|---|
| `⊢ P (a + 2 * (0 * w).re)` | `⊢ P (a + 2 * Complex.re 0)` | `⊢ P (a + 2 * 0)` | `⊢ P a` |

The lemmas also work one by one. Use only those that match your goal, in the order it needs them: `rw` fails at the
first lemma with nothing to rewrite. If the zero is the right factor, start with `mul_zero`:

| Before | After `mul_zero` | After `Complex.zero_re` |
|---|---|---|
| `⊢ P (z * 0).re` | `⊢ P (Complex.re 0)` | `⊢ P 0` |

### The square of a sum

**R18 · `rw [Complex.sq_norm]`** changes the **goal**: the squared norm gets the name `Complex.normSq`, which has the
expansion lemmas. `rw [← Complex.sq_norm]` goes back.

| Before | After |
|---|---|
| `⊢ P (‖z‖ ^ 2)` | `⊢ P (Complex.normSq z)` |

**R19 · `rw [Complex.normSq_add]`** changes the **goal**: the square of a sum becomes two squares and a cross term.

| Before | After |
|---|---|
| `⊢ P (Complex.normSq (z + w))` | `⊢ P (Complex.normSq z + Complex.normSq w + 2 * (z * (starRingEnd ℂ) w).re)` |

**W1: a cross term that sums to zero.** Given `hx : ∑ i, x i = 0`, apply R10, R14, R16, R15 and `rw [hx]`. R17
closes the last goal.

```lean-goal
⊢ ∑ i, (s i + 7 * (x i * w).re) = ∑ i, s i
⊢ ∑ x, s x + ∑ x_1, 7 * (x x_1 * w).re = ∑ i, s i
⊢ ∑ x, s x + 7 * ∑ i, (x i * w).re = ∑ i, s i
⊢ ∑ x, s x + 7 * (∑ i, x i * w).re = ∑ i, s i
⊢ ∑ x, s x + 7 * ((∑ i, x i) * w).re = ∑ i, s i
⊢ ∑ x, s x + 7 * (0 * w).re = ∑ i, s i
```

---

## Part 4 · `sum_sq_rot` (milestone 4)

Statement: for `‖u‖ = 1`, the centred error is `∑ i, ‖ctr p i‖ ^ 2 + ∑ i, ‖ctr q i‖ ^ 2 - 2 * (u * corr p q).re`. It uses
R3, R9, R10, R14, R16 and R18 too.

**R20 · `rw [Complex.normSq_sub]`** changes the **goal**: like R19, for a difference. The cross term gets a minus.

| Before | After |
|---|---|
| `⊢ P (Complex.normSq (z - w))` | `⊢ P (Complex.normSq z + Complex.normSq w - 2 * (z * (starRingEnd ℂ) w).re)` |

**R21 · `rw [mul_assoc]`** changes the **goal**: it moves the parentheses of a product to the right, so that the first
factor stands alone.

| Before | After |
|---|---|
| `⊢ P (a * b * c)` | `⊢ P (a * (b * c))` |

**R22 · `rw [← S]`** changes the **goal**: it replaces the body of a definition by its name. Placeholders: `S` defined by
`def S (f : Fin n → ℂ) : ℂ := ∑ i, f i * f i`.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i * f i)` | `⊢ P (S f)` |

**W2: a square of a difference with a quarter turn.** Multiplying by `Complex.I` turns `w` by 90 degrees and keeps its
norm. Apply R18, R20, R18 backwards (once per square) and R3; `Complex.norm_I` says `‖Complex.I‖ = 1`.

```lean-goal
⊢ ‖z - Complex.I * w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (z * (starRingEnd ℂ) (Complex.I * w)).re
⊢ Complex.normSq (z - Complex.I * w) = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (z * (starRingEnd ℂ) (Complex.I * w)).re
```

---

## Part 5 · `uOpt_mul_corr` (milestone 5)

Statement: `(uOpt p q * corr p q).re = ‖corr p q‖`. The closed-form rotation turns `corr p q` onto the positive real
axis. It starts with R1 and R2 again.

**R23 · `rw [Complex.ofReal_ne_zero]`** changes the **goal**: a real number cast into `ℂ` is nonzero when the real number
is. Follow it with `norm_ne_zero_iff` (R6) if the real number is a norm.

| Before | After |
|---|---|
| `⊢ ↑r ≠ 0` | `⊢ r ≠ 0` |

**R24 · `rw [div_mul_eq_mul_div]`** changes the **goal**: a factor after a fraction moves into the numerator.

| Before | After |
|---|---|
| `⊢ P (a / b * c)` | `⊢ P (a * c / b)` |

**R25 · `rw [Complex.conj_mul']`** changes the **goal**: a conjugate times the number itself is the squared norm, cast
into `ℂ`. The name ends in `'`; there is no `Complex.conj_mul`.

| Before | After |
|---|---|
| `⊢ P ((starRingEnd ℂ) z * z)` | `⊢ P (↑‖z‖ ^ 2)` |

**R26 · `rw [sq, mul_div_cancel_left₀ _ hb]`** changes the **goal**: `b ^ 2` becomes `b * b`, and one factor cancels, given
`hb : b ≠ 0`.

| Before | After `sq` | After `mul_div_cancel_left₀ _ hb` |
|---|---|---|
| `⊢ P (b ^ 2 / b)` | `⊢ P (b * b / b)` | `⊢ P b` |

**R27 · `rw [Complex.ofReal_re]`** changes the **goal**: the real part of a cast is the real number.

| Before | After |
|---|---|
| `⊢ P (↑r).re` | `⊢ P r` |

**W3: a quotient of a square by a squared norm.** R25, then R6 (`pow_ne_zero` removes the power), R23 and R6:

```lean-goal
⊢ (starRingEnd ℂ) z * z / ↑‖z‖ ^ 2 = 1
⊢ ↑‖z‖ ^ 2 / ↑‖z‖ ^ 2 = 1
⊢ ↑‖z‖ ^ 2 ≠ 0
⊢ ↑‖z‖ ≠ 0
⊢ ‖z‖ ≠ 0
⊢ z ≠ 0
```

---

## Part 6 · `err_opt_eq`

Statement: the error at `(uOpt p q, tOpt p q)` is `∑ i, ‖ctr p i‖ ^ 2 + ∑ i, ‖ctr q i‖ ^ 2 - 2 * ‖corr p q‖`. The
milestones do the work. Use them with `rw`, like library lemmas, and give their hypotheses: `rw [err_split hN]`.

**R28 · `ring`** **closes** an equation that holds in every commutative ring. Norms, sums and names such as `mean p` are
unknowns to it. It closes this goal (placeholders `(a b c : ℝ)`):

```lean-goal
⊢ a + 3 * 0 ^ 2 - b * c = a - c * b
```

---

## Part 7 · `opt_optimal`

Statement: `‖uOpt p q‖ = 1`, and `err p q (uOpt p q) (tOpt p q) ≤ err p q u t` for every `t` and every `u` with `‖u‖ = 1`.
Split it with `refine ⟨norm_uOpt p q, ?_⟩`. After rewriting both sides, the two sums `∑ i, ‖ctr p i‖ ^ 2` and
`∑ i, ‖ctr q i‖ ^ 2` occur on both of them. What is left is a fact about one vector: turning `corr p q` cannot make its
real part longer than the vector.

**R29 · `have h := Complex.re_le_norm z`** changes the **context**: it adds the fact that a real part is at most the norm.
Put any complex number in place of `z`.

| Before | After |
|---|---|
| `⊢ G` | `h : z.re ≤ ‖z‖ ⊢ G` |

**R30 · `rw [norm_mul, hk, one_mul] at h`** changes the **context**: a factor of norm 1 disappears from a norm in `h`.
Placeholders: `(k z : ℂ) (r : ℝ) (hk : ‖k‖ = 1)`.

| Before | After `rw [norm_mul] at h` | After `rw [hk, one_mul] at h` |
|---|---|---|
| `h : r ≤ ‖k * z‖ ⊢ G` | `h : r ≤ ‖k‖ * ‖z‖ ⊢ G` | `h : r ≤ ‖z‖ ⊢ G` |

**R31 · `positivity`** **closes** goals of the form `0 ≤ e` when it can read the sign off the parts of `e`: a cast from
`ℕ`, a norm and an even power are never negative. It closes this goal (placeholders `(n : ℕ) (z : ℂ)`):

```lean-goal
⊢ 0 ≤ ↑n * ‖z‖ ^ 4
```

**R32 · `linarith`** **closes** an inequality that follows from the hypotheses by adding them up, with constant factors.
Sums, norms and products are unknown numbers to it. It closes this goal (placeholders `(a b s r : ℝ)`):

| Before |
|---|
| `h1 : r ≤ b, h2 : 0 ≤ s ⊢ a - 3 * b ≤ a - 3 * r + s` |

---

## Traps

- Replace a theorem's `sorry` with `by …` on its own line; leave the `-- END SPEC` line alone. A `by` typed on the
  marker line becomes part of the comment. The milestones already end in `:= by`.
- `rw [ctr]` and `rw [hsq]` fail inside a sum, because the `i` in the sum is bound. Use `simp only` (R9).
- `corr` conjugates `ctr q i`, not `ctr p i`. The optimum conjugates `corr`, because `conj w * w` is real and
  positive, while `w * w` is not.
- In Lean `a / 0 = 0`. Without the `if`, `uOpt` would be 0 when `corr p q = 0`, and 0 is not a rotation. This happens for
  a single point (`N = 1`), and then every rotation is equally good.
- Do not unfold `corr` in milestone 5 or in the theorems. There it is just one complex number.
- Write cast types out: `(‖corr p q‖ : ℂ) ≠ 0`. Without `: ℂ` it is a fact about a real number, and R26 does not
  accept it.
- `rw [Complex.sq_norm]` rewrites one square at a time (and every copy of it). Count the squares: three in
  milestone 3; in milestone 4 one forwards, then two backwards.
- `rw [sum_ctr hN]` fixes its points at the first match. Use it twice, for `p` and for `q`.
- The order R14, R16 matters. `← Complex.re_sum` does not match while the `2 *` is still inside the sum.
- `linarith` does not know `(u * corr p q).re ≤ ‖corr p q‖` or `0 ≤ ↑N * ‖…‖ ^ 2`. Put both in the context.
- The theorem says nothing about which partners are right. ICP repeats "match, then align", and it can stop at a matching that
  is not the best one.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a name / fold it again | `rw [name]` / `rw [← name]` | R1, R22 |
| both branches of an `if` | `split_ifs with h` | R2 |
| norm of a quotient, product | `rw [norm_div]` / `rw [norm_mul]` | R3 |
| `‖conj z‖`, `‖(‖z‖ : ℂ)‖` | `rw [Complex.norm_conj]` / `rw [Complex.norm_real, norm_norm]` | R4, R5 |
| `‖z‖ / ‖z‖ = 1` from `h : ¬z = 0` | `apply div_self`, `rw [norm_ne_zero_iff]` | R6 |
| `‖1‖`, `‖0‖` | `rw [norm_one]` / `rw [norm_zero]` | R7 |
| `(n : ℂ) ≠ 0` from `hn : 0 < n` | `rw [Nat.cast_ne_zero]; exact hn.ne'` | R8 |
| rewrite or unfold inside a sum | `simp only [h]` | R9 |
| split `∑ (f - g)` / `∑ (f + g)` | `rw [Finset.sum_sub_distrib]` / `rw [Finset.sum_add_distrib]` | R10 |
| sum of a constant → `n * a` | `rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]` | R11 |
| `b * (a / b) → a`, `a - a → 0` | `rw [mul_div_cancel₀ _ hb]` / `rw [sub_self]` | R12, R13 |
| constant factor out of a sum | `rw [← Finset.mul_sum]` / `rw [← Finset.sum_mul]` | R14, R15 |
| real part out of a sum | `rw [← Complex.re_sum]` | R16 |
| remove a zero term (only the lemmas that match) | `rw [zero_mul, Complex.zero_re, mul_zero, add_zero]` / `rw [mul_zero]` | R17 |
| `‖z + w‖ ^ 2`, `‖z - w‖ ^ 2` | `rw [Complex.sq_norm, …]`, `rw [Complex.normSq_add]` / `rw [Complex.normSq_sub]` | R18–R20 |
| `a * b * c → a * (b * c)` | `rw [mul_assoc]` | R21 |
| `(r : ℂ) ≠ 0 → r ≠ 0` | `rw [Complex.ofReal_ne_zero]` | R23 |
| `a / b * c → a * c / b` | `rw [div_mul_eq_mul_div]` | R24 |
| `conj z * z → ‖z‖ ^ 2` | `rw [Complex.conj_mul']` | R25 |
| `b ^ 2 / b → b` | `rw [sq, mul_div_cancel_left₀ _ hb]` | R26 |
| `(r : ℂ).re → r` | `rw [Complex.ofReal_re]` | R27 |
| identity of numbers | `ring` | R28 |
| `z.re ≤ ‖z‖` | `have h := Complex.re_le_norm z` | R29 |
| drop a factor of norm 1 in `h` | `rw [norm_mul, hk, one_mul] at h` | R30 |
| `0 ≤ n * ‖z‖ ^ 2` | `positivity` | R31 |
| add up inequalities | `linarith` | R32 |
| see the state | infoview | |
