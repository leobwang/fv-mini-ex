# H178 · Discrete Lyapunov theorem for 2x2 systems: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). M302 (one system with a weighted energy) is a good warm-up, and
E163 introduces `traj`. **New here:** matrix algebra with transposes and dot products over `ℝ`, polynomial
inequalities with `nlinarith`, limits of sequences (`Tendsto … atTop (𝓝 0)`), and the Lyapunov argument:

- The *weighted energy* of a state is `V P x = x ⬝ᵥ (P *ᵥ x)`, for a symmetric matrix `P`.
- `P` is *positive definite* when `V P x > 0` for every `x ≠ 0`. For a symmetric 2x2 matrix this is the same as
  `0 < P 0 0` and `0 < P.det` (*Sylvester's criterion*). The theorem assumes the two numbers, for `P` and for `Q`.
- One step `x ↦ A *ᵥ x` lowers the energy by `V Q x`, where `Q = P - Aᵀ * P * A`. If `Q` is also positive
  definite, the energy goes down in every step. Milestone 3 shows that the loss is at least a fixed fraction, so
  the energy goes to 0, and the state with it.
- The hypotheses can be met: M302's system, `A = !![1/2, 1; 0, 1/2]` with `P = !![1, 0; 0, 8]`, satisfies them.

`V` is a helper defined below the spec. The theorem does not mention it, so you may change it.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change or matter.
- `G (…)` is "the rest of your goal". The step changes only the part inside `G (…)`, wherever it sits in a larger
  goal.
- `T : Prop` is a goal that the step leaves alone.
- Placeholders are written as Lean binders. Unless an entry says otherwise, `a b m n r s : ℝ`,
  `K N D : Matrix (Fin 2) (Fin 2) ℝ` and `u v w : Fin 2 → ℝ`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `x : Fin 2 → ℝ` | a vector with coordinates `x 0` and `x 1` |
| `M i j` | the entry of `M` in row `i`, column `j`, counted from 0 |
| `M *ᵥ x`, `x ᵥ* M` | matrix times column vector, row vector times matrix |
| `v ⬝ᵥ w` | the dot product, a real number; `x ⬝ᵥ x` is the squared length |
| `x ⬝ᵥ P *ᵥ A *ᵥ x` | `x ⬝ᵥ (P *ᵥ (A *ᵥ x))`: `*ᵥ` binds tighter than `⬝ᵥ`, and Lean drops the parentheses |
| `c * x ⬝ᵥ x` | `c * (x ⬝ᵥ x)`, printed without the parentheses |
| `Mᵀ`, `M.det` | the transpose and the determinant |
| `Tendsto s atTop (𝓝 0)` | the sequence `s 0, s 1, …` converges to 0 (`atTop`: the index goes to infinity; `𝓝 0`: near 0) |
| `𝓝 (0 i)` | near coordinate `i` of the zero vector, which is the number 0 |
| `‖a‖`, `\|a\|`, `√a` | the norm, the absolute value, the square root; for a real number `‖a‖` is `\|a\|` |

---

## Part 1 · `V_bounds` (milestone 1)

Statement: for a symmetric `M` with `0 < M 0 0` and `0 < M.det` there are `c > 0` and `C > 0` such that
`c * (x ⬝ᵥ x) ≤ V M x ≤ C * (x ⬝ᵥ x)` for every `x`. To start a milestone, replace `sorry` with your tactics.

**R1 · `congrFun (congrFun e i) j`** changes the **context**: equal matrices have equal entries at `(i, j)`.
Write the statement you want after `have h :`. `Kᵀ 0 1` is `K 1 0` by definition, so Lean accepts it without `ᵀ`.
Placeholders: `(e : Kᵀ = K)`. The step is `have h : K 1 0 = K 0 1 := congrFun (congrFun e 0) 1`.

| Before | After |
|---|---|
| `e : Kᵀ = K ⊢ T` | `h : K 1 0 = K 0 1 ⊢ T` |

**R2 · `rw [Matrix.det_fin_two] at h`** changes the **context**: a 2x2 determinant becomes its formula.

| Before | After |
|---|---|
| `h : 0 < K.det ⊢ T` | `h : 0 < K 0 0 * K 1 1 - K 0 1 * K 1 0 ⊢ T` |

**R3 · `by_contra h`** changes the **context and the goal**: assume the opposite, then reach `False`.

| Before | After |
|---|---|
| `⊢ 0 < a` | `h : ¬0 < a ⊢ False` |

**R4 · `nlinarith [fact, …]`** **closes** a polynomial inequality, or `False`, when it follows from the facts you
list, the hypotheses, and products of two of these. The usual facts are squares, `sq_nonneg e : 0 ≤ e ^ 2`. When a
square `e ^ 2` or `e * e` is already written in the goal or a hypothesis, `nlinarith` adds `0 ≤ e ^ 2` itself; you
list the others. The example is closed by `nlinarith [sq_nonneg (a - 3 * b)]`.

| Before | After |
|---|---|
| `⊢ 6 * a * b ≤ a ^ 2 + 9 * b ^ 2` | no goals |

**R5 · `simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]`** changes the **goal**: dot products and
matrix-vector products become sums of products of coordinates. Add your own definitions to the list.

| Before | After |
|---|---|
| `⊢ G (u ⬝ᵥ K *ᵥ v)` | `⊢ G (u 0 * (K 0 0 * v 0 + K 0 1 * v 1) + u 1 * (K 1 0 * v 0 + K 1 1 * v 1))` |

**R6 · `refine ⟨a, b, ha, hb, ?_⟩`** changes the **goal**: you give the numbers and the parts you can already
prove; the rest stays. Placeholders: `(G : ℝ → ℝ → Prop) (ha : 0 < a) (hb : 0 < b)`.

| Before | After |
|---|---|
| `⊢ ∃ x y, 0 < x ∧ 0 < y ∧ G x y` | `⊢ G a b` |

**R7 · `add_pos ha hb`, `div_pos ha hb`** are facts, so with `have` they change the **context**. Placeholders:
`(ha : 0 < a) (hb : 0 < b)`. If you need `0 ≤ e` and have `h : 0 < e`, write `h.le`.

| Before | After both `have`s |
|---|---|
| `ha : 0 < a, hb : 0 < b ⊢ T` | `h1 : 0 < a + b, h2 : 0 < a / b ⊢ T` |

**R8 · `rw [div_mul_eq_mul_div]`** changes the **goal**: a factor after a fraction moves into the numerator.

| Before | After |
|---|---|
| `⊢ G (a / b * m)` | `⊢ G (a * m / b)` |

**R9 · `rw [div_le_iff₀ hb]`** changes the **goal**: it multiplies an inequality by the positive denominator on
its left side. Placeholders: `(hb : 0 < b)`.

| Before | After |
|---|---|
| `⊢ a / b ≤ m` | `⊢ a ≤ m * b` |

**R10 · `refine le_of_mul_le_mul_left ?_ ha`** changes the **goal**: it is enough to prove the inequality after
multiplying both sides by a positive number. Placeholders: `(ha : 0 < a)`.

| Before | After |
|---|---|
| `⊢ m ≤ n` | `⊢ a * m ≤ a * n` |

**W1: a quadratic form as a polynomial** (`h : N 1 0 = 5`). R5 with `h` in the list, then `ring`:

```lean-goal
⊢ v ⬝ᵥ N *ᵥ v = N 0 0 * v 0 ^ 2 + (N 0 1 + 5) * v 0 * v 1 + N 1 1 * v 1 ^ 2
⊢ v 0 * (N 0 0 * v 0 + N 0 1 * v 1) + v 1 * (5 * v 0 + N 1 1 * v 1) = N 0 0 * v 0 ^ 2 + (N 0 1 + 5) * v 0 * v 1 + N 1 1 * v 1 ^ 2
```

**W2: a lower bound.** `N = !![2, 1; 1, 2]` has trace 4 and determinant 3, so its smaller eigenvalue is at least 3/4
(here it is 1). After R8 and R9, right side minus left side is `(2 * a + b) ^ 2 + (a + 2 * b) ^ 2`, the squared
length of `N *ᵥ ![a, b]`. Give `nlinarith` these two squares:

```lean-goal
⊢ 3 / 4 * (a ^ 2 + b ^ 2) ≤ 2 * a ^ 2 + 2 * a * b + 2 * b ^ 2
⊢ 3 * (a ^ 2 + b ^ 2) ≤ (2 * a ^ 2 + 2 * a * b + 2 * b ^ 2) * 4
```

This is no accident. A 2x2 matrix satisfies `N * N = trace * N - det * 1` (Cayley–Hamilton), so for a symmetric
`N` the difference is always the squared length of `N *ᵥ v`.

**W3: an upper bound.** Multiply by the first coefficient (R10), then complete the square. What is left over is a
second fact for `nlinarith`. The multiplication shows you which square to list; once you list the right facts,
`nlinarith` may not need R10:

```lean-goal
⊢ 2 * a * b ≤ 3 * a ^ 2 + b ^ 2
⊢ 3 * (2 * a * b) ≤ 3 * (3 * a ^ 2 + b ^ 2)
```

**W4: the sign of a factor.** If `0 < a` and `a * b` is larger than an even power, then `0 < b`. R3, then R4 with the
fact that the even power is `≥ 0`. (The example has `s ^ 4`, so it lists `sq_nonneg (s ^ 2)`. For a plain square,
bare `nlinarith` is enough.)

```lean-goal
⊢ 0 < b
⊢ False
```

---

## Part 2 · `V_step` (milestone 2)

Statement: `V P (A *ᵥ x) = V P x - V (P - Aᵀ * P * A) x`. No coordinates are needed, only matrix algebra.

**R11 · `rw [Matrix.sub_mulVec]`** changes the **goal**: a difference of matrices applied to a vector becomes a
difference of vectors. Placeholders: `(G : (Fin 2 → ℝ) → Prop)`.

| Before | After |
|---|---|
| `⊢ G ((K - N) *ᵥ v)` | `⊢ G (K *ᵥ v - N *ᵥ v)` |

**R12 · `rw [dotProduct_sub]`** changes the **goal**: the dot product distributes over a difference.

| Before | After |
|---|---|
| `⊢ G (u ⬝ᵥ (v - w))` | `⊢ G (u ⬝ᵥ v - u ⬝ᵥ w)` |

**R13 · `rw [sub_sub_cancel]`** changes the **goal**: subtracting a difference from its first term leaves the
second term.

| Before | After |
|---|---|
| `⊢ G (a - (a - b))` | `⊢ G b` |

**R14 · `rw [← Matrix.mulVec_mulVec]`** changes the **goal**: a product of matrices applied to a vector becomes
two applications. The right factor acts first. For three matrices use it twice.

| Before | After |
|---|---|
| `⊢ G ((K * N) *ᵥ v)` | `⊢ G (K *ᵥ N *ᵥ v)` |

**R15 · `rw [Matrix.dotProduct_mulVec u]`** changes the **goal**: the matrix moves from the right vector to the
left one. Name the left vector `u`, so that `rw` picks the dot product you mean.

| Before | After |
|---|---|
| `⊢ G (u ⬝ᵥ K *ᵥ v)` | `⊢ G (u ᵥ* K ⬝ᵥ v)` |

**R16 · `rw [Matrix.vecMul_transpose]`** changes the **goal**: a row vector times a transpose is the matrix times
the column vector.

| Before | After |
|---|---|
| `⊢ G (u ᵥ* Kᵀ)` | `⊢ G (K *ᵥ u)` |

---

## Part 3 · `contraction` (milestone 3)

Statement: some `ρ` with `0 ≤ ρ < 1` satisfies `V P (A *ᵥ x) ≤ ρ * V P x` for every `x`. The same `ρ` must work for
all states, so a loss that is only positive is not enough: it must be a fraction of `V P x`.

**R17 · `rw [Matrix.transpose_sub]`** changes the **goal**: transpose of a difference. Placeholders:
`(G : Matrix (Fin 2) (Fin 2) ℝ → Prop)`, also in R18–R20.

| Before | After |
|---|---|
| `⊢ G (K - N)ᵀ` | `⊢ G (Kᵀ - Nᵀ)` |

**R18 · `rw [Matrix.transpose_mul]`** changes the **goal**: transpose of a product, in the opposite order.

| Before | After |
|---|---|
| `⊢ G (K * N)ᵀ` | `⊢ G (Nᵀ * Kᵀ)` |

**R19 · `rw [Matrix.transpose_transpose]`** changes the **goal**: two transposes cancel.

| Before | After |
|---|---|
| `⊢ G Kᵀᵀ` | `⊢ G K` |

**R20 · `rw [Matrix.mul_assoc]`** changes the **goal**: it moves the parentheses of a product to the right.
Matrix products associate but do not commute, so `ring` does not work on them. When both sides of an equation become the
same, `rw` closes the goal.

| Before | After |
|---|---|
| `⊢ G (K * N * D)` | `⊢ G (K * (N * D))` |

**R21 · `obtain ⟨m, _, hm, _⟩ := h`** changes the **context**: it takes an `∃`/`∧` statement apart and names the
parts. Write `_` for a part you do not need. Milestone 1 has five parts: two numbers, two signs, one statement
about all `x`. Placeholders: `(g : ℝ → ℝ → Prop)`.

| Before | After |
|---|---|
| `h : ∃ m r, 0 < m ∧ g m r ⊢ T` | `hm : 0 < m ⊢ T`, and a new `m : ℝ` |

If `h : ∀ x, D x ∧ E x`, then `(h x).1` proves `D x` and `(h x).2` proves `E x`.

**R22 · `Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)`** is the fact `0 ≤ v ⬝ᵥ v`: a dot product is a sum by
definition, and every term `v i * v i` is `≥ 0`. With `have h : 0 ≤ v ⬝ᵥ v := …` it changes the **context**.

| Before | After |
|---|---|
| `⊢ T` | `h : 0 ≤ v ⬝ᵥ v ⊢ T` |

**R23 · `rw [div_lt_one hb]`** changes the **goal**: a fraction with a positive denominator is below 1 when the
numerator is below the denominator. Placeholders: `(hb : 0 < b)`.

| Before | After |
|---|---|
| `⊢ a / b < 1` | `⊢ a < b` |

**R24 · `rw [le_div_iff₀ hb]`** changes the **goal**: it multiplies an inequality by the positive denominator on
its right side. Placeholders: `(hb : 0 < b)`.

| Before | After |
|---|---|
| `⊢ a ≤ m / b` | `⊢ a * b ≤ m` |

**R25 · `mul_le_mul_of_nonneg_left h ha`** is a fact: both sides of `h` multiplied by a number `≥ 0`, on the left.
With `have` it changes the **context**. Placeholders: `(h : m ≤ n) (ha : 0 ≤ a)`.

| Before | After |
|---|---|
| `h : m ≤ n, ha : 0 ≤ a ⊢ T` | `h' : a * m ≤ a * n ⊢ T` |

**R26 · `mul_nonneg ha hb`** is a fact: a product of numbers `≥ 0` is `≥ 0`. Placeholders:
`(ha : 0 ≤ a) (hb : 0 ≤ b)`.

| Before | After |
|---|---|
| `ha : 0 ≤ a, hb : 0 ≤ b ⊢ T` | `h : 0 ≤ a * b ⊢ T` |

**W5: turning a loss into a factor.** One step from `m` to `m'` loses at least `n`, and `m ≤ 2 * n`. So it loses at
least half of `m`. Multiply `h1` by 1/2 (R25); then `linarith` finishes, because only sums are left:

| Before | After `have e := mul_le_mul_of_nonneg_left h1 …` |
|---|---|
| `h1 : m ≤ 2 * n, h2 : m' ≤ m - n ⊢ m' ≤ 1 / 2 * m` | `e : 1 / 2 * m ≤ 1 / 2 * (2 * n) ⊢ m' ≤ 1 / 2 * m` |

---

## Part 4 · `V_decay` (milestone 4)

Statement: `V P (traj A x0 k) ≤ ρ ^ k * V P x0`, given `0 ≤ ρ` and the bound for one step.

**R27 · `induction k with`** changes the **goal list and the context**: one goal for `0`, and one for `k + 1` with
the statement for `k` as `ih`. Write `| zero => …` and `| succ k ih => …`. Placeholders: `(G : ℕ → Prop) (k : ℕ)`.

| Before | After |
|---|---|
| `k : ℕ ⊢ G k` | goal `G 0`; goal `G (k + 1)` with `ih : G k` |

**R28 · `rw [f]`** for a recursive function `f` changes the **goal**: `f (k + 1)` becomes the body of that case,
once. Placeholders: `tank u v`, defined by `| 0 => v` and `| k + 1 => tank u v k / 2 + u`, with `(u v : ℝ)`.

| Before | After |
|---|---|
| `⊢ G (tank u v (k + 1))` | `⊢ G (tank u v k / 2 + u)` |

**R29 · `rw [pow_succ', mul_assoc]`** changes the **goal**: it splits one factor off a power, on the left.
(`pow_succ` puts it on the right.)

| Before | After |
|---|---|
| `⊢ G (r ^ (k + 1) * m)` | `⊢ G (r * (r ^ k * m))` |

**R30 · `refine le_trans h ?_`** changes the **goal**: it uses `h : a ≤ m` as the first of two inequalities.
`exact le_trans h h'` gives both at once.

| Before | After |
|---|---|
| `h : a ≤ m ⊢ a ≤ n` | `⊢ m ≤ n` |

**W6: geometric decay of a sequence of numbers.** `h : ∀ k, s (k + 1) ≤ 1 / 3 * s k`. After the induction (R27) and R29,
`refine le_trans (h k) ?_` leaves what `ih` gives after a multiplication by 1/3 (R25). The start:

```lean-goal
⊢ s k ≤ (1 / 3) ^ k * s 0
```

---

## Part 5 · `tendsto_zero_of_dot` (milestone 5)

Statement: if `y k ⬝ᵥ y k → 0`, then `y k → 0` as a vector.

**R31 · `rw [tendsto_pi_nhds]`** changes the **goal**: vectors converge exactly when every coordinate converges.
Placeholders: `(z : ℕ → Fin 2 → ℝ) (w : Fin 2 → ℝ)`.

| Before | After |
|---|---|
| `⊢ Tendsto z atTop (𝓝 w)` | `⊢ ∀ (x : Fin 2), Tendsto (fun i => z i x) atTop (𝓝 (w x))` |

**R32 · `have h' := h.sqrt`, then `rw [Real.sqrt_zero] at h'`** change the **context**: the square roots converge
to the square root of the limit, and `√0` is 0. Placeholders: `(s : ℕ → ℝ)`.

| Before | After `have h' := h.sqrt` | After `rw [Real.sqrt_zero] at h'` |
|---|---|---|
| `h : Tendsto s atTop (𝓝 0) ⊢ T` | `h' : Tendsto (fun x => √(s x)) atTop (𝓝 √0) ⊢ T` | `h' : Tendsto (fun x => √(s x)) atTop (𝓝 0) ⊢ T` |

**R33 · `refine squeeze_zero_norm ?_ hs`** changes the **goal**: a sequence tends to 0 when its norm stays below a
sequence `b` that does. Placeholders: `(s b : ℕ → ℝ) (hs : Tendsto b atTop (𝓝 0))`.

| Before | After |
|---|---|
| `⊢ Tendsto s atTop (𝓝 0)` | `⊢ ∀ (n : ℕ), ‖s n‖ ≤ b n` |

**R34 · `rw [Real.norm_eq_abs]`** changes the **goal**: the norm of a real number is its absolute value.
Optional before R35, which also accepts the norm.

| Before | After |
|---|---|
| `⊢ G ‖a‖` | `⊢ G \|a\|` |

**R35 · `apply Real.abs_le_sqrt`** changes the **goal**: to put `|a|` below a square root, put `a ^ 2` below the
number under it.

| Before | After |
|---|---|
| `⊢ \|a\| ≤ √b` | `⊢ a ^ 2 ≤ b` |

**R36 · `revert i`, then `rw [Fin.forall_fin_two]`** change the **context and the goal**: `i` moves back into the
goal as a `∀`, which becomes the two cases, joined by `∧`. Placeholders: `(G : Fin 2 → Prop)`.

| Before | After `revert i` | After `rw [Fin.forall_fin_two]` |
|---|---|---|
| `i : Fin 2 ⊢ G i` | `⊢ ∀ (i : Fin 2), G i` | `⊢ G 0 ∧ G 1` |

---

## Part 6 · `lyapunov_stable`

Statement: under the conditions on `P` and `Q = P - Aᵀ * P * A`, `Tendsto (traj A x0) atTop (𝓝 0)` for every `x0`.
The milestones give `ρ`, `c`, and the decay of the energy. What is left is one limit and one squeeze.

**R37 · `tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1`** is the fact `r ^ k → 0`. With `have` it changes the
**context**. Placeholders: `(h0 : 0 ≤ r) (h1 : r < 1)`.

| Before | After |
|---|---|
| `h0 : 0 ≤ r, h1 : r < 1 ⊢ T` | `h : Tendsto (fun n => r ^ n) atTop (𝓝 0) ⊢ T` |

**R38 · `have h' := h.mul_const m`, then `rw [zero_mul] at h'`** change the **context**: a sequence that tends to 0,
times a constant, tends to 0. Placeholders: `(s : ℕ → ℝ) (m : ℝ)`.

| Before | After `have h' := h.mul_const m` | After `rw [zero_mul] at h'` |
|---|---|---|
| `h : Tendsto s atTop (𝓝 0) ⊢ T` | `h' : Tendsto (fun x => s x * m) atTop (𝓝 (0 * m)) ⊢ T` | `h' : Tendsto (fun x => s x * m) atTop (𝓝 0) ⊢ T` |

**R39 · `refine squeeze_zero ?_ ?_ hb`** changes the **goal list**: a sequence between 0 and a sequence `b` that
tends to 0 tends to 0. Placeholders: `(s b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0))`.

| Before | After |
|---|---|
| `⊢ Tendsto s atTop (𝓝 0)` | `⊢ ∀ (t : ℕ), 0 ≤ s t` and `⊢ ∀ (t : ℕ), s t ≤ b t` |

**R40 · `rw [← mul_div_assoc]`** changes the **goal**: a factor before a fraction moves into the numerator.

| Before | After |
|---|---|
| `⊢ G (a * (m / b))` | `⊢ G (a * m / b)` |

**W7: a limit by squeezing.** From `h : ∀ k, s k ≤ (1 / 3) ^ k * 7` and `h0 : ∀ k, 0 ≤ s k`: the bound tends to 0 (R37,
R38), and `squeeze_zero h0 h hb` closes the goal (R39):

| Before | With the bound's limit in the context |
|---|---|
| `⊢ Tendsto s atTop (𝓝 0)` | `hb : Tendsto (fun x => (1 / 3) ^ x * 7) atTop (𝓝 0) ⊢ Tendsto s atTop (𝓝 0)` |

---

## Traps

- The symmetry of `Q = P - Aᵀ * P * A` is not a hypothesis. Milestone 1 asks for it, so prove it first (R17–R20).
- `0 < M 1 1` is not a hypothesis either. It follows from the determinant (W4).
- Before `rw [hb]`, the determinant contains both `M 0 1` and `M 1 0`, which are different names for `nlinarith` and
  `ring`. Replace one by the other everywhere, also in `hV`.
- With `ρ = 1 - c / C`, the part `0 ≤ ρ` needs `c ≤ C`, and nothing in the context says so. Losing a slightly
  smaller fraction makes that part trivial.
- `V P x` and `V (P - Aᵀ * P * A) x` are single numbers for `linarith`. It cannot multiply two unknowns, so do the
  multiplications with R25 and R26 first.
- `rw [V]` opens only one form of `V`, with one matrix and one vector. `simp only [V]` opens them all.
- `rw [Matrix.dotProduct_mulVec]` without the vector rewrites the first dot product it meets, which is on the left side of
  the goal of milestone 2. Name `x` (R15).
- `ring` does not prove equations between matrices, because their product does not commute. Use R17–R20.
- `positivity` fails on `0 ≤ x 0 * x 0 + x 1 * x 1`. It knows `x 0 ^ 2`, not a product of two
  equal factors. Use R22.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one entry of a matrix equation | `congrFun (congrFun e i) j` | R1 |
| 2x2 determinant → entries | `rw [Matrix.det_fin_two] at h` | R2 |
| assume the opposite | `by_contra h` | R3 |
| polynomial inequality | `nlinarith [sq_nonneg (…), …]` | R4 |
| vectors → coordinates | `simp only [V, dotProduct, Matrix.mulVec, Fin.sum_univ_two]`, then `ring` | R5, W1 |
| give witnesses | `refine ⟨a, b, ha, hb, ?_⟩` | R6 |
| `0 < a + b`, `0 < a / b` | `add_pos ha hb`, `div_pos ha hb` | R7 |
| `a / b * m → a * m / b` | `rw [div_mul_eq_mul_div]` | R8 |
| clear a denominator | `rw [div_le_iff₀ hb]` / `rw [le_div_iff₀ hb]` | R9, R24 |
| multiply the goal by `a > 0` | `refine le_of_mul_le_mul_left ?_ ha` | R10 |
| `K - N` applied to a vector, in a dot product | `rw [Matrix.sub_mulVec, dotProduct_sub]` | R11, R12 |
| `a - (a - b) → b` | `rw [sub_sub_cancel]` | R13 |
| product applied to a vector → one at a time | `rw [← Matrix.mulVec_mulVec]` | R14 |
| move a matrix across a dot product | `rw [Matrix.dotProduct_mulVec u, Matrix.vecMul_transpose]` | R15, R16 |
| transpose of `-`, `*`, `ᵀ` | `rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]` | R17–R19 |
| parentheses in a matrix product | `rw [Matrix.mul_assoc]` | R20 |
| use an `∃ … ∧ …` | `obtain ⟨m, _, hm, _⟩ := h` | R21 |
| `0 ≤ v ⬝ᵥ v` | `Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)` | R22 |
| `a / b < 1` | `rw [div_lt_one hb]` | R23 |
| multiply a fact by `a ≥ 0` | `mul_le_mul_of_nonneg_left h ha` | R25 |
| `0 ≤ a * b` | `mul_nonneg ha hb` | R26 |
| a statement for every `k` | `induction k with` | R27 |
| one step of a run | `rw [traj]` | R28 |
| `r ^ (k + 1) * m → r * (r ^ k * m)` | `rw [pow_succ', mul_assoc]` | R29 |
| chain `≤` | `le_trans h h'` | R30 |
| vector limit → coordinates | `rw [tendsto_pi_nhds]` | R31 |
| limit of square roots | `h.sqrt`, `Real.sqrt_zero` | R32 |
| limit 0 from a bound on the norm | `squeeze_zero_norm`, `Real.norm_eq_abs`, `Real.abs_le_sqrt` | R33–R35 |
| both values of `i : Fin 2` | `revert i; rw [Fin.forall_fin_two]` | R36 |
| `r ^ k → 0`, times a constant | `tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1`, `h.mul_const m` | R37, R38 |
| limit 0 of a sequence `≥ 0` | `refine squeeze_zero ?_ ?_ hb` | R39 |
| `a * (m / b) → a * m / b` | `rw [← mul_div_assoc]` | R40 |
| see the state | infoview | |
