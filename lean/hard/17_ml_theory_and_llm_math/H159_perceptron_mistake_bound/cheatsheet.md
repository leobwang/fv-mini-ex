# H159 · The perceptron makes at most R²/γ² mistakes: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `rcases` (E006) and `have` (E021);
`linarith` (E035), `positivity` (E037), `subst` (E050), `push_cast`/`exact_mod_cast` (E063),
`nlinarith` (E068), and induction on an inductive `Prop` (M004, M005).
**New here:** real inner product spaces (`⟪x, y⟫_ℝ`, `‖x‖`) and the lemmas that split `+`, pull out
`•` and expand a squared norm; Cauchy–Schwarz (`real_inner_le_norm`); squaring both sides of an
inequality (`pow_le_pow_left₀`); dividing an inequality by a natural number that may be zero; and rule
induction on a run relation whose steps have implicit arguments (`induction h with | @mistake …`).

Why it matters: this is Novikoff's 1962 theorem, the first mistake bound in learning theory. If some unit
vector separates the data with margin `γ` and every point has norm at most `R`, the perceptron makes at
most `R² / γ²` updates, whatever order the examples come in. The bound depends on neither the dimension
of `E` nor the size of `D`.

The objects, all frozen in the spec:

- `E` is a real inner product space: `[NormedAddCommGroup E] [InnerProductSpace ℝ E]`. Examples: `ℝ`,
  `EuclideanSpace ℝ (Fin n)` (vectors with the dot product). `⟪x, y⟫_ℝ` is the inner product, `‖x‖` the
  norm with `‖x‖ ^ 2 = ⟪x, x⟫_ℝ`, and `r • x` scales the vector `x` by the number `r`.
- `D : Set (E × ℝ)` is the dataset. A pair `p ∈ D` has a point `p.1 : E` and a label `p.2 : ℝ`, with
  `hlab : p.2 = 1 ∨ p.2 = -1` and `hR : ‖p.1‖ ≤ R`.
- `wstar : E` is the separating direction, `hw : ‖wstar‖ = 1`, and `hsep : γ ≤ p.2 * ⟪wstar, p.1⟫_ℝ` says
  every example lies on its label's side by at least the margin `γ`, with `hγ : 0 < γ`.
- `Run D w k`: the perceptron reaches weights `w` after `k` mistakes. `start` is `Run D 0 0`. `mistake`
  takes a run to `w`, any `p ∈ D` that `w` misclassifies (`p.2 * ⟪w, p.1⟫_ℝ ≤ 0`), and gives
  `Run D (w + p.2 • p.1) (k + 1)`. The adversary picks which misclassified example comes next.
- The theorem `perceptron_mistake_bound`: `Run D w k → ↑k * γ ^ 2 ≤ R ^ 2`.
- Milestones (yours to prove, change or skip): `alignment_grows`, `norm_grows`, `cauchy_schwarz_unit`,
  `divide_by_k`.

The guide's objects play these roles. `Climb S a n` (start at height `0`, add any `s ∈ S` per step)
stands for `Run D w k`: both are inductive `Prop`s with a start constructor and a step constructor whose
arguments are implicit. `ground` / `up` play `start` / `mistake`; `hc hs ih` play `hrun hp ih` (`Run` has
one more premise, `hmis`). The vectors `x y z : E` and the real `r` stand for `wstar`, `w`, `p.1` and the
label `p.2`. In W2 a vector of norm `2` stands for `wstar` of norm `1`; in W4,
`↑n ^ 2 ≤ ↑n * b` stands for `(↑k * γ) ^ 2 ≤ ↑k * R ^ 2`. Every tactic behaves the same way on both.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`, `have` or `apply`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`, wherever
  it sits. `G : Prop` is any goal; an entry that only adds a hypothesis shows the new hypothesis and
  leaves `⊢ G` alone, and `g : … → G` only finishes the example.
- "no goals" means the tactic closed the goal.
- Placeholders are written as Lean binders. `{E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]`
  is any real inner product space (`ℝ`, `EuclideanSpace ℝ (Fin 3)`).
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `⟪x, y⟫_ℝ` | the real inner product of `x y : E`; needs `open scoped InnerProductSpace` to parse |
| `‖x‖` | the norm of the vector `x` |
| `‖r‖` with `r : ℝ` | the absolute value of the number `r`; `simp` rewrites it to `\|r\|` (Traps) |
| `r • x` | the vector `x` scaled by the number `r` |
| `p.1`, `p.2` | the point and the label of the example `p : E × ℝ` |
| `↑k` | the natural number `k` cast to ℝ |
| `↑(k + 1)`, `↑0` | the cast of `k + 1` and of `0`; `push_cast` (R6) and `simp` (R2) rewrite them |
| `n > 0` | notation for `0 < n`; `Nat.eq_zero_or_pos` (R15) states its second case this way |
| `case start`, `case mistake` | the two goals of an induction on a run (R1) |
| `a✝`, `a_ih✝`, `s✝` | names Lean made up and you cannot type; give your own with `with` or `rename_i` (R1) |
| `w✝`, `k✝` | the original `w` and `k` of the statement, shadowed after the induction by the step's `w` and `k` |

---

## Part 1 · `alignment_grows`

Statement: along a run, `↑k * γ ≤ ⟪wstar, w⟫_ℝ`. Each mistake adds `p.2 * ⟪wstar, p.1⟫_ℝ ≥ γ` to the
alignment with `wstar`. Induction on the run (R1); the start case is `simp` (R2); the step splits the
inner product (R3, R4), takes the margin at `p` (R5), and closes with `push_cast` and `linarith` (R6, R7).

### Rule induction on a run

**R1 · `induction h`** changes the **goal list and the context**. For `h : Climb S a n` it makes one goal
per constructor. In the `up` goal the context gains the parts of the step: the earlier run, the step's
premise, and the induction hypothesis for the earlier run. Lean names them `a✝ …`; `rename_i` (or the
`with` form below) gives them names. Placeholders: `(S : Set ℝ) (P : ℝ → ℕ → Prop) (h : Climb S a n)`.

| Before | After `induction h` | After `rename_i a n s hc hs ih` (in `up`) |
|---|---|---|
| `h : Climb S a n ⊢ P a n` | `⊢ P 0 0`, `a✝¹ : Climb S a✝² n✝, a✝ : s✝ ∈ S, a_ih✝ : P a✝² n✝ ⊢ P (a✝² + s✝) (n✝ + 1)` | `hc : Climb S a n, hs : s ∈ S, ih : P a n ⊢ P (a + s) (n + 1)` |

The usual form names everything at once:
`induction h with | ground => … | @up a n s hc hs ih => …`. The `@` is needed because `a n s` are implicit
arguments of `up`; without it the names go to the premises instead. In the exercise this is
`| @mistake w k p hrun hp hmis ih => …`, and the context then has `hrun : Run D w k`, `hp : p ∈ D`,
`hmis : p.2 * ⟪w, p.1⟫_ℝ ≤ 0` and `ih`, the claim for `w` and `k`.

**R2 · `simp`** **closes** the start case. `↑0` becomes `0` (`CharP.cast_eq_zero`), then
`inner_zero_right : ⟪x, 0⟫_ℝ = 0`, `norm_zero : ‖0‖ = 0`, `zero_pow` and `zero_mul` reduce both sides to
`0`. Placeholders: `(x : E) (r : ℝ)`.

| Before | After |
|---|---|
| `⊢ ↑0 * r ≤ ⟪x, 0⟫_ℝ` | no goals |
| `⊢ ‖0‖ ^ 2 ≤ ↑0 * r ^ 2` | no goals |

### Inner products

**R3 · `rw [inner_add_right]`** changes the **goal**. The lemma is
`inner_add_right : ⟪x, y + z⟫_𝕜 = ⟪x, y⟫_𝕜 + ⟪x, z⟫_𝕜`, here with `𝕜 = ℝ`. Placeholders: `(x y z : E)`.

| Before | After |
|---|---|
| `⊢ P ⟪x, y + z⟫_ℝ` | `⊢ P (⟪x, y⟫_ℝ + ⟪x, z⟫_ℝ)` |

**R4 · `rw [real_inner_smul_right]`** changes the **goal**. The lemma is
`real_inner_smul_right : ⟪x, r • y⟫_ℝ = r * ⟪x, y⟫_ℝ`: a scalar in the right slot comes out as a factor.
Placeholders: `(x y : E) (r : ℝ)`.

| Before | After |
|---|---|
| `⊢ P ⟪x, r • y⟫_ℝ` | `⊢ P (r * ⟪x, y⟫_ℝ)` |

### Using the hypotheses and closing

**R5 · `have hb := hS s hs`** changes the **context**. A hypothesis `hS : ∀ s ∈ S, Q s` is a function:
give it the point `s` and the proof `hs : s ∈ S`, and it returns `Q s`. In the exercise:
`have hg := hsep p hp`, `have hx := hR p hp`, `have h := hlab p hp`. The same pattern applies a milestone
to its hypotheses (`have h1 := alignment_grows hsep h`). Placeholders:
`(S : Set ℝ) (Q : ℝ → Prop) (hS : ∀ s ∈ S, Q s) (s : ℝ) (hs : s ∈ S)`.

| Before | After |
|---|---|
| `hS : ∀ s ∈ S, Q s, hs : s ∈ S ⊢ G` | `hb : Q s ⊢ G` |

**R6 · `push_cast`** changes the **goal**: a cast of a sum becomes a sum of casts, `↑(n + 1)` → `↑n + 1`.
Placeholders: `(n : ℕ) (r : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (↑(n + 1) * r)` | `⊢ P ((↑n + 1) * r)` |

**R7 · `linarith`** **closes** a linear inequality that follows from the hypotheses by adding multiples of
them. It multiplies out products first, so `(↑n + 1) * r` is `↑n * r + r`, and `(c * r) ^ 2` and
`c * (c * r ^ 2)` are the same thing; each product of unknowns (`↑n * r`, `c ^ 2 * r ^ 2`) then counts as one
unknown. It does not see through `↑(n + 1)` (use R6 first), does not unfold definitions, and does not
multiply two hypotheses together. Placeholders: `(n : ℕ) (r a b c : ℝ)`.

| Before | After |
|---|---|
| `h1 : ↑n * r ≤ a, h2 : r ≤ b ⊢ (↑n + 1) * r ≤ a + b` | no goals |
| `h : (c * r) ^ 2 ≤ c * b ⊢ c * (c * r ^ 2) ≤ c * b` | no goals |

**W1: a walk with steps of size at most `B` stays below `n * B`.** `induction h with` (R1),
`| ground => simp` (as R2), then in `up`: `have hb := hS s hs` (R5), `push_cast` (R6), `linarith` (R7).
This is the shape of `alignment_grows`, with `hb` in the role of the margin.

| Before |
|---|
| `hS : ∀ s ∈ S, s ≤ B, h : Climb S a n ⊢ a ≤ ↑n * B` |

---

## Part 2 · `norm_grows`

Statement: along a run, `‖w‖ ^ 2 ≤ ↑k * R ^ 2`. Expanding `‖w + p.2 • p.1‖ ^ 2` gives
`‖w‖ ^ 2 + 2 * (p.2 * ⟪w, p.1⟫_ℝ) + (‖p.2‖ * ‖p.1‖) ^ 2`: the cross term is `≤ 0` because `p` was a
mistake (`hmis`), and the last term is at most `R ^ 2` because `‖p.2‖ = 1`. So prove two facts first,
`hy : ‖p.2‖ = 1` (R8, R9) and `hx : ‖p.1‖ ^ 2 ≤ R ^ 2` (R10), then expand (R11, R4, R12) and close with
`push_cast` and `linarith` (R6, R7). The induction and the start case are as in Part 1.

**R8 · `rcases h with h | h`** changes the **goal list**: a hypothesis `h : A ∨ B` gives one goal with
`h : A` and one with `h : B`. For the label, `rcases hlab p hp with h | h` gives `p.2 = 1` and `p.2 = -1`.
Placeholders: `(A B G : Prop) (h : A ∨ B)`.

| Before | After |
|---|---|
| `h : A ∨ B ⊢ G` | `h : A ⊢ G`, `h : B ⊢ G` |

**R9 · `simp [h]`** **closes** `‖r‖ = 1` from `h : r = -1` (or `h : r = 1`). `simp` substitutes `h`, then
`norm_neg : ‖-a‖ = ‖a‖` and `norm_one : ‖1‖ = 1` finish. Placeholders: `(r : ℝ)`.

| Before | After |
|---|---|
| `h : r = -1 ⊢ ‖r‖ = 1` | no goals |

**R10 · `pow_le_pow_left₀ ha hab n`** is a **term** that adds to the **context**:
`pow_le_pow_left₀ : 0 ≤ a → a ≤ b → a ^ n ≤ b ^ n`. Squaring keeps `≤` only for a nonnegative left side,
hence `ha`. For a norm, `norm_nonneg x : 0 ≤ ‖x‖` gives it. The old name `pow_le_pow_left` no longer
exists. Placeholders: `(x : E) (b : ℝ) (hb : ‖x‖ ≤ b)`.

| Before | After `have h := pow_le_pow_left₀ (norm_nonneg x) hb 2` |
|---|---|
| `hb : ‖x‖ ≤ b ⊢ G` | `h : ‖x‖ ^ 2 ≤ b ^ 2 ⊢ G` |

**R11 · `rw [norm_add_sq_real]`** changes the **goal**. The lemma is
`norm_add_sq_real : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2`. Placeholders: `(x y : E)`.

| Before | After |
|---|---|
| `⊢ P (‖x + y‖ ^ 2)` | `⊢ P (‖x‖ ^ 2 + 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2)` |

**R12 · `rw [norm_smul]`** changes the **goal**. The lemma is `norm_smul : ‖r • x‖ = ‖r‖ * ‖x‖`. For a real
`r`, `‖r‖` is `|r|`; with `hr : ‖r‖ = 1`, `rw [hr, one_mul]` leaves `‖x‖`. Placeholders: `(x : E) (r : ℝ)`.

| Before | After |
|---|---|
| `⊢ P ‖r • x‖` | `⊢ P (‖r‖ * ‖x‖)` |

In the exercise, one `rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hy, one_mul]` turns the
mistake goal into `‖w‖ ^ 2 + 2 * (p.2 * ⟪w, p.1⟫_ℝ) + ‖p.1‖ ^ 2 ≤ ↑(k + 1) * R ^ 2`; then `push_cast`
and `linarith` use `ih`, `hmis` and `hx`.

**W3: expanding `‖x + 2 • y‖ ^ 2`.** R11, then R4 and R12, then `simp` evaluates `‖2‖` and `ring` finishes:

```lean-goal
⊢ ‖x + 2 • y‖ ^ 2 = ‖x‖ ^ 2 + 4 * ⟪x, y⟫_ℝ + 4 * ‖y‖ ^ 2
⊢ ‖x‖ ^ 2 + 2 * ⟪x, 2 • y⟫_ℝ + ‖2 • y‖ ^ 2 = ‖x‖ ^ 2 + 4 * ⟪x, y⟫_ℝ + 4 * ‖y‖ ^ 2
⊢ ‖x‖ ^ 2 + 2 * (2 * ⟪x, y⟫_ℝ) + (‖2‖ * ‖y‖) ^ 2 = ‖x‖ ^ 2 + 4 * ⟪x, y⟫_ℝ + 4 * ‖y‖ ^ 2
⊢ ‖x‖ ^ 2 + 2 * (2 * ⟪x, y⟫_ℝ) + (2 * ‖y‖) ^ 2 = ‖x‖ ^ 2 + 4 * ⟪x, y⟫_ℝ + 4 * ‖y‖ ^ 2
```

---

## Part 3 · `cauchy_schwarz_unit`

Statement: `‖wstar‖ = 1 → ⟪wstar, w⟫_ℝ ≤ ‖w‖`. Cauchy–Schwarz (R13), then replace `‖wstar‖` by `1` in that
hypothesis (R14).

**R13 · `real_inner_le_norm x y`** is a **term** that adds to the **context**:
`real_inner_le_norm : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖` (Cauchy–Schwarz). Placeholders: `(x y : E)`.

| Before | After `have hcs := real_inner_le_norm x y` |
|---|---|
| `⊢ G` | `hcs : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ ⊢ G` |

**R14 · `rw [hx, one_mul] at h`** changes the **context**: it rewrites inside the hypothesis `h`, not the
goal. `one_mul : 1 * a = a`. `rw [hx] at h ⊢` rewrites both. Placeholders:
`(x y : E) (hx : ‖x‖ = 1)`.

| Before | After |
|---|---|
| `hx : ‖x‖ = 1, h : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ ⊢ G` | `h : ⟪x, y⟫_ℝ ≤ ‖y‖ ⊢ G` |

**W2: Cauchy–Schwarz against a vector of norm 2.** R13, then `rw [hx] at hcs` (R14 without `one_mul`), then
`exact hcs`:

| Before | After `have hcs := real_inner_le_norm x y` | After `rw [hx] at hcs` |
|---|---|---|
| `hx : ‖x‖ = 2 ⊢ ⟪x, y⟫_ℝ ≤ 2 * ‖y‖` | `hcs : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ ⊢ ⟪x, y⟫_ℝ ≤ 2 * ‖y‖` | `hcs : ⟪x, y⟫_ℝ ≤ 2 * ‖y‖ ⊢ ⟪x, y⟫_ℝ ≤ 2 * ‖y‖` |

---

## Part 4 · `divide_by_k`

Statement: `(↑k * γ) ^ 2 ≤ ↑k * R ^ 2 → ↑k * γ ^ 2 ≤ R ^ 2`. Dividing by `↑k` needs `↑k > 0`, so split on
`k = 0` (R15). With no mistakes the claim is `0 ≤ R ^ 2` (R16, R17, R18). Otherwise move `0 < k` into ℝ
(R19), multiply the goal through by `↑k` (R20), and `linarith` (R7) closes it from the hypothesis.
`nlinarith` (R21) does all of it in one step.

**R15 · `rcases Nat.eq_zero_or_pos n with hn | hn`** changes the **goal list**:
`Nat.eq_zero_or_pos n : n = 0 ∨ n > 0`, so one goal has `hn : n = 0` and the other `hn : n > 0`.
Placeholders: `(n : ℕ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P n` | `hn : n = 0 ⊢ P n`, `hn : n > 0 ⊢ P n` |

**R16 · `subst hn`** changes the **goal and the context**: with `hn : n = 0`, every `n` becomes `0`, and `n`
and `hn` leave the context. Placeholders: `(n : ℕ) (r : ℝ) (hn : n = 0)`.

| Before | After |
|---|---|
| `hn : n = 0 ⊢ P (↑n * r)` | `⊢ P (↑0 * r)` |

**R17 · `simp`** changes the **goal**: `↑0 * a` becomes `0` (`CharP.cast_eq_zero`, `zero_mul`). It stops at
`0 ≤ b ^ 2`, which needs R18. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ ↑0 * a ≤ b ^ 2` | `⊢ 0 ≤ b ^ 2` |

**R18 · `positivity`** **closes** `0 ≤ e` or `0 < e` when `e` is built from squares, casts of naturals,
products and sums of such terms. An atom such as `r` counts as positive when `hr : 0 < r` is in the
context. It fails on an inequality with something other than `0` on the left ("not a positivity goal"),
so `↑0 * a ≤ b ^ 2` needs R17 first. Placeholders: `(n : ℕ) (b r : ℝ)`.

| Before | After |
|---|---|
| `⊢ 0 ≤ b ^ 2` | no goals |
| `hr : 0 < r ⊢ 0 ≤ ↑n * r` | no goals |

**R19 · `exact_mod_cast hn`** **closes** a cast version of `hn`: here `(0 : ℝ) < ↑n` from `hn : n > 0` in ℕ.
Use it inside `have hn' : (0 : ℝ) < n := by exact_mod_cast hn`. Placeholders: `(n : ℕ) (hn : n > 0)`.

| Before | After `have hn' : (0 : ℝ) < n := by exact_mod_cast hn` |
|---|---|
| `hn : n > 0 ⊢ G` | `hn' : 0 < ↑n ⊢ G` |

**R20 · `apply le_of_mul_le_mul_left _ hc`** changes the **goal**: to prove `a ≤ b` it is enough to prove
`c * a ≤ c * b` for some `c > 0`. The lemma is `le_of_mul_le_mul_left : a * b ≤ a * c → 0 < a → b ≤ c`; the
`_` is the goal that remains. Placeholders: `(a b c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `hc : 0 < c ⊢ a ≤ b` | `⊢ c * a ≤ c * b` |

In the exercise the goal becomes `↑k * (↑k * γ ^ 2) ≤ ↑k * R ^ 2`, which is `h` multiplied out; R7's
second example shows `linarith` closing that shape.

**R21 · `nlinarith`** **closes** a goal that needs a product of two facts. It multiplies pairs of
hypotheses (and the negated goal) and adds squares such as `b ^ 2 ≥ 0`, then runs `linarith`. Here it
multiplies `0 < a` by the negated goal `b < a`. Placeholders: `(a b : ℝ) (ha : 0 < a)`.

| Before | After |
|---|---|
| `ha : 0 < a, h : a * a ≤ a * b ⊢ a ≤ b` | no goals |

**W4: divide `↑n ^ 2 ≤ ↑n * b` by `↑n`.** R15 splits; the `n = 0` case is R16, R17 and `exact hb`; the
`n > 0` case is R19, R20 and R7. The second proof in the guide is `nlinarith` alone (R21).

| Before | After `rcases Nat.eq_zero_or_pos n with hn \| hn` |
|---|---|
| `hb : 0 ≤ b, h : ↑n ^ 2 ≤ ↑n * b ⊢ ↑n ≤ b` | `hn : n = 0 ⊢ ↑n ≤ b`, `hn : n > 0 ⊢ ↑n ≤ b` |

---

## Part 5 · `perceptron_mistake_bound`

Statement: the theorem itself. Induction on it directly fails: its hypothesis `↑k * γ ^ 2 ≤ R ^ 2` says
nothing about `w`. Prove the milestones first; this proof only chains them. Take the three bounds on the
final `w` with one `have` each (R5): `h1 : ↑k * γ ≤ ⟪wstar, w⟫_ℝ`, `h2 : ‖w‖ ^ 2 ≤ ↑k * R ^ 2`,
`h3 : ⟪wstar, w⟫_ℝ ≤ ‖w‖`. Chain `h1` and `h3` (R22), square (R10, with `0 ≤ ↑k * γ` by R18 from `hγ`) to
get `(↑k * γ) ^ 2 ≤ ‖w‖ ^ 2`, chain that with `h2` (R22), and hand the result to `divide_by_k`.

**R22 · `h1.trans h2`** is a **term** that adds to the **context**: `le_trans` written with dot notation,
`a ≤ b → b ≤ c → a ≤ c`. Placeholders: `(a b c : ℝ)`.

| Before | After `have h := h1.trans h2` |
|---|---|
| `h1 : a ≤ b, h2 : b ≤ c ⊢ G` | `h : a ≤ c ⊢ G` |

---

## Traps

- Induct on the run, not on `k`. `induction k` has no information about how `w` was built.
- Without the `@`, names go to the premises only. `| mistake w k p hrun hp hmis ih` fails with "Too many
  variable names provided", and `| mistake hrun hp hmis ih` works but leaves the step's weights, count and
  example as `w✝ k✝ p✝`, which you cannot type (R1).
- Plain `simp` on `‖p.2‖ = 1` leaves `|p.2| = 1`: it cannot know the label is `±1`. Split `hlab p hp` first
  (R8), then `simp [h]` in each case (R9).
- `linarith` fails on a goal with `↑(k + 1)`: it treats the cast as an unknown unrelated to `↑k`. Run
  `push_cast` first (R6).
- `pow_le_pow_left₀` needs `0 ≤` the left side. For `↑k * γ` that is where `hγ : 0 < γ` is used
  (`(by positivity)`, R18).
- `positivity` on the `k = 0` goal `↑0 * γ ^ 2 ≤ R ^ 2` fails with "not a positivity goal": `simp` first
  (R17).
- `nlinarith` does not find the main theorem from `h1`, `h2`, `h3`, even with `sq_nonneg` hints. Square
  explicitly (R10), then divide.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induct on a run, naming the parts | `induction h with \| start => … \| @mistake w k p hrun hp hmis ih => …` | R1 |
| close the start case | `simp` | R2 |
| `⟪x, y + z⟫_ℝ → ⟪x, y⟫_ℝ + ⟪x, z⟫_ℝ` | `rw [inner_add_right]` | R3 |
| `⟪x, r • y⟫_ℝ → r * ⟪x, y⟫_ℝ` | `rw [real_inner_smul_right]` | R4 |
| use `∀ p ∈ D, Q p` at `p` | `have hg := hsep p hp` | R5 |
| `↑(k + 1) → ↑k + 1` | `push_cast` | R6 |
| finish a linear goal | `linarith` | R7 |
| split `p.2 = 1 ∨ p.2 = -1` | `rcases hlab p hp with h \| h` | R8 |
| `‖p.2‖ = 1` in each case | `simp [h]` | R9 |
| square `a ≤ b` with `0 ≤ a` | `pow_le_pow_left₀ ha hab 2` | R10 |
| expand `‖x + y‖ ^ 2` | `rw [norm_add_sq_real]` | R11 |
| `‖r • x‖ → ‖r‖ * ‖x‖` | `rw [norm_smul]` | R12 |
| Cauchy–Schwarz | `real_inner_le_norm x y` | R13 |
| rewrite in a hypothesis | `rw [hw, one_mul] at hcs` | R14 |
| split `k = 0` / `k > 0` | `rcases Nat.eq_zero_or_pos k with hk \| hk` | R15 |
| replace `k` by `0` | `subst hk` | R16 |
| `↑0 * a ≤ b → 0 ≤ b` | `simp` | R17 |
| `0 ≤ b ^ 2`, `0 ≤ ↑k * γ` | `positivity` | R18 |
| `0 < k` in ℕ → `(0 : ℝ) < ↑k` | `have hk' : (0 : ℝ) < k := by exact_mod_cast hk` | R19 |
| divide an inequality by `c > 0` | `apply le_of_mul_le_mul_left _ hc` | R20 |
| a product of two facts | `nlinarith` | R21 |
| chain `a ≤ b` and `b ≤ c` | `h1.trans h2` | R22 |
| see the state | infoview | |
