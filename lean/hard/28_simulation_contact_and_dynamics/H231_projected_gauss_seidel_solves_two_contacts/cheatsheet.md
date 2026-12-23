# H231 · Projected Gauss–Seidel solves a two-contact LCP: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). E191 (one contact as a projection) and E107 (`ContractingWith`)
are good preparation, but every entry you need is repeated here. **New here:** Banach's fixed point theorem as a
source of a solution, iterates `f^[k]`, and limits of sequences of pairs.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal. `G` and `Q` stand for any goal.
- Placeholders are written as Lean binders, such as `(x y : ℝ)`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `z.1`, `z.2` | the impulses at contact 1 and contact 2, for `z : ℝ × ℝ` |
| `a * z.1 + b * z.2 + q1` | the separating velocity at contact 1 after both impulses; `q1` is the velocity before |
| `max 0 (-w / a)` | the impulse that brings the velocity `w` to 0, or `0` if `w` is already positive |
| `-w / a` | `(-w) / a`: the minus sign belongs to the numerator |
| `respond m b q y` | helper: the impulse one contact chooses when the other contact's impulse is `y` |
| `sweep a b d q1 q2 y` | helper: the second impulse after a sweep, when it was `y` before |
| `f^[k] x` | `f` applied `k` times to `x` |
| `(fun k => …)`, `Tendsto u atTop (𝓝 y)` | a sequence; "the sequence `u` tends to `y` as `k → ∞`" |
| `NNReal` | the type of real numbers `≥ 0` |
| `c.toNNReal`, `↑c.toNNReal` | `Real.toNNReal c`: `c` packed as an `NNReal` (`0` if `c < 0`); the same number back in `ℝ` |
| `ContractingWith K f` | `K < 1`, and `f` shrinks every distance at least by the factor `K` |
| `dist x y` | the distance `\|x - y\|` for real numbers |

The route in one picture. One sweep turns the pair `(z1, z2)` into a pair that depends on `z2` only:

| | First impulse | Second impulse |
|---|---|---|
| before the sweep | `z1` (never read) | `y` |
| after the sweep | `respond a b q1 y` | `sweep a b d q1 q2 y` |

So the second impulse is an iteration of one real function, and the first impulse follows it one step later.

---

## Part 1 · `comp_iff_max` and `pgs_fixed_iff` (milestones 1 and 2)

Statements: `Comp z (a * z + w)` holds exactly when `z = max 0 (-w / a)`, and a sweep leaves `z` unchanged exactly
when `z` solves the LCP. Milestone 1 is E191 with a factor `a > 0`. Milestone 2 applies it to each contact.

### Opening a statement

**R1 · `unfold D`** changes the **goal**: it replaces a defined name by its body. Placeholders: `(c y : ℝ)`, and
`Within` defined by `def Within (c y : ℝ) : Prop := 0 ≤ y ∧ y ≤ c`.

| Before | After `unfold Within` |
|---|---|
| `⊢ Within c y` | `⊢ 0 ≤ y ∧ y ≤ c` |

**R2 · `constructor`** changes the **goal list**: an `↔` becomes one goal per direction. Placeholders:
`(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R3 · `rintro ⟨ha, hb⟩`** changes the **goal and the context**: it introduces the hypothesis of an implication and
splits its `∧` into named parts. Use three names for `A ∧ B ∧ C`. Placeholders: `(A B G : Prop)`.

| Before | After |
|---|---|
| `⊢ A ∧ B → G` | `ha : A, hb : B ⊢ G` |

### Case splits and `max`

**R4 · `rcases mul_eq_zero.mp h with h0 | h0`** changes the **goal list**. The lemma is
`mul_eq_zero : a * b = 0 ↔ a = 0 ∨ b = 0`. Placeholders: `(x y : ℝ) (Q : Prop) (h : x * y = 0)`.

| Before | After |
|---|---|
| `h : x * y = 0 ⊢ Q` | `h0 : x = 0 ⊢ Q`, `h0 : y = 0 ⊢ Q` |

**R5 · `rcases le_total x y with hxy | hxy`** changes the **goal list**. The lemma is
`le_total x y : x ≤ y ∨ y ≤ x`; with `0` for `y` it splits on the sign of `x`. Placeholders: `(x y : ℝ) (Q : Prop)`.

| Before | After |
|---|---|
| `⊢ Q` | `hxy : x ≤ y ⊢ Q`, `hxy : y ≤ x ⊢ Q` |

**R6 · `rw [max_eq_left hyx]`, `rw [max_eq_right hxy]`** change the **goal**, or with `at h` the **context**: a
`max` becomes its larger side. Placeholders: `(x y : ℝ)`, and `hyx : y ≤ x` or `hxy : x ≤ y`.

| Step | Before | After |
|---|---|---|
| `rw [max_eq_left hyx]` | `⊢ P (max x y)` | `⊢ P x` |
| `rw [max_eq_right hxy]` | `⊢ P (max x y)` | `⊢ P y` |

### Quotients

**R7 · `div_nonneg`, `div_nonpos_of_nonpos_of_nonneg`** change the **context**: the sign of a quotient. The second
argument is `0 ≤ m`, which is `hm.le` for `hm : 0 < m`. `(by linarith)` can stand for the first argument `hx`, but only
where Lean already knows the numerator `x`: write the type after `h :` as below, or use the term inside
`rw [max_eq_right (…)]` (R6), where the `max` shows it. Placeholders: `(x m : ℝ) (hm : 0 < m)`.

| Step | Before | After |
|---|---|---|
| `have h : 0 ≤ x / m := div_nonneg hx hm.le` | `hx : 0 ≤ x ⊢ G` | `h : 0 ≤ x / m ⊢ G` |
| `have h : x / m ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx hm.le` | `hx : x ≤ 0 ⊢ G` | `h : x / m ≤ 0 ⊢ G` |

**R8 · `rw [eq_div_iff hm.ne']`** changes the **goal**: it multiplies out a denominator. `hm.ne'` is `m ≠ 0`.
Placeholders: `(x y m : ℝ) (hm : 0 < m)`.

| Before | After |
|---|---|
| `⊢ x = y / m` | `⊢ x * m = y` |

**R9 · `field_simp`** changes the **goal**: it clears denominators that are nonzero by a hypothesis such as
`hm : 0 < m`. `ring` finishes what is left. Sometimes `field_simp` closes the goal alone; then Lean reports an
error at the following `ring`, and you delete that line. Placeholders: `(x y m : ℝ) (hm : 0 < m)`.

| Before | After |
|---|---|
| `⊢ m * (x / m) + y = y + x` | `⊢ x + y = y + x` |

**R10 · `linarith`** **closes** a goal `s ≤ t`, `s < t` or `s = t` that follows from the hypotheses by adding them
and scaling them by numbers. `linarith [sq_nonneg x]` also uses the fact `0 ≤ x ^ 2`. Placeholders: `(x y : ℝ)`.

| Before | After |
|---|---|
| `h1 : x + y = 0, h2 : 0 ≤ y ⊢ x ≤ 0` | no goals |

### Maps on pairs

**R11 · `have e : s = t := by ring`, then `rw [e]`** changes the **context**, then the **goal**: it regroups an
expression into the shape a lemma needs. Placeholders: `(x y z : ℝ)`.

| Before | After `have` | After `rw [e]` |
|---|---|---|
| `⊢ P (x + y + z)` | `e : x + y + z = x + (z + y) ⊢ P (x + y + z)` | `⊢ P (x + (z + y))` |

**R12 · `rw [lem hm]`** with an `↔` lemma changes the **goal**: the left proposition becomes the right one,
anywhere in the goal. Milestone 1 is such a lemma. Placeholders: `(A B : ℝ → Prop) (C : Prop) (m : ℝ)`,
`lem : 0 < m → (A m ↔ B m)` and `hm : 0 < m`.

| Before | After |
|---|---|
| `⊢ A m ∧ C` | `⊢ B m ∧ C` |

**R13 · `simp only [f, Prod.ext_iff]`** changes the **goal**: an equation of pairs becomes one equation per part. It
unfolds `f`, and every `let` in `f` is replaced by its value. Placeholders: `(p : ℝ × ℝ)`, and `turn` defined by
`let u := p.2 + 1; (u, 3 * u)`.

| Before | After |
|---|---|
| `⊢ turn p = p` | `⊢ p.2 + 1 = p.1 ∧ 3 * (p.2 + 1) = p.2` |

---

## Part 2 · `respond_close` and `sweep_contracting` (milestones 3 and 4)

Statements: `respond` changes by at most `|b| / m` times the change of `y`, and `sweep` is a contraction with
constant `b ^ 2 / (a * d)`. The constant is below 1 because `0 < a * d - b ^ 2`.

### Absolute values

**R15 · `rw [max_comm c]`** changes the **goal**: `max c x` becomes `max x c`. With two such terms, write
`rw [max_comm c, max_comm c]`: each use fixes its own `x`. Placeholders: `(x c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (max c x)` | `⊢ P (max x c)` |

**R16 · `refine (abs_max_sub_max_le_abs _ _ _).trans ?_`** changes the **goal**. The lemma is
`|max a c - max b c| ≤ |a - b|`, and `.trans` continues from its right side. Placeholders: `(x y c r : ℝ)`.

| Before | After |
|---|---|
| `⊢ \|max x c - max y c\| ≤ r` | `⊢ \|x - y\| ≤ r` |

**R17 · `rw [abs_mul, abs_neg, abs_div, abs_of_pos hm]`** changes the **goal**: the absolute value moves to the
factors. Placeholders: `(c m x : ℝ) (hm : 0 < m)`.

| Before | After `rw [abs_mul]` | After `rw [abs_neg]` | After `rw [abs_div]` | After `rw [abs_of_pos hm]` |
|---|---|---|---|---|
| `⊢ P \|-(c / m) * x\|` | `⊢ P (\|(-(c / m))\| * \|x\|)` | `⊢ P (\|c / m\| * \|x\|)` | `⊢ P (\|c\| / \|m\| * \|x\|)` | `⊢ P (\|c\| / m * \|x\|)` |

**R18 · `calc`** changes the **goal list**: one goal per link. Write `calc a ≤ b := proof`, then `_ ≤ c := proof` on
the next line, where `_` is the previous right side. Placeholders: `(a b c d : ℝ)`.

| Before | After |
|---|---|
| `⊢ a ≤ d` | `⊢ a ≤ b`, `⊢ b ≤ c`, `⊢ c = d` |

**R19 · `refine mul_le_mul_of_nonneg_left ?_ hc`** changes the **goal**: it cancels the common left factor `c`. As a
`calc` link: `mul_le_mul_of_nonneg_left h (by positivity)`. Placeholders: `(a b c : ℝ) (hc : 0 ≤ c)`.

| Before | After |
|---|---|
| `⊢ c * a ≤ c * b` | `⊢ a ≤ b` |

**R20 · `rw [← sq_abs x]`** changes the **goal**. The lemma is `|x| ^ 2 = x ^ 2`, used from right to left, so that both
sides of an equation speak about `|x|`. Placeholders: `(x : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (x ^ 2)` | `⊢ P (\|x\| ^ 2)` |

**R21 · `positivity`** **closes** `0 ≤ e` or `0 < e` when the signs of the parts show it: squares, absolute values, and
products and quotients of such terms. Placeholders: `(x m n : ℝ) (hm : 0 < m) (hn : 0 < n)`.

| Before | After |
|---|---|
| `hm : 0 < m, hn : 0 < n ⊢ 0 ≤ x ^ 2 / (m * n)` | no goals |

### Contractions

**R22 · `constructor`** on `ContractingWith K f` changes the **goal list**: the constant, then the Lipschitz bound.
Placeholders: `(K : NNReal) (f : ℝ → ℝ)`.

| Before | After |
|---|---|
| `⊢ ContractingWith K f` | `⊢ K < 1`, `⊢ LipschitzWith K f` |

**R23 · `rw [Real.toNNReal_lt_one]`, then `rw [div_lt_one hm]`** changes the **goal**: a bound on the packed
constant becomes a bound between real numbers. `(by positivity)` can stand for `hm`. Placeholders: `(x m : ℝ) (hm : 0 < m)`.

| Before | After `rw [Real.toNNReal_lt_one]` | After `rw [div_lt_one hm]` |
|---|---|---|
| `⊢ (x / m).toNNReal < 1` | `⊢ x / m < 1` | `⊢ x < m` |

**R24 · `refine LipschitzWith.of_dist_le_mul fun x y => ?_`** changes the **goal and the context**: one inequality
for two arbitrary points. Placeholders: `(K : NNReal) (f : ℝ → ℝ)`.

| Before | After |
|---|---|
| `⊢ LipschitzWith K f` | `x y : ℝ ⊢ dist (f x) (f y) ≤ ↑K * dist x y` |

**R25 · `rw [Real.coe_toNNReal _ hc]`, then `rw [Real.dist_eq]`** changes the **goal**: the packed constant becomes the
number itself, because it is `≥ 0`; a distance becomes an absolute value. `rw [Real.dist_eq]` rewrites one pair of
points, so use it once per pair. `(by positivity)` can stand for `hc`. Placeholders: `(c x y : ℝ) (hc : 0 ≤ c)`.

| Before | After `rw [Real.coe_toNNReal _ hc]` | After `rw [Real.dist_eq]` |
|---|---|---|
| `⊢ P (↑c.toNNReal * dist x y)` | `⊢ P (c * dist x y)` | `⊢ P (c * \|x - y\|)` |

---

## Part 3 · `iterate_snd` (milestone 5)

Statement: the second part of `k` sweeps from `z0` is `k` rounds of `sweep` from `z0.2`.

**R27 · `induction k with`** changes the **goal list**: the claim for `0`, and the claim for `k + 1` with the
hypothesis `ih` for `k`. Write each case as `| zero => …` and `| succ k ih => …`; the guide uses `?_` there, which leaves
the case as a goal. Placeholders: `(P : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P k` | `⊢ P 0`, `ih : P k ⊢ P (k + 1)` |

**R28 · `rw [Function.iterate_succ_apply']`** changes the **goal**: it brings the last round to the front. Without the
`'` the lemma brings out the first round instead, `f^[k] (f x)`. For a term under `fun k => …`, use
`simp only [Function.iterate_succ_apply']`. Placeholders: `(f : ℝ → ℝ) (k : ℕ) (x : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (f^[k + 1] x)` | `⊢ P (f (f^[k] x))` |

---

## Part 4 · `pgs_converges`

Statement: some `z` solves `LCP2`, and the sweeps from every start `z0` tend to it. The second part of `z` comes from
Banach's theorem (R26), the first part is the response to it.

### The candidate

**R29 · `pos_of_mul_pos_right`** changes the **context**: if a product and its first factor are positive, so is the
second factor. Placeholders: `(x y : ℝ) (hxy : 0 < x * y) (hx : 0 < x)`.

| Before | After `have h := pos_of_mul_pos_right hxy hx.le` |
|---|---|
| `hxy : 0 < x * y, hx : 0 < x ⊢ G` | `h : 0 < y ⊢ G` |

**R26 · Banach's fixed point theorem** changes the **context**. For `hf : ContractingWith K f`, `hf.fixedPoint` is a
number, `hf.fixedPoint_isFixedPt` proves that `f` does not move it, and `hf.tendsto_iterate_fixedPoint` proves that
every iteration tends to it. `obtain` gives the number a short name:

```lean
obtain ⟨x, hx, hlim⟩ : ∃ x, f x = x ∧ ∀ x0, Tendsto (fun k => f^[k] x0) atTop (𝓝 x) :=
  ⟨hf.fixedPoint, hf.fixedPoint_isFixedPt, hf.tendsto_iterate_fixedPoint⟩
```

| Before | After |
|---|---|
| `hf : ContractingWith K f ⊢ G` | `hx : f x = x, hlim : ∀ (x0 : ℝ), Tendsto (fun k => f^[k] x0) atTop (𝓝 x) ⊢ G` |

**R14 · `exact Prod.ext h1 h2`** **closes** an equation of pairs from one equation per part. A part that holds by
definition is `rfl`. Placeholders: `(p q : ℝ × ℝ)`.

| Before | After |
|---|---|
| `h1 : p.1 = q.1, h2 : p.2 = q.2 ⊢ p = q` | no goals |

### Limits

**R30 · `fun_prop`** **closes** `Continuous f` when `f` is built from continuous pieces: `+`, `*`, `max`, division by a
constant. It does not look inside your own definitions, so `unfold` them first (R1). Placeholders: `(c : ℝ)`.

| Before | After |
|---|---|
| `⊢ Continuous fun x => max (c * x) (x / 2)` | no goals |

**R31 · `exact (hc.tendsto y).comp hu`** **closes** a goal about a continuous function of a convergent sequence. The goal
may have this form only by definition, as in the second row, where `turn` is the function of R13 and `f` is
`fun x => x + 1`: you need not unfold anything. Placeholders: `(f : ℝ → ℝ) (u : ℕ → ℝ) (p : ℕ → ℝ × ℝ) (y : ℝ)
(hc : Continuous f)`.

| Before | After |
|---|---|
| `hu : Tendsto u atTop (𝓝 y) ⊢ Tendsto (fun k => f (u k)) atTop (𝓝 (f y))` | no goals |
| `hu : Tendsto (fun k => (p k).2) atTop (𝓝 y) ⊢ Tendsto (fun k => (turn (p k)).1) atTop (𝓝 (y + 1))` | no goals |

**R32 · `tendsto_add_atTop_iff_nat 1`** says that `fun n => u (n + 1)` and `u` have the same limits. `rw [← …]` changes the
**goal**. As a term, `(tendsto_add_atTop_iff_nat 1).mpr hu` shifts a limit you already have. Placeholders:
`(u : ℕ → ℝ × ℝ) (z : ℝ × ℝ)`; any type with limits works.

| Before | After `rw [← tendsto_add_atTop_iff_nat 1]` |
|---|---|
| `⊢ Tendsto (fun k => u k) atTop (𝓝 z)` | `⊢ Tendsto (fun n => u (n + 1)) atTop (𝓝 z)` |

**R33 · `h1.prodMk_nhds h2`** **closes** the limit of a sequence of pairs from the limits of its parts.
Placeholders: `(u : ℕ → ℝ × ℝ) (x y : ℝ)`, `h1 : Tendsto (fun k => (u k).1) atTop (𝓝 x)` and
`h2 : Tendsto (fun k => (u k).2) atTop (𝓝 y)`.

| Before | After |
|---|---|
| `⊢ Tendsto (fun k => u k) atTop (𝓝 (x, y))` | no goals |

### Worked combinations (W1–W4, on other objects)

**W1: a factor that is 0 gives a quotient.** From `1 ≤ x` and `x * (m * x - 4) = 0`, R4 gives two cases. `linarith`
refutes `x = 0`. In the other case R8 clears the denominator, and `linarith` closes the goal:

```lean-goal
⊢ x = 4 / m
⊢ x * m = 4
```

**W2: a contraction from its formula.** For `third x = 1 / 3 * x + 5`, R22 and R23 handle the constant. R24 and R25 turn
the Lipschitz goal into plain numbers. The difference is then written as a product (R11), and R17 finishes:

```lean-goal
⊢ LipschitzWith (1 / 3).toNNReal third
⊢ dist (third x) (third y) ≤ ↑(1 / 3).toNNReal * dist x y
⊢ |third x - third y| ≤ 1 / 3 * |x - y|
```

**W3: induction on the number of rounds.** `plusTwo x = x + 2` satisfies `plusTwo^[k] x = x + 2 * k`. In the step, R28
exposes the last round, and `ih` replaces the rounds before it:

```lean-goal
⊢ plusTwo^[k + 1] x = x + 2 * ↑(k + 1)
⊢ plusTwo (plusTwo^[k] x) = x + 2 * ↑(k + 1)
⊢ plusTwo (x + 2 * ↑k) = x + 2 * ↑(k + 1)
```

**W4: a limit that is visible only after one step.** `u 0` is unknown, but `u (k + 1) = v k ^ 2`, and `v` tends to `y`.
Shift the goal (R32), rewrite, then use continuity (R31):

```lean-goal
⊢ Tendsto u atTop (𝓝 (y ^ 2))
⊢ Tendsto (fun n => u (n + 1)) atTop (𝓝 (y ^ 2))
⊢ Tendsto (fun n => v n ^ 2) atTop (𝓝 (y ^ 2))
```

---

## Traps

- `have h := div_nonneg (by linarith) ha.le` fails with "linarith failed to find a contradiction" and a hypothesis such as
  `a✝ : ?m.25 < 0`. The `?m.25` is the numerator, which Lean does not know yet. Write the type (R7).
- `pgs` as a map on pairs has no contraction bound with this constant in the usual distance on `ℝ × ℝ`: if `|b| > a`, the
  first impulse can move more than the second one did. Work with the second impulse alone.
- The first impulse of `z0` is arbitrary, so `((pgs …)^[k] z0).1` is not a function of `sweep` at `k = 0`. State `h1` with
  `k + 1`, then shift (R32).
- The bound uses `b ^ 2 < a * d`, not `|b| < a` and `|b| < d`. Two factors `|b| / a` and `|b| / d` can be on different sides
  of 1; only their product matters. So do not try to prove that each contact alone contracts.
- `abs_max_sub_max_le_abs` needs the common term on the right of `max`. Here `0` is on the left, so use R15 first.
- Milestone 1 does not match `a * z.1 + b * z.2 + q1`: Lean reads it as `(a * z.1 + b * z.2) + q1`. Regroup first (R11).
- `rw` cannot rewrite under `fun k => …`, because `k` is bound there. Use `simp only [iterate_snd]`.
- `linarith` does not evaluate `max`, does not split products, and does not clear denominators. Use R6, R4 and R8 first.
- The solution is unique, although the theorem does not say it: by milestone 2 a sweep leaves every solution unchanged, so
  the sweeps that start there tend to it, and a sequence has only one limit. M399 proves uniqueness for `n` contacts.
- The model has exact real numbers and no friction. It says nothing about stopping after finitely many sweeps, as an
  engine does. Per sweep, the error of the second impulse shrinks at least by the factor `b ^ 2 / (a * d)`; the
  `max` can make it shrink faster.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| open a definition | `unfold Comp` | R1 |
| `A ↔ B` → two implications | `constructor` | R2 |
| `A ∧ B ∧ C → G` → named parts | `rintro ⟨hz, hv, h⟩` | R3 |
| `x * y = 0` → two cases | `rcases mul_eq_zero.mp h with h0 \| h0` | R4 |
| split on the sign of `w` | `rcases le_total w 0 with hw \| hw` | R5 |
| evaluate a `max` | `rw [max_eq_left h]`, `rw [max_eq_right h]` | R6 |
| sign of `-w / a` | `have h : 0 ≤ -w / a := div_nonneg (by linarith) ha.le`, `have h : -w / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le` | R7 |
| prove `z = u / a` | `rw [eq_div_iff ha.ne']` | R8 |
| clear denominators | `field_simp`, then `ring` if a goal is left | R9 |
| linear goal | `linarith`, `linarith [sq_nonneg b]` | R10 |
| regroup a sum | `have e : s = t := by ring`, then `rw [e]` | R11 |
| use milestone 1 in a goal | `rw [comp_iff_max ha]` | R12 |
| `pgs … z = z` → two equations | `simp only [pgs, Prod.ext_iff]` | R13 |
| prove an equation of pairs | `Prod.ext h1 h2` | R14 |
| `max 0 x` → `max x 0` | `rw [max_comm 0]` | R15 |
| difference of two `max` | `refine (abs_max_sub_max_le_abs _ _ _).trans ?_` | R16 |
| absolute value of a product | `rw [abs_mul, abs_neg, abs_div, abs_of_pos hm]` | R17 |
| chain inequalities | `calc a ≤ b := …` then `_ ≤ c := …` | R18 |
| cancel a left factor | `mul_le_mul_of_nonneg_left h hc` | R19 |
| `b ^ 2` → `\|b\| ^ 2` | `rw [← sq_abs b]` | R20 |
| a sign from the shape | `positivity` | R21 |
| contraction → constant and Lipschitz bound | `constructor` | R22 |
| packed constant below 1 | `rw [Real.toNNReal_lt_one, div_lt_one hm]` | R23 |
| Lipschitz → two points | `refine LipschitzWith.of_dist_le_mul fun x y => ?_` | R24 |
| packed constant and `dist` → numbers | `rw [Real.coe_toNNReal _ hc, Real.dist_eq, Real.dist_eq]` | R25 |
| fixed point and its limits | `hf.fixedPoint`, `hf.fixedPoint_isFixedPt`, `hf.tendsto_iterate_fixedPoint` | R26 |
| induction on the sweeps | `induction k with` | R27 |
| last round to the front | `rw [Function.iterate_succ_apply']` | R28 |
| `0 < d` from `0 < a * d` | `pos_of_mul_pos_right h ha.le` | R29 |
| continuity | `unfold respond; fun_prop` | R30 |
| limit through a continuous function | `(hc.tendsto y).comp hu` | R31 |
| shift a limit by one step | `rw [← tendsto_add_atTop_iff_nat 1]`, `(tendsto_add_atTop_iff_nat 1).mpr hu` | R32 |
| limit of a pair | `h1.prodMk_nhds h2` | R33 |
