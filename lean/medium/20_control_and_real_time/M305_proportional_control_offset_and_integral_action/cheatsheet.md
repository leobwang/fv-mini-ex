# M305 · Proportional control leaves an offset; integral action removes it: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** Mathlib's limits of sequences (`Tendsto`),
continuity, equations between pairs, and these words from control:

- The *plant* is the system being steered; here it is a position `x`. The controller sends it a *command* `u`.
  A *gain* (`Kp`, `Ki`) is the constant factor by which the controller multiplies the error.
- The *setpoint* `r` is the position you want. The *error* is `r - x`. The *disturbance* `w` is a constant push
  that the controller does not know.
- An *equilibrium* is a state that one step leaves alone. If a run converges and the step is continuous, its
  limit is an equilibrium.
- The *steady-state offset* is the distance that remains between the limit and the setpoint. P control has to
  command `-w` to hold the position still, and it commands something only when the error is not 0.
- *P* (proportional) control commands `Kp * (r - x)`. *PI* control adds the value `z` of an integrator.
- An *integrator* sums past errors, here times `Ki`. It stands still only when the error is 0, and it can
  hold the command `-w` while the error is 0. This is why PI control has no offset once it has settled.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ H` is a proof state: hypotheses `Γ`, goal `H`. A cell shows only the hypotheses that change.
- `G (…)` is "the rest of your goal" (`G : ℝ → Prop`). The step changes only the part inside `G (…)`, wherever it
  sits in a larger goal.
- `T : Prop` is a goal that the step leaves alone.
- Placeholders are written as Lean binders, such as `(a b : ℝ)`. A bracket such as `[TopologicalSpace F]` is a
  requirement on the type `F` (a *type class*): limits make sense in it. `ℝ` and `ℝ × ℝ` qualify.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Tendsto u atTop (𝓝 a)` | the sequence `u : ℕ → ℝ` converges to `a`. `atTop` says "as the index grows"; `𝓝 a` says "close to `a`". In Part 3, `u : ℕ → ℝ × ℝ` is a sequence of pairs and `a` is a pair: then both coordinates converge |
| `fun k => u k` | the same sequence as `u` |
| `pState Kp r w x0` | the whole run, a sequence `ℕ → ℝ`. `pState Kp r w x0 k` is one position |
| `ℝ × ℝ`, `s.1`, `s.2` | pairs of reals, and the two coordinates of `s` |
| `piState Kp Ki r w s0` | the whole run of PI control, a sequence of pairs `ℕ → ℝ × ℝ` |
| `Continuous f` | the function `f` is continuous (in Part 3, from pairs to pairs): if `u k` converges to `a`, then `f (u k)` converges to `f a` |
| `¬A` | `A → False` |
| `a ≠ b` | `a = b → False` |
| `f ∘ u` | the sequence `fun k => f (u k)` |

---

## Part 1 · `p_settles_at_offset`

Statement: for `0 < Kp < 2`, `Tendsto (pState Kp r w x0) atTop (𝓝 (r + w / Kp))`. The position converges to a
point that is `w / Kp` away from the setpoint. First find a formula for `pState … k` (R1–R4), then take its limit
(R5–R11).

### A formula for a recursion

The guide's own recursion is a water tank that starts at level `u`. Each hour half of the water leaks out and
`v` flows in: `tank u v 0 = u` and `tank u v (k + 1) = tank u v k / 2 + v`.

**R1 · `induction k with`** changes the **goal list and the context**: one goal for `0`, and one for `k + 1` with
the claim for `k` as `ih`. Write `| zero => …` and `| succ k ih => …` below it. Placeholders: `(G : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ G k` | `⊢ G 0`, `k : ℕ, ih : G k ⊢ G (k + 1)` |

**R2 · `rw [f]`** for a recursive `f` changes the **goal**: `f` at `0` or at `k + 1` becomes the matching line of
the definition. Placeholders: `(u v : ℝ) (k : ℕ)`.

| Before | After `rw [tank]` |
|---|---|
| `⊢ G (tank u v 0)` | `⊢ G u` |
| `⊢ G (tank u v (k + 1))` | `⊢ G (tank u v k / 2 + v)` |

**R3 · `field_simp`** changes the **goal**: it multiplies an equation out until no `/ c` is left. It needs
`c ≠ 0`, and finds it from `0 < c` or `c ≠ 0` in the context. Placeholders: `(a b c d : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `⊢ a + b / c = d` | `⊢ a * c + b = c * d` |

**R4 · `ring`** **closes** an equation between polynomials. It knows `c ^ 0 = 1` and `c ^ (k + 1) = c ^ k * c`,
and it treats `c ^ k` as an unknown. It does not use hypotheses. Placeholders: `(a c : ℝ) (k : ℕ)`.

| Before | After |
|---|---|
| `⊢ a + c ^ (k + 1) * a = c * (c ^ k * a) + c ^ 0 * a` | no goals |

### Limits of powers

**R5 · `rw [tendsto_pow_atTop_nhds_zero_iff]`** changes the **goal**: the powers of `c` converge to 0 exactly
when `|c| < 1`. Placeholders: `(c : ℝ)`.

| Before | After |
|---|---|
| `⊢ Tendsto (fun k => c ^ k) atTop (𝓝 0)` | `⊢ \|c\| < 1` |

**R6 · `rw [abs_lt]`** changes the **goal**: a bound on `|a|` becomes two inequalities. Placeholders:
`(a b : ℝ)`. Split them with `constructor`.

| Before | After |
|---|---|
| `⊢ \|a\| < b` | `⊢ -b < a ∧ a < b` |

**R7 · `linarith`** **closes** a goal `=`, `<`, `≤` or `False` that follows from the hypotheses by adding them up
with constant factors. A product of two variables counts as one unknown. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `h1 : a < 3, h2 : b = 2 * a ⊢ b - 1 < 5` | no goals |

### Limits of formulas

**R8 · `rw [funext h]`** changes the **goal**: with `h : ∀ k, u k = …` it replaces the sequence `u` itself by its
formula. `funext h` is the equation `u = fun k => …`. Placeholders: `(u e : ℕ → ℝ) (G : (ℕ → ℝ) → Prop)`.

| Before | After |
|---|---|
| `h : ∀ (k : ℕ), u k = e k + 1 ⊢ G u` | `⊢ G fun x => e x + 1` |

**R9 · `hu.mul_const b`** is the lemma `Filter.Tendsto.mul_const`: multiplying a sequence by `b` on the right
multiplies its limit by `b`. With `have` it changes the **context**. Placeholders: `(u : ℕ → ℝ) (a b : ℝ)`.

| Before | After `have h := hu.mul_const b` |
|---|---|
| `hu : Tendsto u atTop (𝓝 a) ⊢ T` | `h : Tendsto (fun x => u x * b) atTop (𝓝 (a * b)) ⊢ T` |

**R10 · `hu.const_add b`** is the lemma `Filter.Tendsto.const_add`: adding `b` on the left adds `b` to the limit.
With `have` it changes the **context**. Placeholders: `(u : ℕ → ℝ) (a b : ℝ)`.

| Before | After `have h := hu.const_add b` |
|---|---|
| `hu : Tendsto u atTop (𝓝 a) ⊢ T` | `h : Tendsto (fun x => b + u x) atTop (𝓝 (b + a)) ⊢ T` |

**R11 · `rw [zero_mul, add_zero] at h`** changes the **context**: it simplifies the value in `h`.
Placeholders: `(a b : ℝ)`.

| Before | After `rw [zero_mul] at h` | After `rw [add_zero] at h` |
|---|---|---|
| `h : G (b + 0 * a) ⊢ G b` | `h : G (b + 0) ⊢ G b` | `h : G b ⊢ G b` |

### Worked combinations (W1–W3, on objects that are not the exercise's)

**W1: a formula for the tank.** On paper: the level `2 * v` stays put, since half of it is `v`. Put
`level = 2 * v + d` into one step: the new level is `2 * v + d / 2`. So the distance `d` is multiplied by `1 / 2`
each hour. The induction (R1) has these two goals, and `rw [tank]`, `rw [ih]`, `ring` finish them:

```lean-goal
⊢ tank u v 0 = 2 * v + (1 / 2) ^ 0 * (u - 2 * v)
⊢ tank u v (k + 1) = 2 * v + (1 / 2) ^ (k + 1) * (u - 2 * v)
```

**W2: a variable below the line.** `ring` cannot cancel `c * (b / c)`, because that needs `c ≠ 0`. Use
`field_simp` first, then `ring`:

```lean-goal
⊢ a - c * (a + b / c) + b = a - c * a
⊢ a - (a * c + b) + b = a * (1 - c)
```

**W3: the limit of a formula.** To prove `Tendsto (fun k => a + (-1 / 3) ^ k * b) atTop (𝓝 a)`, first get
`hpow : Tendsto (fun k => (-1 / 3) ^ k) atTop (𝓝 0)` (R5–R7). Then `have h := (hpow.mul_const b).const_add a`
builds the formula from the inside out, and R11 tidies the value:

| Before | After `rw [zero_mul, add_zero] at h` |
|---|---|
| `h : Tendsto (fun x => a + (-1 / 3) ^ x * b) atTop (𝓝 (a + 0 * b)) ⊢ Tendsto (fun k => a + (-1 / 3) ^ k * b) atTop (𝓝 a)` | `h : Tendsto (fun x => a + (-1 / 3) ^ x * b) atTop (𝓝 a) ⊢ Tendsto (fun k => a + (-1 / 3) ^ k * b) atTop (𝓝 a)` |

---

## Part 2 · `p_misses_setpoint`

Statement: if also `w ≠ 0`, then `¬ Tendsto (pState Kp r w x0) atTop (𝓝 r)`. The run does not converge to the
setpoint. Part 1 gives one limit and the assumption gives another, and a sequence has only one.

**R12 · `intro h`** on `¬A` changes the **goal and the context**. Placeholders: `(A : Prop)`.

| Before | After |
|---|---|
| `⊢ ¬A` | `h : A ⊢ False` |

**R13 · `tendsto_nhds_unique h1 h2`** is a fact: two limits of the same sequence are equal. With `have` it
changes the **context**. Placeholders: `(u : ℕ → ℝ) (a b : ℝ)`; `ℝ × ℝ` works too.

| Before | After `have heq := tendsto_nhds_unique h1 h2` |
|---|---|
| `h1 : Tendsto u atTop (𝓝 a), h2 : Tendsto u atTop (𝓝 b) ⊢ T` | `heq : a = b ⊢ T` |

**R14 · `div_ne_zero`** changes the **goal list**: a quotient is not 0 when both parts are not 0. Give the two
facts directly as `div_ne_zero ha hb'`. For `hb : 0 < b`, `hb.ne'` is a proof of `b ≠ 0`. Placeholders:
`(a b : ℝ)`.

| Before | After `refine div_ne_zero ?_ ?_` |
|---|---|
| `⊢ a / b ≠ 0` | `⊢ a ≠ 0`, `⊢ b ≠ 0` |

**R15 · `apply h`** with `h : a ≠ 0` changes the **goal**: to contradict `a ≠ 0`, prove `a = 0`. Placeholders:
`(a : ℝ)`.

| Before | After |
|---|---|
| `h : a ≠ 0 ⊢ False` | `h : a ≠ 0 ⊢ a = 0` |

---

## Part 3 · `pi_settles_only_at_setpoint`

Statement: if `Ki ≠ 0` and a run of PI control converges to the pair `s`, then `s.1 = r ∧ s.2 = -w`. The position
settles at the setpoint, and the integrator settles at the value that cancels the push. First show that one step
leaves `s` alone (R16–R18, R13), then solve the two equations (R19–R21).

**R16 · `unfold f`, then `fun_prop`** **closes** `Continuous f`. `unfold` replaces `f` by its body, and
`fun_prop` proves continuity of anything built from `+`, `-`, `*`, pairs and coordinates. The example is
`shear c p = (p.1 + c * p.2, p.2 + p.1 * p.1)`. Placeholders: `(c : ℝ)`.

| Before | After `unfold shear` | After `fun_prop` |
|---|---|---|
| `⊢ Continuous (shear c)` | `⊢ Continuous fun p => (p.1 + c * p.2, p.2 + p.1 * p.1)` | no goals |

**R17 · `(hc.tendsto a).comp hu`** is a fact: a continuous `f` sends a sequence with limit `a` to one with limit
`f a`. State the type in the `have`; otherwise Lean prints the sequence as `f ∘ u`. It changes the **context**.
Placeholders: `{F : Type} [TopologicalSpace F] (f : F → F) (u : ℕ → F) (a : F) (hc : Continuous f)`.

| Before | After `have h : Tendsto (fun k => f (u k)) atTop (𝓝 (f a)) := (hc.tendsto a).comp hu` |
|---|---|
| `hu : Tendsto u atTop (𝓝 a) ⊢ T` | `h : Tendsto (fun k => f (u k)) atTop (𝓝 (f a)) ⊢ T` |

**R18 · `hu.comp (tendsto_add_atTop_nat 1)`** is a fact: starting one step later does not change the limit. It
changes the **context**. Placeholders: `{F : Type} [TopologicalSpace F] (u : ℕ → F) (a : F)`.

| Before | After `have h : Tendsto (fun k => u (k + 1)) atTop (𝓝 a) := hu.comp (tendsto_add_atTop_nat 1)` |
|---|---|
| `hu : Tendsto u atTop (𝓝 a) ⊢ T` | `h : Tendsto (fun k => u (k + 1)) atTop (𝓝 a) ⊢ T` |

**R19 · `simp only [f, Prod.ext_iff] at h`** changes the **context**: `Prod.ext_iff` says two pairs are equal
exactly when both coordinates are. The name `f` unfolds the pair on the left. Placeholders:
`(c : ℝ) (p q : ℝ × ℝ)`.

| Before | After `simp only [shear, Prod.ext_iff] at h` |
|---|---|
| `h : shear c p = q ⊢ T` | `h : p.1 + c * p.2 = q.1 ∧ p.2 + p.1 * p.1 = q.2 ⊢ T` |

**R20 · `obtain ⟨h1, h2⟩ := h`** changes the **context**: it splits an `∧`. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ⊢ T` | `h1 : A, h2 : B ⊢ T` |

**R21 · `mul_eq_zero`, then `resolve_left`** use a product that is 0. `mul_eq_zero` says one factor is 0, and
`h.resolve_left ha` rules out the first one with `ha : a ≠ 0`. As one term: `(mul_eq_zero.mp h).resolve_left ha`,
where `.mp` uses the `↔` from left to right. The `rw` changes the **context**, and `exact` **closes** the goal.
Placeholders: `(a b : ℝ) (ha : a ≠ 0)`.

| Before | After `rw [mul_eq_zero] at h` | After `exact h.resolve_left ha` |
|---|---|---|
| `h : a * b = 0 ⊢ b = 0` | `h : a = 0 ∨ b = 0 ⊢ b = 0` | no goals |

### Worked combinations (W4–W5, on objects that are not the exercise's)

**W4: a limit is left alone by one step.** If the tank's level converges to `a`, then `a / 2 + v = a`. `h1` comes
from continuity (R17) and `h2` from starting one step later (R18):

| Context | Goal |
|---|---|
| `h1 : Tendsto (fun k => tank u v k / 2 + v) atTop (𝓝 (a / 2 + v))` | |
| `h2 : Tendsto (fun k => tank u v (k + 1)) atTop (𝓝 a)` | `⊢ a / 2 + v = a` |

By definition `tank u v (k + 1)` is `tank u v k / 2 + v`, so both are about the same sequence, and
`exact tendsto_nhds_unique h1 h2` closes the goal (R13). Lean unfolds the definition for you here.

**W5: the pairs that a map leaves alone.** `drift c b p = (p.1 + c * (p.2 - 4), p.2 + p.1 * (p.2 - 4) + p.1 - b)`
with `c ≠ 0`. From `drift c b p = p`, R19 and R20 give two equations. The first gives `c * (p.2 - 4) = 0` by
`linarith`, and R21 gives `h4 : p.2 - 4 = 0`. Then substitute `h4` into the second, and `linarith` finishes:

| Before | After `rw [h4] at h2` |
|---|---|
| `h2 : p.2 + p.1 * (p.2 - 4) + p.1 - b = p.2, h4 : p.2 - 4 = 0 ⊢ p.1 = b` | `h2 : p.2 + p.1 * 0 + p.1 - b = p.2 ⊢ p.1 = b` |

---

## Traps

- `ring` alone fails in the `k + 1` case of Part 1. It leaves terms with `Kp * Kp⁻¹`, because it does not know
  `Kp ≠ 0`. Run `field_simp` first (W2), with `h0 : 0 < Kp` in the context.
- `rw [hclosed]` fails on the goal of Part 1 with "Did not find an occurrence of the pattern". The goal has the
  whole run `pState Kp r w x0`, not `pState Kp r w x0 k`. Use `funext` (R8).
- In `Tendsto`, the formula and the order of its factors must match what R9 and R10 build: `b + u k * a`. If you
  write the formula in another order, use `const_mul` or `add_const`, which work on the other side.
- `fun_prop` does not look inside your definitions. Without `unfold` it reports "No theorems found".
- `linarith` does not use `he : r - s.1 = 0` inside the product `Kp * (r - s.1)`. Rewrite with `he` first (W5).
- `simp [piStep, Prod.ext_iff] at h` also solves and rearranges the equations, so the result looks different from
  the skeleton's checkpoint. `simp only` with the same names keeps their shape.
- Part 3 does not say that PI control converges. That depends on `Kp` and `Ki`; for some gains the run oscillates
  or diverges.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a formula for every `k` | `induction k with`, then `\| zero => …`, `\| succ k ih => …` | R1 |
| unfold one step of a recursion | `rw [f]` | R2 |
| clear `/ c` | `field_simp`, with `0 < c` in the context | R3 |
| polynomial identity | `ring` | R4 |
| `cᵏ → 0` | `rw [tendsto_pow_atTop_nhds_zero_iff, abs_lt]` | R5, R6 |
| linear goal from the hypotheses | `linarith` | R7 |
| replace a whole sequence by its formula | `rw [funext h]` | R8 |
| limit of `b + u k * a` | `(hu.mul_const a).const_add b` | R9, R10 |
| `b + 0 * a → b` in `h` | `rw [zero_mul, add_zero] at h` | R11 |
| prove `¬A` | `intro h`, then reach `False` | R12 |
| two limits of one sequence | `tendsto_nhds_unique h1 h2` | R13 |
| `a / b ≠ 0` | `div_ne_zero ha hb.ne'` | R14 |
| use `h : a ≠ 0` | `apply h`, then prove `a = 0` | R15 |
| a step map is continuous | `unfold f; fun_prop` | R16 |
| limit of `f (u k)` | `(hc.tendsto a).comp hu` | R17 |
| limit of `u (k + 1)` | `hu.comp (tendsto_add_atTop_nat 1)` | R18 |
| pair equation → two equations | `simp only [f, Prod.ext_iff] at h`, `obtain ⟨h1, h2⟩ := h` | R19, R20 |
| `a * b = 0` with `a ≠ 0` | `(mul_eq_zero.mp h).resolve_left ha` | R21 |
| see the state | infoview | |
