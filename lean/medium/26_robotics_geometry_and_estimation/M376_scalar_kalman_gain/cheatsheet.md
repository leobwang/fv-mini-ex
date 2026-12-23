# M376 · The scalar Kalman gain minimises posterior variance: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** random variables as functions on a measure
space, Mathlib's variance and independence, and proofs that an expression is least by completing the square.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `C` is "the rest of your goal" (`C : ℝ → Prop`). The step changes only the part inside `C (…)`, wherever it
  sits in a larger goal. The exercise uses the letter `P` for a variance.
- `G` is a whole goal that the step leaves alone (`G : Prop`).
- In R6–R9, `Ω` is a type with `[MeasurableSpace Ω]` and `μ : Measure Ω`.
- With `open ProbabilityTheory` (the exercise has it) you can drop the prefix: `variance_const_mul` is
  `ProbabilityTheory.variance_const_mul`.

## Reading the goals

| You see | It means |
|---|---|
| `Ω`, `ω` | the set of outcomes, and one outcome |
| `μ : Measure Ω`, `[IsProbabilityMeasure μ]` | the probability on `Ω`; its total mass is 1 |
| `E : Ω → ℝ` | a random variable: a function from outcomes to numbers |
| `x : Ω → ℝ`, `x ω` | the true position, and its value at the outcome `ω`; a fixed position is a constant function |
| `Var[X; μ]` | the variance of `X` under `μ`, a real number |
| `MemLp X 2 μ` | `X` is square-integrable: `X²` has a finite integral, so the variance is meaningful |
| `X ⟂ᵢ[μ] Y` | `X` and `Y` are independent under `μ` (`IndepFun X Y μ`) |
| `(fun ω => f ω) + fun ω => g ω` | the sum of two **functions**: one `X + Y`, as R8 needs it |
| `fun ω => f ω + g ω` | one function whose values are sums. Equal to the line above, but different text |
| `fun x => K * V x` | the same as `fun ω => K * V ω`: only the bound name differs |

---

## Part 1 · `variance_update_error`

Statement: after an update with gain `K`, the error `update K (x + E) (x + V) - x` has variance
`postVar K Var[E; μ] Var[V; μ]`. The unknown position `x` cancels, and the error is $(1-K)E + KV$.

### Rewriting the error

**R1 · `have h : T := proof`** changes the **context**: it adds `h`. The goal stays the same. Placeholders:
`(T G : Prop)`. If you write it as `have h : T := by …`, indent the proof lines further than `have`.

| Before | After |
|---|---|
| `⊢ G` | `h : T ⊢ G` |

**R2 · `funext ω`** changes the **goal and the context**: two functions are equal when their values at every
`ω` are. Placeholders: `{Ω : Type} (f g : Ω → ℝ)`.

| Before | After |
|---|---|
| `⊢ f = g` | `ω : Ω ⊢ f ω = g ω` |

**R3 · `simp only [D]`** changes the **goal**: it replaces a defined name by its body. Placeholders:
`(a b : ℝ)`, and `D` defined by `def D (a b : ℝ) : ℝ := a - 3 * b`. If the two sides of an equation become
the same text, it also closes the goal.

| Before | After |
|---|---|
| `⊢ C (D a b)` | `⊢ C (a - 3 * b)` |

**R4 · `simp only [Pi.add_apply]`** changes the **goal**: the value of a sum of functions becomes a sum of
numbers. Placeholders: `(f g : Ω → ℝ) (ω : Ω)`. Combine it with R3: `simp only [D, Pi.add_apply]`.

| Before | After |
|---|---|
| `⊢ C ((f + g) ω)` | `⊢ C (f ω + g ω)` |

**R5 · `ring`** **closes** an equation that holds in every commutative ring. It treats anything other than
`+`, `*`, `-`, `^` and numerals as an unknown, and it does not use hypotheses. It closes this goal
(placeholders `(a b c : ℝ)`):

```lean-goal
⊢ a + c * (b - a) - b = (1 - c) * (a - b)
```

### Variance of an independent sum

**R6 · `IndepFun.comp` with `measurable_const_mul`** changes the **context**. Functions of independent
variables are independent: from `hXY : X ⟂ᵢ[μ] Y` and two measurable functions `φ`, `ψ`,
`hXY.comp hφ hψ` proves that `φ ∘ X` and `ψ ∘ Y` are independent. Here `φ` is "multiply by `a`", and
`measurable_const_mul a` proves that it is measurable. Placeholders: `(X Y : Ω → ℝ) (a b : ℝ)`.

| Before | After `have hi : … := hXY.comp (measurable_const_mul a) (measurable_const_mul b)` |
|---|---|
| `hXY : X ⟂ᵢ[μ] Y ⊢ G` | `hi : (fun ω => a * X ω) ⟂ᵢ[μ] fun ω => b * Y ω ⊢ G` |

**R7 · `MemLp.const_mul`** changes the **context**. Lemma: `MemLp X p μ → ∀ a, MemLp (fun ω => a * X ω) p μ`.
You can also pass `hX.const_mul a` directly as an argument (W1). Placeholders:
`(X : Ω → ℝ) (hX : MemLp X 2 μ) (a : ℝ)`.

| Before | After `have hm : … := hX.const_mul a` |
|---|---|
| `hX : MemLp X 2 μ ⊢ G` | `hm : MemLp (fun ω => a * X ω) 2 μ ⊢ G` |

**R8 · `rw [hXY.variance_add hX hY]`** changes the **goal**. The lemma is `IndepFun.variance_add`: for
square-integrable, independent `X` and `Y`, `Var[X + Y; μ] = Var[X; μ] + Var[Y; μ]`. Placeholders:
`(X Y : Ω → ℝ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hXY : X ⟂ᵢ[μ] Y)`.

| Before | After |
|---|---|
| `⊢ C Var[X + Y; μ]` | `⊢ C (Var[X; μ] + Var[Y; μ])` |

**R9 · `rw [variance_const_mul]`** changes the **goal**: a constant factor comes out squared. Placeholders:
`(X : Ω → ℝ) (a : ℝ)`. One `rw` treats one variable; use it again for the next.

| Before | After |
|---|---|
| `⊢ C Var[fun ω => a * X ω; μ]` | `⊢ C (a ^ 2 * Var[X; μ])` |

### Worked combination (not the exercise's objects)

**W1: the variance of `3 X - 2 Y`.** First `h` turns the function into a sum of two functions (R1, R2, R4,
R5), with `-2` as the second constant, and `hi` is R6. Then `rw [h]`, R8 with two R7, R9 twice, `ring`:

```lean-goal
⊢ Var[fun ω => 3 * X ω - 2 * Y ω; μ] = 9 * Var[X; μ] + 4 * Var[Y; μ]
⊢ Var[(fun ω => 3 * X ω) + fun ω => -2 * Y ω; μ] = 9 * Var[X; μ] + 4 * Var[Y; μ]
⊢ Var[fun x => 3 * X x; μ] + Var[fun x => -2 * Y x; μ] = 9 * Var[X; μ] + 4 * Var[Y; μ]
⊢ 3 ^ 2 * Var[X; μ] + (-2) ^ 2 * Var[Y; μ] = 9 * Var[X; μ] + 4 * Var[Y; μ]
```

---

## Part 2 · `postVar_gain_le`

Statement: `postVar (gain P R) P R ≤ postVar K P R` for every real `K`. No calculus: write the right side as
the left side plus a square times `P + R`, then drop that term. It uses R1, R3 and R5 again.

**R10 · `positivity`** **closes** goals of the form `0 < e`, `0 ≤ e` or `e ≠ 0`. It reads the sign of `e` off
its parts: hypotheses such as `ha : 0 < a`, sums and products of positive parts, and even powers, which are
never negative. It closes these three goals (placeholders `(a b c : ℝ) (ha : 0 < a) (hb : 0 < b)`):

```lean-goal
⊢ 0 < a + b
⊢ a + b ≠ 0
⊢ 0 ≤ (a + b) * c ^ 2
```

**R11 · `field_simp`** changes the **goal**: it multiplies an equation out until no `/` is left. Every
denominator must be nonzero. `field_simp` looks for that in the context: `hs : s ≠ 0` works, and so do
positive parts such as `0 < P` and `0 < R` for the denominator `P + R`. Placeholders:
`(a s c : ℝ) (hs : s ≠ 0)`. It does not unfold your definitions: use R3 first. Usually `ring` finishes.

| Before | After |
|---|---|
| `hs : s ≠ 0 ⊢ a / s = c` | `⊢ a = s * c` |

**R12 · `linarith`** **closes** an inequality that follows from the hypotheses by adding them and multiplying
them by numbers. The hypotheses can be equations, so you need not rewrite with `h` first. It does not find the
sign of a square by itself: a fact such as `hs` must be in the context. Placeholders: `(a b s : ℝ)`,
`h : b = a + s`, `hs : 0 ≤ s`. It closes

```lean-goal
⊢ a ≤ b
```

**W2: completing the square.** `a t² - 2 b t` is least at `t = b / a`, for `a > 0`. The fact
`h : a * t ^ 2 - 2 * b * t = a * (b / a) ^ 2 - 2 * b * (b / a) + a * (t - b / a) ^ 2` is proved by R11, R5.
The square's coefficient is the coefficient of `t²`. Then `hs : 0 ≤ a * (t - b / a) ^ 2` by R10, and R12 closes
the goal from `h` and `hs`:

```lean-goal
⊢ a * (b / a) ^ 2 - 2 * b * (b / a) ≤ a * t ^ 2 - 2 * b * t
```

---

## Part 3 · `postVar_gain_eq`

Statement: at the Kalman gain the variance is `P * R / (P + R)`, at most `P` and at most `R`. So the fused
estimate is never worse than the prior alone or the sensor alone. R1, R3, R5, R10 and R11 return.

**R13 · `refine ⟨h, ?_, ?_⟩`** changes the **goal list**: `h` proves the first part of `A ∧ B ∧ D`, and the two
others become goals. Placeholders: `(A B D : Prop) (h : A)`.

| Before | After |
|---|---|
| `h : A ⊢ A ∧ B ∧ D` | `⊢ B`, `⊢ D` |

**R14 · `rw [div_le_iff₀ hc]`** changes the **goal**: the denominator moves to the right side. The lemma is
`0 < c → (a / c ≤ b ↔ a ≤ b * c)`. Placeholders: `(a b c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `hc : 0 < c ⊢ a / c ≤ b` | `⊢ a ≤ b * c` |

**R15 · `nlinarith`** **closes** an inequality like `linarith`, but first it also multiplies pairs of
hypotheses. Below it needs `0 < a * b`, the product of `ha : 0 < a` and `hb : 0 < b`. Placeholders:
`(a b c : ℝ)`. It closes

```lean-goal
⊢ a * c ≤ a * (b + c)
```

**W3: a bound on a fraction.** `a ^ 2 / (a + b) ≤ a` for positive `a`, `b`: `hs : 0 < a + b` by R10, then R14,
then R15:

```lean-goal
⊢ a ^ 2 / (a + b) ≤ a
⊢ a ^ 2 ≤ a * (a + b)
```

---

## Traps

- Replace `sorry` with `by …` on its own line; leave the `-- END SPEC` line alone. A `by` typed on the marker
  line becomes part of the comment.
- R8 needs a sum of two **functions**. On `Var[fun ω => (1 - K) * E ω + K * V ω; μ]` it fails with `Did not find
  an occurrence of the pattern`. State `h` with `(fun ω => …) + (fun ω => …)`.
- After `funext ω`, `ring` alone does not see through `(f + g) ω`: use R4 before it.
- `ring` does not cancel denominators: it treats `(P + R)⁻¹` as an unknown. Use `field_simp` first, and unfold
  `gain` before that, or `field_simp` sees no fraction.
- `ring` fails after `field_simp` if Lean cannot tell that `P + R ≠ 0`. Here `hP` and `hR` are enough. They
  matter: `gain 1 (-1) = 1 / 0 = 0` in Lean, because `a / 0 = 0`.
- `rw [div_le_iff₀ hS]` needs a visible fraction on the left of `≤`: do `rw [h]` first.
- `nlinarith` applied directly to (2), even after unfolding, fails. It cannot guess the square: supply `h`.
- Names: `ProbabilityTheory.variance_mul` is deprecated; use `variance_const_mul`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| add a fact | `have h : T := by …` | R1 |
| functions equal → values equal | `funext ω` | R2 |
| unfold definitions, and `(f + g) ω` | `simp only [names, Pi.add_apply]` | R3, R4 |
| polynomial identity | `ring` | R5 |
| scaled variables stay independent | `hXY.comp (measurable_const_mul a) (measurable_const_mul b)` | R6 |
| scaled variable is square-integrable | `hX.const_mul a` | R7 |
| `Var[X + Y; μ] → Var[X; μ] + Var[Y; μ]` | `rw [hXY.variance_add hX hY]` | R8 |
| `Var[a X] → a² Var[X]` | `rw [variance_const_mul]` | R9 |
| `0 < e`, `0 ≤ e`, `e ≠ 0` | `positivity` | R10 |
| identity with fractions | `field_simp`, then `ring` | R11, R5 |
| `a ≤ b` from `h : b = a + s` and `hs : 0 ≤ s` | `linarith` | R12 |
| first of three claims known | `refine ⟨h, ?_, ?_⟩` | R13 |
| `a / c ≤ b → a ≤ b * c` | `rw [div_le_iff₀ hc]` | R14 |
| inequality needing a product of facts | `nlinarith` | R15 |
| see the state | infoview | |
