# M374 · Differential-drive arc odometry solves the unicycle model: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** Mathlib's derivative predicate `HasDerivAt`,
its chain-rule lemmas, and the algebra tactics `field_simp` and `linear_combination`.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`.
- In entries that add a hypothesis, `G : Prop` is your goal. It stays the same.
- The derivative lemmas are used on a fact you have: `hf.sin` means `HasDerivAt.sin hf`.

## Reading the goals

| You see | It means |
|---|---|
| `HasDerivAt f f' t` | the function `f : ℝ → ℝ` is differentiable at `t`, and its derivative there is the number `f'` |
| `arcX x0 θ0 v ω` | the function `s ↦ arcX x0 θ0 v ω s`: the last argument, the time, is left out |
| `fun x => c * f x` | the function `x ↦ c · f(x)`. The bound name (`x`, `y`, `s`) does not matter |
| `f + k`, `f - k` | the sum or difference of two functions, `x ↦ f x + k x` |
| `sin`, `cos` | `Real.sin`, `Real.cos` (the exercise has `open Real`) |
| `-sin (f t) * f'` | `(-sin (f t)) * f'` |
| `v / ω * a` | `(v / ω) * a` |

---

## Part 1 · `arc_solves_unicycle`

Statement: at every time `t`, the arc's x, y and heading have derivatives `v cos θ`, `v sin θ` and `ω`. You
build each derivative fact from the inside of the formula outwards, then compare it with the goal.

### Adding facts and splitting

**R1 · `have h : T := proof`** changes the **context**: it adds `h`. The goal stays the same. For the
derivative lemmas you can leave out `: T`, since Lean reads the statement off the proof. Placeholders:
`(T G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : T ⊢ G` |

**R2 · `refine ⟨?_, ?_, hC⟩`** changes the **goal list**: one goal for each `?_`. A part you already have a
proof of goes in directly. Placeholders: `(A B C : Prop) (hC : C)`.

| Before | After |
|---|---|
| `⊢ A ∧ B ∧ C` | `⊢ A`, `⊢ B` |

### Building a derivative fact

Placeholders for R3–R9: `(f : ℝ → ℝ) (f' c t : ℝ)`. All of them change the **context**: they add `h`.

**R3 · `have h := hasDerivAt_id' t`** starts the chain: the function `x ↦ x` has derivative `1`.

| Before | After |
|---|---|
| `⊢ G` | `h : HasDerivAt (fun x => x) 1 t ⊢ G` |

**R4 · `have h := hf.const_mul c`** multiplies by a constant on the left.

| Before | After |
|---|---|
| `hf : HasDerivAt f f' t ⊢ G` | `h : HasDerivAt (fun y => c * f y) (c * f') t ⊢ G` |

**R5 · `have h := hf.const_add c`** adds a constant on the left. The derivative stays the same.

| Before | After |
|---|---|
| `hf : HasDerivAt f f' t ⊢ G` | `h : HasDerivAt (fun x => c + f x) f' t ⊢ G` |

**R6 · `have h := hf.sub_const c`** subtracts a constant. The derivative stays the same.

| Before | After |
|---|---|
| `hf : HasDerivAt f f' t ⊢ G` | `h : HasDerivAt (fun x => f x - c) f' t ⊢ G` |

**R7 · `have h := hf.const_sub c`** subtracts the function *from* a constant. The derivative changes sign.

| Before | After |
|---|---|
| `hf : HasDerivAt f f' t ⊢ G` | `h : HasDerivAt (fun x => c - f x) (-f') t ⊢ G` |

**R8 · `have h := hf.sin`** is the chain rule for the sine of a function.

| Before | After |
|---|---|
| `hf : HasDerivAt f f' t ⊢ G` | `h : HasDerivAt (fun x => sin (f x)) (cos (f t) * f') t ⊢ G` |

**R9 · `have h := hf.cos`** is the chain rule for the cosine of a function. Note the minus sign.

| Before | After |
|---|---|
| `hf : HasDerivAt f f' t ⊢ G` | `h : HasDerivAt (fun x => cos (f x)) (-sin (f t) * f') t ⊢ G` |

The steps chain in one line: `((hf.sin.sub_const c).const_mul d)` is R8, then R6, then R4.

### Handing the fact to the goal

**R10 · `refine h.congr_deriv ?_`** changes the **goal**: the function already matches, so what is left is that
the two derivatives are equal. Placeholders: `(f : ℝ → ℝ) (a b t : ℝ)`.

| Before | After |
|---|---|
| `h : HasDerivAt f a t ⊢ HasDerivAt f b t` | `⊢ a = b` |

**R11 · the same through a definition** changes the **goal**. The goal names a function, `h` shows its formula.
`refine` compares them by unfolding the name, so no `simp only` is needed. Placeholders: `ramp k`, defined by
`def ramp (k s : ℝ) : ℝ := 3 + k * s`, and `(a b t : ℝ)`.

| Before | After |
|---|---|
| `h : HasDerivAt (fun s => 3 + k * s) a t ⊢ HasDerivAt (ramp k) b t` | `⊢ a = b` |

### Algebra

**R12 · `field_simp`** changes the **goal**: it clears denominators and cancels common factors, and closes the
goal if both sides become the same. It must know that each denominator is nonzero, from a hypothesis such as
`hc : c ≠ 0` or `hc : 0 < c`. Placeholders: `(a b c : ℝ) (hc : c ≠ 0)`.

| Before | After |
|---|---|
| `hc : c ≠ 0 ⊢ a / c = b` | `⊢ a = c * b` |

**R14 · `ring`** **closes** an equation that holds in every commutative ring. It treats `sin u` and `c⁻¹` as
unknowns, so it cannot cancel `c⁻¹ * c`, and it does not use hypotheses.

**W1: a mass on a spring.** `spring a k s` is `a / k * sin (k * s)`, with `hk : k ≠ 0`. Its velocity is
`a * cos (k * t)`. Apply R3, R4, R8, R4, then R10 with R11; R12 closes the last goal:

```lean-goal
⊢ HasDerivAt (spring a k) (a * cos (k * t)) t
⊢ a / k * (cos (k * t) * (k * 1)) = a * cos (k * t)
```

---

## Part 2 · `arc_on_turning_circle`

Statement: the squared distance from the arc to the turning centre is `(v / ω) ^ 2`. Each offset from the
centre is one product, and `sin² + cos² = 1` adds up their squares. It uses R1 and R14 again.

**R13 · `simp only [D]`** changes the **goal**: it replaces a defined name by its body. Names you do not list
stay folded. Placeholders: `D a b`, defined by `def D (a b : ℝ) : ℝ := a * b + 1`.

| Before | After |
|---|---|
| `⊢ P (D a b)` | `⊢ P (a * b + 1)` |

**R16 · `have h := sin_sq_add_cos_sq u`** changes the **context**. It can also be used without a `have`, as the
fact inside R15. Placeholders: `(u : ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : sin u ^ 2 + cos u ^ 2 = 1 ⊢ G` |

**R15 · `linear_combination c * h`** **closes** an equation that is `c` times the equation `h`. Lean moves
everything to one side, subtracts `c * (left of h - right of h)`, and lets `ring` check that 0 is left. To find
`c`, ask what `h` must be multiplied by to give the difference between the two sides of the goal.
Placeholders: `(a b c : ℝ)`.

| Before | After `linear_combination c * h` |
|---|---|
| `h : a = b ⊢ a * c + 1 = c * b + 1` | no goals |

**W2: the identity with a coefficient.** `linear_combination a * sin_sq_add_cos_sq u` closes

```lean-goal
⊢ a * sin u ^ 2 - a = -(a * cos u ^ 2)
```

---

## Part 3 · `wheels_roll`

Statement: the *twist* is the pair (forward speed, turn rate), here `(linVel, angVel)`. If a motion obeys the
unicycle equations at time `t` with this twist, then the right contact point
`(x + (b/2) sin θ, y - (b/2) cos θ)` has velocity `r ωR (cos θ, sin θ)`, and the left one
`(x - (b/2) sin θ, y + (b/2) cos θ)` has velocity `r ωL (cos θ, sin θ)`. The facts `hR` and `hL` give the ground
speeds back from the twist: `v + (b/2) ω = r ωR` and `v - (b/2) ω = r ωL`. It uses R1, R2, R4, R8–R10 and
R12–R15 again.

**R17 · `have h := hf.add hk`** changes the **context**: the sum of two functions. A goal about
`fun x => f x + k x` accepts it, since `f + k` means the same function. Placeholders for R17 and R18:
`(f k : ℝ → ℝ) (f' k' t : ℝ)`.

| Before | After |
|---|---|
| `hf : HasDerivAt f f' t, hk : HasDerivAt k k' t ⊢ G` | `h : HasDerivAt (f + k) (f' + k') t ⊢ G` |

**R18 · `have h := hf.sub hk`** changes the **context**: the difference of two functions.

| Before | After |
|---|---|
| `hf : HasDerivAt f f' t, hk : HasDerivAt k k' t ⊢ G` | `h : HasDerivAt (f - k) (f' - k') t ⊢ G` |

**W3: an algebra fact under a common factor.** `hp : HasDerivAt p (m * exp (q t)) t`,
`hq : HasDerivAt q n t` and `h : m + c * n = k`. With `he := hq.exp.const_mul c`, apply R17 with R10; then
`linear_combination exp (q t) * h` closes the last goal. The infoview prints `Real.exp` as `rexp`:

```lean-goal
⊢ HasDerivAt (fun x => p x + c * rexp (q x)) (k * rexp (q t)) t
⊢ m * rexp (q t) + c * (rexp (q t) * n) = k * rexp (q t)
```

---

## Traps

- Replace `sorry` with `by …` on its own line and leave the `-- END SPEC` line alone. A `by` typed on the marker
  line becomes part of the comment, and the checker then reports a misleading `nested BEGIN SPEC`.
- `exact h` fails with `Type mismatch` when only the derivative is written differently, even for `ω * 1`
  against `ω`. Use R10 and prove the equation.
- `convert h using 1` looks like R10, but it also asks for equalities between type-class instances, such as
  `instAddCommGroup = normedAddCommGroup.toAddCommGroup`. R10 leaves only the equation you want.
- `ring` cannot cancel `ω`. On `v / ω * (c * ω) = v * c` it stops at `v * ω * ω⁻¹ * c = v * c`. Use R12.
- `field_simp` cancels `ω` only if it finds `ω ≠ 0` in the context. Without `hω` it stops at
  `v * ω * c / ω = v * c`.
- `field_simp` does not look inside your definitions. For `hR` and `hL`, unfold `linVel` and `angVel` first
  (R13); otherwise the division by `b` stays hidden and `ring` fails.
- In the last step of the circle proof, write the angle in R16 the way the goal shows it. If you unfolded `arcθ`
  in the goal but pass `sin_sq_add_cos_sq (arcθ θ0 ω s)`, `linear_combination` fails with `ring failed`: it sees
  `sin (θ0 + ω * s)` and `sin (arcθ θ0 ω s)` as two different unknowns. Leave `arcθ` folded in both places, or
  pass `sin_sq_add_cos_sq (θ0 + ω * s)`.
- `hasDerivAt_id t` (no prime) is about `id`, and `id x` then stays in the later facts. Start from
  `hasDerivAt_id' t`.
- Lean defines `v / 0 = 0`. So for `ω = 0` the formula gives `arcX x0 θ0 v 0 s = x0`: a robot that never moves,
  not one that drives straight. That is why `arc_solves_unicycle` needs `hω`. The circle theorem is still true
  for `ω = 0`, but then it only says that this point has distance 0 from itself.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| add a fact | `have h : T := by …` | R1 |
| split, with one part known | `refine ⟨?_, ?_, hC⟩` | R2 |
| derivative of `x ↦ x` | `hasDerivAt_id' t` | R3 |
| `c * f` / `c + f` | `hf.const_mul c` / `hf.const_add c` | R4, R5 |
| `f - c` / `c - f` | `hf.sub_const c` / `hf.const_sub c` | R6, R7 |
| `sin (f x)` / `cos (f x)` | `hf.sin` / `hf.cos` | R8, R9 |
| `f + k` / `f - k` | `hf.add hk` / `hf.sub hk` | R17, R18 |
| right function, wrong-looking derivative | `refine h.congr_deriv ?_` | R10, R11 |
| cancel a nonzero denominator | `field_simp` | R12 |
| unfold a definition | `simp only [D]` | R13 |
| polynomial identity | `ring` | R14 |
| goal is `c` times a fact `h` | `linear_combination c * h` | R15 |
| `sin² + cos² = 1` | `sin_sq_add_cos_sq u` | R16 |
| see the state | infoview | |
