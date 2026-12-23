# M395 · Impulse collisions conserve momentum and never create energy: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** real-number formulas with denominators
(`field_simp`), the sign tactics `positivity`, `linarith` and `nlinarith`, and equality cases through
`mul_eq_zero`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`.
- `G` is any goal: the step changes a hypothesis and leaves the goal alone.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `m1`, `m2` | the two masses, both > 0 |
| `v1`, `v2` | the velocities before the impact, positive to the right |
| `e` | the restitution: the bodies separate at `e` times the speed at which they approached |
| `m1 * m2 / (m1 + m2)` | the reduced mass: the mass that the relative motion of the two bodies feels |
| `j` | the impulse (change of momentum) that body 2 receives; body 1 receives `-j` |
| `(collide m1 m2 e v1 v2).1`, `.2` | the velocity of body 1, of body 2, after the impact |
| `KE m1 m2 (v1, v2)` | the kinetic energy `m1 * v1 ^ 2 / 2 + m2 * v2 ^ 2 / 2` |

The model has no contact test: `collide` applies the impulse for every `v1` and `v2`. A simulator calls it
only when the bodies touch and approach. The theorems hold in every case.

---

## Part 1 · `collide_momentum`

Statement: the total momentum `m1 * (velocity 1) + m2 * (velocity 2)` is the same after the impact.
R1, then R2, then `ring` ([`TACTIC_STATES.md`](../../../TACTIC_STATES.md), "Closing").

**R1 · `simp only [f]`** changes the **goal**: it replaces the name `f` by its body. It also substitutes a
`let` and computes `.1` and `.2` of a pair. Placeholders: `(a x : ℝ)`, and `f` defined by
`def f (a x : ℝ) : ℝ × ℝ := let s := x / a; (x - s, x + s)`.

| Before | After |
|---|---|
| `⊢ P (f a x).1` | `⊢ P (x - x / a)` |

**R2 · `field_simp`** changes the **goal**: it multiplies an equation out until no `/` is left. It has to know
that each denominator is not 0; a hypothesis `0 < a` in the context is enough, and it handles sums such as
`a + b` from `0 < a` and `0 < b`. Placeholders: `(a x y : ℝ) (ha : 0 < a)`.

| Before | After |
|---|---|
| `ha : 0 < a ⊢ x / a = y` | `⊢ x = a * y` |

**W1: R1 and R2 on a pair.** `share a b x` splits a load `x` between two springs. After `simp only [share]`
the goal is

```lean-goal
⊢ a * (x / (a + b)) + b * (x / (a + b)) = x
```

and `field_simp` closes it. On larger formulas it leaves a polynomial identity, which `ring` closes.

---

## Part 2 · `collide_energy_le`

Statement: for `0 ≤ e ≤ 1` the energy after the impact is at most the energy before. `nlinarith` does not
find this from the unfolded formulas. Prove an equation for the energy that is lost, with R1, R2 and `ring`,
as a lemma of your own. Then read the sign of its right side.

**R3 · `nlinarith`** **closes** an inequality or an equation that follows by multiplying hypotheses together.
Placeholders: `(t : ℝ)`.

| Before | After |
|---|---|
| `h0 : 0 ≤ t, h1 : t ≤ 1 ⊢ 0 ≤ 1 - t ^ 2` | no goals |
| `h0 : 0 ≤ t, h : (1 - t ^ 2) / 2 = 0 ⊢ t = 1` | no goals |

**R4 · `positivity`** **closes** `0 ≤ X`, `0 < X` and `X ≠ 0`. It reads `X` factor by factor: an even power is
≥ 0 by itself, and any other factor needs its sign in the context. A difference `1 - c` has no visible sign, so
add `0 ≤ 1 - c` to the context first. Placeholders: `(a b c x : ℝ)`.

| Before | After |
|---|---|
| `ha : 0 < a, hb : 0 < b, hc : 0 ≤ c ⊢ 0 ≤ c / 2 * (a / b) * x ^ 2` | no goals |
| `hc : 0 ≤ 1 - c ⊢ 0 ≤ (1 - c) * x ^ 2` | no goals |

**R5 · `linarith`** **closes** a goal that is a linear combination of hypotheses: it adds them and multiplies
them by numbers. Inequalities and equations both work. Placeholders: `(A B L : ℝ)`, where each may stand for a
long expression.

| Before | After |
|---|---|
| `hl : A - B = L, hn : 0 ≤ L ⊢ B ≤ A` | no goals |
| `hl : A - B = L, h : B = A ⊢ L = 0` | no goals |

**W2: an inequality from an identity.** To prove `a * b / (a + b) ≤ (a + b) / 4`, first prove that the gap is a
positive factor times a square. The lemma `gap` starts at

```lean-goal
⊢ (a + b) / 4 - a * b / (a + b) = 1 / (4 * (a + b)) * (a - b) ^ 2
```

and closes by `field_simp`, then `ring`. In the inequality, `have hg := gap a b ha hb` adds the equation,
`positivity` proves that its right side is ≥ 0, and `linarith` combines the two.

---

## Part 3 · `collide_energy_eq_iff`

Statement: for `0 ≤ e` (no upper bound is needed) the energy is conserved exactly when `e = 1` or `v1 = v2`. Start again from your
lemma of Part 2.

**R6 · `constructor`** changes the **goal list**: `↔` becomes its two directions. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R7 · `rw [mul_eq_zero] at h`** changes the **context**. The lemma is `mul_eq_zero : a * b = 0 ↔ a = 0 ∨ b = 0`.
`a * b * c` is `(a * b) * c`, so for three factors rewrite twice; the `∨` then nests to the left.
Placeholders: `(a b c : ℝ)`.

| Before | After | After the second `rw` |
|---|---|---|
| `h : a * b = 0 ⊢ G` | `h : a = 0 ∨ b = 0 ⊢ G` | |
| `h : a * b * c = 0 ⊢ G` | `h : a * b = 0 ∨ c = 0 ⊢ G` | `h : (a = 0 ∨ b = 0) ∨ c = 0 ⊢ G` |

**R8 · `rcases h with (ha | hb) | hc`** changes the **goal list**: one goal per case. The brackets in the
pattern follow the brackets of `h`. Placeholders: `(A B C G : Prop)`.

| Before | After |
|---|---|
| `h : (A ∨ B) ∨ C ⊢ G` | `ha : A ⊢ G`, `hb : B ⊢ G`, `hc : C ⊢ G` |

**R9 · `exact absurd h h'`** **closes** any goal when `h : A` and `h' : ¬A`. `x ≠ 0` means `¬(x = 0)`, and
`positivity` (R4) proves `x ≠ 0`. Placeholders: `(a b : ℝ) (G : Prop)`.

| Before | After |
|---|---|
| `h : a / b = 0, h' : a / b ≠ 0 ⊢ G` | no goals |

**R10 · `rw [sq_eq_zero_iff] at h`** changes the **context**. The lemma is `a ^ 2 = 0 ↔ a = 0`. Placeholders:
`(a : ℝ)`.

| Before | After |
|---|---|
| `h : a ^ 2 = 0 ⊢ G` | `h : a = 0 ⊢ G` |

**R11 · `rw [sub_eq_zero] at h`** changes the **context**. The lemma is `a - b = 0 ↔ a = b`. Placeholders:
`(a b : ℝ)`.

| Before | After |
|---|---|
| `h : a - b = 0 ⊢ G` | `h : a = b ⊢ G` |

**R12 · `left`, `right`** changes the **goal**: `A ∨ B` becomes the side you will prove. `linarith` and
`nlinarith` do not choose a side, so do it first. Placeholders: `(A B : Prop)`.

| Before | After `left` | After `right` |
|---|---|---|
| `⊢ A ∨ B` | `⊢ A` | `⊢ B` |

**R13 · `rintro (rfl | rfl)`** changes the **goal list**: it introduces an `∨`, splits it, and substitutes each
equation everywhere, in the context too. Placeholders: `(P : ℝ → ℝ → Prop) (x y : ℝ)`.

| Before | After |
|---|---|
| `⊢ x = 1 ∨ x = y → P x y` | `⊢ P 1 y`, `⊢ P x x` |

**W3: the equality case of W2.** `a * b / (a + b) = (a + b) / 4 ↔ a = b` goes through the same steps, with two
factors instead of three. After R7 the context has `h0 : 1 / (4 * (a + b)) = 0 ∨ (a - b) ^ 2 = 0`. The first
case is a contradiction (R9), and the second gives `a = b` (R10, R11). In the exercise the goal of `→` is an `∨`,
so choose its side (R12) in each case that is not a contradiction.

---

## Traps

- From `1 - e ^ 2 = 0` alone you cannot conclude `e = 1`: `e = -1` also solves it (then `j = 0`, and the bodies
  pass through each other). `nlinarith` needs `0 ≤ e` in the context.
- `nlinarith` on the goal `e = 1 ∨ v1 = v2` fails with `linarith failed to find a contradiction` and `⊢ False`:
  the missing step is `left` (R12), not a fact about `e`.
- `positivity` fails on `0 ≤ (1 - e ^ 2) * …` until `0 ≤ 1 - e ^ 2` is in the context (R4).
- `ring` before `field_simp` fails: it treats `m1⁻¹` as an unknown and cannot cancel `m1 * m1⁻¹`.
- `unfold collide` leaves the `let` in the goal, printed as `have j := …; …`. `simp only [collide]`
  substitutes it.
- A `have` belongs to one proof. Two theorems need the energy equation, so state it as a lemma above both.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| definition → formula, `let` and `.1` computed | `simp only [f]` | R1 |
| an equation with `/` | `field_simp`, then `ring` | R2 |
| `0 ≤ 1 - t ^ 2` from `0 ≤ t ≤ 1` | `nlinarith` | R3 |
| `t = 1` from `1 - t ^ 2 = 0` and `0 ≤ t` | `nlinarith` | R3 |
| sign of a product, or `X ≠ 0` | `positivity` | R4 |
| combine equations and inequalities | `linarith` | R5 |
| prove `A ↔ B` | `constructor` | R6 |
| `a * b * c = 0` → which factor is 0 | `rw [mul_eq_zero, mul_eq_zero] at h` | R7 |
| one goal per factor | `rcases h with (ha \| hb) \| hc` | R8 |
| prove `A ∨ B` by proving one side | `left` or `right` | R12 |
| contradictory hypotheses | `exact absurd h h'` | R9 |
| `(a - b) ^ 2 = 0` → `a = b` | `rw [sq_eq_zero_iff, sub_eq_zero] at h` | R10, R11 |
| assume `x = 1 ∨ x = y` and substitute | `rintro (rfl \| rfl)` | R13 |
