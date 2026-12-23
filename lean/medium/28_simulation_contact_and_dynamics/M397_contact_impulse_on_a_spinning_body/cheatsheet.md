# M397 · Contact impulse on a spinning planar body: effective mass: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). M395 (the same impact for two bodies on a line) helps but is not
needed. **New here:** a `structure` as the state, `linear_combination` with an equation as hypothesis (the unit
normal), and folded definitions used as unknowns.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `m`, `I` | mass and moment of inertia (resistance to a change of spin), both > 0 |
| `t.vx`, `t.vy`, `t.ω` | the fields of the twist `t`: velocity of the center of mass, and angular velocity (counterclockwise) |
| `{ vx := a, vy := b, ω := c }` | the twist with these fields; you write it `⟨a, b, c⟩` |
| `rx`, `ry` | the contact point, measured from the center of mass |
| `nx`, `ny` | the contact normal, pointing away from the surface; `hn` says it has length 1 |
| `cross2 rx ry nx ny` | `rx * ny - ry * nx`, the lever arm: a force along `n` through the center has lever arm 0 |
| `vn rx ry nx ny t` | normal velocity of the contact point: `< 0` moves into the surface, `> 0` separates |
| `invMass m I rx ry nx ny` | `1 / m + cross2 … ^ 2 / I`, the inverse of the effective mass. A long lever arm makes the point easier to push |
| `impulse m I e rx ry nx ny t` | the impulse (change of momentum) along the normal, usually written `j` |
| `e` | the restitution: the contact point leaves at `e` times the speed at which it came in |
| `hit m I e rx ry nx ny t` | the twist after the impact |
| `I * ω - m * cross2 rx ry vx vy` | the angular momentum about the contact point |

The model has no friction (the impulse has no tangential part) and no contact test: `hit` applies the impulse
even to a body that is separating, and then it pulls. A simulator calls it only for `vn ≤ 0`.

The final `sorry` of each theorem is replaced by `by` and your tactics, indented below it.

---

## Part 1 · `contact_moment_unchanged`

Statement: the angular momentum about the contact point is the same before and after the impact. The impulse acts
at that point, so it has no lever arm there. This holds for any impulse, so do not unfold `impulse`. Use R1,
then R2, then `ring` ([`TACTIC_STATES.md`](../../../TACTIC_STATES.md), "Closing").

**R1 · `simp only [f]`** changes the **goal**: it replaces the name `f` by its body. It also substitutes a `let`
and computes a field such as `.a` of a structure. A name that is not in the list stays folded, and `ring`,
`field_simp` and `linarith` then treat it as one unknown. Placeholders: `(x y : ℝ)`, `f x y := ⟨x - x / y, x + x / y⟩`
(a structure with fields `a`, `b`), and `q x y := y / g x`, where `g` is another definition.

| Before | After |
|---|---|
| `⊢ P (f x y).a` | `⊢ P (x - x / y)` |
| `⊢ P (q x y)` | `⊢ P (y / g x)` |

**R2 · `field_simp`** changes the **goal**: it multiplies an equation out until no `/` is left. It has to know that
each denominator is not 0; a hypothesis `0 < b` in the context is enough. A folded name such as `g x` works as a
denominator too, if its sign is in the context. When nothing is left to prove, `field_simp` closes the goal.
Placeholders: `(b x y : ℝ)`, `g : ℝ → ℝ`.

| Before | After |
|---|---|
| `hb : 0 < b ⊢ x / b = y` | `⊢ x = b * y` |
| `hg : 0 < g x ⊢ y / g x * g x = y` | no goals |

---

## Part 2 · `restitution_law`

Statement: after the impact the contact point's normal velocity is `-e` times what it was. The skeleton splits this
into three lemmas and gives their statements; you prove them, using R1, R2 and the two entries below.

**R3 · `linear_combination c * h`** **closes** an equation that follows from an equation `h`. It checks with `ring`
that (left - right of the goal) equals `c` times (left - right of `h`). `ring` alone never uses a hypothesis.
You supply the multiplier `c`, which may be any expression. Placeholders: `(x y z c : ℝ)`.

| Before | After |
|---|---|
| `h : x + y = 1 ⊢ c * x + z + c * y = z + c` | no goals |

**R4 · `positivity`** **closes** `0 ≤ X` and `0 < X`. It reads `X` piece by piece: an even power is ≥ 0 by itself,
and any other variable needs its sign in the context. It does not look inside a folded name `g x` or a subtraction
`1 - c`, so put their signs in the context first. Placeholders: `(a b c x y : ℝ)`, `g : ℝ → ℝ`.

| Before | After |
|---|---|
| `ha : 0 < a, hb : 0 < b ⊢ 0 < 1 / a + x ^ 2 / b` | no goals |
| `hg : 0 < g x, hc : 0 ≤ 1 - c ⊢ 0 ≤ (1 - c) * y ^ 2 / g x` | no goals |

**W1: finding the multiplier.** A vector `(x, y)` rotated by a unit vector `(u, w)` keeps its length:

```lean-goal
⊢ (u * x - w * y) ^ 2 + (w * x + u * y) ^ 2 = x ^ 2 + y ^ 2
```

Try the multiplier 0: `linear_combination 0 * h` fails and prints what is missing,
`u ^ 2 * x ^ 2 + u ^ 2 * y ^ 2 - x ^ 2 + x ^ 2 * w ^ 2 + w ^ 2 * y ^ 2 - y ^ 2 = 0`. Factor the left side by hand:
it is `(x ^ 2 + y ^ 2) * (u ^ 2 + w ^ 2 - 1)`. So the multiplier is `x ^ 2 + y ^ 2`. Quick way to read it: it is minus
the part of the leftover that has no `u` and no `w`.

---

## Part 3 · `impulse_nonneg`

Statement: if `0 ≤ e` and the contact point is not separating (`vn ≤ 0`), the impulse is ≥ 0: the surface pushes and
never pulls. The impulse is a quotient, so look at the numerator and the denominator separately.

**R5 · `apply div_nonneg`** changes the **goal list**. The lemma is `div_nonneg : 0 ≤ a → 0 ≤ b → 0 ≤ a / b`.
Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ 0 ≤ a / b` | `⊢ 0 ≤ a`, `⊢ 0 ≤ b` |

**R6 · `nlinarith`** **closes** an inequality that follows by multiplying hypotheses together. `positivity` cannot do
the first row: the sign comes from two factors that are both ≤ 0. Placeholders: `(a x : ℝ)`.

| Before | After |
|---|---|
| `ha : 0 ≤ a, hx : x ≤ 0 ⊢ 0 ≤ -(2 + a) * x` | no goals |
| `h0 : 0 ≤ a, h1 : a ≤ 1 ⊢ 0 ≤ 1 - a ^ 2` | no goals |

---

## Part 4 · `hit_energy_le`

Statement: for `0 ≤ e ≤ 1` the kinetic energy after the impact is at most the energy before. `nlinarith` does not
find this from the unfolded formulas. Prove equations for the change of energy first (R1–R3), then read the sign.

**R7 · `linarith`** **closes** a goal that is a linear combination of hypotheses: it adds them and multiplies them by
numbers. Placeholders: `(A B C L : ℝ)`, where each may stand for a long expression.

| Before | After |
|---|---|
| `h1 : A - B = C, h2 : C = -L, h3 : 0 ≤ L ⊢ A ≤ B` | no goals |

**W2: the multiplier after `field_simp`.** A load `x` is split along the two directions of a unit vector `(u, w)`:

```lean-goal
⊢ b * (x / b * u) ^ 2 + b * (x / b * w) ^ 2 = x ^ 2 / b
⊢ x ^ 2 * (u ^ 2 + w ^ 2) = x ^ 2
```

The second line is the goal after `field_simp`, and there the multiplier is `x ^ 2`. In the first line it would be
`x ^ 2 / b`, but `linear_combination` alone cannot check that one: `ring` does not cancel `b * b⁻¹`. So clear the
denominators first, and find the multiplier for the goal that you then have.

**W3: an identity about a named quotient.** `stretch c x := x / c` is the length by which a load `x` stretches a spring
of stiffness `c`. Unfold only that name, then R2 and `ring`:

```lean-goal
⊢ c * stretch c x ^ 2 / 2 - x * stretch c x = -(x ^ 2 / (2 * c))
⊢ c * (x / c) ^ 2 / 2 - x * (x / c) = -(x ^ 2 / (2 * c))
⊢ x ^ 2 * (1 - 2) = -x ^ 2
```

---

## Traps

- Unfolding `impulse` too early puts `invMass` in every denominator and makes the formulas several times longer. List
  the names one by one in `simp only [...]`, and leave `impulse` out until you need its value.
- After `simp only [impulse]`, `field_simp` can cancel `invMass …` only if `0 < invMass …` is in the context. Add your
  lemma (i) with `have` first.
- `unfold hit` leaves the `let` in the goal, printed as `have j := …; …`. `simp only [hit]` substitutes it.
- `ring` and `field_simp` never use `hn`. If `ring` fails and the leftover contains `nx ^ 2` and `ny ^ 2`, you need R3.
- `ring failed` inside `linear_combination` means that the multiplier is wrong or that a denominator is still there.
- `positivity` fails on `0 ≤ (1 - e ^ 2) * …` until `0 ≤ 1 - e ^ 2` is in the context (R4, R6).
- A `have` belongs to one proof. Lemma (i) is used in several, so state it as a theorem above them.
- `grind` and `try?` are banned: they would find the multiplier for you, and finding it is the lesson.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| definitions → formulas, `let` and fields computed | `simp only [f]` | R1 |
| keep a name as an unknown | leave it out of the list | R1 |
| an equation with `/` | `field_simp`, then `ring` | R2 |
| cancel `y / g x * g x` | `have hg : 0 < g x`, then `field_simp` | R2 |
| an equation that needs `h : a = b` | `linear_combination c * h` | R3 |
| find the multiplier `c` | `linear_combination 0 * h`, factor the leftover | R3, W1 |
| sign of a sum, product or quotient | `positivity` | R4 |
| `0 ≤ a / b` → two goals | `apply div_nonneg` | R5 |
| `0 ≤ -(2 + a) * x` from `x ≤ 0` | `nlinarith` | R6 |
| `0 ≤ 1 - a ^ 2` from `0 ≤ a ≤ 1` | `nlinarith` | R6 |
| combine equations and inequalities | `linarith` | R7 |
