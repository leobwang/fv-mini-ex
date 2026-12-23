# E190 · Newton's restitution law for a 1-D impulse collision: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** a collision modeled as an impulse, a definition
over `ℝ` with a `let` that returns a pair, and `field_simp` for equations with fractions.

## How to read an entry

Each entry is one tactic. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `m1`, `m2` | the masses of the two bodies |
| `v1`, `v2` | their velocities before the impact, along one line |
| `e` | the coefficient of restitution: `0` for a perfectly inelastic impact, `1` for an elastic one |
| `m1 * m2 / (m1 + m2)` | the reduced mass of the two bodies |
| `j` | the impulse: the momentum that body 1 loses and body 2 gains |
| `ℝ × ℝ`, `(x, y)` | a pair of reals |
| `(collide m1 m2 e v1 v2).1`, `….2` | the first and second component: the velocities of body 1 and body 2 after the impact |
| `v2 - v1` | the relative velocity before the impact. It is negative when the bodies approach with body 1 on the left |
| `let s := t` | a local name `s` for the value `t`. Some tactics print it as `have s := t;` |

`noncomputable` on a definition means that Lean generates no code for it, because division on `ℝ` cannot be
executed. It has no effect on proofs.

---

## Part 1 · `restitution_law`

Statement: for `m1, m2 > 0`, velocity of body 2 minus velocity of body 1 after the impact is `-e * (v2 - v1)`.
It holds for every real `e`. Route: unfold (R1, R2) → clear fractions (R3) → polynomial identity (R4).

### Unfolding a definition that returns a pair

**R1 · `simp only [share]`** changes the **goal**: it replaces a defined function, applied to its arguments, by
its body, and puts the value of a `let` wherever its name was used. Placeholders: `(a b : ℝ)`, and `share`
defined by `share a b = let s := a + b; (a / s, b / s)`.

| Before | After |
|---|---|
| `⊢ P (share a b)` | `⊢ P (a / (a + b), b / (a + b))` |

**R2 · `simp only []`** changes the **goal**: a component of an explicit pair becomes that component. The empty
list means "no lemmas, only evaluate". `simp only [f]` does it in the same step when unfolding `f` produces the
pair, so you do not need a separate call (W1). Placeholders: `{α β : Type} (a : α) (b : β) (P : α → β → Prop)`.

| Before | After |
|---|---|
| `⊢ P (a, b).1 (a, b).2` | `⊢ P a b` |

### Fractions

**R3 · `field_simp`** changes the **goal**: it cancels common factors and multiplies out denominators. It clears
a denominator only if it can show that it is nonzero. From `0 < a` and `0 < b` in the context it finds `a ≠ 0`,
`b ≠ 0` and `a + b ≠ 0` by itself. If both sides become the same, it closes the goal. Placeholders:
`(a b c x : ℝ) (ha : 0 < a) (hb : 0 < b)`.

| Before | After |
|---|---|
| `⊢ c / (a + b) = x` | `⊢ c = (a + b) * x` |

**R4 · `ring`** **closes** an equation that follows from the rules for `+`, `-` and `*` alone. It uses no
hypotheses. Placeholders: `(a b x y : ℝ)`.

| Before | After |
|---|---|
| `⊢ (x + y) * a - (x * a - b * y) = y * (a + b)` | no goals |

### Worked combinations (W1–W2, on a function that is not the exercise's)

**W1: unfold, clear, finish.** The claim is `(share a b).1 * (x + b) + (share a b).2 * (x - a) = x` for
`a, b > 0`. `simp only [share]` (R1, R2) and then `field_simp` (R3) give these two goals, and `ring` (R4) closes
the second:

```lean-goal
⊢ a / (a + b) * (x + b) + b / (a + b) * (x - a) = x
⊢ a * (x + b) + b * (x - a) = (a + b) * x
```

**W2: why positivity is needed.** In Lean `x / 0 = 0`. So `share 0 0` is `(0, 0)`, and its two fractions do not
add up to 1.

---

## Traps

- `field_simp` before unfolding only rearranges the right side. It does not look inside `collide`, so unfold
  first (R1).
- `ring` straight after unfolding fails. It does not know `m1 * m1⁻¹ = 1`, which needs `m1 ≠ 0`. Use `field_simp`
  first (R3).
- `unfold` keeps the `let` in the goal, printed as `have j := …;`. `simp only [collide]` removes it (R1).
- The law is false for zero masses: with `m1 = m2 = 0` Lean computes `j = 0`, and the velocities do not change.
- `collide` does not check that the bodies approach. If they already move apart, it still applies an impulse,
  which then pulls instead of pushing. The algebra of the law holds in both cases.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a definition and its `let` | `simp only [name]` | R1 |
| `(a, b).1` → `a` | `simp only []`, or part of R1 | R2 |
| clear denominators, given `0 < a`, `0 < b` | `field_simp` | R3 |
| polynomial identity | `ring` | R4 |
