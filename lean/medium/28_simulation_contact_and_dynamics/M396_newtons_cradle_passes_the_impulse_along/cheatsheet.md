# M396 · Newton's cradle: equal-mass elastic collisions pass the impulse along: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). `collide` is the function of M395, but nothing from M395 is
needed. **New here:** real-number formulas with denominators (`field_simp`), and functions `ℕ → ℝ` described
index by index with `Function.update` and `Pi.single`.

Each `sorry` in `problem.lean` is replaced by `by`, followed by your tactics on indented lines.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`.
- `G` is any goal.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `m` | the mass of every ball, > 0 |
| `u : ℕ → ℝ` | a velocity for each ball: `u i` is the velocity of ball `i`, positive to the right |
| `collide m1 m2 e v1 v2` | the pair (velocity of body 1, velocity of body 2) after an impact. `m1`, `m2` are the masses; `v1`, `v2` the velocities before it |
| `e` | the restitution: the bodies separate at `e` times the speed at which they approached |
| `j` (inside `collide`) | the impulse (change of momentum) that body 2 receives; body 1 receives `-j` |
| `m1 * m2 / (m1 + m2)` | the reduced mass: the mass that the relative motion of the two bodies feels |
| `collide m m 1 a b` | the pair of velocities after two balls of mass `m`, with velocities `a` and `b`, collide with `e = 1`: they separate as fast as they approached |
| `hit m i u` | the velocities after balls `i` and `i + 1` collide |
| `sweep m n u` | the velocities after the first `n` collisions: (0, 1), then (1, 2), up to (n - 1, n) |
| `Function.update u i x` | the function `u` with its value at `i` replaced by `x` |
| `Function.update u i x j` | that function, read at `j` |
| `Pi.single i x` | the function that is `x` at `i` and 0 everywhere else: only ball `i` moves |
| `Pi.single i x j` | that function, read at `j` |

What the model leaves out: `hit` has no test for contact or approach, so it applies an impulse even to balls that
are at rest or separating. The collisions happen one pair at a time, in a fixed order. This is how a physics
engine usually treats a row of balls; it is not a model of all balls touching and being struck at the same
instant.

---

## Part 1 · `collide_equal_masses_swap`

Statement: two balls of equal mass that collide with `e = 1` exchange their velocities, `(a, b)` becomes
`(b, a)`. R1, R2, `constructor`, then R3 and `ring` in each goal
([`TACTIC_STATES.md`](../../../TACTIC_STATES.md), "Structure" and "Closing").

**R1 · `simp only [f]`** changes the **goal**: it replaces the name `f` by its body. It also substitutes a
`let` and computes `.1` and `.2` of a pair. Placeholders: `(c x : ℝ)`, `(P : ℝ × ℝ → Prop)`, and `f` defined by
`def f (c x : ℝ) : ℝ × ℝ := let s := x / c; (x - s, x + s)`.

| Before | After |
|---|---|
| `⊢ P (f c x)` | `⊢ P (x - x / c, x + x / c)` |

**R2 · `rw [Prod.mk.injEq]`** changes the **goal**: two pairs are equal exactly when both components are.
Placeholders: `(x y z w : ℝ)`.

| Before | After |
|---|---|
| `⊢ (x, y) = (z, w)` | `⊢ x = z ∧ y = w` |

**R3 · `field_simp`** changes the **goal**: it cancels common factors and multiplies an equation out until no `/`
is left. It has to know that each denominator is not 0; a hypothesis `0 < c` in the context is enough, for `c`
and for `c + c`. Placeholders: `(c x y : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `hc : 0 < c ⊢ x / c = y` | `⊢ x = c * y` |
| `hc : 0 < c ⊢ c * x / (c + c) = y` | `⊢ x = (1 + 1) * y` |

**W1: an equation between pairs.** `share c d x` splits a load `x` between two springs of stiffness `c` and `d`.
For equal springs, R1 and R2 give

```lean-goal
⊢ (c * (x / (c + c)), c * (x / (c + c))) = (x / 2, x - x / 2)
⊢ c * (x / (c + c)) = x / 2 ∧ c * (x / (c + c)) = x - x / 2
```

and `constructor` makes one goal for each component. `field_simp` and `ring` close both.

---

## Part 2 · `sweep_passes_velocity`

Statement: at the start only ball 0 moves, with velocity `v`. After `n` collisions only ball `n` moves, with the
same velocity `v`. Part 1 is all the physics this needs: a collision swaps two entries of the velocity function.

### Induction on the number of collisions

**R4 · `induction n with`** changes the **goal list** and the **context**: one goal for `0`, and one for `k + 1`
that has the statement for `k` as the hypothesis `ih`. Placeholders: `(Q : ℕ → Prop) (n : ℕ)`. Write it as

```lean
induction n with
| zero => …
| succ k ih =>
  …
```

| Before | After, `zero` | After, `succ k ih` |
|---|---|---|
| `n : ℕ ⊢ Q n` | `⊢ Q 0` | `k : ℕ, ih : Q k ⊢ Q (k + 1)` |

**R5 · `rw [g]`** for a function `g` defined by recursion changes the **goal**: `g (k + 1) x` becomes the body of
that case. It unfolds one step only, and it needs `0` or `k + 1` to be visible. Placeholders: `(k : ℕ) (x : ℝ)`,
and `twice` defined by `twice 0 x = x` and `twice (k + 1) x = 2 * twice k x`.

| Before | After |
|---|---|
| `⊢ P (twice (k + 1) x)` | `⊢ P (2 * twice k x)` |

**W2: R4 and R5 together.** `twice n 0 = 0` is proved by induction on `n`. The case `zero` is `rfl`. In the case
`succ`, `rw [twice, ih]` unfolds one step and uses the hypothesis, and `ring` closes `2 * 0 = 0`.

**R6 · `simp only [hF]`** with an equation `hF : ∀ x y, F x y = (…, …)` changes the **goal**: it rewrites every
`F x y` and then computes `.1` and `.2`. A theorem of yours works as `hF` once you give it its hypotheses, as in
`simp only [my_theorem c hc]`, and a definition can stand in the same list. Placeholders:
`(F : ℝ → ℝ → ℝ × ℝ) (x y : ℝ) (P : ℝ → ℝ → Prop)`.

| Before | After |
|---|---|
| `hF : ∀ (x y : ℝ), F x y = (x + y, x) ⊢ P (F x y).1 (F x y).2` | `⊢ P (x + y) x` |

### Reading `Pi.single` at an index

**R7 · `rw [Pi.single_eq_same]`** changes the **goal**: at its own index, `Pi.single i x` is `x`. Placeholders:
`(i : ℕ) (x : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (Pi.single i x i)` | `⊢ P x` |

**R8 · `rw [Pi.single_eq_of_ne hj]`** changes the **goal**: at any other index it is 0. The hypothesis is
`hj : j ≠ i`, with the index you read on the left. Placeholders: `(i j : ℕ) (x : ℝ)`.

| Before | After |
|---|---|
| `hj : j ≠ i ⊢ P (Pi.single i x j)` | `⊢ P 0` |

**R9 · `omega`** **closes** linear equations, inequalities and `≠` between natural numbers. Use it in place of a
hypothesis: `Pi.single_eq_of_ne (by omega : i + 2 ≠ i)`. Placeholders: `(i : ℕ)`.

| Before | After |
|---|---|
| `⊢ i + 2 ≠ i` | no goals |

### Comparing two functions

**R10 · `ext i`** changes the **goal** and the **context**: two functions are equal when they agree at every
index. Placeholders: `(p q : ℕ → ℝ)`.

| Before | After |
|---|---|
| `⊢ p = q` | `i : ℕ ⊢ p i = q i` |

**R11 · `by_cases h : A`** changes the **goal list**: one goal where `A` holds and one where it does not. `A` is
your choice. For numbers, `h : ¬i = 3` and `h : i ≠ 3` are the same statement, so `h` fits R8 and R13.
Placeholders: `(A G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : A ⊢ G`, `h : ¬A ⊢ G` |

**R12 · `rw [Function.update_self]`** changes the **goal**: at the index that was written, the updated function has
the new value. Placeholders: `(u : ℕ → ℝ) (i : ℕ) (x : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (Function.update u i x i)` | `⊢ P x` |

**R13 · `rw [Function.update_of_ne hj]`** changes the **goal**: at any other index, the update has no effect.
`hj : j ≠ i` has the index you read on the left. Placeholders: `(u : ℕ → ℝ) (i j : ℕ) (x : ℝ)`.

| Before | After |
|---|---|
| `hj : j ≠ i ⊢ P (Function.update u i x j)` | `⊢ P (u j)` |

**W3: is an updated function equal to another one?** The zero function with `x` written at index 3 is
`Pi.single 3 x`. After `ext i` the goal is

```lean-goal
⊢ Function.update (fun x => 0) 3 x i = Pi.single 3 x i
```

One update wrote one index, so there is one question: `by_cases h : i = 3`. If yes, `rw [h]` and then R12 and R7.
If no, R13 and R8 with the same `h`.

---

## Traps

- `ring` without `field_simp` fails in Part 1: it treats `m⁻¹` as an unknown and cannot cancel `m * m⁻¹`.
- `rw [ih]` before `rw [sweep]` fails with "Did not find an occurrence of the pattern": the goal has
  `sweep m (k + 1)`, and `ih` is about `sweep m k`.
- `rw [sweep]` a second time fails with "Failed to rewrite using equation theorems": in `sweep m k`, `k` is
  neither `0` nor `k' + 1`. Use `ih` there.
- `simp only [collide_equal_masses_swap]` without `m hm` leaves every `collide` in the goal: `simp only` cannot
  prove `0 < m` by itself. Give the theorem its arguments.
- `rw [collide_equal_masses_swap m hm]` works too, but leaves pairs such as `(x, y).1` in the goal. `simp only`
  computes them.
- `Function.update_self` needs the same index twice. Right after `ext i` the goal reads the function at `i`, not
  at the written index, so `rw` fails until you split the cases and `rw [h]`.
- With two updates, one inside the other, `rw` reaches the inner one only after the outer one is gone. Ask about
  the index of the outer update first.
- In R8 and R13 the order in `≠` matters: `hj : i ≠ j` is a different statement. `hj.symm` turns it around.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| definition → formula, `let` and `.1` computed | `simp only [f]` | R1 |
| `(x, y) = (z, w)` → two equations | `rw [Prod.mk.injEq]`, then `constructor` | R2 |
| an equation with `/` | `field_simp`, then `ring` | R3 |
| a claim for every `n : ℕ` | `induction n with` | R4 |
| one step of a recursive function | `rw [g]` | R5 |
| replace calls by the pair they return | `simp only [my_theorem c hc]` | R6 |
| `Pi.single i x` at `i` / elsewhere | `rw [Pi.single_eq_same]` / `rw [Pi.single_eq_of_ne h]` | R7, R8 |
| `i + 2 ≠ i` | `omega` | R9 |
| two functions are equal | `ext i` | R10 |
| split on a question about `i` | `by_cases h : i = 3` | R11 |
| `Function.update u i x` at `i` / elsewhere | `rw [Function.update_self]` / `rw [Function.update_of_ne h]` | R12, R13 |
