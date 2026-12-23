# M390 · A braking-distance shield for a double integrator: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** Mathlib's algebra tactics over `ℝ` (`field_simp`,
`positivity`, `linarith`), `split_ifs`, and these words from robot safety:

- A *double integrator* is a body whose command is its acceleration: the acceleration changes the velocity, and
  the velocity changes the position.
- The *braking distance* `v ^ 2 / (2 * b)` is the distance covered from velocity `v` to a stop under the constant
  acceleration `-b`.
- A *shield* is a small checked program between an untrusted controller and the robot. It passes a command on, or
  replaces it by a safe one. The proof is about the shield, so it holds for every controller: `anom` is arbitrary.
- An *inductive* property is one that a step preserves. `Safe` is inductive; `p ≤ o` alone is not (Part 4).

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P (…)` is "the rest of your goal". The step changes only the part inside `P (…)`, wherever it sits in a larger
  goal. The capital `P` has nothing to do with the position `p`.
- `G : Prop` alone is a goal that the step leaves alone.
- Placeholders are written as Lean binders, such as `(x y : ℝ)`.
- The guide's own structure is `Cart`, with the fields `left` (distance still to cover) and `fuel`.
  `Enough m c` says `0 ≤ c.fuel ∧ c.left ≤ c.fuel / m`: at `m` units of fuel per unit of distance, the fuel lasts.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `s.p`, `s.v` | position and velocity of the state `s` |
| `{ p := x, v := y }` | the state with position `x` and velocity `y`; you write `⟨x, y⟩` |
| `{ p := x, v := y }.p` | the position of that state, so `x` (R5) |
| `s.v + -b * dt` | the velocity after a braking step, if it is not negative |
| `s.p - s.v ^ 2 / (2 * -b)` | the place where the robot stops. The `-b` makes it `s.p` **plus** the braking distance |
| `Safe o b s` | `0 ≤ s.v ∧ s.p + s.v ^ 2 / (2 * b) ≤ o` |
| `if A then x else y` | `x` when `A` holds, and `y` otherwise (R3) |
| `noncomputable def` | a definition that Lean cannot run, because it computes with real numbers. Proofs use it as usual |
| `open Classical in` | an `if` needs a way to decide its condition. Lean finds none for `Safe …`, so classical logic (`A` or `¬A`) supplies it. No proof step depends on this |
| `run o b dt anom s0 k` | the state after `k` shielded steps |
| `¬A` | not `A`; it is `A → False` |
| `case pos`, `case neg` | the two goals of `split_ifs`: the condition holds, or it does not |

---

## Part 1 · `brake_safe`

Statement: if `s` is `Safe`, then so is the state after one step of full braking. In both branches of `kin` the sum
position + braking distance is the same before and after the step. That is the equation `key`.

**R1 · `obtain ⟨h1, h2⟩ := h`** changes the **context**: it splits `h : A ∧ B` into its halves. It also looks
through a name such as `Enough` or `Safe`, so no `unfold` is needed. Placeholders: `(m : ℝ) (c : Cart) (G : Prop)`.

| Before | After |
|---|---|
| `h : Enough m c ⊢ G` | `h1 : 0 ≤ c.fuel, h2 : c.left ≤ c.fuel / m ⊢ G` |

**R2 · `unfold f`** changes the **goal**: every `f …` becomes its body. The guide's function is `drive m c d`: drive
the distance `d`, or as far as the fuel goes. Placeholders: `(m d : ℝ) (c : Cart) (P : Cart → Prop)`.

| Before | After `unfold drive` |
|---|---|
| `⊢ P (drive m c d)` | `⊢ P (if m * d ≤ c.fuel then { left := c.left - d, fuel := c.fuel - m * d } else { left := c.left - c.fuel / m, fuel := 0 })` |

**R3 · `split_ifs with hc`** changes the **goal list and the context**: one goal per branch of an `if` in the goal.
`hc` is the condition in the first goal, and its negation in the second. Placeholders: `(A : Prop) (x y : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (if A then x else y)` | `hc : A ⊢ P x`, `hc : ¬A ⊢ P y` |

**R4 · `refine ⟨h, ?_⟩`** changes the **goal**: it proves the first half of `A ∧ B` with `h` and leaves `B`. It also
looks through a name such as `Enough`. The new goal shows fields of an explicit structure. Placeholders:
`(m x y : ℝ)`.

| Before | After |
|---|---|
| `h : 0 ≤ y ⊢ Enough m { left := x, fuel := y }` | `⊢ { left := x, fuel := y }.left ≤ { left := x, fuel := y }.fuel / m` |

**R5 · `dsimp only`** changes the **goal**: a field of an explicit structure becomes its value. The step is there
for you to read the goal; the next `rw [key]` would also work without it. Placeholders: `(x y : ℝ)`.

| Before | After |
|---|---|
| `⊢ P ({ left := x, fuel := y }.left + { left := x, fuel := y }.fuel)` | `⊢ P (x + y)` |

**R6 · `field_simp`** changes the **goal**: it multiplies an equation out until no `/ d` is left. It needs `d ≠ 0`,
and it finds that itself from `hd : 0 < d` in the context. Placeholders: `(x y d : ℝ)`.

| Before | After |
|---|---|
| `hd : 0 < d ⊢ x + y ^ 2 / d = x + y` | `⊢ x * d + y ^ 2 = d * (x + y)` |

**R7 · `ring`** **closes** an equation between polynomials. It multiplies everything out and compares. It uses no
hypotheses. Placeholders: `(x y : ℝ)`.

| Before | After |
|---|---|
| `⊢ x * (x + 2 * y) + y ^ 2 = (x + y) ^ 2` | no goals |

### Worked combination (W1, on objects that are not the exercise's)

**W1: a quantity that a step keeps in balance.** If the fuel lasts, it still lasts after `drive`. The goal at the
start; then in the first branch after R3, after R4 and after R5; then after `rw [key]` with
`key : (c.fuel - m * d) / m = c.fuel / m - d`:

```lean-goal
⊢ Enough m (drive m c d)
⊢ Enough m { left := c.left - d, fuel := c.fuel - m * d }
⊢ { left := c.left - d, fuel := c.fuel - m * d }.left ≤ { left := c.left - d, fuel := c.fuel - m * d }.fuel / m
⊢ c.left - d ≤ (c.fuel - m * d) / m
⊢ c.left - d ≤ c.fuel / m - d
```

In the second branch the fuel ends on the way, and the new fuel is 0. After R3, after R5, and after `rw [key]` with
`key : 0 / m = 0`:

```lean-goal
⊢ Enough m { left := c.left - c.fuel / m, fuel := 0 }
⊢ c.left - c.fuel / m ≤ 0 / m
⊢ c.left - c.fuel / m ≤ 0
```

---

## Part 2 · `shield_step`

Statement: one shielded step leads from a `Safe` state to a `Safe` state, whatever `anom` is; and if `anom` itself
leads to a `Safe` state, the shield returns `anom`. Start with R2 on `shield` only, then R3.

**R8 · `exact ⟨h, fun _ => rfl⟩`** **closes** `A ∧ (B → x = x)`. `fun _ =>` takes the assumption `B` and ignores it;
`rfl` proves `x = x`. Placeholders: `(A B : Prop) (x : ℝ)`.

| Before | After |
|---|---|
| `h : A ⊢ A ∧ (B → x = x)` | no goals |

**R9 · `exact T hm h`** **closes** the goal that the theorem `T` states. You give the hypotheses; Lean finds the
arguments in braces. The guide's theorem is `enough_left`, which needs `0 < m` and `Enough m c`. Such a term also fits
inside `⟨_, _⟩`. Placeholders: `(m : ℝ) (c : Cart)`.

| Before | After `exact enough_left hm h` |
|---|---|
| `hm : 0 < m, h : Enough m c ⊢ c.left * m ≤ c.fuel` | no goals |

**R10 · `fun h' => absurd h' hn`** **closes** `A → B` when `hn : ¬A` is in the context. `absurd h' hn` takes a proof of
`A` and a proof of `¬A`, and proves anything. Placeholders: `(A B : Prop)`.

| Before | After `exact fun h' => absurd h' hn` |
|---|---|
| `hn : ¬A ⊢ A → B` | no goals |

### Worked combination (W2, on objects that are not the exercise's)

**W2: a filter that is an `if`.** `add x y = if x + y ≤ 5 then x + y else x`: a counter at `x` skips an
addition that would take it above 5. With `h : x ≤ 5`, the goal at the start, then the two goals after R2 and R3:

```lean-goal
⊢ add x y ≤ 5 ∧ (x + y ≤ 5 → add x y = x + y)
⊢ x + y ≤ 5 ∧ (x + y ≤ 5 → x + y = x + y)
⊢ x ≤ 5 ∧ (x + y ≤ 5 → x = x + y)
```

R8 closes the first. The second takes `⟨h, fun h' => absurd h' hx⟩` (R10), where `hx : ¬x + y ≤ 5`.

---

## Part 3 · `run_stays_short`

Statement: from a `Safe` start, the position after `k` shielded steps is at most `o`, for every sequence of proposals.
Prove `Safe` for every step first, then read `p ≤ o` off at step `k`.

**R11 · `induction n with`** changes the **goal list and the context**: a goal for `0`, and a goal for `n + 1` that has
the claim for `n` as `ih`. Write the cases as `| zero => …` and `| succ n ih => …`. Placeholders: `(Q : ℕ → Prop)`.

| Before | After |
|---|---|
| `n : ℕ ⊢ Q n` | `⊢ Q 0`, `ih : Q n ⊢ Q (n + 1)` |

`run … 0` is `s0` by definition, and `run … (n + 1)` is one `kin` step with the shielded command. `exact` sees through
both, so no `unfold run` is needed.

**R12 · `exact (T …).1`** **closes** `A` when `T …` proves `A ∧ B`. `.2` is the other half. Placeholders:
`(A B : ℕ → Prop) (T : ∀ n, A n → A (n + 1) ∧ B n)`.

| Before | After `exact (T n ih).1` |
|---|---|
| `ih : A n ⊢ A (n + 1)` | no goals |

**R13 · `have hd : 0 ≤ e := by positivity`** changes the **context**: it adds the sign of `e`. `positivity` reads the
sign off the shape of `e`: an even power is `≥ 0`, and products and quotients of parts with known signs are too. It
finds `0 < m` in the context. Placeholders: `(m t : ℝ) (G : Prop)`.

| Before | After |
|---|---|
| `hm : 0 < m ⊢ G` | `hd : 0 ≤ t ^ 2 / (3 * m) ⊢ G` |

**R14 · `linarith`** **closes** a goal `≤`, `<` or `=` that follows from the hypotheses by adding them up with constant
factors. `t ^ 2 / m` counts as one unknown, so its sign must be in the context. Placeholders: `(x c m t : ℝ)`.

| Before | After |
|---|---|
| `hp : x + t ^ 2 / m ≤ c, hd : 0 ≤ t ^ 2 / m ⊢ x ≤ c` | no goals |

### Worked combination (W3, on objects that are not the exercise's)

**W3: a bound for every step, then its use at one step.** `count u n` starts at 0 and tries to add
`u n` in step `n`, with the filter `add`. To prove `count u k - t ^ 2 / 2 ≤ 5`:

| Step | State after it |
|---|---|
| start | `⊢ count u k - t ^ 2 / 2 ≤ 5` |
| inside `hall : ∀ n, count u n ≤ 5`, case `succ` (R11) | `ih : count u n ≤ 5 ⊢ count u (n + 1) ≤ 5` |
| `exact (add_spec ih (u n)).1` (R12) | that case is closed |
| `have hk := hall k` | `hk : count u k ≤ 5 ⊢ count u k - t ^ 2 / 2 ≤ 5` |
| `have hd : … := by positivity` (R13) | `hd : 0 ≤ t ^ 2 / 2 ⊢ count u k - t ^ 2 / 2 ≤ 5` |
| `linarith` (R14) | no goals |

---

## Part 4 · `position_check_fails`

Statement: some state has `0 ≤ v` and `p ≤ 0`, and yet one step of full braking ends beyond the obstacle at 0 (with
`b = 1` and `dt = 1`). So a shield that checks only `p ≤ o` can accept a state from which even full braking does not
help. `Safe` contains the velocity for this reason.

**R15 · `refine ⟨⟨x, y⟩, ?_, ?_⟩`** changes the **goal list**: the inner `⟨x, y⟩` is the state that you claim exists, and
each `?_` is one condition on it. Use one `?_` per condition. Placeholders: `(A B : Cart → Prop) (x y : ℝ)`.

| Before | After |
|---|---|
| `⊢ ∃ c, A c ∧ B c` | `⊢ A { left := x, fuel := y }`, `⊢ B { left := x, fuel := y }` |

**R16 · `norm_num [f]`** **closes** a goal about numbers. It opens `f`, reads the fields, decides the condition of an
`if`, and computes.

| Before | After `norm_num [drive]` |
|---|---|
| `⊢ (drive 2 { left := 7, fuel := 10 } 3).fuel = 4` | no goals |

---

## Traps

- `ring` alone cannot prove `key`: it leaves terms with `b⁻¹`, because it does not know that `b` is not 0. Run
  `field_simp` first.
- If `field_simp` already closes the goal (W1, first branch), a `ring` after it fails with "no goals". Delete it.
- In `shield_step`, do not unfold `kin`. `split_ifs` then splits on the first `if` of the motion, not on the
  shield's condition, and the goals fill the screen. You only need what `brake_safe` says about `kin`.
- Induction directly on `(run o b dt anom s0 k).p ≤ o` gets stuck: its `ih` says nothing about the velocity. Part 4
  gives a state with `p ≤ o` that one shielded step takes past `o`, so that induction step is false.
- `linarith` in `run_stays_short` fails without `hd`: it does not know that a fraction with a square is `≥ 0`.
- `norm_num` without `[kin]` closes the first two goals of Part 4 and stops at the third, because it does not open
  `kin`.
- `kin` is the exact motion only for `0 ≤ s.v` and `0 < dt`. For `s.v = -5`, `a = 1`, `dt = 1` it returns velocity 0,
  but the real velocity is `-4`. `Safe` contains `0 ≤ s.v`, so the theorems never use `kin` on such a state. There is
  no hypothesis `0 < dt`: a real step has it, but `key` is an identity, so no proof needs it.
- `0 < b` does matter. Lean defines `y / 0 = 0`, so for `b = 0` the "braking distance" would be 0 for every velocity.
- The theorem speaks about the end of each step. It covers the time inside a step too: the velocity is never
  negative there, so the position is largest at the end. That remark is not part of the Lean statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| split `h : A ∧ B`, also behind a name | `obtain ⟨h1, h2⟩ := h` | R1 |
| open a definition | `unfold f` | R2 |
| one goal per branch of an `if` | `split_ifs with hc` | R3 |
| prove one half of `A ∧ B` now | `refine ⟨h, ?_⟩` | R4 |
| `0 ≤ 0` | `le_refl 0` | R4 |
| read a field of `{ p := x, v := y }` | `dsimp only` | R5 |
| equation with `/` | `field_simp`, then `ring`, with `0 < b` in the context | R6, R7 |
| use the equation `key` | `rw [key]` | TACTIC_STATES |
| `A ∧ (B → x = x)` from `h : A` | `exact ⟨h, fun _ => rfl⟩` | R8 |
| use a theorem you proved | `exact T hm h` | R9 |
| `A → B` from `hn : ¬A` | `fun h' => absurd h' hn` | R10 |
| a fact for every step | `have hall : ∀ n, … := by`, `intro n`, `induction n with` | R11 |
| first half of a theorem `A ∧ B` | `(T …).1` | R12 |
| the sign of a fraction | `have hd : 0 ≤ e := by positivity` | R13 |
| linear goal from the hypotheses | `linarith` | R14 |
| give a state for `∃` | `refine ⟨⟨x, y⟩, ?_, ?_, ?_⟩` | R15 |
| goal about numbers | `norm_num [f]` | R16 |
| see the state | infoview | |
