# M342 · Online softmax: running max and rescaled sum: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033); E175: the correction factor `exp (m - m')` and its
two lemmas `Real.exp_add` (R10) and `sub_add_sub_cancel` (R11); M336: a loop as a left fold
`List.foldl` and induction on a list with the accumulator generalized (R1–R4 repeat this, now for a
state that is a pair).
**New here:** the online-softmax recurrence, where one step rescales the running sum when the max grows,
so the invariant needs two rescalings in a row (the old sum and the new term, R8–R12); core's
`List.max?` read as a fold (R13, R14); using a lemma whose hypothesis holds by `rfl` (R16); and
normalizing a list sum: `List.sum_map_mul_right`, `mul_inv_cancel₀`, `List.sum_pos` (R17–R23).

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`/`apply`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`, or `P : List ℝ → Prop`, …). The step changes only the
  part inside `P (…)`, wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{α β : Type}` are any types. `f : β → α → β` is a loop body:
  it takes the state and the next element and returns the new state.
- "no goals" means the tactic closed the goal.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `x :: xs` | the list whose first element is `x` and whose rest is `xs`: one row of scores |
| program instance | Triton's name for one launched copy of the kernel; here it owns one row (the topic's "thread") |
| `List.foldl f b xs` | the loop `s = b; for y in xs: s = f(s, y)`, returning the last `s` |
| `List.foldl step (m, l) xs` | the kernel's loop from the state `(m, l)` = (running max, running sum) |
| `List.foldl max m xs` | the max of `m` and every score in `xs` |
| `(a, b).1`, `(a, b).2` | the first and second component of the pair, i.e. `a` and `b` (R7 reads them) |
| `List.map f l` | `f` applied to every element of `l` |
| `l.sum`, `(List.map f l).sum` | the sum of the elements of `l`, resp. of `f y` over every element `y` of `l`, repeats counted (a list sum; there is no `∑` here) |
| `Real.exp t` | `e^t` (the kernel's `tl.exp`) |
| `(x :: xs).max?` | core's maximum of a list: `none` for `[]`, `some M` with `M` the largest element otherwise |
| `some a = some b` | an equation between two `Option` values (R14 turns it into `a = b`) |
| `a⁻¹` | `1 / a` |
| `x_1` | a bound variable that Lean renamed because `x` is already taken |
| `case a`, `case cons` | the name of a goal; the goal list shows it above the goal |

---

## Part 1 · `foldl_step`

Statement: `xs.foldl step (m, l) = (M, l * exp (m - M) + (xs.map fun y => exp (y - M)).sum)` with
`M = xs.foldl max m`.
Reading `xs` from any state `(m, l)` gives the max of everything, and the old sum rescaled to the new max
plus one term per new score. This is the kernel's loop invariant.

### Induction over the fold

**R1 · `induction xs generalizing a with | nil => ?_ | cons y ys ih => ?_`** changes the **goal list and the
context**. There is one goal for `[]` and one for `y :: ys`. `generalizing a` removes `a` from the context
before the induction, so `ih` starts with `∀ (a : ℕ)` and each case gets its own `a`. Arms `?_` leave both
goals open, to be done next with `·`. Placeholders: `(P : ℕ → List ℕ → Prop) (xs : List ℕ) (a : ℕ)`.
In the exercise the start state is the pair `(m, l)` and both components change in a step, so
generalize both: `generalizing m l` (see the Traps for `generalizing m` alone).

| Before | After |
|---|---|
| `xs : List ℕ, a : ℕ ⊢ P a xs` | `a : ℕ ⊢ P a []`, `ih : ∀ (a : ℕ), P a ys, a : ℕ ⊢ P a (y :: ys)` |

**R2 · `rw [List.foldl_cons]`** changes the **goal**. The lemma is
`List.foldl_cons : foldl f b (a :: l) = foldl f (f b a) l`: it runs the first iteration. `rw` fixes `f` at
the first fold over a cons it meets, reading left to right. In the exercise that is the `foldl step` on the
left side; the `foldl max m (y :: ys)` on the right is a different `f`, so it stays (step 5 expands it).
Placeholders: `{α β : Type} (f : β → α → β) (b : β) (a : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.foldl f b (a :: l))` | `⊢ P (List.foldl f (f b a) l)` |

**R3 · `rw [d]`** for a definition over pairs changes the **goal**: `d (a, n) y` becomes its body. The body
says `s.1`, `s.2`, so after the rewrite they read `(a, n).1`, `(a, n).2`; they are left like that until a
`simp only` (R7). Placeholders: `cnt (s : ℕ × ℕ) (y : ℕ) : ℕ × ℕ := (s.1 + y, s.2 + 1)`, `(a n y : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (cnt (a, n) y)` | `⊢ P ((a, n).1 + y, (a, n).2 + 1)` |

**R4 · `rw [ih]`** with `ih : ∀ a b, …` changes the **goal**: `rw` finds `a` and `b` in the goal. Its pattern
is `ys.foldl f (?a, ?b)`, so the state must be a pair written out, `(_, _)`, which is what R3 produced.
Placeholders: `(f : ℕ × ℕ → ℕ → ℕ × ℕ) (g : ℕ → ℕ → ℕ × ℕ) (ys : List ℕ) (c d : ℕ)`.

| Before | After |
|---|---|
| `ih : ∀ (a b : ℕ), List.foldl f (a, b) ys = g a b ⊢ P (List.foldl f (c, d) ys)` | `⊢ P (g c d)` |

### The right side on `y :: ys`

**R5 · `List.map_cons`** changes the **goal**: `map f (a :: l) = f a :: map f l`. Placeholders:
`(f : ℝ → ℝ) (a : ℝ) (l : List ℝ)`.

| Before | After |
|---|---|
| `⊢ P (List.map f (a :: l))` | `⊢ P (f a :: List.map f l)` |

**R6 · `List.sum_cons`** changes the **goal**: `(a :: l).sum = a + l.sum`. Placeholders: `(a : ℝ) (l : List ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a :: l).sum` | `⊢ P (a + l.sum)` |

**R7 · `simp only [...]`** also reads pair projections and changes the **goal**: `(a, b).1` becomes `a`.
Every `simp only` does this on the side; `simp only []` does nothing else. So
`simp only [List.foldl_cons, List.map_cons, List.sum_cons]` expands the right side AND cleans up the
`(m, l).1` left by R3. Placeholders: `(a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (a, b).1` | `⊢ P a` |

**W1 · a running (sum, count) fold** (guide W1): `xs.foldl cnt (a, n) = (a + xs.sum, n + xs.length)`, the same
proof shape as Part 1 with simpler arithmetic. R1, then `· simp` for `[]`, then in the `cons` goal R2, R3, R4,
then `simp only [List.sum_cons, List.length_cons]` (R6, R7), then `rw [add_assoc]` twice (R12; the first
regroups the sum, the second the count) and `rw [Nat.add_comm 1]` (`1 + t = t + 1`), which closes the goal:

```lean-goal
⊢ List.foldl cnt (a, n) (y :: ys) = (a + (y :: ys).sum, n + (y :: ys).length)
⊢ List.foldl cnt (cnt (a, n) y) ys = (a + (y :: ys).sum, n + (y :: ys).length)
⊢ List.foldl cnt ((a, n).1 + y, (a, n).2 + 1) ys = (a + (y :: ys).sum, n + (y :: ys).length)
⊢ ((a, n).1 + y + ys.sum, (a, n).2 + 1 + ys.length) = (a + (y :: ys).sum, n + (y :: ys).length)
⊢ (a + y + ys.sum, n + 1 + ys.length) = (a + (y + ys.sum), n + (ys.length + 1))
⊢ (a + (y + ys.sum), n + 1 + ys.length) = (a + (y + ys.sum), n + (ys.length + 1))
⊢ (a + (y + ys.sum), n + (1 + ys.length)) = (a + (y + ys.sum), n + (ys.length + 1))
```

`rw [ih]` (third line to fourth) works only because `ih` is `∀ (a n : ℕ), …`: the state after one element is
`((a, n).1 + y, …)`, not `(a, n)`.

### Rescaling: two rescalings in a row

After R7 the exercise's goal is a pair equation whose first components already agree. The second
components differ by the rescaling: the left side has `(l * exp (m - a) + exp (y - a)) * exp (a - M)` with
`a = max m y`, the right side `l * exp (m - M) + exp (y - M)`.

**R8 · `add_mul`** changes the **goal**: `(a + b) * c = a * c + b * c`. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P ((a + b) * c)` | `⊢ P (a * c + b * c)` |

**R9 · `mul_assoc`** changes the **goal**: `a * b * c = a * (b * c)` (`*` groups to the left), so the two
exponentials sit next to each other. `rw` regroups the first such product it meets. Placeholders:
`(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a * b * c)` | `⊢ P (a * (b * c))` |

**R10 · `rw [← Real.exp_add]`** changes the **goal**: `exp a * exp b` becomes `exp (a + b)` (E175 R1). With
several such products, `rw` merges the first one it meets, reading left to right, and leaves the others; a
second `rw [← Real.exp_add]` gets the next one. Placeholders: `(a b c d : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (Real.exp a * Real.exp b) (Real.exp c * Real.exp d)` | `⊢ P (Real.exp (a + b)) (Real.exp c * Real.exp d)` |

**R11 · `rw [sub_add_sub_cancel]`** changes the **goal**: `a - b + (b - c) = a - c`, the middle max cancels
(E175 R2). Like R10 it rewrites the first match only, so it is used twice. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a - b + (b - c))` | `⊢ P (a - c)` |

**R12 · `rw [add_assoc]`** **closes** the goal here: `a + b + c = a + (b + c)`, and `rw` closes `t = t` by
itself. In the exercise the left side is `l * … + exp … + sum`, the right side `l * … + (exp … + sum)`
(R6 put the parentheses there). Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ a + b + c = a + (b + c)` | no goals |

**W2 · rescale a running sum plus a new term** (guide W2): reference `q` → `s`, with letters `c p q r s`.
R8, R9, R10, R10, R11, R11; the last rewrite closes the goal:

```lean-goal
⊢ (c * Real.exp (p - q) + Real.exp (r - q)) * Real.exp (q - s) = c * Real.exp (p - s) + Real.exp (r - s)
⊢ c * Real.exp (p - q) * Real.exp (q - s) + Real.exp (r - q) * Real.exp (q - s) = c * Real.exp (p - s) + Real.exp (r - s)
⊢ c * (Real.exp (p - q) * Real.exp (q - s)) + Real.exp (r - q) * Real.exp (q - s) = c * Real.exp (p - s) + Real.exp (r - s)
⊢ c * Real.exp (p - q + (q - s)) + Real.exp (r - q) * Real.exp (q - s) = c * Real.exp (p - s) + Real.exp (r - s)
⊢ c * Real.exp (p - q + (q - s)) + Real.exp (r - q + (q - s)) = c * Real.exp (p - s) + Real.exp (r - s)
⊢ c * Real.exp (p - s) + Real.exp (r - q + (q - s)) = c * Real.exp (p - s) + Real.exp (r - s)
```

The first `rw [← Real.exp_add]` hits the `c * (…)` product because it comes first; the second hits the
new term's product. In the exercise the goal is a pair and ends in `+ sum`, so one `rw [add_assoc]` (R12)
is left at the end.

---

## Part 2 · `kernel_eq`

Statement: if `(x :: xs).max? = some M`, then `kernel x xs = (M, ((x :: xs).map fun y => exp (y - M)).sum)`. Pass 1,
started at `(x, 1)`, returns the row max and the softmax denominator relative to it. This is Part 1 at the
start state `(x, 1)`, once `M` is written as a fold.

**R13 · `simp only [List.max?] at h`** changes the **context**: core defines the max of a nonempty list as a
fold of `max` from its first element, so `(x :: xs).max?` becomes `some (List.foldl max x xs)`.
Placeholders: `(x M : ℝ) (xs : List ℝ)`.

| Before | After |
|---|---|
| `h : (x :: xs).max? = some M ⊢ P` | `h : some (List.foldl max x xs) = some M ⊢ P` |

**R14 · `simp only [Option.some.injEq] at h`** changes the **context**: `some a = some b` becomes `a = b`
(`some` is injective). R13 and R14 go together: `simp only [List.max?, Option.some.injEq] at hM`.
Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `h : some a = some b ⊢ P` | `h : a = b ⊢ P` |

**R15 · `rw [h]`** with `h : t = M` changes the **goal**: every `t` becomes `M`, also inside `fun y => …`.
That works because `t` does not mention the bound `y` (contrast the Traps). Placeholders:
`(t M : ℝ) (l : List ℝ)`.

| Before | After |
|---|---|
| `⊢ P t (List.map (fun y => y - t) l)` | `⊢ P M (List.map (fun y => y - M) l)` |

After `rw [kernel, foldl_step, hM]` the goal is
`(M, 1 * Real.exp (x - M) + (List.map (fun y => Real.exp (y - M)) xs).sum) = (M, (List.map (fun y => Real.exp (y - M)) (x :: xs)).sum)`,
and `simp` closes it (`one_mul`, R5, R6).

---

## Part 3 · `softmax_sum_one`

Statement: `(softmax x xs).sum = 1`. The outputs `exp (y - m) / l` of pass 2 sum to 1, because `l` is
exactly the sum of the numerators (Part 2) and that sum is positive.

**R16 · `rw [lemma a _ rfl]`** changes the **goal**: it uses a lemma with a hypothesis, proving the
hypothesis by `rfl`. The `_` is a value Lean finds by itself: checking `rfl` against `a + a = ?b` sets
`?b := a + a`. In the exercise, `rfl` proves `(x :: xs).max? = some ?M` by unfolding `List.max?` (R13), which
sets `?M := List.foldl max x xs`. Placeholders: `twice_eq (a b : ℕ) (h : a + a = b) : 2 * a = b`, `(a : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (2 * a)` | `⊢ P (a + a)` |

**R17 · `simp only [div_eq_mul_inv]`** changes the **goal**: `a / b` becomes `a * b⁻¹`, also under `fun`
(where `rw` cannot reach, since the term mentions the bound `y`). Like any `simp only`, it also reads the
pair projections that R16 left (R7). Placeholders: `(l : List ℝ) (f : ℝ → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (List.map (fun y => f y / c) l)` | `⊢ P (List.map (fun y => f y * c⁻¹) l)` |

**R18 · `rw [List.sum_map_mul_right]`** changes the **goal**. The lemma is
`List.sum_map_mul_right : (map (fun b => f b * r) l).sum = (map f l).sum * r`: a constant factor comes out of
the sum. `r` must not depend on the element. Placeholders: `(l : List ℝ) (f : ℝ → ℝ) (r : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (List.map (fun b => f b * r) l).sum` | `⊢ P ((List.map f l).sum * r)` |

**R19 · `apply mul_inv_cancel₀`** changes the **goal**: `mul_inv_cancel₀ : a ≠ 0 → a * a⁻¹ = 1`, so what is
left is `a ≠ 0`. Placeholders: `(a : ℝ)`.

| Before | After |
|---|---|
| `⊢ a * a⁻¹ = 1` | `⊢ a ≠ 0` |

**R20 · `apply ne_of_gt`** changes the **goal**: `a ≠ 0` follows from `0 < a`. Placeholders: `(a : ℝ)`.

| Before | After |
|---|---|
| `⊢ a ≠ 0` | `⊢ 0 < a` |

**R21 · `apply List.sum_pos`** changes the **goal list**. The lemma is
`List.sum_pos : (∀ x ∈ l, 0 < x) → l ≠ [] → 0 < l.sum`: a sum of positive numbers over a nonempty list is
positive. Two goals are left. Placeholders: `(l : List ℝ)`.

| Before | After |
|---|---|
| `⊢ 0 < l.sum` | `⊢ ∀ x ∈ l, 0 < x`, `⊢ l ≠ []` |

**R22 · `simp [Real.exp_pos]`** **closes** `∀ z ∈ map (fun y => exp (…)) l, 0 < z`. `simp` turns "every element
of the mapped list" into "every `y ∈ l`, `0 < exp (…)`", and `Real.exp_pos : 0 < Real.exp x` finishes. Plain
`simp` stops there. Placeholders: `(l : List ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ ∀ z ∈ List.map (fun y => Real.exp (y - c)) l, 0 < z` | no goals |

**R23 · `simp`** **closes** `map f (a :: l) ≠ []`: a mapped cons is a cons. Placeholders:
`(f : ℝ → ℝ) (a : ℝ) (l : List ℝ)`.

| Before | After |
|---|---|
| `⊢ List.map f (a :: l) ≠ []` | no goals |

**W3 · weights `exp (2 * y)` divided by their total sum to 1** (guide W3): R17, R18, R19, R20, R21, then R22
and R23 on the two goals:

```lean-goal
⊢ (List.map (fun y => Real.exp (2 * y) / (List.map (fun z => Real.exp (2 * z)) (a :: l)).sum) (a :: l)).sum = 1
⊢ (List.map (fun y => Real.exp (2 * y) * (List.map (fun z => Real.exp (2 * z)) (a :: l)).sum⁻¹) (a :: l)).sum = 1
⊢ (List.map (fun y => Real.exp (2 * y)) (a :: l)).sum * (List.map (fun z => Real.exp (2 * z)) (a :: l)).sum⁻¹ = 1
⊢ (List.map (fun y => Real.exp (2 * y)) (a :: l)).sum ≠ 0
⊢ 0 < (List.map (fun y => Real.exp (2 * y)) (a :: l)).sum
⊢ ∀ x ∈ List.map (fun y => Real.exp (2 * y)) (a :: l), 0 < x
⊢ List.map (fun y => Real.exp (2 * y)) (a :: l) ≠ []
```

In the exercise, R16 first turns `kernel x xs` into Part 2's pair, and then the goal has this shape.

---

## Traps

- **The state is a pair: generalize both components.** M336's accumulator was one number; here a step
  changes both `m` and `l`. With `generalizing m` alone, `ih` is `∀ m, List.foldl step (m, l) ys = …` with
  `l` fixed, while after the first score the state is `(max m y, l * exp (…) + exp (…))`. `rw [ih]` fails
  with "Did not find an occurrence of the pattern List.foldl step (?m, l) ys". Write `generalizing m l` (R1, W1).
- `rw [List.foldl_cons]` rewrites only the `foldl step` on the left side, not the `foldl max` on the right
  (another loop body). Expand the right side with `simp only [List.foldl_cons, …]`, which rewrites every
  fold over a cons (R2, R7).
- `rw [← Real.exp_add]` and `rw [sub_add_sub_cancel]` rewrite the first match only. Part 1 needs each twice:
  once for the old sum `l`, once for the new term `exp (y - …)` (W2).
- `rw` cannot rewrite under `fun y => …` or `∑` when the term mentions the bound `y`: `rw [div_eq_mul_inv]`
  fails in Part 3. Use `simp only [...]` (R17). A term that does not mention `y`, like `List.foldl max x xs`,
  is fine for `rw` (R15).
- `simp` alone does not know `0 < Real.exp t`; give it `Real.exp_pos` (R22).
- `rw` already closes `t = t`, so a trailing `rfl` after `rw [add_assoc]` fails with "No goals".
- After R21 the bound variable may print as `x_1` (the exercise already uses `x`); it does not matter for R22.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a list, state kept general | `induction xs generalizing m l with \| nil => ?_ \| cons y ys ih => ?_` | R1 |
| run the first loop iteration | `rw [List.foldl_cons]` | R2 |
| unfold a definition | `rw [step]` | R3 |
| use the hypothesis at the new state | `rw [ih]` | R4 |
| expand `map`, `sum`, `foldl` on a cons; read `(a, b).1` | `simp only [List.foldl_cons, List.map_cons, List.sum_cons]` | R2, R5–R7 |
| `(a + b) * c`, regroup `a * b * c` | `rw [add_mul, mul_assoc]` | R8, R9 |
| `exp a * exp b → exp (a + b)` | `rw [← Real.exp_add]` | R10 |
| `a - b + (b - c) → a - c` | `rw [sub_add_sub_cancel]` | R11 |
| `a + b + c = a + (b + c)` | `rw [add_assoc]` | R12 |
| `List.max?` hypothesis → fold equation | `simp only [List.max?, Option.some.injEq] at hM` | R13, R14 |
| replace a term everywhere | `rw [hM]` | R15 |
| use Part 2 without naming `M` | `rw [kernel_eq x xs _ rfl]` | R16 |
| `/` → `* ⁻¹` under `fun` | `simp only [div_eq_mul_inv]` | R17 |
| constant factor out of a list sum | `rw [List.sum_map_mul_right]` | R18 |
| `a * a⁻¹ = 1` from `0 < a` | `apply mul_inv_cancel₀; apply ne_of_gt` | R19, R20 |
| a list sum is positive | `apply List.sum_pos`, then `simp [Real.exp_pos]` and `simp` | R21–R23 |
| see the state | infoview | |
