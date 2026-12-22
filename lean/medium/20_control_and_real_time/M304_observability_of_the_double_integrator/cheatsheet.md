# M304 · Position measurements are enough; velocity measurements are not: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033); E163 (`traj`) helps but is not needed. **New here:** Mathlib's
matrix-vector product `*ᵥ` on concrete vectors, showing that two vectors differ, and observability:

- The *double integrator* is a cart on a line, driven by a force. Here it has zero input (no force): in each step
  the position grows by the velocity, and the velocity stays the same.
- A *sensor* shows one coordinate of the state at each time step. In this model it has no error.
- The system is *observable* from a sensor when the sensor's readings over time determine the start. To prove it,
  compute the start from the readings. To disprove it, give two different starts with the same readings.

## How to read an entry

Each entry is one tactic or one lemma used with `rw` or `simp`. It says what changes (the **goal**, the
**context** or the **goal list**), lists the placeholders with their types, then shows the proof state before and
after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- `T : Prop` is a goal that the step leaves alone.
- Placeholders are written as Lean binders, such as `(v w : Fin 2 → ℝ)`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `x : Fin 2 → ℝ` | a vector with two real coordinates: `x 0` is the position, `x 1` the velocity |
| `![a, b]` | the vector with coordinates `a`, `b` |
| `!![a, b; c, d]` | the matrix with rows `a b` and `c d`; `M i j` is row `i`, column `j`, counted from 0 |
| `A *ᵥ x` | matrix `A` times column vector `x`: the state one step after `x` |
| `(A *ᵥ x) 0` | the position one step after `x` |
| `traj A x k` | the state `k` steps after the start `x`, a vector |
| `traj A x k 1` | its coordinate 1: the velocity reading at time `k` |
| `x ≠ x'` | `x = x' → False`: the two vectors differ in some coordinate |
| `vecHead x`, `vecHead (vecTail x)` | `x 0` and `x 1`, in a form `simp` can stop at (see Traps) |
| `(fun i => i) ⟨0, ⋯⟩` | the index `0`, printed this way after `fin_cases` |

---

## Part 1 · `recon`

This hole is a definition, not a proof: from the positions `y0` (time 0) and `y1` (time 1), compute the start.
The first coordinate of the answer is the position, the second the velocity. Work it out on paper, then write one
vector (R1). Part 2 checks it.

**R1 · `![a, b]`** is a term of type `Fin 2 → ℝ`, so it can be the whole body of a definition, as in
`def pair (a b : ℝ) : Fin 2 → ℝ := ![b, a - 2]`. In a proof, `simp` changes the **goal**: it reads off the
coordinates. Placeholders: `(a b : ℝ) (P : ℝ → ℝ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (![a, b] 0) (![a, b] 1)` | `⊢ P a b` |

---

## Part 2 · `state_from_two_positions`

Statement: `recon (traj A x 0 0) (traj A x 1 0) = x`. Feed `recon` the positions at times 0 and 1 of the run that
starts at `x`, and it returns `x`. Unfold the run (R2), compute the one matrix product (R3–R7), then compare the
vectors coordinate by coordinate (R8, R9).

### Unfolding

**R2 · `rw [f]`, `f` a recursive function** changes the **goal**: one application of `f` is replaced by the
defining equation that fits its argument. The literal `1` counts as `0 + 1`. Placeholders: `(u v : ℝ) (k : ℕ)`,
and as the function a water tank that starts at level `v` and gains `u` per step: `tank u v 0 = v`,
`tank u v (k + 1) = u + tank u v k`.

| Before | After |
|---|---|
| `⊢ P (tank u v 0)` | `⊢ P v` |
| `⊢ P (tank u v 1)` | `⊢ P (u + tank u v 0)` |
| `⊢ P (tank u v (k + 1))` | `⊢ P (u + tank u v k)` |

**R3 · `simp only [D]`** changes the **goal**: it replaces a defined name by its body, with the arguments put in.
Placeholders: `D` defined by `def D : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, 4]`, `pair` as in R1, `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P D` | `⊢ P !![1, 2; 3, 4]` |
| `⊢ P (pair a b)` | `⊢ P ![b, a - 2]` |

### Matrix times vector → numbers

One call does R3–R7: `simp [names, Matrix.mulVec, dotProduct, Fin.sum_univ_two]`, where `names` are your
definitions. Literal entries (R7) need no name. The entries show what each part contributes.

**R4 · `Matrix.mulVec`** changes the **goal**: coordinate `i` of `M *ᵥ v` becomes row `i` of `M`, dot `v`.
Placeholders: `(M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (i : Fin 2)`.

| Before | After |
|---|---|
| `⊢ P ((M *ᵥ v) i)` | `⊢ P ((fun j => M i j) ⬝ᵥ v)` |

**R5 · `dotProduct`** changes the **goal**: a dot product `⬝ᵥ` becomes a sum over the coordinates. Placeholders:
`(v w : Fin 2 → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (v ⬝ᵥ w)` | `⊢ P (∑ i, v i * w i)` |

**R6 · `Fin.sum_univ_two`** changes the **goal**: a sum over `Fin 2` becomes two terms. Placeholders:
`(f : Fin 2 → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i)` | `⊢ P (f 0 + f 1)` |

**R7 · entry of a literal matrix** changes the **goal**. Plain `simp` reads it off. Placeholders:
`(a b c d : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (!![a, b; c, d] 1 0)` | `⊢ P c` |

### Vector equation → coordinates

**R8 · `ext i`** changes the **goal and the context**: two vectors are equal when every coordinate is.
Placeholders: `(v w : Fin 2 → ℝ)`.

| Before | After |
|---|---|
| `⊢ v = w` | `i : Fin 2 ⊢ v i = w i` |

**R9 · `fin_cases i`** changes the **goal list and the context**: `i` leaves the context, and there is one goal
for each value `0, 1`. `simp` turns the long index into `0` or `1`. Placeholders: `(v w : Fin 2 → ℝ)`.

| Before | After |
|---|---|
| `i : Fin 2 ⊢ v i = w i` | `⊢ v ((fun i => i) ⟨0, ⋯⟩) = w ((fun i => i) ⟨0, ⋯⟩)`, `⊢ v ((fun i => i) ⟨1, ⋯⟩) = w ((fun i => i) ⟨1, ⋯⟩)` |

**R10 · `ring`** **closes** an identity between polynomials. You need it only if your `recon` is written in a form
that `simp` does not finish. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ 2 * (a + b) - 2 * b = 2 * a` | no goals |

### Worked combinations (W1–W2, on objects that are not the exercise's)

**W1: one coordinate of a product as a formula.** `K = !![2, 0; 3, 5]`. The call
`simp [K, Matrix.mulVec, dotProduct, Fin.sum_univ_two]` closes

```lean-goal
⊢ (K *ᵥ v) 1 = 3 * v 0 + 5 * v 1
```

**W2: a vector rebuilt from two numbers.** With `pair` from R1, `pair (v 1 + 2) (v 0)` is `v` again. After
`ext i` and `fin_cases i`, `simp [pair]` closes both goals:

```lean-goal
⊢ pair (v 1 + 2) (v 0) = v
⊢ pair (v 1 + 2) (v 0) i = v i
```

Skeleton steps 1 and 2 are there so that you see the numbers. You can also merge them into the last `simp`: after
`ext i` and `fin_cases i`, put `traj` and the names from W1 (with `A` for `K`) into the same list as `recon`.

---

## Part 3 · `velocity_hides_position`

Statement: `∃ x x', x ≠ x' ∧ ∀ k, traj A x k 1 = traj A x' k 1`. Two different starts have the same velocity
reading at every time, so no function of the velocity readings, however long you record, can compute the start.
First prove what the velocity reading is, for every start and every time (R15, W3). Then name two starts (R11),
show that they differ (R12–R14, W4), and compare their readings.

### Naming two vectors that differ

**R11 · `refine ⟨v, w, ?_, ?_⟩`** changes the **goal list**: you choose both vectors, and each half of the `∧` is
a goal about them. Placeholders: `(Q S : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) (v w : Fin 2 → ℝ)`.

| Before | After |
|---|---|
| `⊢ ∃ x x', Q x x' ∧ S x x'` | `⊢ Q v w`, `⊢ S v w` |

**R12 · `intro h` on `v ≠ w`** changes the **context and the goal**: `v ≠ w` means `v = w → False`.
Placeholders: `(v w : Fin 2 → ℝ)`.

| Before | After |
|---|---|
| `⊢ v ≠ w` | `h : v = w ⊢ False` |

**R13 · `have h0 := congrFun h i`** changes the **context**. The lemma is `congrFun : f = g → ∀ a, f a = g a`:
equal functions agree at every argument, and a vector is a function of its index. You choose the index.
Placeholders: `(v w : Fin 2 → ℝ) (T : Prop)`.

| Before | After `have h0 := congrFun h 0` |
|---|---|
| `h : v = w ⊢ T` | `h : v = w, h0 : v 0 = w 0 ⊢ T` |

**R14 · `simp at h`** simplifies a hypothesis. When `h` is a false equation between numbers, it becomes `False`,
and that **closes** the goal. Entries of `![a, b]` are read off on the way (R1). Placeholders: `(T : Prop)`.

| Before | After |
|---|---|
| `h : 3 = 5 ⊢ T` | no goals |

### All times

**R15 · `induction k with | zero => … | succ k ih => …`** changes the **goal list and the context**: one goal for
time `0`, one for time `k + 1`. The second gains the induction hypothesis `ih`, the statement at time `k`.
Placeholders: `(P : ℕ → Prop) (k : ℕ)`.

| Before | After |
|---|---|
| `k : ℕ ⊢ P k` | `⊢ P 0`, `k : ℕ, ih : P k ⊢ P (k + 1)` |

### Worked combinations (W3–W4, on objects that are not the exercise's)

**W3: a quantity that never changes.** Two containers trade their contents in every step
(`swap = !![0, 1; 1, 0]`, and `level v k` is the state after `k` steps from `v`). The total stays the same. First
prove it for **one** step from **any** state `w` (`swap_total`). `simp` with the usual names leaves an identity
for `ring`:

```lean-goal
⊢ (swap *ᵥ w) 0 + (swap *ᵥ w) 1 = w 0 + w 1
⊢ w 1 + w 0 = w 0 + w 1
```

Then do the induction (R15). Case `succ` is `rw [level]` (R2), which unfolds both readings at once, then
`rw [swap_total]` and `rw [ih]`:

```lean-goal
⊢ level v (k + 1) 0 + level v (k + 1) 1 = v 0 + v 1
⊢ (swap *ᵥ level v k) 0 + (swap *ᵥ level v k) 1 = v 0 + v 1
⊢ level v k 0 + level v k 1 = v 0 + v 1
```

`swap_total` applies here because it holds for every `w`, so also for `w = level v k`.

**W4: two literal vectors that differ.** `![7, 3]` and `![7, 5]` differ at index 1, so use `congrFun h 1`. Then
`simp at h1` closes the goal. On two literal vectors like these, `simp` alone also closes the first goal below;
`congrFun` shows which coordinate differs, and it also works when the vectors are not literals.

| Before | After `intro h` | After `have h1 := congrFun h 1` |
|---|---|---|
| `⊢ ![7, 3] ≠ ![7, 5]` | `h : ![7, 3] = ![7, 5] ⊢ False` | `h1 : ![7, 3] 1 = ![7, 5] 1 ⊢ False` |

---

## Traps

- A wrong `recon` shows up only in Part 2, as an equation that is not true for every `x`, such as `x 0 = 0`.
  No tactic closes it. Go back to the definition.
- `recon` needs no division. With `/` in it, Lean reports "failed to compile definition, consider marking it as
  'noncomputable'", and the signature is frozen. Solve the two equations without dividing.
- `simp [A]` alone stops at `vecHead x + vecHead (vecTail x)`. Add `Matrix.mulVec`, `dotProduct` and
  `Fin.sum_univ_two` (W1).
- `rw [traj]` needs a time that is literally `0`, `1` or `… + 1`. On `traj A x k` with a variable `k` it fails with
  "Failed to rewrite using equation theorems". Do the induction first.
- In the induction, do not run `simp [A, …]` while `traj` is still in the goal. It also opens the `A` inside
  `traj A x k`, which becomes `traj !![1, 1; 0, 1] x k`, and `rw [ih]` no longer finds its left side. A separate
  fact about one step (W3) avoids this.
- State the fact about the velocity with `∀ x`. Proved for one fixed start, it rewrites only one side of the last
  goal.
- `rw` does not rewrite below `∀ k`. Use `intro k` first.
- `congrFun h i` at an index where the two vectors agree gives a true equation. `simp` turns it into `True`, and
  the goal `False` stays. Take the other index.
- `decide` cannot prove that two real vectors differ: equality on `ℝ` is not computable.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a vector from two numbers | `![a, b]` | R1 |
| unfold a recursive function once | `rw [traj]` | R2 |
| unfold a definition | `simp only [D]`, or its name in a `simp` list | R3 |
| `(M *ᵥ v) i` → numbers | `simp [names, Matrix.mulVec, dotProduct, Fin.sum_univ_two]` | R3–R7 |
| vector equation → coordinates | `ext i; fin_cases i` | R8, R9 |
| polynomial identity | `ring` | R10 |
| prove `∃ x x', … ∧ …` | `refine ⟨v, w, ?_, ?_⟩` | R11 |
| prove `v ≠ w` | `intro h; have h0 := congrFun h i; simp at h0`; two literal vectors: also `simp` | R12–R14, W4 |
| a fact for every time `k` | `induction k with \| zero => … \| succ k ih => …` | R15 |
| a quantity that never changes | one step from any state, then induction | W3 |
| see the state | infoview | |
