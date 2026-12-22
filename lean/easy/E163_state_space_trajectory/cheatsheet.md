# E163 · Trajectory of a linear state-space system: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** Mathlib's square matrices, the
matrix-vector product `*ᵥ`, and a plant's trajectory as a recursive function of time.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (the **goal**, the **context** or
the **goal list**), gives the lemma's statement, lists the placeholders with their types, then shows the
proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{M : Type}` is any type. A bracket such as `[Monoid M]` is a
  requirement on `M` (a *type class*). Each entry says which familiar types meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `k : ℕ` | discrete time: the number of steps taken so far |
| `Fin n → ℝ` | a vector of `n` real numbers, here a state of the plant; `x i` is coordinate `i`, counted from 0 |
| `Matrix (Fin n) (Fin n) ℝ` | a real `n × n` matrix |
| `A *ᵥ x` | matrix `A` times column vector `x`, a vector again (`Matrix.mulVec A x`; the notation needs `open Matrix`) |
| `A *ᵥ B *ᵥ x` | `A *ᵥ (B *ᵥ x)`: `B` acts first, then `A` |
| `A ^ k *ᵥ x` | `(A ^ k) *ᵥ x`: Lean drops the parentheses, since `^` binds tighter |
| `A * B` | the matrix product |
| `1 *ᵥ x` | the identity matrix times `x` |
| `traj A x0 k` | the state after `k` steps from `x0` |
| `traj A (traj A x0 j) k` | the state after `k` steps from the state reached at time `j` |
| `j + k + 1` | `(j + k) + 1`: `+` groups to the left |

---

## Part 1 · `traj_eq_pow`

Statement: the state after `k` steps is `A ^ k` applied to the start `x0`. Route: induction on `k` (R1). Each
case unfolds `traj` once (R2). Case `zero` ends with R3 and R4, case `succ` with `rw [ih]`, R5 and R6.

**R1 · `induction k with | zero => … | succ k ih => …`** changes the **goal list and the context**: one goal for
time `0`, one for time `k + 1`. The second gains the induction hypothesis `ih`, the statement at time `k`.
Placeholders: `(P : ℕ → Prop) (k : ℕ)`.

| Before | After |
|---|---|
| `k : ℕ ⊢ P k` | `⊢ P 0`, `k : ℕ, ih : P k ⊢ P (k + 1)` |

**R2 · `rw [f]`, `f` a recursive function** changes the **goal**: one application of `f` is replaced by the
defining equation that fits its argument. Placeholders: `(u v : ℝ) (k : ℕ)`, and as the function a water tank
that starts at level `v` and gains `u` per step: `tank u v 0 = v`, `tank u v (k + 1) = u + tank u v k`.

| Before | After |
|---|---|
| `⊢ P (tank u v 0)` | `⊢ P v` |
| `⊢ P (tank u v (k + 1))` | `⊢ P (u + tank u v k)` |

**R3 · `rw [pow_zero]`** changes the **goal**. The lemma is `a ^ 0 = 1`. Placeholders:
`{M : Type} [Monoid M] (a : M)` (`M` has an associative `*` with a neutral element `1`; `ℝ` and square
matrices qualify). For matrices, `1` is the identity matrix.

| Before | After |
|---|---|
| `⊢ P (a ^ 0)` | `⊢ P 1` |

**R4 · `rw [one_mulVec]`** changes the **goal**. The lemma `Matrix.one_mulVec` is `1 *ᵥ v = v`. Placeholders:
`{n : ℕ} (v : Fin n → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (1 *ᵥ v)` | `⊢ P v` |

**R5 · `rw [mulVec_mulVec]`** changes the **goal**. The lemma `Matrix.mulVec_mulVec` is
`M *ᵥ (N *ᵥ v) = (M * N) *ᵥ v`: the matrix that acts last stands on the left of the product. Placeholders:
`{n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (M *ᵥ N *ᵥ v)` | `⊢ P ((M * N) *ᵥ v)` |

**R6 · `rw [pow_succ']`** changes the **goal**. The lemma is `a ^ (k + 1) = a * a ^ k`: the new factor goes on
the **left**. Placeholders: `{M : Type} [Monoid M] (a : M) (k : ℕ)`, as in R3.

| Before | After |
|---|---|
| `⊢ P (a ^ (k + 1))` | `⊢ P (a * a ^ k)` |

**R7 · `rw [pow_succ]`** changes the **goal**. The lemma is `a ^ (k + 1) = a ^ k * a`: the new factor goes on the
**right**. Placeholders as in R6. The recursion `A *ᵥ …` adds its factor on the left, so this problem needs R6.

| Before | After |
|---|---|
| `⊢ P (a ^ (k + 1))` | `⊢ P (a ^ k * a)` |

### Worked combination

**W1: merge two matrices, then match the power.** Here the single `B` acts first, so R5 puts it on the right
and R7 is the lemma that fits. `rw` closes the goal by itself once both sides are the same:

```lean-goal
⊢ B ^ m *ᵥ B *ᵥ v = B ^ (m + 1) *ᵥ v
⊢ (B ^ m * B) *ᵥ v = B ^ (m + 1) *ᵥ v
```

---

## Part 2 · `traj_add`

Statement: `j + k` steps from `x0` end in the same state as `k` steps from the state at time `j`. The matrix
`A` does not depend on time, so the plant can be restarted at any moment. Route: induction on `k` (R1), with
`j` fixed. Case `zero` uses R8 and R2; case `succ` uses R9, R2 on each side, and `rw [ih]`.

**R8 · `rw [Nat.add_zero]`** changes the **goal**. The lemma is `n + 0 = n`. Placeholders: `(j : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (j + 0)` | `⊢ P j` |

**R9 · `rw [← Nat.add_assoc]`** changes the **goal**. The lemma is `n + m + k = n + (m + k)`, and `←` uses it
right to left. The result ends in `+ 1`, the form R2 needs. Placeholders: `(j k : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (j + (k + 1))` | `⊢ P (j + k + 1)` |

### Worked combination

**W2: regroup the time, then unfold.** R9, then R2, on the tank:

```lean-goal
⊢ tank u v (j + (k + 1)) = u + tank u v (j + k)
⊢ tank u v (j + k + 1) = u + tank u v (j + k)
```

---

## Traps

- `pow_succ` instead of `pow_succ'` in Part 1 leaves `(A * A ^ k) *ᵥ x0 = (A ^ k * A) *ᵥ x0`. It is true, since
  powers of one matrix commute, but `rw` does not see it. Matrix products do not commute in general, so the
  order of the factors always matters.
- `rw [traj]` needs a time that is literally `0` or `… + 1`. On `traj A x0 k` with a variable `k` it fails with
  "Failed to rewrite using equation theorems". Do the induction first.
- `rw [traj]` does not see that `j + 0` is `j`, or that `j + (k + 1)` is `j + k + 1`. It skips that side and
  unfolds the other one. Use R8 or R9 first.
- One `rw [traj]` unfolds one application. Part 2 needs two of them, one per side.
- `induction k <;> simp_all [traj, pow_succ', mulVec_mulVec]` closes Part 1, and
  `induction k <;> simp_all [traj]` closes Part 2. Do the `rw` chains anyway: with `pow_succ` in that call
  `simp_all` stops at the same goal as in the first trap, and you need to know why.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact for every time `k` | `induction k with \| zero => … \| succ k ih => …` | R1 |
| unfold a recursive function once | `rw [traj]` | R2 |
| `a ^ 0 → 1` | `rw [pow_zero]` | R3 |
| `1 *ᵥ v → v` | `rw [one_mulVec]` | R4 |
| `M *ᵥ (N *ᵥ v) → (M * N) *ᵥ v` | `rw [mulVec_mulVec]` | R5 |
| `a ^ (k + 1) → a * a ^ k` | `rw [pow_succ']` | R6 |
| `a ^ (k + 1) → a ^ k * a` | `rw [pow_succ]` | R7 |
| `j + 0 → j` | `rw [Nat.add_zero]` | R8 |
| `j + (k + 1) → j + k + 1` | `rw [← Nat.add_assoc]` | R9 |
| see the state | infoview | |
