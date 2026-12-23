# M391 · Interval reachability over-approximates a monotone system: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** the order on vectors `Fin n → ℝ`, Mathlib's
iterate `g^[k]`, matrix times vector, and these words from robotics:

- A *disturbance* is an input that nobody controls, such as wind or wheel slip. Only its bounds are known:
  `wl ≤ w k ≤ wu`.
- The *reachable set* at step `k` is the set of all states that some allowed disturbances can lead to.
- A *box* is the set of all `x` with `l ≤ x ≤ u`. Its corners are `l` and `u`. *Interval reachability* computes a
  box that contains the reachable set. The box may be too large (an *over-approximation*), but a robot that avoids
  an obstacle with the whole box surely avoids it.

For a monotone step it is enough to run the two corners. Example, with position and velocity as the state:
`A = !![1, 1; 0, 1]`, `B = !![0; 1]`, start at `(0, 0)`, disturbance between `-1` and `1`. The upper corner runs
`(0, 0)`, `(0, 1)`, `(1, 2)`, so after 2 steps the position is at most 1 and the velocity at most 2.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P (…)` is "the rest of your goal". The step changes only the part inside `P (…)`, wherever it sits in a larger
  goal. `G : Prop` alone is a goal that the step leaves alone.
- Placeholders are written as Lean binders, such as `(v v' : ι → ℝ)`. `{ι : Type}` is any index type; in the
  exercise it is `Fin n` or `Fin m`. The bracket `[Fintype ι]` says that `ι` is finite; both are.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin n → ℝ` | a vector with `n` real entries; `x i` is entry `i` |
| `x : ℕ → Fin n → ℝ` | the whole run: `x k` is the state at step `k`, and `x k i` is its entry `i` |
| `x ≤ x'` between vectors | `x i ≤ x' i` for every `i` |
| `g^[k] a` | `g` applied `k` times, starting at `a` |
| `boxIter f wl k l` | the lower corner after `k` steps: start at `l`, disturbance `wl` each time |
| `boxIter f wu k u` | the upper corner after `k` steps |
| `A *ᵥ x` | the matrix `A` times the column vector `x` |
| `linStep A B x w i` | entry `i` of `A *ᵥ x + B *ᵥ w` |
| `∑ x_1, A i x_1 * x x_1` | `∑ j, A i j * x j`. Lean named the index `x_1`; the other `x` is the state |
| `∑ x, B i x * w x` | `∑ j, B i j * w j`. Here `x` is only an index, not the state |

---

## Part 1 · `reach_in_box`

Statement: if `f` is monotone, `l ≤ x 0 ≤ u`, and every disturbance lies between `wl` and `wu`, then for every `k`
the state `x k` lies between the two corner runs.

**R1 · `intro a b hab`** changes the **goal and the context**. It names the variables and hypotheses of a `∀` and
`→`, also when a definition hides them: `Flips g` is the guide's name for `∀ a b, a ≤ b → g b ≤ g a`. No `unfold`
is needed. Placeholders: `(g : ℝ → ℝ)`. (In this part you need it only for the plain `∀ k`.)

| Before | After |
|---|---|
| `⊢ Flips g` | `a b : ℝ, hab : a ≤ b ⊢ g b ≤ g a` |

**R4 · `induction k with`** changes the **goal list**: one goal for `0`, and one for `k + 1` with the induction
hypothesis `ih`. Write `| zero => …` and `| succ k ih => …`, with the two proofs
after the arrows (W1). Placeholders: `(P : ℕ → Prop) (k : ℕ)`.

| Before | After, `zero` | After, `succ k ih` |
|---|---|---|
| `⊢ P k` | `⊢ P 0` | `ih : P k ⊢ P (k + 1)` |

**R5 · `Function.iterate_succ_apply'`** changes the **goal**. The lemma is `g^[k + 1] a = g (g^[k] a)`: it peels off
the **last** step. Placeholders: `{α : Type} (g : α → α) (k : ℕ) (a : α)`.

| Before | After `rw [Function.iterate_succ_apply']` |
|---|---|
| `⊢ P (g^[k + 1] a)` | `⊢ P (g (g^[k] a))` |

**R6 · the same lemma as a term** changes the **context**. When a definition hides the `^[k]`, `rw` does not find
it. State the equation that you want, and give the lemma as its proof: Lean opens the definition when it compares
the two. The three `_` are the function, the number of steps and the start. The guide's iterate is
`trail g d k a = (fun y => g y + d)^[k] a`. Placeholders: `(g : ℝ → ℝ) (d a : ℝ) (k : ℕ)`.

| Before | After `have hs : … := Function.iterate_succ_apply' _ _ _` |
|---|---|
| `⊢ G` | `hs : trail g d (k + 1) a = g (trail g d k a) + d ⊢ G` |

For 0 steps no lemma is needed. `trail g d 0 a` is `a` by definition, so `exact h` with `h : 0 ≤ a` closes this
goal:

```lean-goal
⊢ 0 ≤ trail g d 0 a
```

**R7 · `rw [hs]`** with `hs : ∀ k, s (k + 1) = g (s k)` changes the **goal**. `rw` finds the value of `k` itself and
rewrites every copy. Placeholders: `(s : ℕ → ℝ) (g : ℝ → ℝ) (k : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (s (k + 1))` | `⊢ P (g (s k))` |

**R8 · `⟨_, _⟩`, `.1`, `.2`** **closes** `A ∧ B` from a proof of each half. For `h : A ∧ B`, `h.1` proves `A` and
`h.2` proves `B`. If `hq : ∀ k, Q k ∧ A`, first choose the `k`: `(hq k).1`. Placeholders:
`(A B : Prop) (Q : ℕ → Prop)`.

| Before | After `exact ⟨(hq k).1, h.2⟩` |
|---|---|
| `h : A ∧ B, hq : ∀ (k : ℕ), Q k ∧ A ⊢ Q k ∧ B` | no goals |

**R9 · `hg _ _ hab`** **closes** the goal. A hypothesis `hg : Flips g` is used like the `∀` that it hides: first the
variables, then the proofs. Write `_` for the variables; Lean finds them from the goal. Count them: one `_` for each
variable after the `∀`. Placeholders: `(g : ℝ → ℝ) (a b : ℝ)`.

| Before | After `exact hg _ _ hab` |
|---|---|
| `hg : Flips g, hab : a ≤ b ⊢ g b ≤ g a` | no goals |

### Worked combination (W1, on objects that are not the exercise's)

**W1: a fact about every step of an iterate.** If `g` keeps numbers `≥ 0` and `0 ≤ d`, then `0 ≤ trail g d k a`.
Induction (R4), then the step equation `hs` (R6), then `rw [hs]`. The states in the case `k + 1`:

```lean-goal
⊢ 0 ≤ trail g d (k + 1) a
⊢ 0 ≤ g (trail g d k a) + d
```

Now `ih : 0 ≤ trail g d k a` fits the inside of `g`. That is why the last step must be outside.

---

## Part 2 · `linStep_mono`

Statement: if every entry of `A` and of `B` is `≥ 0`, then `linStep A B` is monotone. The entries of the vectors may
have any sign. This part starts with R1.

**R2 · `intro i`** on an inequality between vectors changes the **goal and the context**: it becomes the inequality
at one entry. You can write it in the same `intro` as R1. Placeholders: `{ι : Type} (v v' : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ v ≤ v'` | `i : ι ⊢ v i ≤ v' i` |

**R3 · `hv j`** changes the **context**. A hypothesis `hv : v ≤ v'` is a function: applied to an entry `j`, it proves
the inequality there. You can also use `(hv j)` directly as an argument. Placeholders: `(v v' : ι → ℝ) (j : ι)`.

| Before | After `have hj : v j ≤ v' j := hv j` |
|---|---|
| `hv : v ≤ v' ⊢ G` | `hj : v j ≤ v' j ⊢ G` |

**R10 · `simp only [f, Pi.add_apply]`** changes the **goal**: it opens the definition `f`, and then an entry of a sum
of vectors becomes the sum of the entries. The guide's function is `shift v b = v + b`. Placeholders:
`(v b : ι → ℝ) (i : ι)`.

| Before | After `simp only [shift]` | After `simp only [Pi.add_apply]` |
|---|---|---|
| `⊢ P (shift v b i)` | `⊢ P ((v + b) i)` | `⊢ P (v i + b i)` |

**R11 · `simp only [mulVec, dotProduct]`** changes the **goal**: entry `i` of a matrix times a vector becomes row `i`
times the vector, $(Mv)_i = \sum_j M_{ij} v_j$. Placeholders:
`{p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (v : Fin q → ℝ) (i : Fin p)`.

| Before | After `simp only [mulVec]` | After `simp only [dotProduct]` |
|---|---|---|
| `⊢ P ((M *ᵥ v) i)` | `⊢ P ((fun j => M i j) ⬝ᵥ v)` | `⊢ P (∑ x, M i x * v x)` |

**R12 · `refine add_le_add ?_ ?_`** changes the **goal list**: compare the first summands, then the second ones.
Placeholders: `(a b c d : ℝ)`.

| Before | After |
|---|---|
| `⊢ a + b ≤ c + d` | `⊢ a ≤ c`, `⊢ b ≤ d` |

**R13 · `refine Finset.sum_le_sum fun j _ => ?_`** changes the **goal and the context**: two sums over the same index
are compared term by term. The `_` is the fact that `j` belongs to the sum, which you do not need. Placeholders:
`{ι : Type} [Fintype ι] (s t : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ ∑ j, s j ≤ ∑ j, t j` | `j : ι ⊢ s j ≤ t j` |

**R14 · `mul_le_mul_of_nonneg_left hbc ha`** **closes** a goal with the same factor on the left of both products. The
lemma is `b ≤ c → 0 ≤ a → a * b ≤ a * c`: first the inequality, then the sign. Placeholders: `(a b c : ℝ)`.

| Before | After `exact mul_le_mul_of_nonneg_left hbc ha` |
|---|---|
| `hbc : b ≤ c, ha : 0 ≤ a ⊢ a * b ≤ a * c` | no goals |

### Worked combination (W2, on objects that are not the exercise's)

**W2: two dot products with a common right vector.** `v ≤ v'` and `0 ≤ c j` for every `j` give
`v ⬝ᵥ c ≤ v' ⬝ᵥ c`. Open the dot products (R11), compare term by term (R13), and use `hv j` (R3):

```lean-goal
⊢ v ⬝ᵥ c ≤ v' ⬝ᵥ c
⊢ ∑ i, v i * c i ≤ ∑ i, v' i * c i
⊢ v j * c j ≤ v' j * c j
```

The common factor is on the right here, so the last lemma is `mul_le_mul_of_nonneg_right`.

---

## Traps

- `Function.iterate_succ_apply` without the prime peels off the **first** step: `g^[k + 1] a = g^[k] (g a)`. Then the
  start changes and `ih` no longer fits. As the proof of `hlo` it gives "Type mismatch".
- `rfl` does not prove `hlo`. Lean's iterate is defined by the first step, not by the last one.
- `rw [Function.iterate_succ_apply']` on a goal with `boxIter` fails with "Did not find an occurrence of the pattern".
  Use R6, or run `unfold boxIter` first.
- While `linStep` is closed, `simp only [Pi.add_apply]` leaves the goal at one entry `i` unchanged. There is no error,
  only the warning "This simp argument is unused". Put `linStep` in the list too (R10).
- If you forget R2, `simp only [linStep, Pi.add_apply]` stops at `A *ᵥ x + B *ᵥ w ≤ …`, an inequality between
  vectors. `Pi.add_apply` needs an entry `i`.
- `x`, `x'`, `w`, `w'` are four variables, so `hf` needs four `_` before the two proofs.
- Nonnegative entries of `A` and `B` are necessary. With `A = !![-1]` a larger state gives a smaller next state, the
  two corners change places, and running each corner alone is wrong.
- The corner runs use a constant disturbance, but `w k` may change at every step. The theorem covers all such
  sequences.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| open a `∀` hidden in a definition | `intro a b hab` | R1 |
| `v ≤ v'` → one entry | `intro i` | R2 |
| entry `j` of `hv : v ≤ v'` | `hv j` | R3 |
| a claim for every step `k` | `induction k with`, then `\| zero => …` and `\| succ k ih => …` | R4 |
| `g^[k + 1] a → g (g^[k] a)` | `rw [Function.iterate_succ_apply']` | R5 |
| step equation of a named iterate | `have hs : … := Function.iterate_succ_apply' _ _ _` | R6 |
| use `hs : ∀ k, s (k + 1) = …` | `rw [hs]` | R7 |
| prove `A ∧ B`; half of `hq k : A ∧ B` | `⟨_, _⟩`; `(hq k).1`, `(hq k).2` | R8 |
| use a `∀` hidden in a hypothesis | `hg _ _ hab` | R9 |
| entry of a named sum of vectors | `simp only [f, Pi.add_apply]` | R10 |
| entry of `M *ᵥ v` → a sum | `simp only [mulVec, dotProduct]` | R11 |
| `a + b ≤ c + d` | `refine add_le_add ?_ ?_` | R12 |
| `∑ j, s j ≤ ∑ j, t j` | `refine Finset.sum_le_sum fun j _ => ?_` | R13 |
| `a * b ≤ a * c` | `mul_le_mul_of_nonneg_left hbc ha` | R14 |
| see the state | infoview | |
