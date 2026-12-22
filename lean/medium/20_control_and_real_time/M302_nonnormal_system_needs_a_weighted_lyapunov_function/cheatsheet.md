# M302 · A non-normal system needs a weighted Lyapunov function: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** Mathlib's matrix-vector product `*ᵥ` and dot
product `⬝ᵥ` over `ℝ`, polynomial inequalities with `nlinarith`, and Lyapunov functions:

- A *linear system* moves its state `x` to `A *ᵥ x` in each time step, for a fixed matrix `A`.
- A *Lyapunov function* is a number computed from the state that is positive away from `0` and goes down in
  every step. For the quadratic ones used here, shrinking by a fixed factor each time forces the state
  to `0`.
- `A` is *normal* when `A * Aᵀ = Aᵀ * A` (`Aᵀ` is the transpose). For a normal matrix whose eigenvalues are all
  smaller than 1 in absolute value, the plain energy `x ⬝ᵥ x` is a Lyapunov function. For a non-normal one it may
  not be, and a *weight matrix* `P` repairs it: `V x = x ⬝ᵥ (P *ᵥ x)`.

## How to read an entry

Each entry is one tactic or one lemma used with `simp only`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `G (…)` is "the rest of your goal" (`G : ℝ → Prop`). The step changes only the part inside `G (…)`, wherever it
  sits in a larger goal. (The letter `P` is the exercise's weight matrix.)
- `T : Prop` is a goal that the step leaves alone.
- Placeholders are written as Lean binders, such as `(v w : Fin 2 → ℝ)`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `x : Fin 2 → ℝ` | a vector with two real coordinates, `x 0` and `x 1` |
| `![a, b]` | the vector with coordinates `a`, `b` |
| `!![a, b; c, d]` | the matrix with rows `a b` and `c d`; `M i j` is row `i`, column `j`, counted from 0 |
| `M *ᵥ x` | matrix times column vector |
| `v ⬝ᵥ w` | the dot product, a real number |
| `x ⬝ᵥ K *ᵥ x` | `x ⬝ᵥ (K *ᵥ x)`: `*ᵥ` binds tighter, and Lean drops the parentheses |
| `x = 0`, for a vector `x` | `x` is the zero vector; `0 i` is its coordinate `i`, the number 0 |
| `2⁻¹` | what `simp` turns `1 / 2` into |
| `vecHead x`, `vecHead (vecTail x)` | `x 0` and `x 1`, in a form `simp` can stop at (W2) |
| `(fun i => i) ⟨0, ⋯⟩` | the index `0`, printed this way after `fin_cases` |

---

## Part 1 · `energy_can_grow`

Statement: `∃ x, x ⬝ᵥ x < (A *ᵥ x) ⬝ᵥ (A *ᵥ x)`. Some state has more energy after one step than before.
Name the state (R1), then compute (R2–R6). If numbers are left over, see W5.

**R1 · `refine ⟨![a, b], ?_⟩`** changes the **goal**: you choose the vector, and the statement about it is left.
Placeholders: `(G : (Fin 2 → ℝ) → Prop) (a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ ∃ x, G x` | `⊢ G ![a, b]` |

### From matrices and vectors to numbers

One call does R2–R6: `simp [names, Matrix.mulVec, dotProduct, Fin.sum_univ_two]`, where `names` are your
definitions. Literal entries (R6) need no name. The entries show what each part contributes.

**R2 · `simp only [D]`** changes the **goal**: it replaces a defined name by its body. Placeholders:
`D` defined by `def D : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, 4]`, `(G : Matrix (Fin 2) (Fin 2) ℝ → Prop)`.

| Before | After |
|---|---|
| `⊢ G D` | `⊢ G !![1, 2; 3, 4]` |

**R3 · `dotProduct`** changes the **goal**: a dot product becomes a sum over the coordinates. Placeholders:
`(v w : Fin 2 → ℝ)`.

| Before | After |
|---|---|
| `⊢ G (v ⬝ᵥ w)` | `⊢ G (∑ i, v i * w i)` |

**R4 · `Matrix.mulVec`** changes the **goal**: coordinate `i` of `M *ᵥ v` becomes row `i` of `M`, dot `v`.
Placeholders: `(M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (i : Fin 2)`.

| Before | After |
|---|---|
| `⊢ G ((M *ᵥ v) i)` | `⊢ G ((fun j => M i j) ⬝ᵥ v)` |

**R5 · `Fin.sum_univ_two`** changes the **goal**: a sum over `Fin 2` becomes two terms. Placeholders:
`(f : Fin 2 → ℝ)`.

| Before | After |
|---|---|
| `⊢ G (∑ i, f i)` | `⊢ G (f 0 + f 1)` |

**R6 · entries of literals** change the **goal**. Plain `simp` reads them off. Placeholders:
`(a b c d : ℝ) (G : ℝ → ℝ → Prop)`.

| Before | After |
|---|---|
| `⊢ G (!![a, b; c, d] 1 0) (![a, b] 1)` | `⊢ G c b` |

---

## Part 2 · `V_halves`

Statement: `V (A *ᵥ x) ≤ (1/2) * V x`. One step at least halves the weighted energy, from every state.
After R2–R6 this is an inequality between polynomials in `x 0` and `x 1`.

**R7 · `sq_nonneg a`** is a fact, `0 ≤ a ^ 2`, for any real `a`. With `have` it changes the **context**. You can
also pass it to a tactic directly, as in R8. Placeholders: `(a : ℝ) (T : Prop)`.

| Before | After `have h := sq_nonneg a` |
|---|---|
| `⊢ T` | `h : 0 ≤ a ^ 2 ⊢ T` |

**R8 · `nlinarith [fact, …]`** **closes** an inequality between polynomials when it follows from the facts you
list, the hypotheses, and products of these. It multiplies out both sides for you. Placeholders: `(a b : ℝ)`.
The example is closed by `nlinarith [sq_nonneg (a - 3 * b)]`; without the square in the list, `nlinarith` fails.

| Before | After |
|---|---|
| `⊢ 6 * a * b ≤ a ^ 2 + 9 * b ^ 2` | no goals |

### Worked combinations (W1–W5, on objects that are not the exercise's)

`N = !![0, 1; 0, 0]` and `K = !![2, 0; 0, 3]`.

**W1: a weighted energy as a polynomial.** `simp [K, Matrix.mulVec, dotProduct, Fin.sum_univ_two]`, then `ring`:

```lean-goal
⊢ x ⬝ᵥ K *ᵥ x = 2 * x 0 ^ 2 + 3 * x 1 ^ 2
⊢ x 0 * (2 * x 0) + x 1 * (3 * x 1) = 2 * x 0 ^ 2 + 3 * x 1 ^ 2
```

**W2: the same with only `simp [K]`.** It stops at `vecHead x`, and `ring` then fails, because it does not know
that `vecHead x` is `x 0`:

```lean-goal
⊢ vecHead x * (2 * vecHead x) + vecHead (vecTail x) * (3 * vecHead (vecTail x)) = 2 * x 0 ^ 2 + 3 * x 1 ^ 2
```

`simp [Matrix.vecHead, Matrix.vecTail]` repairs it afterwards. Better: use the full list from the start.

**W3: an energy inequality along one step `x ↦ N *ᵥ x`.** The same `simp` with `N` and `K`, then
`nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]`:

```lean-goal
⊢ N *ᵥ x ⬝ᵥ K *ᵥ N *ᵥ x ≤ x ⬝ᵥ K *ᵥ x
⊢ x 1 * (2 * x 1) ≤ x 0 * (2 * x 0) + x 1 * (3 * x 1)
```

**W4: finding the square.** Subtract the left side from the right side and complete the square. For R8's example
the difference is `(a - 3 * b) ^ 2`, and `ring` confirms it:

```lean-goal
⊢ a ^ 2 + 9 * b ^ 2 - 6 * a * b = (a - 3 * b) ^ 2
```

**W5: numbers left after naming a state** (for Part 1). To prove that some `x` has `x ⬝ᵥ x < x ⬝ᵥ K *ᵥ x`, take
`![1, 2]` (R1) and run the usual `simp` with `K`. It evaluates the entries but may leave the arithmetic undone.
Here 5 < 14 is true, so `norm_num` closes the goal:

```lean-goal
⊢ ![1, 2] ⬝ᵥ ![1, 2] < ![1, 2] ⬝ᵥ K *ᵥ ![1, 2]
⊢ 1 + 2 * 2 < 2 + 2 * (3 * 2)
```

---

## Part 3 · `V_pos`

Statement: `0 < V x`, given `hx : x ≠ 0`. The weighted energy is positive at every state except `0`.
Rewrite `V x` as a sum of squares (R2–R6, R9). Then one of the two coordinates is not zero (R11–R15), and that is
all `positivity` needs (R10).

**R9 · `ring`** **closes** an identity between polynomials. Use it after `simp`, which leaves products such as
`a * a` where you want `a ^ 2`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ a * a + b * (5 * b) = a ^ 2 + 5 * b ^ 2` | no goals |

**R10 · `positivity`** **closes** `0 < e` by looking at how `e` is built: an even power is `≥ 0`, and it is `> 0`
when its base is not zero. It finds `a ≠ 0` (or `¬a = 0`) in the context by itself. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `ha : a ≠ 0 ⊢ 0 < 5 * a ^ 2 + b ^ 2` | no goals |

### Using `x ≠ 0`

**R11 · `by_cases h : a = 0`** changes the **goal list and the context**: the same goal twice, once with `a = 0`
and once with `¬a = 0`. Placeholders: `(a : ℝ) (T : Prop)`.

| Before | After |
|---|---|
| `⊢ T` | `h : a = 0 ⊢ T`, `h : ¬a = 0 ⊢ T` |

**R12 · `intro h` on `a ≠ 0`** changes the **context and the goal**: `a ≠ 0` means `a = 0 → False`.
Placeholders: `(a : ℝ)`.

| Before | After |
|---|---|
| `⊢ a ≠ 0` | `h : a = 0 ⊢ False` |

**R13 · `apply hv`** with `hv : v ≠ 0` changes the **goal**: to contradict `v ≠ 0`, prove `v = 0`.
Placeholders: `(v : Fin 2 → ℝ)`.

| Before | After |
|---|---|
| `hv : v ≠ 0 ⊢ False` | `hv : v ≠ 0 ⊢ v = 0` |

**R14 · `ext i`** changes the **goal and the context**: two vectors are equal when every coordinate is.
Placeholders: `(v w : Fin 2 → ℝ)`.

| Before | After |
|---|---|
| `⊢ v = w` | `i : Fin 2 ⊢ v i = w i` |

**R15 · `fin_cases i`** changes the **goal list and the context**: `i` leaves the context, and there is one goal
for each value `0, 1`. `exact` accepts a proof of `v 0 = w 0` for the first goal as it is printed.
Placeholders: `(v w : Fin 2 → ℝ)`.

| Before | After |
|---|---|
| `i : Fin 2 ⊢ v i = w i` | `⊢ v ((fun i => i) ⟨0, ⋯⟩) = w ((fun i => i) ⟨0, ⋯⟩)`, `⊢ v ((fun i => i) ⟨1, ⋯⟩) = w ((fun i => i) ⟨1, ⋯⟩)` |

---

## Traps

- `simp` that ends in `vecHead` or `vecTail` is missing a name: add `Matrix.mulVec`, `dotProduct` and
  `Fin.sum_univ_two` (W2).
- `simp` opens only the definitions you name. If `V`, `A` or `P` is still in the goal, add it to the list.
- In Part 1, `simp` can leave an inequality between numbers for a right state as well as for a wrong one. Check it
  by hand. If it is true, the state is fine: finish with `norm_num` (W5). If it is false, or the goal is `False`,
  change the state, not the tactic. `norm_num` on a false one stops at `False`.
- `nlinarith` with no facts fails on `V_halves`. It needs the square from you (R8, W4). A multiple of the right
  square works too, so fractions can be avoided.
- `positivity` does not use `a ≠ 0` for the product `a * a`, only for the power `a ^ 2`. That is why Part 3 writes
  `V x` with `^ 2` first.
- `positivity` does not use `x ≠ 0` for a vector `x`. It needs the fact about a coordinate, `x 0 ≠ 0` or
  `x 1 ≠ 0`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `∃ x : Fin 2 → ℝ, …` | `refine ⟨![a, b], ?_⟩` | R1 |
| matrices and vectors → numbers | `simp [names, Matrix.mulVec, dotProduct, Fin.sum_univ_two]` | R2–R6 |
| true inequality between numbers | `norm_num` | W5 |
| `0 ≤ a ^ 2` | `sq_nonneg a` | R7 |
| polynomial inequality | `nlinarith [sq_nonneg (…)]` | R8 |
| which square? | complete the square in (right side) - (left side) | W4 |
| polynomial identity | `ring` | R9 |
| `0 <` a sum of squares | `positivity`, with `a ≠ 0` in the context | R10 |
| split on `a = 0` | `by_cases h : a = 0` | R11 |
| prove `a ≠ 0` | `intro h`, then reach `False` | R12 |
| use `hv : v ≠ 0` | `apply hv`, then prove `v = 0` | R13 |
| vector equation → coordinates | `ext i; fin_cases i` | R14, R15 |
| see the state | infoview | |
