# M303 · Deadbeat control of the double integrator: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** Mathlib's matrix-vector product `*ᵥ`, dot product
`⬝ᵥ` and scaling `•` over `ℝ`, a definition you must find yourself, and feedback control:

- A *plant* is the thing being controlled. This one moves its state `x` to `A x + u B` in each time step, where
  the number `u` is the command you choose.
- *State feedback* with *gain* `k` always commands `u = -(k · x)`, minus the dot product of gain and state. The
  plant together with this rule is the *closed loop*, `cl k x`.
- A gain is *deadbeat* when the closed loop reaches exactly 0 from every state in a fixed number of steps, here two.
- The model has no noise, no limit on the size of `u`, and an exactly known state.

## How to read an entry

Each entry is one term, one tactic, or one lemma used with `simp only`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before and
after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `G (…)` is "the rest of your goal" (`G : ℝ → Prop`). The step changes only the part inside `G (…)`, wherever it
  sits in a larger goal.
- `T : Prop` is a goal that the step leaves alone.
- Placeholders are written as Lean binders, such as `(v w : Fin 2 → ℝ)`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `x : Fin 2 → ℝ` | a vector with two real coordinates, `x 0` and `x 1` |
| `![a, b]` | the vector with entries `a`, `b` |
| `!![a, b; c, d]` | the matrix with rows `a b` and `c d` |
| `M *ᵥ x` | matrix times column vector |
| `v ⬝ᵥ w` | the dot product, a real number |
| `r • v` | the number `r` times every entry of `v` |
| `cl k (cl k x)` | the state after two steps from `x` with gain `k` |
| `v = 0`, for a vector `v` | `v` is the zero vector |
| `0 0`, `0 1` | entry 0 or 1 of the zero vector, so the number 0 |
| `(fun i => i) ⟨0, ⋯⟩` | the index `0`, printed this way after `fin_cases` |
| `K'` | an arbitrary gain; `'` is part of the name |
| `vecHead v`, `vecHead (vecTail v)` | `v 0` and `v 1`, in a form `simp` can stop at (R7, W3) |

---

## Part 1 · `K`

Write a vector of two numbers such that two closed-loop steps bring every state to 0. Find it on paper: run two steps
from (1, 0) and from (0, 1) with an unknown gain, and ask for the zero vector.

**R1 · `![a, b]`** is a **term** of type `Fin 2 → ℝ`, so it can be the body of the definition, with no `by`. Later,
`simp [g]` reads off the entries of a vector `g` defined this way, which changes the **goal**. Placeholders: `g` defined by
`def g : Fin 2 → ℝ := ![3, 5]`, `(G : ℝ → ℝ → Prop)`.

| Before | After `simp [g]` |
|---|---|
| `⊢ G (g 0) (g 1)` | `⊢ G 3 5` |

---

## Part 2 · `deadbeat`

Statement: `cl K (cl K x) = 0` for every state `x`. Two steps with your gain end at the zero vector. Split the
vector equation into two number equations (R2, R3), evaluate (R4, R7–R10), and finish with `ring` (R11).

### Vector equation → coordinates

**R2 · `ext i`** changes the **goal and the context**: two vectors are equal when every entry is.
Placeholders: `(v w : Fin 2 → ℝ)`.

| Before | After |
|---|---|
| `⊢ v = w` | `i : Fin 2 ⊢ v i = w i` |

**R3 · `fin_cases i`** changes the **goal list and the context**: `i` leaves the context, and there is one goal
for each value `0, 1`. Placeholders: `(v w : Fin 2 → ℝ)`.

| Before | After |
|---|---|
| `i : Fin 2 ⊢ v i = w i` | `⊢ v ((fun i => i) ⟨0, ⋯⟩) = w ((fun i => i) ⟨0, ⋯⟩)`, `⊢ v ((fun i => i) ⟨1, ⋯⟩) = w ((fun i => i) ⟨1, ⋯⟩)` |

### From matrices and vectors to numbers

One call does all of it: `simp [names, Matrix.vecHead, Matrix.vecTail]`, where `names` are your definitions (R4) and
the other two are R7. `simp` already knows R8, R9, R10, how to multiply a matrix literal by a vector, and how to
expand a dot product of vectors with two entries (R5, R6), so these need no name. The entries show what each part
contributes.

**R4 · `simp only [D]`** changes the **goal**: it replaces a defined name by its body. Placeholders:
`D` defined by `def D : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]`, `(G : Matrix (Fin 2) (Fin 2) ℝ → Prop)`.

| Before | After |
|---|---|
| `⊢ G D` | `⊢ G !![1, 1; 1, 1]` |

**R5 · `dotProduct`** (background: `simp` does this without the name) changes the **goal**: a dot product becomes a
sum over the coordinates. Placeholders: `(v w : Fin 2 → ℝ)`.

| Before | After |
|---|---|
| `⊢ G (v ⬝ᵥ w)` | `⊢ G (∑ i, v i * w i)` |

**R6 · `Fin.sum_univ_two`** (background, with R5) changes the **goal**: a sum over `Fin 2` becomes two terms.
Placeholders: `(f : Fin 2 → ℝ)`.

| Before | After |
|---|---|
| `⊢ G (∑ i, f i)` | `⊢ G (f 0 + f 1)` |

**R7 · `Matrix.vecHead`, `Matrix.vecTail`** change the **goal**. `vecHead v` is the first entry of `v`, and
`vecTail v` is `v` without it. `simp` creates both while it multiplies, and with these two names it also removes them.
In this Part they only make the goals readable: `ring` closes them either way. In Parts 3 and 4, at vectors of
numbers, `simp` gets stuck without them (W3).
Placeholders: `(v : Fin 2 → ℝ) (G : ℝ → ℝ → Prop)`.

| Before | After |
|---|---|
| `⊢ G (vecHead v) (vecHead (vecTail v))` | `⊢ G (v 0) (v 1)` |

**R8 · `Pi.sub_apply`** changes the **goal**: vectors are subtracted entry by entry. Placeholders:
`(v w : Fin 2 → ℝ) (i : Fin 2)`.

| Before | After |
|---|---|
| `⊢ G ((v - w) i)` | `⊢ G (v i - w i)` |

**R9 · `Pi.smul_apply`, then `smul_eq_mul`** change the **goal**: an entry of a scaled vector is a product of
numbers. Placeholders: `(r : ℝ) (v : Fin 2 → ℝ) (i : Fin 2)`.

| Before | After `simp only [Pi.smul_apply]` | After `simp only [smul_eq_mul]` |
|---|---|---|
| `⊢ G ((r • v) i)` | `⊢ G (r • v i)` | `⊢ G (r * v i)` |

**R10 · entries of literals and of the zero vector** change the **goal**. Plain `simp` reads them off.
Placeholders: `(a b : ℝ) (G : ℝ → ℝ → Prop)`.

| Before | After |
|---|---|
| `⊢ G (![a, b] 1) (0 1)` | `⊢ G b 0` |

**R11 · `ring`** **closes** an identity between polynomials, one that holds for all values of the unknowns.
Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ a - 3 * (a - b) - (b - 2 * (a - b)) = 0` | no goals |

### Worked combination (on objects that are not the exercise's)

**W1: a vector equation.** `D = !![1, 1; 1, 1]` and `s = ![1, 1]`. `ext i`, `fin_cases i`, the `simp` call above with
`D, s`, then `ring`, each on all goals. The first goal goes through these states:

```lean-goal
⊢ D *ᵥ D *ᵥ x - (2 * s ⬝ᵥ x) • s = 0
⊢ (D *ᵥ D *ᵥ x - (2 * s ⬝ᵥ x) • s) ((fun i => i) ⟨0, ⋯⟩) = 0 ((fun i => i) ⟨0, ⋯⟩)
⊢ x 0 + x 1 + (x 0 + x 1) - 2 * (x 0 + x 1) = 0
```

---

## Part 3 · `deadbeat_unique`

Statement: if a gain `K'` brings every state to 0 in two steps, then `K' = K`. The hypothesis `h` speaks about every
state. Two well-chosen states turn it into two linear equations for `K' 0` and `K' 1` (R12–R14), and
those give the entries (R15).

**R12 · `have h0 := h ![a, b]`** changes the **context**: it adds the statement `h` for one vector of your choice. `h` stays.
Placeholders: `(f : (Fin 2 → ℝ) → Fin 2 → ℝ) (a b : ℝ) (h : ∀ x, f x = 0) (T : Prop)`.

| Before | After |
|---|---|
| `h : ∀ (x : Fin 2 → ℝ), f x = 0 ⊢ T` | `h0 : f ![a, b] = 0 ⊢ T` |

**R13 · `have h0 := congrFun h i`** changes the **context**: from a vector equation `h` it adds the equation of the
entries number `i`. Placeholders: `(v w : Fin 2 → ℝ) (h : v = w) (T : Prop)`; the example uses `i = 0`. R12 and R13 fit in one
line: `have h0 := congrFun (h ![a, b]) 0`.

| Before | After |
|---|---|
| `h : v = w ⊢ T` | `h0 : v 0 = w 0 ⊢ T` |

**R14 · `simp [names] at h`** changes the **context**: it simplifies the hypothesis `h` instead of the goal. Use
`at h0 h1` for two at once. If `h` turns out to be false, `simp` closes the goal. Placeholders: `(a : ℝ) (T : Prop)`.

| Before | After |
|---|---|
| `h : ![a, 7] 0 - 4 = 0 0 ⊢ T` | `h : a - 4 = 0 ⊢ T` |

**R15 · `linarith`** **closes** an equation or inequality that follows from the hypotheses by linear arithmetic:
adding them and multiplying them by numbers. Placeholders: `(a : ℝ)`.

| Before | After |
|---|---|
| `h : 5 - (a + 1) = 0 ⊢ a = 4` | no goals |

### Worked combinations (on objects that are not the exercise's)

`N = !![6, 4; 0, 0]`, `c = ![2, 0]` and `w = ![3, 2]`.

**W2: finding an unknown vector.** `v` is unknown and `h : ∀ x, N *ᵥ x - (v ⬝ᵥ x) • c = 0`. Take entry 0 of `h` at `![1, 0]` and at
`![0, 1]`, then `simp … at h0 h1`:

| Before | After `simp … at h0 h1` |
|---|---|
| `h0 : (N *ᵥ ![1, 0] - (v ⬝ᵥ ![1, 0]) • c) 0 = 0 0 ⊢ v = w` | `h0 : 6 - v 0 * 2 = 0 ⊢ v = w` |
| `h1 : (N *ᵥ ![0, 1] - (v ⬝ᵥ ![0, 1]) • c) 0 = 0 0 ⊢ v = w` | `h1 : 4 - v 1 * 2 = 0 ⊢ v = w` |

After `ext i`, `fin_cases i` and `simp [w]` the two goals are linear, and `linarith` closes both:

| First goal | Second goal |
|---|---|
| `h0 : 6 - v 0 * 2 = 0 ⊢ v 0 = 3` | `h1 : 4 - v 1 * 2 = 0 ⊢ v 1 = 2` |

Entry 1 of `h` would say nothing here, because it is `0 = 0` for every `v`. Which entry helps depends on the matrices.

**W3: `simp` without R7.** On `(D *ᵥ (D *ᵥ ![0, 1])) 0 = 2`, with `D` from W1, plain `simp [D]` stops at columns of the
matrix written with `vecHead` and `∘` (function composition). `simp [Matrix.vecHead, Matrix.vecTail]` repairs it, and
`norm_num` closes the equation between numbers:

```lean-goal
⊢ (D *ᵥ D *ᵥ ![0, 1]) 0 = 2
⊢ vecHead (vecHead ∘ vecTail ∘ ![![1, 1], ![1, 1]]) + vecHead (vecTail (vecHead ∘ vecTail ∘ ![![1, 1], ![1, 1]])) = 2
⊢ 1 + 1 = 2
```

---

## Part 4 · `not_in_one_step`

Statement: `∃ x, cl K' x ≠ 0`, for every gain `K'`. Some state is not brought to 0 in one step. Name such a state (R16), then
compute (R4, R7–R10, R17).

**R16 · `refine ⟨![a, b], ?_⟩`** changes the **goal**: you choose the vector, and the statement about it is left.
Placeholders: `(G : (Fin 2 → ℝ) → Prop) (a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ ∃ x, G x` | `⊢ G ![a, b]` |

**R17 · `simp` on `![a, b] ≠ 0`** changes the **goal**: a vector is not 0 when its entries are not all 0. If one entry
is a nonzero number, `simp` closes the goal. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ ![a, b] ≠ 0` | `⊢ a = 0 → ¬b = 0` |

**R18 · `intro h` on `v ≠ 0`** changes the **context and the goal**: `v ≠ 0` means `v = 0 → False`.
Placeholders: `(v : Fin 2 → ℝ)`.

| Before | After |
|---|---|
| `⊢ v ≠ 0` | `h : v = 0 ⊢ False` |

### Worked combinations (on objects that are not the exercise's)

With `D` from W1 and `c` from W2, `D *ᵥ x - r • c` is `(x₀ + x₁ - 2 r, x₀ + x₁)`. The number `r` can only change the first entry.

**W4: a good choice.** `refine ⟨![1, 0], ?_⟩` makes the second entry 1.
`simp [D, c, Matrix.vecHead, Matrix.vecTail]` closes the goal:

```lean-goal
⊢ ∃ x, D *ᵥ x - r • c ≠ 0
⊢ D *ᵥ ![1, 0] - r • c ≠ 0
```

**W5: a bad choice.** With `![1, -1]` the second entry is 0. The same `simp` leaves a condition on `r`, which is false
for one value of `r`:

```lean-goal
⊢ D *ᵥ ![1, -1] - r • c ≠ 0
⊢ ¬r = 0
```

**W6: W4 by hand.** `intro h` (R18), then `have h1 := congrFun h 1` (R13). `simp … at h1` (R14) turns `h1` into a false
statement about numbers, which closes the goal.

| After `intro h` | After `have h1 := congrFun h 1` |
|---|---|
| `h : D *ᵥ ![1, 0] - r • c = 0 ⊢ False` | `h1 : (D *ᵥ ![1, 0] - r • c) 1 = 0 1 ⊢ False` |

---

## Traps

- If `ring` fails in `deadbeat` and leaves an equation such as `x 1 = 0`, the algebra is right and `K` is wrong. Go
  back to paper.
- `K` still holds `sorry` until you fill it. `simp [K]` then produces goals with `sorry` in them; do Part 1 first.
- `simp` that ends in `vecHead`, `vecTail` or `∘` is missing `Matrix.vecHead`, `Matrix.vecTail` in its list (R7, W3). At a
  vector of numbers, `Matrix.mulVec, dotProduct, Fin.sum_univ_two` in place of these two names can stop there too.
- "This simp argument is unused" is a harmless warning. It appears when you reuse a list and one of its names is not needed.
- `linarith` does not open definitions. A goal such as `K' 0 = K 0` needs `simp [K]` first.
- `linarith` does not multiply two unknowns. If `h0` or `h1` multiplies unknowns, as in
  `K' 1 * K' 0` or `K' 1 * (1 - K' 1)`, take the other coordinate.
- `simp` closes the whole goal when it can. A tactic written after it then fails with "No goals".
- A gain with a fraction such as `1/2` makes Lean ask for `noncomputable`. The deadbeat gain has no fraction.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a vector as a definition's body | `![a, b]` | R1 |
| vector equation → coordinates | `ext i; fin_cases i` | R2, R3 |
| matrices and vectors → numbers | `simp [names, Matrix.vecHead, Matrix.vecTail]` | R4, R7–R10 |
| run a tactic on every goal | `all_goals tac` | W1 |
| polynomial identity | `ring` | R11 |
| use `h : ∀ x, …` at one vector | `have h0 := h ![a, b]` | R12 |
| entry `i` of a vector equation `h` | `have h0 := congrFun h i` | R13 |
| both at once | `have h0 := congrFun (h ![a, b]) i` | R12, R13 |
| evaluate a hypothesis | `simp [names, …] at h0 h1` | R14 |
| linear equation from hypotheses | `linarith` | R15 |
| prove `∃ x : Fin 2 → ℝ, …` | `refine ⟨![a, b], ?_⟩` | R16 |
| prove `v ≠ 0` | the `simp` above, or `intro h` and one entry | R17, R18, W4, W6 |
| see the state | infoview | |
