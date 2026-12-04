# H156 · Backpropagation computes the gradient of a 2-layer MLP: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `intro`, `exact`, `have` and `refine` with
`?_`; `ring` (TACTIC_STATES). E152 introduced `W *ᵥ x` and `c • x` on vectors (E074 showed `*ᵥ` on literal
matrices). M264 introduced derivatives as `HasDerivAt f f' x` and the rules `hasDerivAt_mul_const`,
`.const_add`, `HasDerivAt.fun_sum` and `HasDerivAt.congr_deriv`; they come back here as R4, R5, R9 and R10.
**New here:** a whole network differentiated along a direction in weight space; the chain rule at a stated
point (`HasDerivAt.comp_of_eq`), the product rule (`.mul`), the power rule (`.pow`), `.sub_const` and
`.div_const`; matrices moving on a line (`Matrix.add_mulVec`, `Matrix.smul_mulVec`); the outer product
`vecMulVec`; rearranging double sums (`Finset.mul_sum`, `Finset.sum_add_distrib`, `congr 1`,
`Finset.sum_congr`); and the unit directions `Matrix.single` and `Pi.single`.

Why it matters: backpropagation is how every framework computes the gradient of a loss with respect to the
weights. For the network `out = ∑ i, w2 i * σ ((W1 *ᵥ x) i)` (m hidden units, n inputs) and the loss
`(out - y) ^ 2 / 2`, the backward pass sends the error `e = out - y` back: `gW2 i = e * σ (a i)` for the
output weights and `gW1 i k = δ1 i * x k` with `δ1 i = w2 i * e * σ' (a i)` for the first layer, where
`a = W1 *ᵥ x` are the pre-activations. The theorem says these numbers really are the partial derivatives.
A derivative in weight space is stated along a line: move both weight sets as `W1 + t • V1`, `w2 + t • v2`
and differentiate in the single real variable `t` at `t = 0`. The answer is the gradient dotted with the
direction, `∑ i, ∑ k, gW1 i k * V1 i k + ∑ i, gW2 i * v2 i`. Choosing a unit direction (one weight moves,
all others stay) gives a single partial derivative (Parts 6 and 7).

## How to read an entry

Each entry is one tactic or one lemma used with `simp only`, `have`, `exact` or `refine`. It says what changes
(**goal**, **context**, or **goal list**), lists the placeholders with their types, then shows the proof
state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`. In R1–R3 the part is a
  whole function of `t`, so `P : (ℝ → ℝ) → Prop`: the rewrite happens under `fun t`. `G : Prop` is any goal;
  an entry that only adds a hypothesis shows the new hypothesis and leaves `⊢ G` alone (the hypothesis `g`
  in the guide only finishes the example).
- "no goals" means the tactic closed the goal.
- Placeholders are written as Lean binders. `{ι κ : Type} [Fintype ι] [Fintype κ]` are finite index types
  (`Fin m`, `Fin n`), which `∑` and `*ᵥ` need; `[DecidableEq ι]` lets `if j = i` be evaluated (`Fin m` has it).
- Guide objects and their roles:
  - `A`, `B : Matrix ι κ ℝ` play `W1` and the direction `V1`; `u : κ → ℝ` plays the input `x` (R1, R2, R7, R13).
  - `u`, `r` in R3 play `w2` and the direction `v2`; `c` in R14–R15 plays the error `out - y`.
  - `g`, `g'` play the activation `σ` and its derivative `σ'` (R6, W2); `f` is the inner function, e.g. a
    pre-activation `t ↦ ((W1 + t • V1) *ᵥ x) i`.
  - `F j : ℝ → ℝ` is the `j`-th term of the network output as a function of `t` (R9, R10).
  - `tot F t = ∑ j, F j t` plays `out` and `loss`: the definition that `refine` sees through (R10).
  - `pair u r = vecMulVec u r` plays `gW1`, and `twice` plays `delta1` and `gW2`: definitions to `unfold` (R11).
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Matrix (Fin m) (Fin n) ℝ` | real `m × n` matrices; `W1 i k` is the entry in row `i`, column `k` |
| `W1 *ᵥ x` | the matrix-vector product, a vector `Fin m → ℝ` with entries `∑ k, W1 i k * x k` (R13) |
| `t • V1`, `t • v2` | every entry of `V1` (or `v2`) times the real number `t` |
| `W1 + t • V1` | the weights moved `t` units along the direction `V1` |
| `c • B *ᵥ u` | `c • (B *ᵥ u)`: `•` and `*ᵥ` both have precedence 73 and group to the right, so `B *ᵥ c • u` is `B *ᵥ (c • u)` (R2) |
| `vecMulVec u r` | the outer product, the matrix with entry `(j, k)` equal to `u j * r k` (R12) |
| `single i k 1` | `Matrix.single i k 1`: the matrix with `1` at `(i, k)` and `0` elsewhere (R25) |
| `Pi.single i 1` | the vector with `1` at `i` and `0` elsewhere (R24) |
| `HasDerivAt f f' x` | `f : ℝ → ℝ` is differentiable at `x` with derivative `f'` |
| `c * d`, `f ^ 2` (functions) | the functions `t ↦ c t * d t` and `t ↦ f t ^ 2`; the rules R8 and R20 print their results this way |
| `↑2 * f x ^ (2 - 1)` | the power rule's `n * f x ^ (n - 1)` at `n = 2`: `↑2` is the natural number 2 cast into `ℝ`, and `2 - 1` is natural-number subtraction, left unevaluated (R22) |
| `W1 + 0 • V1` | the line at `t = 0`; Lean does not simplify `0 • V1` on its own (R7) |
| `0 i`, `0 i k` | an entry of the zero vector or the zero matrix |
| `x✝ : j ∈ univ` | an unnamed hypothesis that `refine Finset.sum_congr rfl fun j _ => ?_` adds (R18) |
| `∑ x, …`, `∑ x_1, …` | after a rewrite Lean may rename bound variables to `x`, `x_1`, `i` |

---

## Part 1 · `preact_hasDerivAt` (milestone 1)

Statement: entry `i` of the pre-activation `(W1 + t • V1) *ᵥ x` has slope `(V1 *ᵥ x) i` at `t = 0`. The
product is linear in the matrix, so this is a line; R1 and R2 make that visible, R4 and R5 prove it.

**R1 · `simp only [Matrix.add_mulVec]`** changes the **goal**. The lemma is
`(A + B) *ᵥ u = A *ᵥ u + B *ᵥ u`. `simp only` rewrites under `fun t`, where `rw` fails (Traps).
Placeholders: `{ι κ : Type} [Fintype κ] (A B : Matrix ι κ ℝ) (u : κ → ℝ) (j : ι)`.

| Before | After |
|---|---|
| `⊢ P fun t => ((A + t • B) *ᵥ u) j` | `⊢ P fun t => (A *ᵥ u + (t • B) *ᵥ u) j` |

**R2 · `simp only [Matrix.smul_mulVec]`** changes the **goal**. The lemma is
`(c • B) *ᵥ u = c • B *ᵥ u`: a scalar comes out of the product. Placeholders: as in R1.

| Before | After |
|---|---|
| `⊢ P fun t => ((t • B) *ᵥ u) j` | `⊢ P fun t => (t • B *ᵥ u) j` |

**R3 · `simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]`** changes the **goal**: entry `j` of a vector
sum is the sum of the entries, entry `j` of `c • r` is `c • r j`, and on numbers `•` is `*`. All three hold by
definition, so `exact` accepts the goal without this step (W1); it is there to display the line.
Placeholders: `{ι : Type} (u r : ι → ℝ) (j : ι)`.

| Before | After |
|---|---|
| `⊢ P fun t => (u + t • r) j` | `⊢ P fun t => u j + t * r j` |

**R4 · `exact hasDerivAt_mul_const c`** **closes** the goal. The lemma is
`hasDerivAt_mul_const c : HasDerivAt (fun x => x * c) c x`. Placeholders: `(c x : ℝ)`.

| Before | After |
|---|---|
| `⊢ HasDerivAt (fun t => t * c) c x` | no goals |

**R5 · `exact h.const_add a`** **closes** the goal. The lemma is
`HasDerivAt.const_add a : HasDerivAt f f' x → HasDerivAt (fun x => a + f x) f' x`. With R4 inside:
`(hasDerivAt_mul_const _).const_add _` proves that `t ↦ a + t * c` has slope `c`; the `_` are found from
the goal. Placeholders: `(a c : ℝ)`.

| Before | After |
|---|---|
| `⊢ HasDerivAt (fun t => a + t * c) c 0` | no goals |

**W1: a fixed matrix times a moving vector** (R1, R2 with `Matrix.mulVec_add`, `Matrix.mulVec_smul`, which
split `A *ᵥ (u + t • r)`; then R4 → R5 at once). The `simp only` leaves the second goal, which is not literally
`a + t * c`, and `exact (hasDerivAt_mul_const _).const_add _` closes it anyway:

```lean-goal
⊢ HasDerivAt (fun t => (A *ᵥ (u + t • r)) j) ((A *ᵥ r) j) 0
⊢ HasDerivAt (fun t => (A *ᵥ u + t • A *ᵥ r) j) ((A *ᵥ r) j) 0
```

---

## Part 2 · `hidden_hasDerivAt` (milestone 2)

Statement: the hidden unit `σ (((W1 + t • V1) *ᵥ x) i)` has slope `σ' ((W1 *ᵥ x) i) * (V1 *ᵥ x) i` at 0:
the chain rule, with σ differentiated at the pre-activation `(W1 *ᵥ x) i`.

**R6 · `refine (hg a).comp_of_eq x hf ?_`** changes the **goal**. The lemma is
`HasDerivAt.comp_of_eq x : HasDerivAt g g' y → HasDerivAt f f' x → y = f x → HasDerivAt (g ∘ f) (g' * f') x`.
You pick the point `a` where `g` is differentiated (here `hσ ((W1 *ᵥ x) i)`); the goal left is that `a` is
where `f` sits at `x`. `g ∘ f` and `fun t => g (f t)` are the same function, so `refine` accepts it.
Placeholders: `(g g' f : ℝ → ℝ) (f' a x : ℝ)`, `(hg : ∀ z, HasDerivAt g (g' z) z)`.

| Before | After |
|---|---|
| `hg : ∀ (z : ℝ), HasDerivAt g (g' z) z, hf : HasDerivAt f f' x ⊢ HasDerivAt (fun t => g (f t)) (g' a * f') x` | `⊢ a = f x` |

In the exercise `f x` is `((W1 + 0 • V1) *ᵥ x) i`, the inner function at `t = 0`.

**R7 · `simp only [zero_smul, add_zero]`** changes the **goal**: `zero_smul : 0 • B = 0` and
`add_zero : A + 0 = A`, anywhere in the goal. When both sides of an `=` become the same, it closes the goal.
Placeholders: `{ι κ : Type} [Fintype κ] (A B : Matrix ι κ ℝ) (u : κ → ℝ) (j : ι)`.

| Before | After |
|---|---|
| `⊢ (A *ᵥ u) j = ((A + 0 • B) *ᵥ u) j` | no goals |

**W2: the chain rule through `g` along the line `c + t * d`** (R6 with the line fact from R4 → R5, then
`simp only [zero_mul, add_zero]`, R7 with `zero_mul` because the line uses `*`, which closes the goal):

```lean-goal
⊢ HasDerivAt (fun t => g (c + t * d)) (g' c * d) 0
⊢ c = c + 0 * d
```

---

## Part 3 · `out_hasDerivAt` (milestone 3)

Statement: the output `out σ (W1 + t • V1) (w2 + t • v2) x = ∑ i, (w2 + t • v2) i * σ (…)` has slope
`∑ i, (v2 i * σ ((W1 *ᵥ x) i) + w2 i * (σ' ((W1 *ᵥ x) i) * (V1 *ᵥ x) i))`. Each term is a product of a moving
weight (a line, as in Part 1) and a moving hidden unit (Part 2).

**R8 · `have h := hc.mul hd`** changes the **context**: the product rule,
`HasDerivAt.mul : HasDerivAt c c' x → HasDerivAt d d' x → HasDerivAt (c * d) (c' * d x + c x * d') x`. The
values `d x`, `c x` are at the point, so in the exercise they still contain `W1 + 0 • V1` and `w2 + 0 • v2`.
Placeholders: `(c d : ℝ → ℝ) (c' d' x : ℝ)`.

| Before | After |
|---|---|
| `hc : HasDerivAt c c' x, hd : HasDerivAt d d' x ⊢ G` | `h : HasDerivAt (c * d) (c' * d x + c x * d') x ⊢ G` |

**R9 · `have h := HasDerivAt.fun_sum (fun j (_ : j ∈ univ) => hF j)`** changes the **context**: the sum rule,
`(∀ i ∈ u, HasDerivAt (F i) (F' i) x) → HasDerivAt (fun y => ∑ i ∈ u, F i y) (∑ i ∈ u, F' i) x`. In the
exercise `hF i` is `(hw i).mul (hidden_hasDerivAt σ σ' W1 V1 x hσ i)`. Placeholders:
`{ι : Type} [Fintype ι] (F : ι → ℝ → ℝ) (F' : ι → ℝ) (x : ℝ)`.

| Before | After |
|---|---|
| `hF : ∀ (j : ι), HasDerivAt (F j) (F' j) x ⊢ G` | `h : HasDerivAt (fun y => ∑ i, F i y) (∑ i, F' i) x ⊢ G` |

**R10 · `refine h.congr_deriv ?_`** changes the **goal**. The lemma is
`HasDerivAt.congr_deriv : HasDerivAt f f' x → f' = g' → HasDerivAt f g' x`: keep `h`'s function and prove
only that the derivatives are equal. `refine` accepts `h` when its function is the goal's after unfolding
definitions: below the goal has `tot F t` and `h` has its body `∑ j, F j t`. In the exercise `h`'s function is
the goal's with `out` (Part 3) or `loss` (Part 5) unfolded. Placeholders:
`{ι : Type} [Fintype ι] (F : ι → ℝ → ℝ) (D E x : ℝ)`.

| Before | After |
|---|---|
| `h : HasDerivAt (fun t => ∑ j, F j t) D x ⊢ HasDerivAt (fun t => tot F t) E x` | `h : HasDerivAt (fun t => ∑ j, F j t) D x ⊢ D = E` |

After R10 the goal is `h`'s derivative, with `W1 + 0 • V1` and `w2 + 0 • v2` inside, equal to the stated one;
R7 clears them and closes it.

**W3: a sum of products of two lines** (R4 → R5 for each line, R8, R9, R10, then
`simp only [zero_mul, add_zero]`, which closes the goal). R9 gives `h` with the derivative
`∑ i, (b i * (c i + 0 * d i) + (a i + 0 * b i) * d i)`:

```lean-goal
⊢ HasDerivAt (fun t => ∑ j, (a j + t * b j) * (c j + t * d j)) (∑ j, (b j * c j + a j * d j)) 0
⊢ ∑ i, (b i * (c i + 0 * d i) + (a i + 0 * b i) * d i) = ∑ j, (b j * c j + a j * d j)
```

---

## Part 4 · `grad_formula` (milestone 4)

Statement: the backward pass dotted with the direction equals the error times the output's slope,
`∑ i, ∑ k, gW1 … i k * V1 i k + ∑ i, gW2 … i * v2 i = (out σ W1 w2 x - y) * ∑ i, (v2 i * σ (…) + w2 i * (σ' (…) * (V1 *ᵥ x) i))`.
This is pure algebra: unfold, write everything as explicit sums, push the factors in, and compare term by term.

**R11 · `unfold pair twice`** changes the **goal**: every listed name is replaced by its body, in one step.
In the exercise, `unfold gW1 gW2 delta1`. Placeholders: `{ι κ : Type} (u : ι → ℝ) (r : κ → ℝ) (j : ι) (k : κ)`.

| Before | After |
|---|---|
| `⊢ P (pair (twice u) r j k)` | `⊢ P (vecMulVec (fun j => 2 * u j) r j k)` |

**R12 · `simp only [Matrix.vecMulVec_apply]`** changes the **goal**: `vecMulVec u r j k = u j * r k`.
Placeholders: as in R11.

| Before | After |
|---|---|
| `⊢ P (vecMulVec u r j k)` | `⊢ P (u j * r k)` |

**R13 · `simp only [Matrix.mulVec, dotProduct]`** changes the **goal**: it unfolds the matrix-vector product
into a sum. Placeholders: `{ι κ : Type} [Fintype κ] (A : Matrix ι κ ℝ) (u : κ → ℝ) (j : ι)`.

| Before | After |
|---|---|
| `⊢ P ((A *ᵥ u) j)` | `⊢ P (∑ x, A j x * u x)` |

**R14 · `simp only [Finset.mul_sum]`** changes the **goal**. The lemma is
`c * ∑ i ∈ s, f i = ∑ i ∈ s, c * f i`; `simp only` repeats it, so a factor goes into nested sums too.
Placeholders: `{ι κ : Type} [Fintype ι] [Fintype κ] (c : ℝ) (u : ι → ℝ) (A : Matrix ι κ ℝ)`.

| Before | After |
|---|---|
| `⊢ P (c * ∑ j, u j * ∑ k, A j k)` | `⊢ P (∑ x, ∑ i, c * (u x * A x i))` |

**R15 · `simp only [mul_add, Finset.sum_add_distrib]`** changes the **goal**: `a * (b + c) = a * b + a * c`,
then `∑ i ∈ s, (f i + g i) = ∑ i ∈ s, f i + ∑ i ∈ s, g i`. Placeholders: `{ι : Type} [Fintype ι] (c : ℝ) (u r : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ j, c * (u j + r j))` | `⊢ P (∑ x, c * u x + ∑ x, c * r x)` |

In the exercise, one `simp only [mul_sum, mul_add, sum_add_distrib]` does R14 and R15 together. The goal
then has two sums on each side, in opposite orders: the `gW1` double sum first on the left, the `v2` sum first
on the right.

**R16 · `rw [add_comm]`** changes the **goal**. The lemma is `add_comm a b : a + b = b + a`. With no
arguments, `rw` rewrites the first `+` it meets, which is the top of the left side. Placeholders: `(a b c d : ℝ)`.

| Before | After |
|---|---|
| `⊢ a + b = c + d` | `⊢ b + a = c + d` |

**R17 · `congr 1`** changes the **goal list**: it strips the `+` from both sides and asks for the pieces.
Placeholders: `(a b c d : ℝ)`. Only use it when the pieces match (Traps).

| Before | After |
|---|---|
| `⊢ a + b = c + d` | `⊢ a = c`, `⊢ b = d` |

**R18 · `refine Finset.sum_congr rfl fun j _ => ?_`** changes the **goal and the context**. The lemma is
`Finset.sum_congr : s₁ = s₂ → (∀ x ∈ s₂, f x = g x) → s₁.sum f = s₂.sum g`: two sums over the same indices
(`rfl`) are equal when their terms are. For a double sum nest it,
`fun i _ => Finset.sum_congr rfl fun k _ => ?_`. Then `ring` closes each term. Placeholders:
`{ι : Type} [Fintype ι] (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ ∑ j, f j = ∑ j, g j` | `j : ι, x✝ : j ∈ univ ⊢ f j = g j` |

**W5: moving a factor into a double sum, then termwise** (R14, R18 nested, then `ring`, which closes the goal):

```lean-goal
⊢ c * ∑ j, u j * ∑ k, A j k * r k = ∑ j, ∑ k, u j * c * r k * A j k
⊢ ∑ x, ∑ i, c * (u x * (A x i * r i)) = ∑ j, ∑ k, u j * c * r k * A j k
⊢ c * (u j * (A j k * r k)) = u j * c * r k * A j k
```

---

## Part 5 · `backprop_directional`

Statement: along every direction `(V1, v2)`, `t ↦ loss σ (W1 + t • V1) (w2 + t • v2) x y` has derivative
`∑ i, ∑ k, gW1 … i k * V1 i k + ∑ i, gW2 … i * v2 i` at 0. Unfolded, the loss is `(out - y) ^ 2 / 2`: three more
rules on top of milestone 3, then milestone 4 and arithmetic.

**R19 · `have h2 := h.sub_const c`** changes the **context**:
`HasDerivAt.sub_const c : HasDerivAt f f' x → HasDerivAt (fun x => f x - c) f' x`. Placeholders:
`(f : ℝ → ℝ) (f' x c : ℝ)`.

| Before | After |
|---|---|
| `h : HasDerivAt f f' x ⊢ G` | `h2 : HasDerivAt (fun x => f x - c) f' x ⊢ G` |

**R20 · `have h2 := h.pow n`** changes the **context**: the power rule,
`HasDerivAt.pow : HasDerivAt f f' x → ∀ n, HasDerivAt (f ^ n) (↑n * f x ^ (n - 1) * f') x`. Placeholders:
`(f : ℝ → ℝ) (f' x : ℝ)`, here with `n = 2`.

| Before | After |
|---|---|
| `h : HasDerivAt f f' x ⊢ G` | `h2 : HasDerivAt (f ^ 2) (↑2 * f x ^ (2 - 1) * f') x ⊢ G` |

**R21 · `have h2 := h.div_const d`** changes the **context**:
`HasDerivAt.div_const : HasDerivAt c c' x → ∀ d, HasDerivAt (fun x => c x / d) (c' / d) x`. Placeholders:
`(f : ℝ → ℝ) (f' x : ℝ)`, here with `d = 2`.

| Before | After |
|---|---|
| `h : HasDerivAt f f' x ⊢ G` | `h2 : HasDerivAt (fun x => f x / 2) (f' / 2) x ⊢ G` |

R19 → R20 → R21 chain into one term: `(((h.sub_const y).pow 2).div_const 2)`. Then R10 (the function is the
goal's with `loss` unfolded), `rw [grad_formula]` on the right side, and R7 inside `out` leave
`↑2 * e ^ (2 - 1) * S / 2 = e * S`, with `e` the error and `S` the slope from milestone 3.

**R22 · `ring`** **closes** the goal. Besides commutative-ring identities, it evaluates the cast numeral `↑2`
and the natural-number exponent `2 - 1`, so the power rule's output needs no clean-up first. It treats `out …`
and the sums as unknowns. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ ↑2 * a ^ (2 - 1) * b / 2 = a * b` | no goals |

**W4: half the square of a line minus 2** (R4 → R5, R19 → R20 → R21 in one term, R10, then
`simp only [zero_mul, add_zero]` and R22):

```lean-goal
⊢ HasDerivAt (fun t => (c + t * d - 2) ^ 2 / 2) ((c - 2) * d) 0
⊢ ↑2 * (c + 0 * d - 2) ^ (2 - 1) * d / 2 = (c - 2) * d
⊢ ↑2 * (c - 2) ^ (2 - 1) * d / 2 = (c - 2) * d
```

---

## Part 6 · `backprop_W1_entry`

Statement: moving only the weight `W1 i k` (direction `Matrix.single i k 1`, and `v2 = 0`), the slope is
`gW1 … i k`. Specialise Part 5 with `have h := backprop_directional σ σ' W1 (Matrix.single i k 1) w2 0 x y hσ`
(TACTIC_STATES, "Adding facts"); its function still has `w2 + t • 0`.

**R23 · `simp only [smul_zero, add_zero] at h`** changes the **context**: in `h`, `smul_zero : c • 0 = 0`,
then `add_zero`, under `fun t` too. Compare R7's `zero_smul : 0 • B = 0`: the zero is on the other side.
Placeholders: `{ι : Type} (u : ι → ℝ) (f : (ι → ℝ) → ℝ) (D x : ℝ)`.

| Before | After |
|---|---|
| `h : HasDerivAt (fun t => t * f (u + t • 0)) D x ⊢ HasDerivAt (fun t => t * f u) D x` | `h : HasDerivAt (fun t => t * f u) D x ⊢ HasDerivAt (fun t => t * f u) D x` |

Then R10, and the goal is `h`'s derivative `∑ i_1, ∑ k_1, gW1 … i_1 k_1 * single i k 1 i_1 k_1 + ∑ i, gW2 … i * 0 i`
equal to `gW1 … i k`.

**R25 · `simp [Matrix.single_apply, ite_and]`** **closes** the goal. `Matrix.single_apply` is
`single j k c a b = if j = a ∧ k = b then c else 0`; `ite_and` splits `if p ∧ q` into two nested `if`s, so
`simp`'s sum lemmas keep only the `(j, k)` term. A sum of `… * 0` (here `gW2 … i * 0 i`) also goes to 0.
Placeholders: `{ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℝ) (j : ι) (k : κ)`.

| Before | After |
|---|---|
| `⊢ ∑ a, ∑ b, A a b * single j k 1 a b = A j k` | no goals |

**W6: a matrix unit of size 3.** `simp [Matrix.single_apply]` alone stops at the `∧` (second line); a second
`simp [ite_and]` finishes:

```lean-goal
⊢ ∑ a, ∑ b, A a b * single j k 3 a b = A j k * 3
⊢ (∑ x, ∑ x_1, if j = x ∧ k = x_1 then A x x_1 * 3 else 0) = A j k * 3
```

---

## Part 7 · `backprop_w2_entry`

Statement: moving only the output weight `w2 i` (direction `Pi.single i 1`, and `V1 = 0`), the slope is
`gW2 … i`. As in Part 6: specialise Part 5 with `V1 = 0`, `v2 = Pi.single i 1`, R23 (now `W1 + t • 0`), R10.

**R24 · `simp [Pi.single_apply]`** **closes** the goal. `Pi.single_apply` is
`Pi.single i c j = if j = i then c else 0`; `simp` then keeps the `i`-th term. A sum of `… * 0` goes to 0
by itself (in the exercise the double sum of `gW1 … * 0 i k`). Placeholders:
`{ι : Type} [Fintype ι] [DecidableEq ι] (f u : ι → ℝ) (i : ι)`.

| Before | After |
|---|---|
| `⊢ ∑ j, f j * Pi.single i 1 j + ∑ j, u j * 0 j = f i` | no goals |

---

## Traps

- The three main theorems end in `:=` with a bare `sorry` (a term), unlike the milestones' `:= by sorry`.
  Pasting tactics there gives errors such as "Unknown identifier `simp`" and "unexpected token 'at'; expected command".
  Start the proof with `by` on its own line.
- `./check lean H156` prints only the last 25 lines of Lean's output. On a FAIL those are often the checker's
  own `#print` probes of the spec definitions, not your error. Run `./check -v lean H156` to see everything.
- `rw [add_mulVec]` on `HasDerivAt (fun t => ((W1 + t • V1) *ᵥ x) i) …` fails with "Did not find an
  occurrence of the pattern `(?A + ?B) *ᵥ ?x`": the product sits under `fun t`, which `rw` cannot enter.
  Use `simp only [add_mulVec]` (R1). The same holds for `smul_zero` in `h` (R23).
- Write `fun t : ℝ =>` in your own `have` statements. With a bare `fun t =>`, `t • v2` makes `t` a natural
  number and the rules fail with "failed to synthesize instance of type class `NontriviallyNormedField ℕ`".
- `(hσ _).comp 0 (preact_hasDerivAt W1 V1 x i)` elaborates, but with `σ'` at `((W1 + 0 • V1) *ᵥ x) i`
  ("Type mismatch … `σ' (((W1 + 0 • V1) *ᵥ x) i) * (V1 *ᵥ x) i`"). `comp_of_eq` (R6) lets you name the point
  and prove the equality separately.
- When nothing fixes the point, a rule built from `hasDerivAt_mul_const` fails with "don't know how to
  synthesize implicit argument `x`". Give it: `hasDerivAt_mul_const (x := 0) d` (W3, W4). In the exercise the
  milestones fix the point.
- `HasDerivAt.fun_sum (fun i _ => …)` cannot tell which finset to sum over; write `(fun i (_ : i ∈ univ) => …)` (R9).
- `convert … using 1` in place of R10 leaves goals about instances, such as
  `instAddCommGroup = NormedField.toNormedDivisionRing.toAddCommGroup`, next to an equation between the two
  functions. Use `refine h.congr_deriv ?_`.
- The rules evaluate at the point, so `W1 + 0 • V1`, `w2 + 0 • v2` (and `c + 0 * d` in W2–W4) stay in the
  derivative until you clear them (R7).
- `zero_smul : 0 • B = 0` (R7) and `smul_zero : c • 0 = 0` (R23) are different lemmas. The wrong one leaves
  the goal or `h` unchanged.
- `congr 1` on two sums in different orders gives false goals (e.g. `∑ gW1-terms = ∑ v2-terms`). Swap first with
  `rw [add_comm]` (R16).
- `simp [Matrix.single_apply]` without `ite_and` stops at `if i = a ∧ k = b then … else 0` (W6).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `(A + t • B) *ᵥ u` → `A *ᵥ u + t • B *ᵥ u` under `fun t` | `simp only [add_mulVec, smul_mulVec]` | R1, R2 |
| see entry `j` of `u + t • r` as `u j + t * r j` | `simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]` | R3 |
| slope of `a + t * c` | `exact (hasDerivAt_mul_const _).const_add _` | R4, R5 |
| chain rule at a point you name | `refine (hσ a).comp_of_eq 0 hf ?_` | R6 |
| `A + 0 • B` → `A` | `simp only [zero_smul, add_zero]` | R7 |
| slope of a product | `hc.mul hd` | R8 |
| slope of `∑ j, F j t` | `HasDerivAt.fun_sum (fun j (_ : j ∈ univ) => hF j)` | R9 |
| keep the function, change the derivative | `refine h.congr_deriv ?_` | R10 |
| expose several definitions | `unfold gW1 gW2 delta1` | R11 |
| entry of an outer product | `simp only [vecMulVec_apply]` | R12 |
| `(A *ᵥ u) j` → `∑ k, A j k * u k` | `simp only [mulVec, dotProduct]` | R13 |
| factor into sums, split sums of pairs | `simp only [mul_sum, mul_add, sum_add_distrib]` | R14, R15 |
| swap the two sides of a `+` | `rw [add_comm]` | R16 |
| `a + b = c + d` → `a = c`, `b = d` | `congr 1` | R17 |
| two sums termwise | `refine sum_congr rfl fun i _ => ?_` (nest for double sums) | R18 |
| slope of `f t - c`, `f t ^ 2`, `f t / 2` | `.sub_const c`, `.pow 2`, `.div_const 2` | R19–R21 |
| `↑2 * a ^ (2 - 1) * b / 2 = a * b` and other identities | `ring` | R22 |
| `w + t • 0` → `w` in a hypothesis | `simp only [smul_zero, add_zero] at h` | R23 |
| keep one term of `∑ … * Pi.single i 1 j` | `simp [Pi.single_apply]` | R24 |
| keep one term of `∑ ∑ … * single i k 1 a b` | `simp [Matrix.single_apply, ite_and]` | R25 |
