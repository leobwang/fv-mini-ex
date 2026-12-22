# H172 · Freivalds' algorithm checks matrix products: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). M289 (the naive shuffle is biased) is a good warm-up for
uniform distributions. **New here:** matrix-vector products (`*ᵥ`) over a field, changing one entry of a vector
(`Function.update`), counting with an injection, and the probability of an event under
`PMF.uniformOfFintype`, with division in `ℝ≥0∞`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp only`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before and
after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal. Where the step changes the context, the goal is an arbitrary `G : Prop`.
- Placeholders are written as Lean binders. `{K : Type} [Field K]` is any field, such as `ℚ`, `ℝ` or
  `ZMod 2`; `{n : ℕ}` is any size. A bracket is a requirement on a type (a *type class*): `[Fintype α]` means
  that α is finite, `[Nonempty α]` that it has an element (`Fin n → Bool` meets both), and `[AddGroup G]` that
  `G` has `+`, `-` and `0` with the usual laws (fields, vectors and matrices meet it). `[DecidablePred p]` means
  that `p x` can be computed for every `x`; the frozen instance `instDecidableAccepts` provides it for `Accepts A B C`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Matrix (Fin n) (Fin n) K` | n×n matrices with entries in `K`; `M i j` is the entry in row `i`, column `j`, counted from 0 |
| `M *ᵥ v` | the matrix `M` times the column vector `v : Fin n → K` |
| `M *ᵥ N *ᵥ v` | `M *ᵥ (N *ᵥ v)`: `N` acts first |
| `(M *ᵥ v) i` | row `i` of `M` times `v`, a number in `K` |
| `!b` with `b : Bool` | the other Boolean |
| `Function.update r j b` | the function `r` with its value at `j` replaced by `b` |
| `Pi.single j x` | the vector with `x` at position `j` and 0 everywhere else |
| `M.col j` | column `j` of `M` |
| `MulOpposite.op x • v` | every entry of `v` multiplied by `x` on the right (R18 removes it) |
| `{r \| p r}.card` | the number of `r` with `p r`: how Lean prints `(Finset.univ.filter fun r => p r).card` |
| `↑{r \| p r}` after `∈`, `Set.MapsTo` or `Set.InjOn` | that same finite set, used as a `Set` |
| `Finset.univ` | the finite set of all elements of a type |
| `Set.MapsTo f S T` | `f` sends every element of `S` into `T` |
| `Set.InjOn f S` | two elements of `S` with the same image under `f` are equal |
| `ENNReal`, `ℝ≥0∞` | the real numbers `≥ 0` together with `∞`, which Lean writes `⊤`; the type of probabilities |
| `(PMF.uniformOfFintype α).toOuterMeasure S` | the probability that a uniform draw from `α` lands in `S` |
| `Fintype.card α` | the number of elements of `α` |
| `↑m` with `m : ℕ` in `ℝ≥0∞` | the natural number `m`, cast into `ℝ≥0∞` |

---

## Part 1 · `accepts_iff` (milestone 1)

Statement: `Accepts A B C r ↔ (A * B - C) *ᵥ bits r = 0`. The test accepts exactly when the error matrix
`A * B - C` sends the 0/1 vector to the zero vector. To start a milestone, replace `sorry` with your tactics.

**R1 · `unfold d`** changes the **goal**: a defined name with its arguments is replaced by its body.
Placeholders: `Fixes`, defined by `def Fixes (M : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) : Prop := M *ᵥ v = v`.

| Before | After |
|---|---|
| `⊢ Fixes M v` | `⊢ M *ᵥ v = v` |

**R2 · `rw [Matrix.mulVec_mulVec]`** changes the **goal**: two matrices applied one after the other become one
product. Placeholders: `(M N : Matrix (Fin n) (Fin n) K) (v : Fin n → K)`.

| Before | After |
|---|---|
| `⊢ P (M *ᵥ N *ᵥ v)` | `⊢ P ((M * N) *ᵥ v)` |

**R3 · `rw [Matrix.sub_mulVec]`** changes the **goal**: a difference of matrices applied to a vector becomes a
difference of vectors. Placeholders: `(M N : Matrix (Fin n) (Fin n) K) (v : Fin n → K)`.

| Before | After |
|---|---|
| `⊢ P ((M - N) *ᵥ v)` | `⊢ P (M *ᵥ v - N *ᵥ v)` |

**R4 · `rw [sub_eq_zero]`** changes the **goal**. The lemma is `a - b = 0 ↔ a = b`; `rw` also accepts an `↔`,
and it closes the goal if both sides are then the same. Placeholders: `{G : Type} [AddGroup G] (a b : G)`.

| Before | After |
|---|---|
| `⊢ P (a - b = 0)` | `⊢ P (a = b)` |

---

## Part 2 · `bits_flip` (milestone 2)

Statement: `bits (Function.update r j (!r j)) = bits r + Pi.single j (if r j then -1 else 1)`. Flipping coin `j`
adds 1 to entry `j` of the vector if the coin was `false`, and -1 if it was `true`.

**R5 · `funext k`** changes the **goal and the context**: two functions are equal when they agree at every `k`.
Vectors are functions. Placeholders: `{α β : Type} (f g : α → β)`.

| Before | After |
|---|---|
| `⊢ f = g` | `k : α ⊢ f k = g k` |

**R6 · `rw [Pi.add_apply]`** changes the **goal**: an entry of a sum of vectors is the sum of the entries.
Placeholders: `(u v : Fin n → K) (k : Fin n)`.

| Before | After |
|---|---|
| `⊢ P ((u + v) k)` | `⊢ P (u k + v k)` |

**R7 · `by_cases hk : k = j`** changes the **goal list and the context**: the same goal twice, once with
`hk : k = j` and once with `hk : ¬k = j`. Prove each in its own `·` block. Placeholders:
`(k j : Fin n) (G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `hk : k = j ⊢ G` and `hk : ¬k = j ⊢ G` |

**R8 · `subst hk`** changes the **context and the goal**: `k` replaces `j` everywhere, and both `j` and `hk`
disappear. Placeholders: `(k j : Fin n) (hk : k = j) (Q : Fin n → Fin n → Prop)`.

| Before | After |
|---|---|
| `hk : k = j ⊢ Q k j` | `⊢ Q k k` |

**R9 · `rw [Function.update_self]`** changes the **goal**: at the updated position, the updated function has the
new value. Placeholders: `{β : Type} (f : Fin n → β) (j : Fin n) (b : β)`.

| Before | After |
|---|---|
| `⊢ P (Function.update f j b j)` | `⊢ P b` |

**R10 · `rw [Function.update_of_ne hk]`** changes the **goal**: at any other position, the updated function has
its old value. Placeholders: as in R9, and `(k : Fin n) (hk : ¬k = j)`.

| Before | After |
|---|---|
| `hk : ¬k = j ⊢ P (Function.update f j b k)` | `⊢ P (f k)` |

**R11 · `rw [Pi.single_eq_same]`** changes the **goal**: the vector `Pi.single j x` has `x` at `j`.
Placeholders: `(j : Fin n) (x : K)`.

| Before | After |
|---|---|
| `⊢ P (Pi.single j x j)` | `⊢ P x` |

**R12 · `rw [Pi.single_eq_of_ne hk]`** changes the **goal**: the vector `Pi.single j x` is 0 everywhere else.
Placeholders: `(j k : Fin n) (hk : ¬k = j) (x : K)`.

| Before | After |
|---|---|
| `hk : ¬k = j ⊢ P (Pi.single j x k)` | `⊢ P 0` |

**R13 · `cases f k`** changes the **goal list**: one goal with `false` and one with `true` in place of the
Boolean `f k`, wherever it occurs. Placeholders: `(f : Fin n → Bool) (k : Fin n) (P : Bool → Prop)`.

| Before | After |
|---|---|
| `⊢ P (f k)` | `⊢ P false`, `⊢ P true` |

**R14 · `simp`** **closes** a goal in which the condition of every `if` is a known Boolean and the rest is
numerals. It also closes `1 ≠ 0` and `-1 ≠ 0` in any field. Placeholders: `K` only.

| Before | After |
|---|---|
| `⊢ 1 = (if (!true) = true then 1 else 0) + if true = true then 1 else 0` | no goals |
| `⊢ -1 ≠ 0` | no goals |

**R15 · `rw [add_zero]`** changes the **goal**. The lemma is `a + 0 = a`; the goal closes if both sides are
then the same. Placeholders: `(a : K)`.

| Before | After |
|---|---|
| `⊢ P (a + 0)` | `⊢ P a` |

**W1: another update as a sum.** `Function.update v j (3 * c) = v + Pi.single j (3 * c - v j)` for an integer
vector `v`. R5, R6 and R7 give this goal twice, once with `hk : k = j` and once with `hk : ¬k = j`:

```lean-goal
⊢ Function.update v j (3 * c) k = v k + Pi.single j (3 * c - v j) k
```

R8, R9, R11 and `ring` close the first; R10, R12, R15 close the second.

---

## Part 3 · `flip_changes` (milestone 3)

Statement: if `D i j ≠ 0` and `(D *ᵥ bits r) i = 0`, then after flipping coin `j` entry `i` of the product is not
0. The entry changes by `D i j` or `-D i j`. R6, R14 and these:

**R16 · `rw [Matrix.mulVec_add]`** changes the **goal**: a matrix times a sum of vectors is a sum of products.
Placeholders: `(M : Matrix (Fin n) (Fin n) K) (u v : Fin n → K)`.

| Before | After |
|---|---|
| `⊢ P (M *ᵥ (u + v))` | `⊢ P (M *ᵥ u + M *ᵥ v)` |

**R17 · `rw [zero_add]`** changes the **goal**. The lemma is `0 + a = a`. Placeholders: `(a : K)`.

| Before | After |
|---|---|
| `⊢ P (0 + a)` | `⊢ P a` |

**R18 · `rw [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, Matrix.col_apply]`** changes the **goal**: a
matrix times a vector whose only nonzero entry is `x` at `j` is column `j` times `x`. The four lemmas go through
these states. Placeholders: `(M : Matrix (Fin n) (Fin n) K) (i j : Fin n) (x : K)`.

| Before | After `Matrix.mulVec_single` | After `Pi.smul_apply` | After `op_smul_eq_mul` | After `Matrix.col_apply` |
|---|---|---|---|---|
| `⊢ P ((M *ᵥ Pi.single j x) i)` | `⊢ P ((MulOpposite.op x • M.col j) i)` | `⊢ P (MulOpposite.op x • M.col j i)` | `⊢ P (M.col j i * x)` | `⊢ P (M i j * x)` |

**R19 · `apply mul_ne_zero ha`** changes the **goal**. The lemma is `a ≠ 0 → b ≠ 0 → a * b ≠ 0`; with the first
fact given, the second is left. Placeholders: `(a b : K) (ha : a ≠ 0)`.

| Before | After |
|---|---|
| `⊢ a * b ≠ 0` | `⊢ b ≠ 0` |

**R20 · `split_ifs`** changes the **goal list**: one goal per branch, with the condition (or its negation) as a
new unnamed hypothesis. `split_ifs <;> t` runs `t` on both. Placeholders: `(c : Bool) (x y : K)`.

| Before | After |
|---|---|
| `⊢ P (if c = true then x else y)` | `⊢ P x`, `⊢ P y` |

---

## Part 4 · `card_half` (milestone 4)

Statement: if `A * B ≠ C`, then `2 * {r | Accepts A B C r}.card ≤ 2 ^ n`: at most half of the 0/1 vectors are
accepted. Flipping one well-chosen coin sends accepted vectors to rejected ones, and no two to the same one.

### A nonzero entry of the error matrix

**R21 · `by_contra hc`** changes the **goal and the context**: assume the negation and derive `False`.
Placeholders: `(G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `hc : ¬G ⊢ False` |

**R22 · `push Not at hc`** changes the **context**: it moves `¬` inwards, through `∃` and `≠`. Placeholders:
`(M : Matrix (Fin n) (Fin n) K)`.

| Before | After |
|---|---|
| `hc : ¬∃ i j, M i j ≠ 0 ⊢ G` | `hc : ∀ (i j : Fin n), M i j = 0 ⊢ G` |

**R23 · `have hM : M = 0 := Matrix.ext hc`** changes the **context**: `Matrix.ext` says that two matrices are
equal when every entry is. State the equation, so that Lean knows the right side. Placeholders: as in R22.

| Before | After |
|---|---|
| `hc : ∀ (i j : Fin n), M i j = 0 ⊢ G` | `hM : M = 0 ⊢ G` |

**R24 · `have he := sub_eq_zero.mp hM`** changes the **context**: R4 used on a hypothesis. `.mp` is the
left-to-right direction of an `↔`. Placeholders: `{G' : Type} [AddGroup G'] (a b : G')`.

| Before | After |
|---|---|
| `hM : a - b = 0 ⊢ G` | `he : a = b ⊢ G` |

With `h : ¬q` (or `h : a ≠ b`, which is `a = b → False`) in the context, `exact h he` closes the goal `False`.

**R25 · `obtain ⟨i, j, hij⟩ := hD`** changes the **context**: it names the two witnesses of an `∃` and the fact
about them. Placeholders: `(Q : Fin n → Fin n → Prop)`.

| Before | After |
|---|---|
| `hD : ∃ i j, Q i j ⊢ G` | `i j : Fin n, hij : Q i j ⊢ G` |

### Counting with an injection

**R26 · `apply Finset.card_le_card_of_injOn f`** changes the **goal list**: `s` has at most as many elements as
`t` if `f` maps `s` into `t` and is injective on `s`. Placeholders:
`{α β : Type} (s : Finset α) (t : Finset β) (f : α → β)`.

| Before | After |
|---|---|
| `⊢ s.card ≤ t.card` | `⊢ Set.MapsTo f ↑s ↑t`, `⊢ Set.InjOn f ↑s` |

`intro r hr` on `Set.MapsTo f S T` gives `hr : r ∈ S` and the goal `f r ∈ T`.

**R27 · `simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hr ⊢`** changes the
**context and the goal**: membership in a filtered set becomes the condition itself. `at hr ⊢` means "in `hr` and in
the goal". Placeholders: `{α : Type} [Fintype α] (p q : α → Prop) [DecidablePred p] [DecidablePred q] (f : α → α) (r : α)`.

| Before | After |
|---|---|
| `hr : r ∈ ↑{x \| p x} ⊢ f r ∈ ↑{x \| q x}` | `hr : p r ⊢ q (f r)` |

**R28 · `have hi := congrFun hv i`** changes the **context**: equal functions have equal values at `i`. If `v` is
the zero vector, `congrFun hv i` can be used where `u i = 0` is expected. Placeholders:
`(u v : Fin n → K) (i : Fin n)`.

| Before | After |
|---|---|
| `hv : u = v ⊢ G` | `hi : u i = v i ⊢ G` |

**R29 · `intro r _ s _ hrs`** changes the **goal and the context**: take two elements of `S` with the same image.
The two `_` skip the facts `r ∈ S` and `s ∈ S`. Placeholders: `{α β : Type} (f : α → β) (S : Set α)`.

| Before | After |
|---|---|
| `⊢ Set.InjOn f S` | `r : α, s : α, hrs : f r = f s ⊢ r = s` |

**R30 · `simp only [Function.update_self] at hk`** changes the **context**: R9 inside a hypothesis. After R28,
`hk` contains the map applied to a vector, `(fun f => …) f`; `simp only` evaluates that too, and `rw` does not.
For another position, use `simp only [Function.update_of_ne hkj] at hk` (R10). Placeholders:
`(f g : Fin n → Bool) (j k : Fin n) (hkj : ¬k = j)`.

| Before | After |
|---|---|
| `hk : (fun f => Function.update f k !f k) f k = (fun f => Function.update f k !f k) g k ⊢ G` | `hk : (!f k) = !g k ⊢ G` |
| `hk : (fun f => Function.update f j !f j) f k = (fun f => Function.update f j !f j) g k ⊢ G` | `hk : f k = g k ⊢ G` |

**R31 · `have hb := Bool.not_inj hk`** changes the **context**: Booleans with equal negations are equal.
Placeholders: `(a b : Bool)`.

| Before | After |
|---|---|
| `hk : (!a) = !b ⊢ G` | `hb : a = b ⊢ G` |

### Adding up

**R32 · `have hs := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun x => p x`** changes the
**context**: the elements with `p` and the elements without `p` are all the elements. Placeholders:
`{α : Type} [Fintype α] (p : α → Prop) [DecidablePred p]`.

| Before | After |
|---|---|
| `⊢ G` | `hs : {x \| p x}.card + {a \| ¬p a}.card = Finset.univ.card ⊢ G` |

**R33 · `rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]`** changes the **goal**:
there are `2 ^ n` Boolean vectors of length `n`. Add `at hs` to do this in a hypothesis. If the goal already has
`Fintype.card (Fin n → Bool)`, leave out the first lemma. Placeholders: `(P : ℕ → Prop)`.

| Before | After `Finset.card_univ` | After `Fintype.card_fun` | After `Fintype.card_bool` | After `Fintype.card_fin` |
|---|---|---|---|---|
| `⊢ P Finset.univ.card` | `⊢ P (Fintype.card (Fin n → Bool))` | `⊢ P (Fintype.card Bool ^ Fintype.card (Fin n))` | `⊢ P (2 ^ Fintype.card (Fin n))` | `⊢ P (2 ^ n)` |

**R34 · `omega`** **closes** linear equations and inequalities between natural numbers, using the context. It treats
`2 ^ n` and each `.card` as an unknown number, here `t`, `a`, `b`. Placeholders: `(a b t : ℕ)`.

| Before | After |
|---|---|
| `hle : a ≤ b, hs : a + b = t ⊢ 2 * a ≤ t` | no goals |

**W2: at most half of the faces of a die.** The faces are `Fin 6`, that is 0, …, 5, and the claim is that at most
half of them are below 3. The map `k ↦ k + 3` (addition in `Fin 6` is modulo 6) sends a face below 3 to one that
is not. R34 finishes from the two facts:

| Goal | with `hle` from R26, R27, R29 | and `hs` from R32, R33 |
|---|---|---|
| `⊢ 2 * {k \| k < 3}.card ≤ 6` | `hle : {k \| k < 3}.card ≤ {k \| ¬k < 3}.card ⊢ 2 * {k \| k < 3}.card ≤ 6` | `hs : {k \| k < 3}.card + {a \| ¬a < 3}.card = 6 ⊢ 2 * {k \| k < 3}.card ≤ 6` |

---

## Part 5 · `prob_of_card` (milestone 5)

Statement: if `2 * {r | p r}.card ≤ 2 ^ n`, then a uniform `r : Fin n → Bool` satisfies `p` with probability at most
1/2. This is only division, but in `ℝ≥0∞`, where every lemma about `/` asks about 0 and `∞`.

**R35 · `rw [PMF.toOuterMeasure_uniformOfFintype_apply]`** changes the **goal**: a uniform probability is the size
of the event over the number of outcomes. Placeholders: `{α : Type} [Fintype α] [Nonempty α] (p : α → Prop)`.

| Before | After |
|---|---|
| `⊢ P ((PMF.uniformOfFintype α).toOuterMeasure {x \| p x})` | `⊢ P (↑(Fintype.card ↑{x \| p x}) / ↑(Fintype.card α))` |

**R36 · `rw [Fintype.card_subtype]`, then `simp only [Set.mem_setOf_eq]`** change the **goal**: the size of a set,
counted as a type, becomes the size of a filtered finite set, as in `h`. The second tactic only tidies the condition.
Placeholders: `{α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (P : ℕ → Prop)`.

| Before | After `rw` | After `simp only` |
|---|---|---|
| `⊢ P (Fintype.card ↑{x \| p x})` | `⊢ P {x \| x ∈ {x \| p x}}.card` | `⊢ P {x \| p x}.card` |

**R37 · `rw [ENNReal.div_le_iff hb hb']`** changes the **goal**: it multiplies out a denominator on the left. In the
exercise write `rw [ENNReal.div_le_iff (by simp) (by simp)]`: `simp` proves that a power of 2 is neither `0` nor `⊤`.
Placeholders: `(a b c : ENNReal) (hb : b ≠ 0) (hb' : b ≠ ⊤)`.

| Before | After |
|---|---|
| `⊢ a / b ≤ c` | `⊢ a ≤ c * b` |

**R38 · `rw [one_div, ← ENNReal.div_eq_inv_mul]`** changes the **goal**. The lemmas are `1 / c = c⁻¹` and
`b / c = c⁻¹ * b`, the second used right to left. Placeholders: `(b c : ENNReal)`.

| Before | After `one_div` | After `← ENNReal.div_eq_inv_mul` |
|---|---|---|
| `⊢ P (1 / c * b)` | `⊢ P (c⁻¹ * b)` | `⊢ P (b / c)` |

**R39 · `rw [ENNReal.le_div_iff_mul_le hc hc']`** changes the **goal**: it multiplies out a denominator on the right.
Here too `(by simp)` proves both conditions. Placeholders:
`(a b c : ENNReal) (hc : c ≠ 0 ∨ b ≠ 0) (hc' : c ≠ ⊤ ∨ b ≠ ⊤)`.

| Before | After |
|---|---|
| `⊢ a ≤ b / c` | `⊢ a * c ≤ b` |

**R40 · `rw [mul_comm]`** changes the **goal**: the first product it finds is turned around. Placeholders:
`(a b : ENNReal)`.

| Before | After |
|---|---|
| `⊢ P (a * b)` | `⊢ P (b * a)` |

**R41 · `exact_mod_cast h`** **closes** a goal that is `h` up to casts: `h` is about natural numbers, the goal about
their images in `ℝ≥0∞`. Placeholders: `(a m : ℕ)`.

| Before | After |
|---|---|
| `h : 3 * a ≤ m ⊢ 3 * ↑a ≤ ↑m` | no goals |

**W3: a die shows less than 2 with probability at least 1/3.** This is a lower bound: the probability is on the
right of `≤`, so R39 comes before R37 (in milestone 5 it is on the left). R35, R36 and `Fintype.card_fin` give the
first line below; R39, R38, R37 and R40 give the others; R41 finishes with `h : 6 ≤ 3 * {k | k < 2}.card`:

```lean-goal
⊢ 1 / 3 ≤ ↑{x | x < 2}.card / ↑6
⊢ 1 / 3 * ↑6 ≤ ↑{x | x < 2}.card
⊢ ↑6 / 3 ≤ ↑{x | x < 2}.card
⊢ ↑6 ≤ ↑{x | x < 2}.card * 3
⊢ ↑6 ≤ 3 * ↑{x | x < 2}.card
```

---

## Part 6 · `complete`

Statement: if `A * B = C`, then `Accepts A B C r` for every `r`. A true claim is never rejected. In this theorem and
in `sound`, replace `sorry` with `by`, and write the tactics indented below it. Milestone 1, `rw [h]`, then:

**R42 · `rw [sub_self]`, `rw [Matrix.zero_mulVec]`** change the **goal**: `M - M` is the zero matrix, and the zero
matrix sends every vector to the zero vector. Placeholders: `(M : Matrix (Fin n) (Fin n) K) (v : Fin n → K)`.

| Before | After `sub_self` | After `Matrix.zero_mulVec` |
|---|---|---|
| `⊢ P ((M - M) *ᵥ v)` | `⊢ P (0 *ᵥ v)` | `⊢ P 0` |

---

## Part 7 · `sound`

Statement: if `A * B ≠ C`, the probability that the test accepts is at most 1/2. There is nothing new here:
`apply prob_of_card` leaves the hypothesis of milestone 5 as the goal, with `Accepts A B C` for `p`, and that is
milestone 4. Repeating the test with k independent vectors lowers the bound to 1/2^k (compare M290).

---

## Traps

- `rw [h0]` before `rw [Pi.add_apply]` in milestone 3 fails with "Did not find an occurrence of the pattern
  `(D *ᵥ bits r) i`". The goal has `(D *ᵥ bits r + …) i`: evaluate the sum at `i` first (R6).
- `rw [Function.update_self]` in milestone 2 fails while the position is still called `k` and the update is at `j`,
  even with `hk : k = j` in the context. `subst hk` first (R8). After it, `j` is gone and everything says `k`.
- `rw [Function.update_self] at hk` in milestone 4 fails with "Did not find an occurrence of the pattern
  `Function.update ?f ?a ?v ?a`": `hk` still has `(fun r => …) r`. Use `simp only [Function.update_self] at hk` (R30).
- `rw [accepts_iff] at hr` directly after `intro r hr` fails: `hr` is a membership, `r ∈ ↑{r | …}`. R27 first.
- `rw [accepts_iff]` in `sound` fails with "Did not find an occurrence of the pattern `Accepts ?A ?B ?C ?r`", although
  you can see it: `r` is bound by the set `{r | …}`. Go through the milestones instead.
- `omega` before R33 fails and lists `Finset.univ.card` and `2 ^ n` as two unrelated unknowns. Compute the size first.
- `div_le_iff₀`, the lemma for ordered fields, does not work in `ℝ≥0∞`: "Did not find an occurrence of the
  pattern". Use `ENNReal.div_le_iff` (R37). Without its two arguments it still rewrites, but leaves the goals
  `↑(2 ^ n) ≠ 0` and `↑(2 ^ n) ≠ ⊤` for the end.
- `exact_mod_cast h` without R40 fails with "mod_cast has type `2 * {r | p r}.card ≤ 2 ^ n` but is expected to have type
  `{x | p x}.card * 2 ≤ 2 ^ n`". The casts are fine; the factors are in the other order.
- In your own lemmas, say in which field the vector lives: `(bits r : Fin n → K)`. A bare `bits r = bits r` gives
  "typeclass instance problem is stuck, `Field ?m.1`", since `r` does not mention `K`.
- `push_neg` still works, but prints a deprecation warning. Write `push Not` (R22).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a definition | `unfold Accepts` / `unfold bits` | R1 |
| `A *ᵥ (B *ᵥ v)` → `(A * B) *ᵥ v` | `rw [Matrix.mulVec_mulVec]` | R2 |
| distribute `*ᵥ` over `-` / `+` | `rw [Matrix.sub_mulVec]` / `rw [Matrix.mulVec_add]` | R3, R16 |
| `a - b = 0` ↔ `a = b` | `rw [sub_eq_zero]` / `sub_eq_zero.mp h` | R4, R24 |
| equal vectors → equal entries | `funext k` | R5 |
| one entry of an equation of vectors | `congrFun h i` | R28 |
| entry of a sum of vectors | `rw [Pi.add_apply]` | R6 |
| split on `k = j` | `by_cases hk : k = j`, then `subst hk` in the first case | R7, R8 |
| evaluate `Function.update` | `rw [Function.update_self]` / `rw [Function.update_of_ne hk]` | R9, R10 |
| the same in a hypothesis | `simp only [Function.update_self] at hk` | R30 |
| evaluate `Pi.single` | `rw [Pi.single_eq_same]` / `rw [Pi.single_eq_of_ne hk]` | R11, R12 |
| try both values of a bit | `cases r k <;> simp` | R13, R14 |
| drop a zero | `rw [add_zero]` / `rw [zero_add]` | R15, R17 |
| `(M *ᵥ Pi.single j x) i` → `M i j * x` | `rw [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, Matrix.col_apply]` | R18 |
| product ≠ 0 | `apply mul_ne_zero ha` | R19 |
| both branches of an `if` | `split_ifs <;> simp` | R20, R14 |
| assume the negation, push it inwards | `by_contra hc`, `push Not at hc` | R21, R22 |
| all entries equal → equal matrices | `Matrix.ext hc` | R23 |
| name the witnesses of `∃ i j` | `obtain ⟨i, j, hij⟩ := hD` | R25 |
| compare two sizes with a map | `apply Finset.card_le_card_of_injOn f` | R26 |
| membership in a filtered set → condition | `simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]`, with its `at` | R27 |
| start an injectivity proof | `intro r _ s _ hrs` | R29 |
| `(!a) = !b` → `a = b` | `Bool.not_inj hk` | R31 |
| with `p` + without `p` = all | `Finset.card_filter_add_card_filter_not (s := Finset.univ) fun x => p x` | R32 |
| number of Boolean vectors → `2 ^ n` | `rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]` | R33 |
| finish linear arithmetic in `ℕ` | `omega` | R34 |
| uniform probability → size / size | `rw [PMF.toOuterMeasure_uniformOfFintype_apply]` | R35 |
| size of a set → size of a filter | `rw [Fintype.card_subtype]` | R36 |
| clear denominators in `ℝ≥0∞` | `rw [ENNReal.div_le_iff (by simp) (by simp)]` / `rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]` | R37, R39 |
| `1 / c * b` → `b / c` | `rw [one_div, ← ENNReal.div_eq_inv_mul]` | R38 |
| turn a product around | `rw [mul_comm]` | R40 |
| goal is `h` up to casts | `exact_mod_cast h` | R41 |
| `M - M` and the zero matrix | `rw [sub_self]` / `rw [Matrix.zero_mulVec]` | R42 |
| see the state | infoview | |
