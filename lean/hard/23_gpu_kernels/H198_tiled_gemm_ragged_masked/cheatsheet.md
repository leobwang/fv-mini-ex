# H198 · Tiled GEMM with ragged edges: masked loads and guarded stores: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (E001–E033), E176 (a thread id decodes to block `id / bd` and thread `id % bd`)
and M335: `Matrix`, `Matrix.of`, `ext i j`, `Matrix.mul_apply`, and the topic's model of a kernel as a
function for **one thread** (`kernel …`) plus a **launch** (the matrix `tiledGemm …` whose entry (i, j)
the owning thread stores). **New here:** GEMM (general matrix multiply, C = A·B) with sizes that the
tiles do not divide. Indices are natural numbers instead of `Fin (g * B)`; the grid has `cdiv M BM` blocks
(ceiling division); loads outside the matrix are **masked** to 0 (a dependent `if`); stores are
**guarded** by `row < M && col < N` and go to the row-major **flat address** `col + N * row` of C. The
guard is what makes that address mean entry (row, col): without it an edge thread with `col ≥ N` writes
into the next row. Tools: quotient and remainder facts (`Nat.div_add_mod`, `Nat.div_mod_unique`), sums
over `Finset.range` (induction, `Finset.sum_range_add`, `Finset.sum_subset`, `Fin.sum_univ_eq_sum_range`),
`finProdFinEquiv` as the flat address and its injectivity, and `∃!` ("exactly one"). Shared memory is
abstracted (as in M335): each tile read is the masked global load it copies, and barriers are not
modeled.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`, `have` or `apply`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before
and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `(f : ℕ → ℤ)` is any function, `(s : Finset ℕ)` any finite
  set of naturals, `{l m n : Type} [Fintype m]` any index types with `m` finite (`Fin K` qualifies).
- Bound variables get renamed when a rewrite rebuilds a sum (`∑ i` may come back as `∑ k` or `∑ x`). The
  name does not matter.
- Two goals after one step are written `⊢ G₁` \| `⊢ G₂`, worked on in that order.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `cdiv a b` | ceiling division `(a + b - 1) / b`, the number of width-b tiles needed to cover a |
| `m / n`, `m % n` (on ℕ) | quotient and remainder: `m = n * (m / n) + m % n` with `m % n < n` when `0 < n` |
| `ldA A r c` | the masked load: entry (r, c) of `A` when `r < M ∧ c < K`, else 0 |
| `if h : c then t else e` | a dependent `if`: in `t` the proof `h : c` is available (the mask is true) |
| `A ⟨r, h⟩ ⟨c, h'⟩` | entry (r, c) of `A`, with the natural numbers `r`, `c` packed into `Fin M`, `Fin K` by proofs `h : r < M`, `h' : c < K` |
| `↑i` with `i : Fin M` | the natural number of `i`; `i.2 : ↑i < M` is its bound |
| `∑ x ∈ Finset.range n, f x` | `f 0 + f 1 + … + f (n - 1)`; a loop `for (x = 0; x < n; ++x)` |
| `∑ i, f ↑i` with `i : Fin n` | the same sum, over the index type `Fin n` (as `Matrix.mul_apply` writes it) |
| `x ∉ s`, `s₁ ⊆ s₂` | `x` is not in `s`; every element of `s₁` is in `s₂` |
| `∃! p, Q p` | there is exactly one `p` with `Q p`: some `p` has it, and every `y` that has it equals `p` |
| `(fun p => Q p) (a, b)` | `Q` not yet applied to the pair; `dsimp only` (R23) substitutes it |
| `((bm, bn), ti, tj)` | the nested pair `((bm, bn), (ti, tj))`; Lean drops the right-hand parentheses |
| `y.1.1`, `y.2.2` | components of a nested pair: `((a, b), c, d).1.1 = a`, `.2.2 = d` |
| `kernel A B BM BN BK bm bn ti tj` | the accumulator of thread (ti, tj) in CTA (bm, bn) (row ti + BM·bm, column tj + BN·bn) |
| `Stores M N BM BN bm bn ti tj a` | that thread is in the grid, passes the store guard, and writes flat address `a` of C |
| `finProdFinEquiv (i, j)` | the flat address of entry (i, j) in `Fin (M * N)`; its value `↑(finProdFinEquiv (i, j))` is `↑j + N * ↑i` by definition |
| `⟨r, hr⟩` (a `Fin m`) | the natural number `r` packed into `Fin m` by a proof `hr : r < m` |
| `case succ`, `ih` | the `n + 1` case of an induction, and its induction hypothesis |

---

## Part 1 · `le_mul_cdiv` (milestone)

Statement: for `0 < b`, `a ≤ b * cdiv a b`. The grid's cdiv(a, b) blocks of width b cover at least a
rows (or K columns). Write q for `(a + b - 1) / b`: the division facts say `b * q + r = a + b - 1` with
`r < b`, so `b * q ≥ a`. That is linear arithmetic once the product `b * q` is one unknown.

**R1 · `have h1 := Nat.div_add_mod m n`** changes the **context**: it adds
`h1 : n * (m / n) + m % n = m`. Placeholders: `(m n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P` | `h1 : n * (m / n) + m % n = m ⊢ P` |

**R2 · `Nat.mod_lt m hn`** proves `m % n < n` from `hn : n > 0`. With `have` it changes the **context**.
Placeholders: `(m n : ℕ) (hn : 0 < n)`.

| Before | After `have h2 := Nat.mod_lt m hn` |
|---|---|
| `hn : 0 < n ⊢ P` | `h2 : m % n < n ⊢ P` |

**R3 · `rw [d]`** changes the **goal**: a defined name, applied to all its arguments, becomes its body.
Use it for `cdiv`, `ldA`, `ldB`, `kernel`, `Stores`. A masked load's body is a dependent `if`. In the guide
`ldv v k` is the masked vector load `if h : k < n then v ⟨k, h⟩ else 0`. Placeholders:
`{n : ℕ} (v : Fin n → ℤ) (k : ℕ)`.

| Before | After `rw [ldv]` |
|---|---|
| `⊢ P (ldv v k)` | `⊢ P (if h : k < n then v ⟨k, h⟩ else 0)` |

**R4 · `omega`** closes the **goal** when it follows from the hypotheses by linear arithmetic over ℕ or ℤ.
A product of two variables such as `n * (m / n)` is not linear, so `omega` treats it as one unknown. It
can use it only when the same term, in the same order, is in a hypothesis. That is why R1 comes first.

| Before | After |
|---|---|
| `h1 : n * (m / n) + m % n = m ⊢ n * (m / n) ≤ m` | no goals |

**W1 · a rounded-down thread id loses less than one block.** R1 and R2 for `m` and `n`, then R4:

```lean-goal
⊢ m < n * (m / n) + n
```

In Part 1 the number is `a + b - 1`, and the goal mentions `cdiv a b`. Unfold it with R3 first: `omega`
does not unfold definitions, so `b * cdiv a b` and `b * ((a + b - 1) / b)` are two unrelated unknowns to it.

---

## Part 2 · `div_lt_cdiv` (milestone)

Statement: for `0 < b` and `i < a`, `i / b < cdiv a b`. The CTA index of an in-bounds row is inside the
grid. Turn the division into a multiplication, then use Part 1.

**R5 · `Nat.div_lt_iff_lt_mul`** is the lemma `0 < k → (x / k < y ↔ x < y * k)`. `rw` with it changes the
**goal**. Placeholders: `(x y k : ℕ) (hk : 0 < k)`.

| Before | After `rw [Nat.div_lt_iff_lt_mul hk]` |
|---|---|
| `hk : 0 < k ⊢ x / k < y` | `⊢ x < y * k` |

The result has the product as `cdiv a b * b`, while Part 1 gives `b * cdiv a b`. For `omega` these are
two different unknowns (R4), so swap the factors with `rw [Nat.mul_comm]` before `omega`.

---

## Part 3 · `tile_sum` (milestone)

Statement: `∑ t ∈ range g, ∑ kk ∈ range B, f (kk + B * t) = ∑ k ∈ range (B * g), f k`. The kernel's two
loops (tile `t`, offset `kk` inside it, element `kk + B * t`) visit 0, …, B·g − 1 once each, in order.
Prove it by induction on the number of tiles g: the last tile is the block `B * g, …, B * g + B - 1` of
the flat sum.

**R6 · `induction n with | zero => … | succ n ih => …`** changes the **goal list**: one goal for `0`, one
for `n + 1` with the **induction hypothesis** `ih` for `n`. In the guide the `zero` case is closed at once
and `?_` leaves the `succ` case open. Placeholders: `(P : ℕ → Prop) (n : ℕ)`.

| Before | After (the `succ` case) |
|---|---|
| `⊢ P n` | `ih : P n ⊢ P (n + 1)` |

**R7 · `Finset.sum_range_succ`** is `∑ x ∈ range (n + 1), f x = ∑ x ∈ range n, f x + f n`: it peels off
the last term. Placeholders: `(f : ℕ → ℤ) (n : ℕ)`. In Part 3 the goal has two sums, and `rw` rewrites
the LEFT one: its bound `g + 1` has the form `_ + 1`, while the right sum's bound `B * (g + 1)` does not
(its outermost operation is `*`).

| Before | After `rw [Finset.sum_range_succ]` |
|---|---|
| `⊢ P (∑ x ∈ Finset.range (n + 1), f x)` | `⊢ P (∑ x ∈ Finset.range n, f x + f n)` |

**R8 · `Nat.mul_succ`** is `n * succ m = n * m + n`; it also matches `b * (n + 1)`. Placeholders:
`(b n : ℕ)`.

| Before | After `rw [Nat.mul_succ]` |
|---|---|
| `⊢ P (b * (n + 1))` | `⊢ P (b * n + b)` |

**R9 · `Finset.sum_range_add`** is
`∑ x ∈ range (n + m), f x = ∑ x ∈ range n, f x + ∑ x ∈ range m, f (n + x)`: it splits a sum after its first
n terms. In Part 3, after R7, `rw [ih]` and R8, only the right sum `range (B * g + B)` has a bound of the
form `_ + _`, so that is the one it splits. Placeholders: `(f : ℕ → ℤ) (n m : ℕ)`.

| Before | After `rw [Finset.sum_range_add]` |
|---|---|
| `⊢ P (∑ x ∈ Finset.range (n + m), f x)` | `⊢ P (∑ x ∈ Finset.range n, f x + ∑ x ∈ Finset.range m, f (n + x))` |

**R10 · `simp only [Nat.add_comm c]`** changes the **goal**: `c + x` becomes `x + c`, also under `∑ x`.
`rw [Nat.add_comm c]` cannot do this, because `c + x` mentions the bound variable `x`. Placeholders:
`(f : ℕ → ℤ) (c m : ℕ)`. In Part 3 the last tile reads `f (kk + B * g)` and R9's split reads
`f (B * g + x)`: use `c := B * g`; the two sides are then the same and the step closes the goal.

| Before | After |
|---|---|
| `⊢ P (∑ x ∈ Finset.range m, f (c + x))` | `⊢ P (∑ x ∈ Finset.range m, f (x + c))` |

**W2 · a vector summed in tiles of width 2 is the flat sum.** R6; in the `succ` case R7 on the left, `rw
[ih]`, R8, then R7 twice more on the right (`2 * g + 2` is `(2 * g + 1) + 1`), and `add_assoc` closes it.
The states at the start and after the first line of the `succ` case:

```lean-goal
⊢ ∑ t ∈ Finset.range g, (f (2 * t) + f (2 * t + 1)) = ∑ k ∈ Finset.range (2 * g), f k
⊢ ∑ t ∈ Finset.range (g + 1), (f (2 * t) + f (2 * t + 1)) = ∑ k ∈ Finset.range (2 * (g + 1)), f k
⊢ ∑ k ∈ Finset.range (2 * g), f k + (f (2 * g) + f (2 * g + 1)) = ∑ k ∈ Finset.range (2 * g + 2), f k
```

---

## Part 4 · `pad_sum` (milestone)

Statement: if `K ≤ L` and `f k = 0` for every `k ≥ K`, then `∑ k ∈ range L, f k = ∑ k ∈ range K, f k`.
The kernel runs `BK * cdiv K BK ≥ K` steps along K; the masked loads make the extra steps add 0.

**R11 · `symm`** changes the **goal**: it swaps the two sides of an equation. Placeholders: `(a b : ℤ)`.

| Before | After |
|---|---|
| `⊢ a = b` | `⊢ b = a` |

**R12 · `apply Finset.sum_subset`** changes the **goal list**. The lemma is
`s₁ ⊆ s₂ → (∀ x ∈ s₂, x ∉ s₁ → f x = 0) → ∑ x ∈ s₁, f x = ∑ x ∈ s₂, f x`: the smaller set must be on the
LEFT (hence R11). Placeholders: `(s₁ s₂ : Finset ℕ) (f : ℕ → ℤ)`.

| Before | After |
|---|---|
| `⊢ ∑ x ∈ s₁, f x = ∑ x ∈ s₂, f x` | `⊢ s₁ ⊆ s₂` \| `⊢ ∀ x ∈ s₂, x ∉ s₁ → f x = 0` |

**R13 · `Finset.range_subset_range`** is `range n ⊆ range m ↔ n ≤ m`. With `rw` it changes the **goal**;
as a term, `Finset.range_subset_range.mpr h` proves the subset from `h : n ≤ m`. Placeholders: `(n m : ℕ)`.

| Before | After `rw [Finset.range_subset_range]` |
|---|---|
| `h : n ≤ m ⊢ Finset.range n ⊆ Finset.range m` | `⊢ n ≤ m` |

**R14 · `simp only [Finset.mem_range, not_lt] at hk`** changes the **context**: `k ∉ range n` (not
`k < n`) becomes `n ≤ k`. `simpa using hk` simplifies `hk` the same way and closes the goal with it.
Placeholders: `(k n : ℕ)`. In Part 4, `intro k _ hk` on the second goal of R12 gives `hk : k ∉ range K`.

| Before | After |
|---|---|
| `hk : k ∉ Finset.range n ⊢ n ≤ k` | `hk : n ≤ k ⊢ n ≤ k` |

---

## Part 5 · `masked_dot` (milestone)

Statement: for `i : Fin M`, `j : Fin N`, `∑ k ∈ range K, ldA A i k * ldB B k j = (A * B) i j`. Inside the
matrix, the masked loads are the entries. Make both sides sums over `Fin K`, then compare them term by
term; every mask is true there.

**R15 · `Matrix.mul_apply`** is `(A * B) i k = ∑ j, A i j * B j k` (M335). In Part 5 it is optional: it
only makes the right side readable, since R17's `apply Finset.sum_congr rfl` unfolds `(A * B) i j` to
that sum by itself. Placeholders:
`{l m n : Type} [Fintype m] (A : Matrix l m ℤ) (B : Matrix m n ℤ) (i : l) (k : n)`.

| Before | After `rw [Matrix.mul_apply]` |
|---|---|
| `⊢ P ((A * B) i k)` | `⊢ P (∑ j, A i j * B j k)` |

**R16 · `Fin.sum_univ_eq_sum_range`** is `∑ i : Fin n, f ↑i = ∑ i ∈ range n, f i`. Right to left
(`rw [← …]`) it turns a `range` sum into a sum over `Fin n`. In Part 5 only the left side is a `range` sum,
so that is the one rewritten. Placeholders: `(f : ℕ → ℤ) (n : ℕ)`.

| Before | After `rw [← Fin.sum_univ_eq_sum_range]` |
|---|---|
| `⊢ P (∑ i ∈ Finset.range n, f i)` | `⊢ P (∑ i, f ↑i)` |

**R17 · `apply Finset.sum_congr rfl`** changes the **goal**: two sums over the same set are equal if their
terms are. Then `intro x hx` names the index and its membership. Placeholders:
`(s : Finset ℕ) (f g : ℕ → ℤ)`.

| Before | After `apply Finset.sum_congr rfl` | After `intro x hx` |
|---|---|---|
| `⊢ ∑ x ∈ s, f x = ∑ x ∈ s, g x` | `⊢ ∀ x ∈ s, f x = g x` | `x : ℕ, hx : x ∈ s ⊢ f x = g x` |

**R18 · `rw [dif_pos hc]`** changes the **goal**: a dependent `if` whose condition holds becomes its first
branch, with `hc` in place of `h`. In Part 5 the conditions are pairs: `dif_pos ⟨i.2, k.2⟩` for
`↑i < M ∧ ↑k < K`. Placeholders: `{n : ℕ} (v : Fin n → ℤ) (k : ℕ) (hk : k < n)`.

| Before | After `rw [dif_pos hk]` |
|---|---|
| `hk : k < n ⊢ P (if h : k < n then v ⟨k, h⟩ else 0)` | `⊢ P (v ⟨k, hk⟩)` |

**W3 · a masked vector load summed over `range n` is the plain sum.** R16, R17, then R3 and R18 close it
(`v ⟨↑k, _⟩` is `v k`, so `rw` finishes with `rfl`):

```lean-goal
⊢ ∑ k ∈ Finset.range n, ldv v k = ∑ k, v k
⊢ ∑ i, ldv v ↑i = ∑ k, v k
⊢ ∀ x ∈ Finset.univ, ldv v ↑x = v x
⊢ ldv v ↑k = v k
```

---

## Part 6 · `store_in_bounds`

Statement: if a thread stores address `a`, then `a < M * N`: no guarded store leaves C. The guard gives
`row < M` and `col < N`, so (row, col) is a point of `Fin M × Fin N`, and `a = col + N * row` is the value of
its flat address, an element of `Fin (M * N)`. This is where the **row** guard is used: without it, a
thread of the last CTA row with `row ≥ M` would write past the end of C.

**R19 · `obtain ⟨⟨-, h2⟩, -, h4⟩ := h`** changes the **context**: it splits `h` along its `∧`s, following
their nesting; `-` drops a part. `Stores` has the nesting `(4 bounds) ∧ (guard) ∧ address`, so
`⟨-, ⟨hr, hc⟩, he⟩` keeps the guard and the address equation, and `⟨⟨-, -, hti, htj⟩, ⟨-, hc⟩, he⟩` keeps
the thread bounds, the column guard and the address. Placeholders: `(A B C D : Prop)`.

| Before | After |
|---|---|
| `h : (A ∧ B) ∧ C ∧ D ⊢ B ∧ D` | `h2 : B, h4 : D ⊢ B ∧ D` |

After R19, `rw [← he]` turns the goal's `a` into `tj + BN * bn + N * (ti + BM * bm)` (TACTIC_STATES).

**R20 · `(finProdFinEquiv (x, y)).isLt`** closes the **goal** `c + n * r < m * n`. `finProdFinEquiv` is
Mathlib's bijection `Fin m × Fin n ≃ Fin (m * n)`; it sends `(x, y)` to the address with value
`↑y + n * ↑x` ("offset + width * block", the topic's encoding) **by definition**, so Lean accepts that sum
wherever the value is expected. `.isLt : ↑u < m * n` is the bound every element `u` of `Fin (m * n)`
carries. Pack the naturals first: `⟨r, hr⟩ : Fin m` needs `hr : r < m`. Placeholders:
`(m n r c : ℕ) (hr : r < m) (hc : c < n)`.

| Before | After `exact (finProdFinEquiv (⟨r, hr⟩, ⟨c, hc⟩)).isLt` |
|---|---|
| `hr : r < m, hc : c < n ⊢ c + n * r < m * n` | no goals |

---

## Part 7 · `stored_once`

Statement: for `a < M * N`, exactly one 4-tuple ((bm, bn), (ti, tj)) has `Stores … bm bn ti tj a`.
Decode twice. The address gives row `a / N` and column `a % N`; the row gives CTA `a / N / BM` and thread
`a / N % BM`, the column CTA `a % N / BN` and thread `a % N % BN`. Existence: that tuple stores `a`.
Uniqueness: a storing thread has `col + N * row = a` with `col < N` (the **column** guard), so its row and
column are `a / N` and `a % N`; then `ti + BM * bm = row` with `ti < BM` fixes `bm` and `ti`.

**R21 · `Nat.pos_of_lt_mul_left`** is `a < b * c → 0 < c`. With `have` it changes the **context**. In
Part 7, `Nat.pos_of_lt_mul_left ha : 0 < N` from `ha : a < M * N`; both decodes by N need it.
Placeholders: `(a b c : ℕ) (h : a < b * c)`.

| Before | After `have hc := Nat.pos_of_lt_mul_left h` |
|---|---|
| `h : a < b * c ⊢ P` | `hc : 0 < c ⊢ P` |

**R22 · `refine ⟨w, ?_, ?_⟩` on `∃! x, Q x`** changes the **goal list**. `∃! x, Q x` means
`∃ x, Q x ∧ ∀ y, Q y → y = x`; giving the witness `w` leaves "w has the property" and "anything with the
property is w". Both show the property as a `fun` applied to its argument. Placeholders (guide): the warp
decode `Q p := p.2 < 32 ∧ p.2 + 32 * p.1 = n`, witness `(n / 32, n % 32)` (warp, lane).

| Before | After |
|---|---|
| `⊢ ∃! p, p.2 < 32 ∧ p.2 + 32 * p.1 = n` | `⊢ (fun p => p.2 < 32 ∧ p.2 + 32 * p.1 = n) (n / 32, n % 32)` \| `⊢ ∀ (y : ℕ × ℕ), (fun p => p.2 < 32 ∧ p.2 + 32 * p.1 = n) y → y = (n / 32, n % 32)` |

**R23 · `dsimp only`** changes the **goal**: it applies the `fun` to its argument and reduces the pair
projections (`(a, b).2` → `b`). `dsimp only at h` does the same to `h`. Needed before `rw [Stores]`:
`rw` does not find `Stores` inside the unapplied `fun`. Placeholders: `(a b n : ℕ)`.

| Before | After |
|---|---|
| `⊢ (fun p => p.2 < 32 ∧ p.2 + 32 * p.1 = n) (a, b)` | `⊢ b < 32 ∧ b + 32 * a = n` |

**R24 · `Nat.mod_add_div`** is `m % k + k * (m / k) = m`: decoding then re-encoding an index gives it back.
One `rw` rewrites every occurrence of the one instance it found. After `rw [Stores]` in Part 7 there are
three instances: the row `a / N % BM + BM * (a / N / BM)` (in the guard and in the address), the column
`a % N % BN + BN * (a % N / BN)`, and, only once both are rewritten, the address
`a % N + N * (a / N)`. So write it three times; the first two hit the row and the column (in whichever
order `rw` finds them), the third the address. In Part 9 there is no outer decode: twice. Placeholders:
`(m k : ℕ)`.

| Before | After `rw [Nat.mod_add_div]` |
|---|---|
| `⊢ P (m % k + k * (m / k))` | `⊢ P m` |

For the existence goal, a nested `∧` is proved by a nested anonymous constructor,
`⟨⟨grid bounds⟩, ⟨guard⟩, rfl⟩`: the four grid bounds come from Part 2 and R2, the guard from
`a / N < M` (R5 read backwards: `(Nat.div_lt_iff_lt_mul hN).mpr ha`) and `a % N < N` (R2).

**R25 · `rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h`** changes the **context**: it introduces the nested pair as its four
components and the hypothesis about it. The hypothesis keeps the projections `((a, b), c, d).1.1` (that
is `a`); R23 `at h` would reduce them, and `obtain` (R19) sees through them anyway. Placeholders:
`(Q : ℕ → ℕ → ℕ → ℕ → Prop) (R : (ℕ × ℕ) × (ℕ × ℕ) → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ (y : (ℕ × ℕ) × ℕ × ℕ), Q y.1.1 y.1.2 y.2.1 y.2.2 → R y` | `a b c d : ℕ, h : Q ((a, b), c, d).1.1 ((a, b), c, d).1.2 ((a, b), c, d).2.1 ((a, b), c, d).2.2 ⊢ R ((a, b), c, d)` |

**R26 · `Nat.div_mod_unique`** is `0 < b → (a / b = d ∧ a % b = c ↔ c + b * d = a ∧ c < b)`. Its right side
is the topic's encoding "offset + width * block", so `.mpr ⟨he, hc⟩` applies directly to the address
equation `tj + BN * bn + N * (ti + BM * bm) = a` with the column guard `hc`, giving `a / N = ti + BM * bm`
and `a % N = tj + BN * bn`. For the second decode the equation must have the decoded number on the
right, so feed it `h1.symm : ti + BM * bm = a / N` (with `hti`): out come `a / N / BM = bm` and
`a / N % BM = ti`. Placeholders: `(a b c d : ℕ) (hb : 0 < b)`.

| Before | After `obtain ⟨h1, h2⟩ := (Nat.div_mod_unique hb).mpr ⟨he, hc⟩` |
|---|---|
| `he : c + b * d = a, hc : c < b ⊢ P` | `h1 : a / b = d, h2 : a % b = c ⊢ P` |

Then `rw [h3, h4, h5, h6]` replaces the witness's `a / N / BM`, `a / N % BM`, … by `bm`, `ti`, …; the two
tuples are then the same and the rewrite closes the goal.

**W4 · each thread id has exactly one (warp, lane) with 32 lanes.** R22; existence with R23, R24, R2;
uniqueness with R25, R23 `at h`, R19, R26 and `rw [h1, h2]`. One decode instead of Part 7's two. The
states at the top level:

```lean-goal
⊢ ∃! p, p.2 < 32 ∧ p.2 + 32 * p.1 = n
⊢ (fun p => p.2 < 32 ∧ p.2 + 32 * p.1 = n) (n / 32, n % 32)
⊢ ∀ (y : ℕ × ℕ), (fun p => p.2 < 32 ∧ p.2 + 32 * p.1 = n) y → y = (n / 32, n % 32)
```

---

## Part 8 · `kernel_eq_mul_entry`

Statement: if thread (ti, tj) of CTA (bm, bn) stores the address `finProdFinEquiv (i, j)` of entry (i, j),
its accumulator is `(A * B) i j`. First pin the thread down: R19 keeps the guard `hr`, `hc` and
`he : tj + BN * bn + N * (ti + BM * bm) = ↑(finProdFinEquiv (i, j))`. With the guard, (row, col) is a
point of `Fin M × Fin N` with the same address as (i, j), and `finProdFinEquiv` is injective (R27, R28),
so row = ↑i and col = ↑j. Without the column guard this fails: in a 2 × 3 matrix C with BM = 1, BN = 2,
thread (0, 1) of CTA (0, 1) has row 0, column 3, address 3, which is entry (1, 0); its masked loads of B
are all 0. After `rw [kernel, hrow, hcol]` (the row `ti + BM * bm` has no bound variable, so `rw` reaches
it inside the sums), the left side is the double tile loop. Milestone 3 merges it into one sum over
`range (BK * cdiv K BK)`, milestone 4 cuts it to `range K`, milestone 5 finishes.

**R27 · `finProdFinEquiv.injective (Fin.ext he)`** changes the **context** (with `have`): equal addresses
give equal pairs. An `Equiv` `e` is injective, `e.injective : e x = e y → x = y`. `Fin.ext` turns an
equation of values `↑u = ↑v` into `u = v` in `Fin (m * n)`. Since the value of
`finProdFinEquiv (⟨r, hr⟩, ⟨c, hc⟩)` is `c + n * r` by definition (R20), `he` may be stated with that sum.
Write the left pair with its type in the `have`: `injective` cannot guess it from the sum `c + n * r`.
Placeholders: `{m n : ℕ} (r c : ℕ) (hr : r < m) (hc : c < n) (y : Fin m × Fin n)`.

| Before | After `have key : ((⟨r, hr⟩, ⟨c, hc⟩) : Fin m × Fin n) = y := finProdFinEquiv.injective (Fin.ext he)` |
|---|---|
| `he : c + n * r = ↑(finProdFinEquiv y) ⊢ P` | `key : (⟨r, hr⟩, ⟨c, hc⟩) = y ⊢ P` |

**R28 · `simp only [Prod.mk.injEq, Fin.ext_iff] at key`** changes the **context**: `Prod.mk.injEq` says
`(a, b) = (c, d)` is `a = c ∧ b = d`, and `Fin.ext_iff` says `x = y` in `Fin n` is `↑x = ↑y`; `simp`
shows the value of `⟨r, hr⟩` as `r`. Then R19 (`obtain ⟨hrow, hcol⟩ := key`) splits the `∧`. In Part 8
`y` is `(i, j)`, so the result is `ti + BM * bm = ↑i ∧ tj + BN * bn = ↑j`. Placeholders:
`{m n : ℕ} (r c : ℕ) (hr : r < m) (hc : c < n) (x : Fin m) (y : Fin n)`.

| Before | After |
|---|---|
| `key : (⟨r, hr⟩, ⟨c, hc⟩) = (x, y) ⊢ r = ↑x ∧ c = ↑y` | `key : r = ↑x ∧ c = ↑y ⊢ r = ↑x ∧ c = ↑y` |

**W5 · two (warp, lane) slots with the same flat thread id are the same slot.** With 4 warps of 32 lanes,
R27 with `y := (⟨w', hw'⟩, ⟨l', hl'⟩)`, then R28; `key` is then the goal:

```lean-goal
⊢ w = w' ∧ l = l'
```

**R29 · `rw [lemma (fun i => …)]`** changes the **goal** when the lemma's side applies its function `f` to
a compound argument. `Finset.sum_range_succ'` is
`∑ i ∈ range (n + 1), f i = ∑ i ∈ range n, f (i + 1) + f 0`. Right to left, the pattern `?f (i + 1)` does
not determine `?f`, and `rw [← Finset.sum_range_succ']` fails with "did not find an occurrence of the
pattern". Passing `f` makes the pattern concrete. Placeholders: `(g : ℕ → ℤ) (n : ℕ)`. Milestone 3 reads
`f (kk + B * t)`, so give it `f := fun k => ldA A i k * ldB B k j`.

| Before | After `rw [← Finset.sum_range_succ' (fun i => g i * 2)]` |
|---|---|
| `⊢ P (∑ i ∈ Finset.range n, g (i + 1) * 2 + g 0 * 2)` | `⊢ P (∑ k ∈ Finset.range (n + 1), g k * 2)` |

**R30 · `rw [lemma h₁]` with a hypothesis left out** changes the **goal list**: `rw` rewrites and adds each
hypothesis you did not give as a new goal AFTER the main one. In the guide, `Finset.sum_subset h1` still
needs the "extra terms are 0" proof. In Part 8, `rw [pad_sum _ (le_mul_cdiv hBK), masked_dot]` closes the
main goal and leaves `∀ k, K ≤ k → ldA A ↑i k * ldB B k ↑j = 0`. Placeholders:
`(s₁ s₂ : Finset ℕ) (f : ℕ → ℤ) (h1 : s₁ ⊆ s₂)`.

| Before | After `rw [Finset.sum_subset h1]` |
|---|---|
| `⊢ P (∑ x ∈ s₁, f x)` | `⊢ P (∑ x ∈ s₂, f x)` \| `⊢ ∀ x ∈ s₂, x ∉ s₁ → f x = 0` |

**R31 · `rw [dif_neg hc]`** changes the **goal**: a dependent `if` whose condition fails becomes its `else`
branch. The proof of `¬c` can be `(by omega)` when `c` is linear arithmetic: in Part 8 it is
`¬(↑i < M ∧ k < K)` from `hk : K ≤ k`. Then `zero_mul` (`0 * a = 0`) closes the tail goal. Placeholders:
`{n : ℕ} (v : Fin n → ℤ) (k : ℕ) (hk : n ≤ k)`.

| Before | After `rw [dif_neg (by omega)]` |
|---|---|
| `hk : n ≤ k ⊢ P (if h : k < n then v ⟨k, h⟩ else 0)` | `⊢ P 0` |

---

## Part 9 · `tiledGemm_eq_mul`

Statement: the launch `tiledGemm A B BM BN BK = A * B`. After `ext i j`, entry (i, j) of the launch is the
accumulator of the decoded thread; Part 8 gives the result once that thread is shown to store the
address of (i, j). That is the existence half of Part 7 with `i.2 : ↑i < M` and `j.2 : ↑j < N` in
place of the address decode, and the address equation `↑j + N * ↑i = ↑(finProdFinEquiv (i, j))` holds
by `rfl` (R20: the value is that sum by definition).

**R32 · `apply hqr`** changes the **goal**: when the goal is the conclusion `R` of `hqr : Q → R`, it becomes
the hypothesis `Q`. `apply kernel_eq_mul_entry A B hBK i j` matches its conclusion against the launch
entry up to unfolding, so `tiledGemm` and `Matrix.of` need no `rw` first, and the goal left is
`Stores M N BM BN (↑i / BM) (↑j / BN) (↑i % BM) (↑j % BN) ↑(finProdFinEquiv (i, j))`. Placeholders:
`(Q R : Prop)`.

| Before | After |
|---|---|
| `⊢ R` | `⊢ Q` |

---

## Traps

- The four spec theorems end in `:=` (the milestones end in `:= by`). Replace each `sorry` after
  `-- END SPEC` with `by` and indented tactics; without `by`, Lean reads the first tactic as a term:
  `obtain ⟨-, ⟨hr, hc⟩, he⟩ := h` fails with "unexpected token ','; expected term", and `ext i j` with
  "Unknown identifier `ext`".
- None of `simp`, `simp_all`, `aesop`, `grind`, `norm_num`, `decide`, `omega`, `linarith`, `nlinarith`,
  `positivity`, `fun_prop`, `exact?` and `try?` proves any of the four theorems. Neither do `simp_all`,
  `aesop` and `grind` given `Stores`, `cdiv`, `kernel`, `ldA`, `ldB`, `tiledGemm` and `Matrix.mul_apply`
  (and `Nat.div_mod_unique` for `grind`), nor `unfold Stores cdiv at *; grind`. The sum moves and the
  decodes are yours. (`unfold Stores cdiv at *; nlinarith` does prove `store_in_bounds`, the short one.)
- Every part of the guard is needed. Drop the column guard and two threads store address 3 of a 2 × 3
  matrix C (BM = 1, BN = 2): thread (0, 1) of CTA (0, 1) (row 0, column 3) and thread (0, 0) of CTA (1, 0)
  (row 1, column 0). `stored_once` and `kernel_eq_mul_entry` are then false. Drop the row guard and
  `store_in_bounds` is false (M = N = 1, BM = 2: thread (1, 0) writes address 1).
- `omega` does not unfold `cdiv`: without `rw [cdiv]` it cannot connect `b * cdiv a b` to the quotient in
  `Nat.div_add_mod`. It also treats `cdiv a b * b` and `b * cdiv a b` as unrelated: swap with
  `Nat.mul_comm` first (Part 2). Without R1 or without R2, Part 1's `omega` fails too.
- `rw [tile_sum]` without its `f` fails with "did not find an occurrence of the pattern": the pattern
  `?f (kk + ?B * t)` does not determine `?f` (R29).
- In Part 3, `rw [Nat.add_comm (B * g)]` fails (the term is under `∑`); use `simp only` (R10). Without
  `Nat.mul_succ`, `Finset.sum_range_add` finds no `range (_ + _)` to split.
- `Finset.sum_subset` puts the SMALLER set on the left. Without `symm`, `apply Finset.sum_subset` in Part 4
  still succeeds, but with the sets swapped: the goals become `range L ⊆ range K` and "terms in range K
  but not in range L are 0", and `hKL : K ≤ L` no longer fits.
- `rw [Stores]` right after `refine ⟨…, ?_, ?_⟩` fails with "Failed to rewrite using equation theorems for
  `Stores`": the goal is `(fun p => Stores …) (…)`. Use `dsimp only` first (R23). With too few
  `Nat.mod_add_div` (R24), the guard and `rfl` do not fit: the goal still says
  `a / N % BM + BM * (a / N / BM) < M`, or `a % N + N * (a / N) = a`.
- `have key := finProdFinEquiv.injective (Fin.ext he)`, without the type of the left pair, fails with
  "Application type mismatch": `he` is expected to have type `↑(finProdFinEquiv ?m) = ↑(finProdFinEquiv ?m')`,
  and Lean cannot read the pair back from the sum `col + N * row`. State it,
  `have key : ((⟨_, hr⟩, ⟨_, hc⟩) : Fin M × Fin N) = (i, j) := …` (R27). Without `Fin.ext_iff` in R28,
  `key` keeps `⟨ti + BM * bm, hr⟩ = i`, and `rw [hrow]` finds no `⟨ti + BM * bm, hr⟩` in the goal.
- In Part 5, `apply Finset.sum_congr rfl` fails until both sides are sums over the same set: rewrite the
  left `range K` sum into a `Fin K` sum first (R16). R15 before it is optional.
- `ti + BM * bm = i` and `col + N * row = a` are the order that `Nat.div_mod_unique`, `Nat.mod_add_div`
  and `finProdFinEquiv` use (offset + width · block), so all three apply to `Stores` as it stands. The
  CUDA comments write `bm*BM + ti` and `row*N + col`; the defs use the other order.
- The masks matter: without them (`ldA A r c := A ⟨r, _⟩ ⟨c, _⟩` with no bound), edge threads would read
  outside A, and the last K-tile would add terms past K. With BK = 0 the K loop is empty, hence `0 < BK`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| quotient/remainder fact in context | `have h1 := Nat.div_add_mod m n` | R1 |
| remainder bound | `Nat.mod_lt m hn` (`hn : 0 < n`) | R2 |
| unfold `cdiv`, `ldA`, `kernel`, `Stores` | `rw [d]` | R3 |
| linear arithmetic, products as atoms | `omega` | R4, W1 |
| `x / k < y` → `x < y * k` | `rw [Nat.div_lt_iff_lt_mul hk]` | R5 |
| induction on ℕ | `induction n with \| zero => … \| succ n ih => …` | R6, W2 |
| peel the last term | `rw [Finset.sum_range_succ]` | R7 |
| `b * (n + 1)` → `b * n + b` | `rw [Nat.mul_succ]` | R8 |
| split `range (n + m)` | `rw [Finset.sum_range_add]` | R9 |
| commute under `∑` | `simp only [Nat.add_comm c]` | R10 |
| swap an equation | `symm` | R11 |
| sum over a bigger set with zero extras | `apply Finset.sum_subset` | R12 |
| `range n ⊆ range m` | `Finset.range_subset_range.mpr h` | R13 |
| `k ∉ range n` → `n ≤ k` | `simpa using hk` | R14 |
| entry of a product → sum (optional) | `rw [Matrix.mul_apply]` | R15 |
| `range n` sum → `Fin n` sum | `rw [← Fin.sum_univ_eq_sum_range]` | R16, W3 |
| compare sums termwise | `apply Finset.sum_congr rfl; intro x hx` | R17 |
| mask true / false | `rw [dif_pos hc]` / `rw [dif_neg (by omega)]` | R18, R31 |
| split `∧`s, drop parts | `obtain ⟨⟨-, h2⟩, -, h4⟩ := h` | R19 |
| in-range (row, col) → address `< m * n` | `(finProdFinEquiv (⟨r, hr⟩, ⟨c, hc⟩)).isLt` | R20 |
| `a < b * c` → `0 < c` | `Nat.pos_of_lt_mul_left h` | R21 |
| prove `∃!` | `refine ⟨w, ?_, ?_⟩` | R22, W4 |
| apply a `fun` to its argument | `dsimp only` (`at h`) | R23 |
| `m % k + k * (m / k)` → `m` | `rw [Nat.mod_add_div]` (once per instance) | R24 |
| introduce a nested pair | `rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h` | R25 |
| decode is unique | `(Nat.div_mod_unique hb).mpr ⟨he, hc⟩` | R26 |
| equal addresses → equal pairs | `finProdFinEquiv.injective (Fin.ext he)` | R27, W5 |
| pair equation → value equations | `simp only [Prod.mk.injEq, Fin.ext_iff] at key` | R28, W5 |
| rewrite with a lemma about `f (…)` | `rw [lemma (fun i => …)]` | R29 |
| `rw` with a missing hypothesis | it becomes the next goal | R30 |
| goal = conclusion of a lemma | `apply lemma` | R32 |
| matrix equation → entry (i, j) | `ext i j` | TACTIC_STATES |
| see the state | infoview | |
