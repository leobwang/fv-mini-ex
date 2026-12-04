# E177 · An XOR swizzle is an involution over GF(2): cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033); literal matrices `!![…]` as in E109 help but are not
required. **New here:** `ZMod 2` (the field GF(2), where `+` is XOR), 3×3 matrices over it, the
matrix-times-vector product `*ᵥ` and vector literals `![…]`, `decide` on concrete matrices, and the
characteristic-two cancellation `a + b + b = a`. This is the GPU-kernel topic's model of a swizzle:
an address is a bit vector and an XOR swizzle is a matrix over GF(2) (the Triton linear-layout view).

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[Semiring α]` is a
  requirement on `α` (a *type class*). Each entry says which familiar types meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `ZMod 2` | the integers mod 2, `{0, 1}`: the field GF(2). `+` is XOR, `*` is AND, and `1 + 1 = 0` |
| `Fin 3 → ZMod 2` | a vector of 3 bits; here `v i` is bit `i` of an offset `o` (bit `i` = `o / 2^i % 2`) |
| `Matrix (Fin 3) (Fin 3) (ZMod 2)` | 3×3 matrices over GF(2), rows and columns indexed by `Fin 3 = {0, 1, 2}` |
| `!![a, b, c; d, e, f; p, q, r]` | the matrix with rows `a b c`, `d e f`, `p q r` (`;` separates rows) |
| `![a, b, c]` | the vector with entries `a, b, c` (entry `0` is `a`) |
| `M *ᵥ v` | matrix `M` times column vector `v`: entry `i` is $\sum_j M_{ij} v_j$. Needs `open Matrix` |
| `S *ᵥ S *ᵥ v` | `S *ᵥ (S *ᵥ v)`: `*ᵥ` groups to the right, so Lean drops the parentheses |
| `u ⬝ᵥ v` | the dot product $\sum_i u_i v_i$ (`dotProduct u v`) |
| `1` (a matrix) | the identity matrix |
| `vecHead v`, `vecTail v` | `v 0`, and `v` with entry 0 removed: what `simp` leaves when it is not told to expand sums (W4) |
| `(fun i => i) ⟨0, ⋯⟩` | the index `0`, printed this way after `fin_cases` |

---

## Part 1 · `swizzle_sq`

Statement: `S * S = 1` for `S = !![1, 0, 1; 0, 1, 0; 0, 0, 1]`: the swizzle undoes itself. Every entry is a
concrete element of `ZMod 2`, so Lean can compute the answer.

**R1 · `decide`** **closes** a statement about concrete `ZMod 2` values, matrix equations included. `ZMod 2`
has two elements with decidable equality, and a 3×3 matrix over it is a finite table, so Lean evaluates both
sides (entry `(0, 2)` of `S * S` is `1 * 1 + 0 * 0 + 1 * 1 = 1 + 1 = 0`) and compares. It does not work on a
goal that mentions a variable such as `v : Fin 3 → ZMod 2`, and it does not work over `ℝ` or `ℂ`. The guide's
example is `(1 : ZMod 2) + 1 = 0`; W1 decides `T * T = 1` for the 2-bit swizzle `T = !![1, 1; 0, 1]`.

---

## Part 2 · `swizzle_mulVec`

Statement: `S *ᵥ v = ![v 0 + v 2, v 1, v 2]` for every bit vector `v`: output bit 0 is bit 0 XOR bit 2, and
bits 1 and 2 pass through. This is CuTe's `Swizzle<1,0,2>`, `o ^ ((o & 0b100) >> 2)`, read on bits. One `simp`
does it; R4, R7, R8, R9 are automatic, and R5, R6 must be named.

**R4 · `Matrix.cons_mulVec`, `Matrix.empty_mulVec`** change the **goal**: a literal matrix times a vector
becomes the vector of row-times-`v` dot products. `simp` uses them by itself. Placeholders:
`{α : Type} [NonUnitalNonAssocSemiring α]` (α has `+`, `0` and `*`; `ZMod 2`, `ℤ`, `ℝ` qualify),
`(a b c d e f p q r : α) (v : Fin 3 → α)`.

| Before | After |
|---|---|
| `⊢ P (!![a, b, c; d, e, f; p, q, r] *ᵥ v)` | `⊢ P ![![a, b, c] ⬝ᵥ v, ![d, e, f] ⬝ᵥ v, ![p, q, r] ⬝ᵥ v]` |

**R5 · `simp only [dotProduct]`** changes the **goal**: a dot product becomes a sum,
`u ⬝ᵥ v = ∑ i, u i * v i`. Placeholders: `{α : Type} [NonUnitalNonAssocSemiring α] (u v : Fin 3 → α)`.

| Before | After |
|---|---|
| `⊢ P (u ⬝ᵥ v)` | `⊢ P (∑ i, u i * v i)` |

**R6 · `rw [Fin.sum_univ_three]`** changes the **goal**: a sum over `Fin 3` becomes three terms. The lemma is
`Fin.sum_univ_three : ∑ i, f i = f 0 + f 1 + f 2`. Placeholders: `{β : Type} [AddCommMonoid β] (f : Fin 3 → β)`
(β has a commutative `+` with `0`; every number type qualifies). `simp` expands sums over `Fin 2` by itself,
but not over `Fin 3` (W5), so name it.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i)` | `⊢ P (f 0 + f 1 + f 2)` |

**R7 · entries of literals, by `simp`** changes the **goal**: `!![…] i j` becomes the entry in row `i`, column
`j`, and `![a, b, c] i` becomes entry `i`. `simp` uses `Matrix.of_apply` and `Matrix.cons_val_…`; you never name
them. Placeholders: `{α : Type} (a b c d e f p q r : α)`.

| Before | After |
|---|---|
| `⊢ P (!![a, b, c; d, e, f; p, q, r] 0 2) (![p, q, r] 1)` | `⊢ P c q` |

**R8 · entry arithmetic, by `simp`** changes the **goal**: `one_mul`, `zero_mul`, `add_zero`, … clean the
products of matrix entries with vector entries. Placeholders: `{α : Type} [Semiring α] (a b c : α)`.

| Before | After |
|---|---|
| `⊢ P (1 * a + 0 * b + 1 * c)` | `⊢ P (a + c)` |

**R9 · equation of two vector literals, by `simp`** changes the **goal**: `![a, b, c] = ![x, y, z]` becomes one
equation per entry; entries that already agree disappear, and the goal is closed when all agree. Placeholders:
`{α : Type} (a b c x y z : α)`.

| Before | After |
|---|---|
| `⊢ ![a, b, c] = ![x, y, z]` | `⊢ a = x ∧ b = y ∧ c = z` |

**W2: the 2-bit swizzle `T = !![1, 1; 0, 1]` (bit 0 ^= bit 1), one step at a time.** `simp only [T]`, R4, R5,
`Fin.sum_univ_two` (R6 for two terms), then one `simp` for R7, R8, R9:

```lean-goal
⊢ T *ᵥ v = ![v 0 + v 1, v 1]
⊢ !![1, 1; 0, 1] *ᵥ v = ![v 0 + v 1, v 1]
⊢ ![![1, 1] ⬝ᵥ v, ![0, 1] ⬝ᵥ v] = ![v 0 + v 1, v 1]
⊢ ![∑ i, ![1, 1] i * v i, ∑ i, ![0, 1] i * v i] = ![v 0 + v 1, v 1]
⊢ ![![1, 1] 0 * v 0 + ![1, 1] 1 * v 1, ![0, 1] 0 * v 0 + ![0, 1] 1 * v 1] = ![v 0 + v 1, v 1]
```

**W3.** The same in one call: `simp [T, dotProduct, Fin.sum_univ_two]`.

**W4: without R5, `simp` takes another route and stops.** `simp [T]` turns each dot product into `vecHead`
and `vecTail` terms that it cannot match with `v 0`, `v 1`:

```lean-goal
⊢ vecHead v + vecHead (vecTail v) = v 0 + v 1 ∧ vecHead (vecTail v) = v 1
```

`simp [Matrix.vecHead, Matrix.vecTail]` finishes from there, but naming R5 (and R6) from the start avoids it.

**W5: over `Fin 3`, R5 without R6 stops at the sum.** `simp [dotProduct]` on `![1, 1, 0] ⬝ᵥ v = v 0 + v 1`
leaves

```lean-goal
⊢ ∑ x, ![1, 1, 0] x * v x = v 0 + v 1
```

and `simp [Fin.sum_univ_three]` closes it.

---

## Part 3 · `swizzle_twice`

Statement: `S *ᵥ (S *ᵥ v) = v`: swizzling an offset twice gives it back. Use Part 2 instead of unfolding `S`
again. After two rewrites and R7, the only fact left is `v 0 + v 2 + v 2 = v 0`: XOR with the same bit twice.

**R2 · `ext i`** changes the **goal and the context**: two vectors are equal when every entry is. Use it when
one side (here `v`) is not a literal, so R9 cannot apply. Placeholders: `{α : Type} (u w : Fin 3 → α)`.

| Before | After |
|---|---|
| `⊢ u = w` | `i : Fin 3 ⊢ u i = w i` |

**R3 · `fin_cases i`** changes the **goal list and the context**: `i` leaves the context, and there is one goal
for each value `0, 1, 2`. Placeholders: `(P : Fin 3 → Prop)`. Use `fin_cases i <;> simp [...]` to run `simp` on
all three.

| Before | After |
|---|---|
| `i : Fin 3 ⊢ P i` | `⊢ P ((fun i => i) ⟨0, ⋯⟩)`, `⊢ P ((fun i => i) ⟨1, ⋯⟩)`, `⊢ P ((fun i => i) ⟨2, ⋯⟩)` |

**R10 · `rw [CharTwo.add_cancel_right]`** changes the **goal**. The lemma is
`CharTwo.add_cancel_right : a + b + b = a` in a ring where `1 + 1 = 0`: adding (XORing) the same `b` twice
cancels. Placeholders: `{R : Type} [Semiring R] [CharP R 2] (a b : R)`; `[CharP R 2]` says `R` has
characteristic 2, and `ZMod 2` has that instance. Plain `simp` does not know it, so pass it to `simp`.

| Before | After |
|---|---|
| `⊢ P (a + b + b)` | `⊢ P a` |

**W6: applying `T` twice.** `rw [T_mulVec]` rewrites the outer `T *ᵥ` first (its argument is `T *ᵥ v`), the
second `rw [T_mulVec]` rewrites the inner one, and R7 inside `simp` then evaluates the literal entries:

```lean-goal
⊢ T *ᵥ T *ᵥ v = v
⊢ ![(T *ᵥ v) 0 + (T *ᵥ v) 1, (T *ᵥ v) 1] = v
⊢ ![![v 0 + v 1, v 1] 0 + ![v 0 + v 1, v 1] 1, ![v 0 + v 1, v 1] 1] = v
```

Then R2, R3 and `simp [CharTwo.add_cancel_right]` (R7, R10) close every entry.

---

## Traps

- **`decide` needs concrete values.** On `S *ᵥ v = …` it fails with "Expected type must not contain free
  variables": `v` is unknown, so there is nothing to compute. Use `simp` (Part 2).
- **`simp` does not know `1 + 1 = 0` in `ZMod 2`.** `simp [S]` on `S * S = 1` leaves an entry `1 + 1` in a
  literal; `decide` (R1) is the direct route. In Part 3 the same fact appears as `v 0 + v 2 + v 2`, which needs
  R10.
- **Plain `simp [S]` stops at `vecHead`/`vecTail`** (W4), and `simp [S, dotProduct]` stops at a sum over
  `Fin 3` (W5). Name both R5 and R6.
- **After the rewrites, `simp` alone leaves `![v 0, v 1, v 2] = v`.** The right side is not a literal, so
  compare entry by entry with R2, R3 first.
- `*ᵥ` and `⬝ᵥ` are notations in the `Matrix` namespace: without `open Matrix` they do not parse.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a matrix equation with concrete `ZMod 2` entries | `decide` | R1 |
| `!![…] *ᵥ v` → dot products | automatic in `simp` | R4 |
| dot product → sum → three terms | `simp [dotProduct, Fin.sum_univ_three]` | R5, R6 |
| entries of literals, `1 * a`, `0 * b` | automatic in `simp` | R7, R8 |
| compare two vector literals | automatic in `simp` | R9 |
| all of Part 2 | `simp [S, dotProduct, Fin.sum_univ_three]` | R4–R9 |
| use a proved formula | `rw [swizzle_mulVec]` (once per occurrence) | TACTIC_STATES |
| vector equation, one side not a literal → entries | `ext i; fin_cases i <;> …` | R2, R3 |
| `a + b + b = a` (XOR twice) | `simp [CharTwo.add_cancel_right]` | R10 |
| see the state | infoview | |
