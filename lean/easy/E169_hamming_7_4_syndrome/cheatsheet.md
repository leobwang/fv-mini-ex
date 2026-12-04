# E169 · Hamming(7,4) codewords have zero syndrome: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033); `ZMod 2` and `*ᵥ` as in E177 help but are not required.
**New here:** the error-correcting-code (ECC) vocabulary of the memory-hierarchy topic: a word is a bit
vector `Fin n → ZMod 2`, a code is the set of words a parity-check matrix `H` sends to `0`, the syndrome
of a received word `r` is `H *ᵥ r`, and a single-bit error at position `j` is `+ Pi.single j 1`. Also new:
`decide` over every vector of bits, and the linearity of `*ᵥ`.

The SECDED(8,4) medium (M322) and the general extended-Hamming hard (H191) reuse exactly this notation.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[Zero α]` is a
  requirement on `α` (a *type class*). Each entry says which familiar types meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `ZMod 2` | the integers mod 2, `{0, 1}`: one bit. `+` is XOR, `*` is AND, and `1 + 1 = 0` |
| `Fin 7 → ZMod 2` | a 7-bit word; `c j` is the bit at position `j`, counted from 0 (the GOAL's position `j + 1`) |
| `Fin 4 → ZMod 2` | a 4-bit message: the data bits `m 0, m 1, m 2, m 3` |
| `Matrix (Fin 3) (Fin 7) (ZMod 2)` | 3×7 bit matrices: 3 check rows, one column per word position |
| `!![a, b; c, d]` | the matrix with rows `a b` and `c d` (`;` separates rows) |
| `![a, b, c]` | the vector with entries `a, b, c` (entry `0` is `a`) |
| `H *ᵥ c` | matrix `H` times column vector `c`: entry `i` is $\sum_j H_{ij} c_j$, the XOR of the bits row `i` checks. This is the **syndrome** of `c`. Needs `open Matrix` |
| `0` (a vector) | the all-zero vector: every check passes |
| `Pi.single j 1` | the word with a `1` at position `j` and `0` elsewhere (R3). `c + Pi.single j 1` is `c` with bit `j` flipped |
| `fun i => H i j` | column `j` of `H`, as a vector indexed by the row `i` |
| `∀ (v : Fin 4 → ZMod 2), …` | a statement about all 16 messages, which `decide` can check one by one (R2) |

---

## Part 1 · `codeword_syndrome`

Statement: `H *ᵥ enc m = 0` for every message `m`: every codeword passes all three checks. Row `i` of `H`
checks the positions whose number (counted from 1) has bit `i` set, and the parity bits at positions 1, 2, 4
are chosen to make each of those XORs zero. There are only 16 messages, so Lean can check them all, once the
message is no longer a fixed variable in the context.

**R1 · `revert v`** changes the **context and the goal**: `v` leaves the context, and the goal becomes a
statement about every `v`. It is the inverse of `intro v`. Placeholders: `(P : (Fin 4 → ZMod 2) → Prop)
(v : Fin 4 → ZMod 2)`. Revert several at once with `revert m j`.

| Before | After |
|---|---|
| `v : Fin 4 → ZMod 2 ⊢ P v` | `⊢ ∀ (v : Fin 4 → ZMod 2), P v` |

**R2 · `decide`** **closes** a statement `∀ v : Fin n → ZMod 2, …` (or `∀ j : Fin n, …`) whose body Lean can
compute. `Fin n → ZMod 2` is a finite type (it has `2 ^ n` elements) with decidable equality, so Lean lists
every vector, evaluates the statement on each, and checks that all are true. Equality of two vectors, such as
`H *ᵥ enc m = 0`, is decided entry by entry. The guide's example closes `⊢ ∀ (v : Fin 2 → ZMod 2), v + v = 0`.
It fails on a goal that still has the variable in the context (W4), and over `ℝ` or `ℂ`.

---

## Part 2 · `single_error_syndrome`

Statement: `H *ᵥ Pi.single j 1 = fun i => H i j` for every position `j`: the syndrome of a flip at `j` is
column `j` of `H`, that is, `j + 1` in binary. The seven columns are distinct and nonzero, which is why one
flipped bit can be located. Same route as Part 1, over the 7 positions: R1, then R2.

**R3 · `Pi.single_apply`** changes the **goal**: entry `i` of `Pi.single j x` becomes
`if i = j then x else 0`. You do not need it in this exercise, since `decide` evaluates `Pi.single` by
itself; it says what the notation means. Placeholders: `{α : Type} [Zero α] (i j : Fin 3) (x : α)` (α has a
`0`; every number type qualifies). Lean cannot always guess the type of `Pi.single j x`; write
`(Pi.single j x : Fin 3 → α)` when it complains.

| Before | After |
|---|---|
| `⊢ P (Pi.single j x i)` | `⊢ P (if i = j then x else 0)` |

**W1, W2: the 3-bit repetition code.** `R = !![1, 1, 0; 0, 1, 1]` checks that neighbouring bits agree, and
`rep b = ![b, b, b]`. Both facts are R1 then R2:

```lean-goal
⊢ R *ᵥ rep b = 0
⊢ ∀ (b : ZMod 2), R *ᵥ rep b = 0
⊢ R *ᵥ Pi.single j 1 = fun i => R i j
⊢ ∀ (j : Fin 3), R *ᵥ Pi.single j 1 = fun i => R i j
```

---

## Part 3 · `received_syndrome`

Statement: `H *ᵥ (enc m + Pi.single j 1) = fun i => H i j`: the received word is a codeword with bit `j`
flipped, and its syndrome is column `j` whatever the message was. This is the decoding principle: the
receiver computes the syndrome, reads off `j`, and flips bit `j` back. Prove it from Parts 1 and 2 instead of
deciding again: the syndrome of a sum is the sum of the syndromes.

**R4 · `rw [Matrix.mulVec_add]`** changes the **goal**. The lemma is
`Matrix.mulVec_add : M *ᵥ (x + y) = M *ᵥ x + M *ᵥ y`: matrix times vector distributes over `+`.
Placeholders: `{α : Type} [NonUnitalNonAssocSemiring α]` (α has `+`, `0` and `*`; `ZMod 2`, `ℤ`, `ℝ`
qualify), `(M : Matrix (Fin 2) (Fin 3) α) (x y : Fin 3 → α)`.

| Before | After |
|---|---|
| `⊢ P (M *ᵥ (x + y))` | `⊢ P (M *ᵥ x + M *ᵥ y)` |

Then `rw [codeword_syndrome]` and `rw [single_error_syndrome]` replace each part by its value (`rw [h]` in
TACTIC_STATES: a proved theorem with variables works like a hypothesis, and `rw` fills in `m` and `j`).

**R5 · `rw [zero_add]`** changes the **goal**: `0 + a` becomes `a`. The lemma is `zero_add : 0 + a = a`.
Placeholders: `{β : Type} [AddZeroClass β] (a : β)` (β has `+` and `0` with `0 + a = a`; vectors
`Fin n → ZMod 2` qualify, with `0` the zero vector). When the goal becomes `a = a`, `rw` closes it.

| Before | After |
|---|---|
| `⊢ P (0 + a)` | `⊢ P a` |

**W3: a repetition codeword with one flipped bit.** R4, then W1 and W2 as rewrites, then R5, which closes the
goal:

```lean-goal
⊢ R *ᵥ (rep b + Pi.single j 1) = fun i => R i j
⊢ R *ᵥ rep b + R *ᵥ Pi.single j 1 = fun i => R i j
⊢ 0 + R *ᵥ Pi.single j 1 = fun i => R i j
⊢ (0 + fun i => R i j) = fun i => R i j
```

---

## Traps

- **`decide` refuses a goal with a variable in the context.** On `H *ᵥ enc m = 0` with `m` in the context it
  stops with "Expected type must not contain free variables". `revert m` first (R1), or write
  `decide +revert`, which does the same.
- **`decide` on the third theorem works too** (`revert m j; decide` checks 112 cases), but it hides the point:
  the syndrome ignores the message because `*ᵥ` is linear (R4).
- **Positions are counted from 0 in Lean** and from 1 in the Hamming layout: Lean's `j` is the GOAL's
  position `j + 1`, and column `j` of `H` is `j + 1` in binary (row 0 is the least significant bit).
- `*ᵥ` is notation in the `Matrix` namespace: without `open Matrix` it does not parse.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| move a variable from the context into the goal | `revert m` (several: `revert m j`) | R1 |
| check a statement for every bit vector / position | `decide` | R2 |
| what `Pi.single j x` is at entry `i` | `rw [Pi.single_apply]` | R3 |
| syndrome of a sum → sum of syndromes | `rw [Matrix.mulVec_add]` | R4 |
| use a proved theorem | `rw [codeword_syndrome]` | TACTIC_STATES |
| `0 + a → a` | `rw [zero_add]` | R5 |
| see the state | infoview | |
