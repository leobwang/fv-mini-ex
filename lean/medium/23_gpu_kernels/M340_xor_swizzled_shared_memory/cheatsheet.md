# M340 · XOR-swizzled shared memory: conflict-free rows and columns: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (E001–E033); E176 (a global thread id `t + bd * b` decodes to block `b` by `/`
and to thread `t` by `%`). **New here:** the hardware model of shared-memory banks
(`bank k a = a % 2^k`), XOR on natural numbers (`^^^`, not E177's GF(2) matrices) and its two facts used
here (it stays below `2^n`, and XOR with a fixed number is injective), "conflict-free" stated as
`Function.Injective`, and decoding a word address into (row, bank) by `/` and `%`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp only`/`have`/`exact`. It says what changes
(**goal**, **context**, or **goal list**), lists the placeholders with their types, then shows the proof
state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : α → Prop`), or, for a lemma used on a hypothesis, `P : Prop` with
  `k : … → P` showing what the new hypothesis says. The step changes only the part inside `P (…)`.
- Placeholders are written as Lean binders: `(n x y : ℕ)` are natural numbers, `(i : Fin n)` is an index
  `0 ≤ i < n`, `{α β : Type}` are any types.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `x ^^^ y` | bitwise XOR of the natural numbers `x` and `y` (CUDA's `x ^ y`) |
| `2 ^ k` | two to the power `k`: the number of banks, and the tile's width and height |
| `Fin (2 ^ k)` | a lane, row or column index `0, …, 2^k − 1` |
| `↑l` | the natural number behind `l : Fin n` |
| `bank k a` | the bank of word address `a`: `a % 2 ^ k` |
| `swz k r c`, `plain k r c` | the word address of element (row r, column c), swizzled `(c ^^^ r) + 2^k * r` or plain `c + 2^k * r` |
| `Function.Injective f` | `f a = f b → a = b` for all `a b`: here, two lanes that hit the same bank are the same lane |
| `fun l => bank k (swz k ↑l ↑c)` | the access pattern: lane `l` ↦ the bank it hits |
| `(fun l => e) a` | `e` with `a` for `l`, not yet reduced; `simp only` reduces it (R7) |
| `(r, c)`, `p.1`, `p.2` | a pair and its two components |
| `case fst`, `case snd` | the two goals after `apply Prod.ext` (R16) |

---

## Part 1 · `bank_swz`

Statement: for `r c : Fin (2 ^ k)`, `bank k (swz k ↑r ↑c) = ↑c ^^^ ↑r`. The thread that touches
element (r, c) of the swizzled tile hits bank `c ^ r`. The row term `2^k * r` is a multiple of the bank
count, so it drops out of the remainder; what is left, `c ^^^ r`, is already below `2^k`.

**R1 · `rw [d]`** changes the **goal**: a defined name, applied to all its arguments, becomes its body.
Use it for `bank`, `swz` and `plain`. Placeholders: `(n a : ℕ)`, with the guide's `d n a = a % 2 ^ n`.

| Before | After |
|---|---|
| `⊢ P (d n a)` | `⊢ P (a % 2 ^ n)` |

**R2 · `rw [Nat.add_mul_mod_self_left]`** changes the **goal**. The lemma is
`(x + y * z) % y = x % y`: a multiple of the modulus, written `y * z` on the right of the `+`, drops out.
This is the layout's "offset + width * row" order, so it matches with no `mul_comm`. Placeholders:
`(x y z : ℕ)`.

| Before | After |
|---|---|
| `⊢ P ((x + y * z) % y)` | `⊢ P (x % y)` |

**R3 · `rw [Nat.mod_eq_of_lt hab]`** changes the **goal**. The lemma is `a < b → a % b = a`. Pass the bound
`hab : a < b` as the argument (or `rw` adds `a < b` as a second goal). Placeholders: `(a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (a % b)` | `⊢ P a` |

**R4 · `Nat.xor_lt_two_pow hx hy`** is a proof of `x ^^^ y < 2 ^ n` from `hx : x < 2 ^ n` and
`hy : y < 2 ^ n`: XOR of two n-bit numbers has n bits. With `have` it changes the **context**; usually you
pass it straight to R3 or R14. Placeholders: `(n x y : ℕ)`.

| Before | After `have hxy := Nat.xor_lt_two_pow hx hy` |
|---|---|
| `hx : x < 2 ^ n, hy : y < 2 ^ n ⊢ P` | `hxy : x ^^^ y < 2 ^ n ⊢ P` |

**R5 · `i.isLt`** (`Fin.isLt`) is a proof of `↑i < n` for `i : Fin n`. It supplies the bounds R3 and R4
need: for `c r : Fin (2 ^ k)`, `Nat.xor_lt_two_pow c.isLt r.isLt : ↑c ^^^ ↑r < 2 ^ k`. Placeholders:
`(n : ℕ) (i : Fin n)`.

| Before | After `have hi := i.isLt` |
|---|---|
| `i : Fin n ⊢ P` | `hi : ↑i < n ⊢ P` |

**W2 · two `__shfl_xor` butterfly stages keep a lane id below the warp size.** For
`l m₁ m₂ : Fin (2 ^ n)`, the partner `l ^ m₁ ^ m₂` is below `2 ^ n`: R4 twice (inner XOR first, its
result is the first argument of the outer one), each `Fin` bound from R5. R3 with that bound closes
`(↑l ^^^ ↑m₁ ^^^ ↑m₂) % 2 ^ n = ↑l ^^^ ↑m₁ ^^^ ↑m₂` in one rewrite. Part 1 ends with the same kind of
R3 step, after R1 and R2.

```lean-goal
⊢ (↑l ^^^ ↑m₁ ^^^ ↑m₂) % 2 ^ n = ↑l ^^^ ↑m₁ ^^^ ↑m₂
```

---

## Part 2 · `col_conflict_free`

Statement: for a fixed column `c`, the map lane `l` ↦ `bank k (swz k ↑l ↑c)` is injective. Lane `l` reads
element (l, c); by Part 1 it hits bank `c ^^^ l`, and XOR with the fixed `c` sends distinct lanes to
distinct banks. On the hardware (32 banks, k = 5) this is `col_conflict_free 5 c` for `c : Fin 32`:
`2 ^ 5` computes to `32`, so `Fin (2 ^ 5)` and `Fin 32` are the same type.

**R6 · `intro a b h`** changes the **goal and the context**: `Function.Injective f` unfolds to
`∀ a b, f a = f b → a = b`. When `f` is a `fun`, `h` shows it applied and not reduced. Placeholders:
`(n : ℕ) (g : Fin n → ℕ)`, with `f = fun l => g l + 1`.

| Before | After |
|---|---|
| `⊢ Function.Injective fun l => g l + 1` | `a b : Fin n, h : (fun l => g l + 1) a = (fun l => g l + 1) b ⊢ a = b` |

**R7 · `simp only [e] at h`** changes the **context**: it rewrites the hypothesis `h` with `e` on both
sides, after reducing `(fun l => …) a` to its body. `rw [e] at h` fails here with "did not find an
occurrence of the pattern", because the term to rewrite sits inside the `fun`, under the bound `l`.
`simp only at h` with no lemma does only the reduction. Placeholders: `(g g' : Fin n → ℕ)`,
`e : ∀ l, g l = g' l` (in Part 2, `e` is Part 1: `bank_swz`).

| Before | After |
|---|---|
| `h : (fun l => g l) a = (fun l => g l) b ⊢ P` | `h : g' a = g' b ⊢ P` |

**R8 · `Nat.xor_right_injective h`** turns `h : x ^^^ a = x ^^^ b` into a proof of `a = b`: it cancels the
**left** operand (the one that is the same on both sides). Placeholders: `(x a b : ℕ)`.

| Before | After `have hab := Nat.xor_right_injective h` |
|---|---|
| `h : x ^^^ a = x ^^^ b ⊢ P` | `hab : a = b ⊢ P` |

**R10 · `Fin.ext`** says `↑a = ↑b → a = b` for `a b : Fin n`: two indices are equal when their values are.
`apply Fin.ext` changes the **goal**; `exact Fin.ext hab` closes it. Placeholders: `(n : ℕ) (a b : Fin n)`.

| Before | After `apply Fin.ext` |
|---|---|
| `h : ↑a = ↑b ⊢ a = b` | `h : ↑a = ↑b ⊢ ↑a = ↑b` |

**W1 · `__shfl_xor_sync(mask, v, m)`: lane `l` reads lane `l ^ m`.** No two lanes read the same partner:
R6, R7 (only the reduction, `simp only at h`), then R9 and R10 in one `exact`. Part 2 has the same shape,
with Part 1 in the `simp only` and R8 instead of R9.

```lean-goal
⊢ Function.Injective fun l => ↑l ^^^ m
⊢ a = b
```

After `intro a b h` the hypothesis is `h : (fun l => ↑l ^^^ m) a = (fun l => ↑l ^^^ m) b`; after
`simp only at h` it is `h : ↑a ^^^ m = ↑b ^^^ m`.

---

## Part 3 · `row_conflict_free`

Statement: for a fixed row `r`, the map lane `l` ↦ `bank k (swz k ↑r ↑l)` is injective. By Part 1 lane `l`
hits bank `l ^^^ r`: now the fixed number is on the **right** of `^^^`.

**R9 · `Nat.xor_left_injective h`** turns `h : a ^^^ x = b ^^^ x` into a proof of `a = b`: it cancels the
**right** operand. R8 on this `h` fails with a type mismatch. Placeholders: `(x a b : ℕ)`.

| Before | After `have hab := Nat.xor_left_injective h` |
|---|---|
| `h : a ^^^ x = b ^^^ x ⊢ P` | `hab : a = b ⊢ P` |

---

## Part 4 · `plain_col_conflict`

Statement: in the plain layout, lane `l` of a column read hits `bank k (plain k ↑l ↑c) = ↑c`, whatever `l`
is: all 2^k lanes queue on one bank. Same steps as Part 1: R1, R2, then R3 with the bound `c.isLt` (R5).
No new entries.

---

## Part 5 · `swz_injective`

Statement: the store map `(r, c)` ↦ `swz k ↑r ↑c` is injective on pairs, so no two elements share a
word. A word address `a` decodes into its row `a / 2^k` and its bank `a % 2^k`. From one equal address you
get an equal row (the quotient) and an equal bank (the remainder, Part 1), and from the bank
`c ^^^ r' = c' ^^^ r'` you get the column back by cancelling `r'`.

**R11 · `rintro ⟨r, c⟩ ⟨r', c'⟩ h`** changes the **goal and the context**: like R6, but it also takes
both pairs apart. Placeholders: `(n : ℕ) (f : Fin n × Fin n → ℕ)`.

| Before | After |
|---|---|
| `⊢ Function.Injective f` | `r c r' c' : Fin n, h : f (r, c) = f (r', c') ⊢ (r, c) = (r', c')` |

**R12 · `have hd := congrArg F h`** changes the **context**: from `h : a = b` it adds `hd : F a = F b`.
`F := (· / 2 ^ k)` reads the row, `F := bank k` the bank. `have` reduces the outer `fun` of `(· / m)`
itself, so `hd` reads `a / m = b / m`; a `fun` inside `a` (as in Part 5's `h`) stays until R7. Placeholders:
`(a b m : ℕ)`.

| Before | After `have hd := congrArg (· / m) h` |
|---|---|
| `h : a = b ⊢ P` | `hd : a / m = b / m ⊢ P` |

**R13 · `Nat.add_mul_div_left`** changes the **goal**: `0 < y → (x + y * z) / y = x / y + z`. The
positivity proof is the third argument: `Nat.add_mul_div_left _ _ hy` (the `_ _` are `x z`, found by
matching). Placeholders: `(x y z : ℕ) (hy : 0 < y)`.

| Before | After `rw [Nat.add_mul_div_left _ _ hy]` |
|---|---|
| `⊢ P ((x + y * z) / y)` | `⊢ P (x / y + z)` |

**R14 · `Nat.div_eq_of_lt`** changes the **goal**: `a < b → a / b = 0`, so the offset part of an address
divides to 0. Placeholders: `(a b : ℕ) (hab : a < b)`.

| Before | After `rw [Nat.div_eq_of_lt hab]` |
|---|---|
| `⊢ P (a / b)` | `⊢ P 0` |

**R15 · `Nat.two_pow_pos n`** is a proof of `0 < 2 ^ n`, the side condition of R13. Placeholders: `(n : ℕ)`.

| Before | After `have hpos := Nat.two_pow_pos n` |
|---|---|
| `⊢ P` | `hpos : 0 < 2 ^ n ⊢ P` |

**R16 · `Prod.ext`** says `p.1 = q.1 → p.2 = q.2 → p = q`. `apply Prod.ext` changes the **goal list**:
one goal per component; in term form, `exact Prod.ext h1 h2`. Placeholders: `{α β : Type} (a a' : α)
(b b' : β)`.

| Before | After `apply Prod.ext` |
|---|---|
| `⊢ (a, b) = (a', b')` | `⊢ (a, b).1 = (a', b').1`, `⊢ (a, b).2 = (a', b').2` |

**W3 · a global thread id divided by the block size is the block** (E176's decode, done with lemmas):
R13 with R15, R14 with R5, then `rw [Nat.zero_add]`, which closes the goal. Part 5's row decode does the
same on both sides of `hd` at once, with R4 for the bound of the offset `c ^^^ r`:

```lean-goal
⊢ (↑t + 2 ^ n * b) / 2 ^ n = b
⊢ ↑t / 2 ^ n + b = b
⊢ 0 + b = b
```

**W4 · swapping the halves of a pair is injective.** R11, R12 once per component, `simp only at h1 h2`
(R7, only the reduction) gives `h1 : c = c'` and `h2 : r = r'`, and `Prod.ext h2 h1` (R16) closes:

```lean-goal
⊢ Function.Injective fun p => (p.2, p.1)
⊢ (r, c) = (r', c')
```

**Which side does a rewrite hit?** In Part 5, `hd` and `hb` have the same shape on both sides, with
different variables: `hb : bank k ((fun p => swz k ↑p.1 ↑p.2) (r, c)) = bank k ((fun p => …) (r', c'))`.
`rw [bank_swz] at hb` rewrites only the **left** side, to `↑(r, c).2 ^^^ ↑(r, c).1`: `rw` instantiates the
lemma at its first match, (r, c), and then rewrites only copies of that instance. A second
`rw [bank_swz] at hb` would do the right side. `simp only [bank_swz] at hb`
rewrites both in one call, and so does `simp only [Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), …] at hd`.
The two `Nat.div_eq_of_lt …` terms are fully applied, one per side, so both must be listed.

---

## Traps

- `simp`, `simp_all`, `grind`, `aesop`, `omega`, `exact?` and `try?` prove none of the five theorems.
  `simp [bank, swz]` on Part 1 stops at `(↑c ^^^ ↑r) % 2 ^ k = ↑c ^^^ ↑r`: it does not know the XOR bound.
  Give R3 the bound from R4 and R5. On Part 4 it stops at `↑c % 2 ^ k = ↑c` for the same reason.
- `rw [bank_swz] at h` right after `intro a b h` fails with "did not find an occurrence of the pattern":
  `h` still holds `(fun l => bank k (swz k ↑l ↑c)) a`. Use `simp only [bank_swz] at h` (R7).
- R8 cancels the **left** operand of `^^^`, R9 the **right** one. Part 2's `h` is `↑c ^^^ ↑a = ↑c ^^^ ↑b`
  (R8); Part 3's and Part 5's are `↑a ^^^ ↑r = ↑b ^^^ ↑r` and `↑c ^^^ ↑r' = ↑c' ^^^ ↑r'` (R9). The wrong one
  gives a type mismatch.
- R8 and R9 give an equation of natural numbers, `↑a = ↑b`; the goal `a = b` is about `Fin`. Wrap it in
  `Fin.ext` (R10).
- In Part 5, apply `hr : ↑r = ↑r'` to `hb` before R9: otherwise `hb` is `↑c ^^^ ↑r = ↑c' ^^^ ↑r'`, the
  right operands differ, and R9 does not apply.
- Without `Nat.zero_add`, the row decode ends at `0 + ↑r = 0 + ↑r'`, which `exact hd` does not accept as
  `↑r = ↑r'`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold `bank`, `swz`, `plain` | `rw [bank, swz]` | R1 |
| drop the row term from the remainder | `rw [Nat.add_mul_mod_self_left]` | R2 |
| `a % b → a` when `a < b` | `rw [Nat.mod_eq_of_lt hab]` | R3 |
| XOR of two n-bit numbers is n-bit | `Nat.xor_lt_two_pow hx hy` | R4 |
| bound of a `Fin` index | `i.isLt : ↑i < n` | R5 |
| start an injectivity proof | `intro a b h` | R6 |
| rewrite a hypothesis, through `(fun l => …) a` | `simp only [e] at h` | R7 |
| cancel `x ^^^ ·` / `· ^^^ x` | `Nat.xor_right_injective h` / `Nat.xor_left_injective h` | R8, R9 |
| `↑a = ↑b` → `a = b` on `Fin` | `Fin.ext h` | R10 |
| injectivity on pairs | `rintro ⟨r, c⟩ ⟨r', c'⟩ h` | R11 |
| apply a function to both sides of `h` | `have hd := congrArg (· / 2 ^ k) h` | R12 |
| `(x + y * z) / y → x / y + z` | `Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)` | R13, R15 |
| `a / b → 0` when `a < b` | `Nat.div_eq_of_lt hab` | R14 |
| equal pairs from equal components | `Prod.ext h1 h2` | R16 |
| see the state | infoview | |
