# H126 · Sequential shift-add multiplier: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular induction on numbers.
**New here:** words `BitVec w` and their numbers `toNat`, shifts as multiplication and division by powers of 2, a
circuit as a function on a record of registers, and an *invariant*: a statement that every clock cycle keeps true.

**The circuit on 4-bit words, `x = 3`, `y = 5`.** The lowest bit of `b` says whether `a` is added.

| After cycle | `acc` | `a` | `b` | `acc + a * b` |
|---|---|---|---|---|
| 0 (start) | 0 | 3 | 5 = `0101` | 15 |
| 1 (bit 1: add 3) | 3 | 6 | 2 = `0010` | 15 |
| 2 (bit 0: no add) | 3 | 12 | 1 = `0001` | 15 |
| 3 (bit 1: add 12) | 15 | 24 mod 16 = 8 | 0 | 15 |
| 4 (bit 0: no add) | 15 | 16 mod 16 = 0 | 0 | 15 |

`y = 5` fits in 3 bits, and the product is there after 3 cycles. The last column never changes.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℕ → Prop` or `P : BitVec w → Prop`). The step changes only the part inside
  `P (…)`, wherever it sits in a larger goal. `G : Prop` is a goal that the step does not touch.
- Placeholders are written as Lean binders. `{α : Type}` is any type; `{w : ℕ}` is any word width.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The guide works on its own hardware:

| Guide | What it is | Plays the role of |
|---|---|---|
| `Tank w` | two water tanks, `top` and `bot`, and the size `cup` of a cup | `MulSt w` |
| `pour t` | one tick: a cup moves from `top` to `bot` | `mstep s` |
| `pours n t` | `n` ticks: one tick, then the other `n - 1` | `mrun k s` |
| `t.top + t.bot = c` | the total amount of water never changes | the invariant `s.acc + s.a * s.b = p` |

## Reading the goals

| You see | It means |
|---|---|
| `BitVec w` | a word of `w` bits. `+` and `*` on words are mod `2 ^ w` |
| `x.toNat` | the number that the word `x` stands for, from `0` to `2 ^ w - 1` |
| `0#w` | the word of width `w` with value 0. A plain `0` of type `BitVec w` is the same word, written differently (R14) |
| `BitVec.toNat 0` | the number of that plain `0` |
| `x <<< k`, `x >>> k` | shift left, shift right by `k` bits. On words, `<<<` loses the bits that leave at the top |
| `a <<< 1 * b >>> 1` | `(a <<< 1) * (b >>> 1)`: shifts bind tighter than `*` |
| `x.getLsbD 0` | the lowest bit of `x`, a `Bool` |
| `if b.getLsbD 0 = true then a else 0` | the `if` of the statement: a `Bool` used as a condition prints with `= true` |
| `decide (n % 2 = 1)` | the `Bool` that is `true` when `n % 2 = 1` |
| `u * v % m`, `u * v / m` | `(u * v) % m`, `(u * v) / m`: `*`, `/`, `%` bind equally and group to the left |
| `{ acc := 0#w, a := x, b := y }` | the start state `⟨0#w, x, y⟩` |
| `{ acc := …, a := …, b := y }.b` | the field `b` of that record. It equals `y` by `rfl` (R19) |

---

## Part 1 · `split_b` (milestone 1)

Statement: `a * b = (a <<< 1) * (b >>> 1) + (if b.getLsbD 0 then a else 0)`. Take the lowest bit off `b`; the product
is twice `a` times the rest, plus `a` if the bit was 1.

### Two facts about the lowest bit

**R1 · `have hd := Nat.div_add_mod n 2`** changes the **context**: it adds `n` as twice its half plus its
remainder. The lemma is `Nat.div_add_mod (m k : ℕ) : k * (m / k) + m % k = m`. Placeholders: `(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P n` | `hd : 2 * (n / 2) + n % 2 = n ⊢ P n` |

**R2 · `rw [BitVec.getLsbD, Nat.testBit_zero]`** changes the **goal**: bit 0 of a word becomes a statement about the
remainder of its number. The first step unfolds `getLsbD`: bit `i` of a word is bit `i` of its number. Placeholders:
`{w : ℕ} (x : BitVec w) (P : Bool → Prop)`.

| Before | After `rw [BitVec.getLsbD]` | After `rw [Nat.testBit_zero]` |
|---|---|---|
| `⊢ P (x.getLsbD 0)` | `⊢ P (x.toNat.testBit 0)` | `⊢ P (decide (x.toNat % 2 = 1))` |

### From words to numbers

**R3 · `apply BitVec.eq_of_toNat_eq`** changes the **goal**: to show that two words are equal, show that their
numbers are equal. Placeholders: `{w : ℕ} (x y : BitVec w)`.

| Before | After |
|---|---|
| `⊢ x = y` | `⊢ x.toNat = y.toNat` |

**R4 · `rw [BitVec.toNat_mul]`** changes the **goal**: the number of a product is the product of the numbers,
mod `2 ^ w`. One `rw` rewrites one product (and its copies); write it again for the next one. Placeholders:
`{w : ℕ} (x y : BitVec w)`.

| Before | After |
|---|---|
| `⊢ P (x * y).toNat` | `⊢ P (x.toNat * y.toNat % 2 ^ w)` |

**R5 · `rw [BitVec.toNat_add]`** changes the **goal**: the same for a sum. Placeholders:
`{w : ℕ} (x y : BitVec w)`.

| Before | After |
|---|---|
| `⊢ P (x + y).toNat` | `⊢ P ((x.toNat + y.toNat) % 2 ^ w)` |

**R6 · `rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]`** changes the **goal**: a left shift by `k` is multiplication
by `2 ^ k`, mod `2 ^ w`. Placeholders: `{w : ℕ} (x : BitVec w) (k : ℕ)`.

| Before | After `rw [BitVec.toNat_shiftLeft]` | After `rw [Nat.shiftLeft_eq]` |
|---|---|---|
| `⊢ P (x <<< k).toNat` | `⊢ P (x.toNat <<< k % 2 ^ w)` | `⊢ P (x.toNat * 2 ^ k % 2 ^ w)` |

**R7 · `rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]`** changes the **goal**: a right shift by `k` is
division by `2 ^ k`, rounded down. There is no `%`, since the result is never too large. Placeholders:
`{w : ℕ} (x : BitVec w) (k : ℕ)`.

| Before | After `rw [BitVec.toNat_ushiftRight]` | After `rw [Nat.shiftRight_eq_div_pow]` |
|---|---|---|
| `⊢ P (x >>> k).toNat` | `⊢ P (x.toNat >>> k)` | `⊢ P (x.toNat / 2 ^ k)` |

**R8 · `rw [pow_one]`** changes the **goal**: `a ^ 1` becomes `a`, in every copy. Placeholders: `(a : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (a ^ 1)` | `⊢ P a` |

### Removing an inner `%`

**R9 · `rw [Nat.mod_mul_mod]`** changes the **goal**: a `% n` on the left factor can go when the whole product is
taken `% n`. Placeholders: `(a b n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (a % n * b % n)` | `⊢ P (a * b % n)` |

**R10 · `rw [Nat.mod_add_mod]`** changes the **goal**: the same for the left term of a sum. Placeholders:
`(a b n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P ((a % n + b) % n)` | `⊢ P ((a + b) % n)` |

### Even or odd

**R11 · `cases Nat.mod_two_eq_zero_or_one n with`** changes the **goal list**: one goal becomes two, and each has
the remainder as a new hypothesis. Write the cases as `| inl h => …` (even) and `| inr h => …` (odd). Placeholders:
`(n : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : n % 2 = 0 ⊢ G`, `h : n % 2 = 1 ⊢ G` |

**R12 · `rw [h] at hd ⊢`** changes the **context and the goal**: it rewrites in the hypothesis `hd` and in the goal
(`⊢`). In VS Code, type `\vdash` to get `⊢`. The ASCII spelling `|-` does not work here (see Traps).
Placeholders: `(n : ℕ) (P Q : ℕ → Prop) (h : n % 2 = 1)`.

| Before | After |
|---|---|
| `hd : P (n % 2) ⊢ Q (n % 2)` | `hd : P 1 ⊢ Q 1` |

**R13 · `rw [if_pos (by decide)]`, `rw [if_neg (by decide)]`** change the **goal**: an `if` becomes its first branch
when you prove the condition, and its second branch when you prove the negation. `by decide` proves both when the
condition contains only concrete numbers, so substitute the remainder first (R12). Placeholders:
`{α : Type} (a b : α) (P : α → Prop)`.

| Before | After `rw [if_pos (by decide)]` | After `rw [if_neg (by decide)]` |
|---|---|---|
| `⊢ P (if decide (1 = 1) = true then a else b) ∧ P (if decide (0 = 1) = true then a else b)` | `⊢ P a ∧ P (if decide (0 = 1) = true then a else b)` | `⊢ P a ∧ P b` |

**R14 · `rw [BitVec.ofNat_eq_ofNat, BitVec.toNat_zero]`** changes the **goal**: the number of the zero word is 0. The
first step turns a plain `0` into `0#w`, the form that `toNat_zero` is about. If your goal already says `0#w`, use
`toNat_zero` alone. Placeholders: `{w : ℕ} (P : ℕ → Prop)`.

| Before | After `rw [BitVec.ofNat_eq_ofNat]` | After `rw [BitVec.toNat_zero]` |
|---|---|---|
| `⊢ P (BitVec.toNat 0)` | `⊢ P (0#w).toNat` | `⊢ P 0` |

**R15 · `generalize n / 2 = q at hd ⊢`** changes the **context and the goal**: it adds a new number `q` and writes it
for every `n / 2`. Then `rw [← hd]` can replace `n` without touching a hidden copy inside `n / 2`. Placeholders:
`(n : ℕ) (P : ℕ → ℕ → Prop)`.

| Before | After `generalize` | After `rw [← hd]` |
|---|---|---|
| `hd : 2 * (n / 2) + 1 = n ⊢ P n (n / 2)` | `q : ℕ, hd : 2 * q + 1 = n ⊢ P n q` | `⊢ P (2 * q + 1) q` |

**R16 · `congr 1`** changes the **goal**: both sides have the shape `… % n`, so it is enough that what is under the
`%` is equal. This is only safe when the two sides really are equal before the `%`, as they are here after R9 and R10.
It is the clean route, not the only one: `ring` can also close such a goal without it, through its fallback (R17).
Placeholders: `(a b n : ℕ)`.

| Before | After |
|---|---|
| `⊢ a % n = b % n` | `⊢ a = b` |

**R17 · `ring`** **closes** an equation that follows from the rules of `+` and `*` alone. It works on `ℕ`, and on
`BitVec w` too, because words with `+` and `*` mod `2 ^ w` obey the same rules. Everything else (`x <<< 1`, `x >>> 1`,
`x % n`, `if`) is an unknown to it, and it does not use hypotheses. Example in the guide:
`x + y + z <<< 1 = x + (z <<< 1 + y)`.

If that is not enough, `ring` falls back to `ring_nf`, which also tidies up *inside* the unknowns, for example under a
`%`. So `ring` proves `(a + b) % n = (b + a) % n` too, but it prints `Try this: ring_nf`. That message alone is not an
error; if the goal is still open, you also get an error such as "unsolved goals".

### Worked combinations

**W1: an equation between words, on numbers.** `x + x = x <<< 1` with R3, then R5, R6, R8, then R16; `ring` closes
the last line:

```lean-goal
⊢ (x + x).toNat = (x <<< 1).toNat
⊢ (x.toNat + x.toNat) % 2 ^ w = x.toNat * 2 % 2 ^ w
⊢ x.toNat + x.toNat = x.toNat * 2
```

**W2: even or odd, with a product.** The square of `n`, written with `n / 2`. R1, R11, and in each case R12, R13, R15,
`rw [← hd]`, `ring`. In the odd case, `ring` closes `(2 * q + 1) * (2 * q + 1) = 4 * q * q + (4 * q + 1)`.

---

## Part 2 · `inv_step` (milestone 2)

Statement: if `s.acc + s.a * s.b = p`, then `(mstep s).acc + (mstep s).a * (mstep s).b = p`. One cycle keeps the
invariant.

**R18 · `rw [e x y]`** changes the **goal**: with its arguments given, an equation `e : ∀ a b, …` rewrites only that
instance. A bare `rw [e]` takes the first match it finds, here `f z z`. Placeholders:
`{w : ℕ} (f g : BitVec w → BitVec w → BitVec w) (x y z : BitVec w)`.

| Before | After |
|---|---|
| `⊢ P (f z z) (f x y)` | `⊢ P (f z z) (g x y)` |

**R19 · `rw [f]`, then `dsimp only`** changes the **goal**: a step function becomes the record it returns, then the
field you ask for. In milestones 2 and 4 `dsimp only` just makes the goal readable; the steps after it also work without
it. Placeholders: `{w : ℕ} (t : Tank w) (P : BitVec w → Prop)`, and `pour` from the guide.

| Before | After `rw [pour]` | After `dsimp only` |
|---|---|---|
| `⊢ P (pour t).top` | `⊢ P { cup := t.cup, top := t.top - t.cup, bot := t.bot + t.cup }.top` | `⊢ P (t.top - t.cup)` |

**R20 · `split`** changes the **goal list**: an `if` in the goal becomes two goals, one per branch, and each has a new
hypothesis: the condition or its negation. All `if`s with the same condition are settled at once. The new hypothesis
prints with a dagger (`h✝`), so you cannot use it by name; you do not need it here. Placeholders:
`{α : Type} (c : Bool) (a b : α) (P : α → Prop)`.

| Before | After |
|---|---|
| `⊢ P (if c = true then a else b)` | `⊢ P a`, `⊢ P b` |

---

## Part 3 · `mrun_inv` (milestone 3)

Statement: if `s.acc + s.a * s.b = p`, then the same holds for `mrun k s`. So `k` cycles keep the invariant.

**R21 · `induction k generalizing s with`** changes the **goal list**: one goal becomes two, and the second has the
induction hypothesis `ih` for **every** state. Hypotheses about `s` go into `ih` as conditions: `ih` then needs a
state and a proof. Write the cases as `| zero => …` and `| succ k ih => …`. Placeholders:
`{S : Type} (Q : ℕ → S → Prop) (k : ℕ) (s : S)`.

| Before | After |
|---|---|
| `⊢ Q k s` | `⊢ Q 0 s`, `ih : ∀ (s : S), Q k s ⊢ Q (k + 1) s` |

**R22 · `rw [f]` for a recursive `f`** changes the **goal**: it does one turn of the recursion. The new state is
inside, `pours k (pour t)`, not outside. Placeholders: `{w : ℕ} (k : ℕ) (t : Tank w) (P : Tank w → Prop)`, and
`pours` from the guide.

| Before | After |
|---|---|
| `⊢ P (pours (k + 1) t)` | `⊢ P (pours k (pour t))` |

### Worked combination

**W3: an invariant for the tanks.** `pour_total` is the one-tick step (like Part 2), `pours_total` the induction
(like Part 3). In the case `succ`, after `rw [pours]`, the goal is `(pours n (pour t)).top + (pours n (pour t)).bot = c`.
That is `ih` at the state `pour t`, and it closes with `exact ih (pour t) (pour_total c t h)`.

---

## Part 4 · `mrun_b` (milestone 4)

Statement: `(mrun k s).b = s.b >>> k`. The same induction (R21, R22), and two facts about shifts.

**R23 · `rw [BitVec.ushiftRight_zero]`** changes the **goal**: a shift by 0 does nothing. Placeholders:
`{w : ℕ} (x : BitVec w)`.

| Before | After |
|---|---|
| `⊢ P (x >>> 0)` | `⊢ P x` |

**R24 · `rw [← BitVec.shiftRight_add]`** changes the **goal**: two right shifts become one. The lemma is
`x >>> (m + n) = x >>> m >>> n`, used right to left. The first shift comes first in the sum. Placeholders:
`{w : ℕ} (x : BitVec w) (m n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (x >>> m >>> n)` | `⊢ P (x >>> (m + n))` |

---

## Part 5 · `mul_correct`

Statement: `(mrun w ⟨0#w, x, y⟩).acc = x * y`. After `w` cycles `acc` holds the product. The invariant at the start
says that `p` is `x * y`; at the end `b` is zero, so only `acc` is left.

This is the case `k = w` of `mul_early` (Part 6): `y.isLt` proves `y.toNat < 2 ^ w` for every word `y : BitVec w`. You may
prove `mul_early` first, as a helper above `mul_correct`, and get both theorems from it. The entries here are for the
direct route, where R26 replaces the argument on numbers.

**R25 · `have h := e s hs`** changes the **context**: it adds a theorem at one state. `e : ∀ s, Q s → R s` needs the
state `s` and a proof `hs` of its condition. Placeholders: `{S : Type} (Q R : S → Prop) (s : S) (hs : Q s) (G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : R s ⊢ G` |

**R28 · `BitVec.zero_add`** changes the **goal**: adding to the zero word does nothing. As a term,
`BitVec.zero_add x` is a proof of `0#w + x = x`; that is how you give it to a theorem in R25. Placeholders:
`{w : ℕ} (x : BitVec w)`.

| Before | After |
|---|---|
| `⊢ P (0#w + x)` | `⊢ P x` |

**R26 · `rw [BitVec.ushiftRight_eq_zero hn] at h`** changes the **context**: a right shift by at least the width
leaves nothing. `hn : w ≤ n` is the proof that the shift is that long; for a shift by exactly `w` it is
`Nat.le_refl w`. Placeholders: `{w : ℕ} (x : BitVec w) (n : ℕ)`.

| Before | After |
|---|---|
| `h : P (x >>> n) ⊢ G` | `h : P 0#w ⊢ G` |

**R27 · `rw [BitVec.mul_zero, BitVec.add_zero] at h`** changes the **context**: a product with the zero word is
zero, and adding zero does nothing. Placeholders: `{w : ℕ} (x y : BitVec w)`.

| Before | After `rw [BitVec.mul_zero] at h` | After `rw [BitVec.add_zero] at h` |
|---|---|---|
| `h : P (x + y * 0#w) ⊢ G` | `h : P (x + 0#w) ⊢ G` | `h : P x ⊢ G` |

### Worked combination

**W4: from the invariant to the final state.** The tanks start with an empty `top`, and `hb` says that `bot` is empty
after `n` ticks. R25 with R28 gives `h`, `rw [hb] at h` puts the zero in, and R27 (the `add_zero` half) leaves the
goal itself.

---

## Part 6 · `mul_early`

Statement: if `y.toNat < 2 ^ k`, then `(mrun k ⟨0#w, x, y⟩).acc = x * y`. The proof of Part 5 with `k` cycles. R26 does
not apply, because `k` may be smaller than `w`; prove `y >>> k = 0#w` on numbers instead (R3, R7, R29, R14).

**R29 · `rw [Nat.div_eq_of_lt hn]`** changes the **goal**: a number divided by a larger one is 0. `hn : n < m` is
the proof that it is larger. Placeholders: `(n m : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (n / m)` | `⊢ P 0` |

---

## Traps

- **`rw [← hd]` without `generalize` (R15).** `rw` replaces every `b.toNat`, also the one inside `b.toNat / 2`. The goal
  then contains `(2 * (b.toNat / 2) + 0) / 2`, and `ring` cannot simplify that division.
- **`rw [BitVec.toNat_zero]` on a plain `0`** fails with "Did not find an occurrence of the pattern `(0#?m).toNat`",
  although the goal shows `BitVec.toNat 0`. Do R14's first step before it.
- **`rw [h] at hd ⊢` before the lowest bit is a remainder** fails: "Did not find an occurrence of the pattern
  `b.toNat % 2`". The goal must contain `decide (b.toNat % 2 = 1)`, so use `hb` first.
- **`|-` instead of `⊢`** in `rw [h] at hd |-` fails with "expected no space before", and the error is reported on the
  *next* line. With Mathlib imported, Lean reads the `|` as the start of an absolute value `|x|`. Write `⊢` (R12, R15).
- **`omega` does not finish milestone 1.** The goal multiplies two unknowns, `a.toNat * b.toNat`, and `omega` only does
  linear arithmetic.
- **`rw [split_b]` without arguments** in milestone 2 splits `(mstep s).a * (mstep s).b`, the first product it finds,
  not `s.a * s.b` (R18).
- **`ring` before `split`** leaves the goal with both `if`s in it: they are different unknowns to `ring`.
- **`induction k with` without `generalizing s`:** `ih` speaks only about the old `s`, so `ih (mstep s) …` fails with
  "Function expected at `ih`" (R21).
- **`k + 1` and `1 + k`.** After R24 in milestone 4 the goal is `s.b >>> (1 + k) = s.b >>> (k + 1)`. Finish with
  `rw [Nat.add_comm]`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a number as 2 · half + remainder | `have hd := Nat.div_add_mod n 2` | R1 |
| bit 0 → remainder | `rw [BitVec.getLsbD, Nat.testBit_zero]` | R2 |
| words equal → numbers equal | `apply BitVec.eq_of_toNat_eq` | R3 |
| `toNat` of `*` / `+` | `rw [BitVec.toNat_mul]` / `rw [BitVec.toNat_add]` | R4, R5 |
| `toNat` of `<<<` | `rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]` | R6 |
| `toNat` of `>>>` | `rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]` | R7 |
| `a ^ 1 → a` | `rw [pow_one]` | R8 |
| drop an inner `%` in a product / sum | `rw [Nat.mod_mul_mod]` / `rw [Nat.mod_add_mod]` | R9, R10 |
| even or odd | `cases Nat.mod_two_eq_zero_or_one n with` | R11 |
| rewrite in `hd` and the goal | rw [h] at hd ⊢ | R12 |
| an `if` with a known condition | `rw [if_pos (by decide)]` / `rw [if_neg (by decide)]` | R13 |
| number of the zero word | `rw [BitVec.ofNat_eq_ofNat, BitVec.toNat_zero]` | R14 |
| hide `n / 2` | generalize n / 2 = q at hd ⊢ | R15 |
| `a % n = b % n` → `a = b` | `congr 1` | R16 |
| algebra on `ℕ` or on words | `ring` | R17 |
| rewrite one chosen instance | `rw [e x y]` | R18 |
| one cycle → its fields | `rw [f]`, `dsimp only` | R19 |
| `if` → two goals | `split` | R20 |
| induction over the cycles | `induction k generalizing s with` | R21 |
| one turn of the recursion | `rw [f]` | R22 |
| shift by 0 / two shifts → one | `rw [BitVec.ushiftRight_zero]` / `rw [← BitVec.shiftRight_add]` | R23, R24 |
| a theorem at one state | `have h := e s hs` | R25 |
| all bits shifted out | `rw [BitVec.ushiftRight_eq_zero hn] at h` | R26 |
| `x + y * 0#w → x` | `rw [BitVec.mul_zero, BitVec.add_zero] at h` | R27 |
| `0#w + x = x` | `BitVec.zero_add x` | R28 |
| `n / m → 0` for `n < m` | `rw [Nat.div_eq_of_lt hn]` | R29 |
| see the state | infoview | |
