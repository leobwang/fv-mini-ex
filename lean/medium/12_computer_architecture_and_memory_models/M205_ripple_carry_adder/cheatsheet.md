# M205 · Ripple-carry adder equals BitVec +: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** the core library's machine words `BitVec w`,
their bits (`getLsbD`), the arithmetic carry `BitVec.carry`, and `BitVec.ofFnLE` from the Batteries library.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{w : Nat}` is any word width.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `BitVec w` | a word of `w` bits. `+` wraps around: it is addition mod `2 ^ w` |
| `x.getLsbD i` | bit `i` of `x`, a `Bool`. Bit 0 is the least significant ("Lsb"); the default ("D") is `false` when `i ≥ w` |
| `a ^^ b` | xor of two Bools. `a ^^ b ^^ c` is grouped to the left: `(a ^^ b) ^^ c` |
| `a.atLeastTwo b c` | `Bool.atLeastTwo a b c`: true when at least two of the three are; defined as `a && b \|\| a && c \|\| b && c` |
| `BitVec.carry i x y c` | the carry into bit `i` of `x + y + c`, defined with numbers: `x.toNat % 2^i + y.toNat % 2^i + c.toNat ≥ 2^i` |
| `BitVec.ofFnLE f` | the word whose bit `i` is `f i`, for `f : Fin w → Bool` ("LE": little endian, bit 0 first) |
| `↑⟨i, hi⟩` | the number `i`, packed into `Fin w` with its bound `hi : i < w` and cast back to `Nat`. It equals `i` by `rfl` |
| `if h : p then … else …` | an `if` whose `then` part may use the proof `h` of `p` (R10) |
| `BitVec.setWidth w (BitVec.ofBool c)` | the carry in `c` as a word: the 1-bit word `c`, resized to `w` bits. Same as `(BitVec.ofBool c).setWidth w` |
| `x.toNat`, `c.toNat` | the number a word stands for; `1` or `0` for a Bool |
| `decide p` | the Bool that says whether the proposition `p` holds |

---

## Part 1 · `rcCarry_eq`

Statement: `rcCarry x y c i = BitVec.carry i x y c`. The carry computed gate by gate (generate, or propagate
the previous carry) is the library's carry, which is defined by comparing numbers.

### Induction on the bit index

**R1 · `induction i with`** changes the **goal list**: one goal becomes two, and the second gains the
induction hypothesis `ih`. Write the cases as `| zero => …` and `| succ i ih => …`. Placeholders:
`(P : Nat → Prop) (i : Nat)`.

| Before | After |
|---|---|
| `i : Nat ⊢ P i` | `⊢ P 0`, `i : Nat, ih : P i ⊢ P (i + 1)` |

**R2 · `rw [f]`** changes the **goal**: a call of a recursive definition `f` becomes the right-hand side of
the clause that matches, one step only. Placeholders: `(x : BitVec w) (i : Nat)`, and `parity` defined in the
guide by `parity x 0 = false` and `parity x (i + 1) = x.getLsbD i ^^ parity x i`.

| Before | After |
|---|---|
| `⊢ P (parity x 0)` | `⊢ P false` |
| `⊢ P (parity x (i + 1))` | `⊢ P (x.getLsbD i ^^ parity x i)` |

**R3 · `rw [BitVec.carry_zero]`** changes the **goal**. The lemma is `BitVec.carry 0 x y c = c`: the carry into
bit 0 is the carry in. Placeholders: `(x y : BitVec w) (c : Bool)`.

| Before | After |
|---|---|
| `⊢ P (BitVec.carry 0 x y c)` | `⊢ P c` |

**R4 · `rw [BitVec.carry_succ]`** changes the **goal**: the carry into bit `i + 1` becomes the majority of the
two bits at `i` and the carry into bit `i`. Placeholders: `(x y : BitVec w) (c : Bool) (i : Nat)`.

| Before | After |
|---|---|
| `⊢ P (BitVec.carry (i + 1) x y c)` | `⊢ P ((x.getLsbD i).atLeastTwo (y.getLsbD i) (BitVec.carry i x y c))` |

### Facts about Bools

**R5 · `cases b`** changes the **goal list**: `b` may be any term of type `Bool`, not only a variable. Every
copy of it in the goal becomes `false` in the first goal and `true` in the second. Placeholders:
`(x : BitVec w) (i : Nat)`. To split on two terms at once: `cases a <;> cases b`.

| Before | After |
|---|---|
| `⊢ P (x.getLsbD i)` | `⊢ P false`, `⊢ P true` |

**R6 · `simp`** **closes** a Bool equation once enough of its inputs are `true` or `false`, for example
`(true && false || k && (true ^^ false)) = true.atLeastTwo false k` with `(k : Bool)` unknown.

### Worked combination

**W1: a recursive carry is the library carry.** The object is an incrementer: `allOnes x i` is the "and" of
the bits of `x` below `i`, and it is the carry into bit `i` of `x + 0 + 1`. After R1, the `succ` case goes
through R2, R4 and `rw [ih]`, and then only Bools are left:

```lean-goal
⊢ (BitVec.carry i x 0 true && x.getLsbD i) = (x.getLsbD i).atLeastTwo (BitVec.getLsbD 0 i) (BitVec.carry i x 0 true)
```

R5 on `x.getLsbD i` and R6 finish it. (`simp` knows that every bit of the word `0` is `false`.)

---

## Part 2 · `rcSum_eq_add`

Statement: `rcSum x y c = x + y + (BitVec.ofBool c).setWidth w`. The word of sum bits is the library's sum of
the two words and the carry in. With `c = false` this says `rcSum x y false = x + y`.

**R7 · `apply BitVec.eq_of_getLsbD_eq`, then `intro i hi`** changes the **goal and the context**. The lemma is
`(∀ i, i < w → x.getLsbD i = y.getLsbD i) → x = y`: words are equal when their bits below `w` are.
Placeholders: `(x y : BitVec w)`.

| Before | After `apply BitVec.eq_of_getLsbD_eq` | After `intro i hi` |
|---|---|---|
| `⊢ x = y` | `⊢ ∀ (i : Nat), i < w → x.getLsbD i = y.getLsbD i` | `i : Nat, hi : i < w ⊢ x.getLsbD i = y.getLsbD i` |

**R8 · `rw [BitVec.getLsbD_add_add_bool hi]`** changes the **goal**: bit `i` of a word sum with a carry in
becomes a xor of two bits and the library carry, grouped to the right. Placeholders:
`(x y : BitVec w) (c : Bool) (i : Nat) (hi : i < w)`.

| Before | After |
|---|---|
| `⊢ P ((x + y + BitVec.setWidth w (BitVec.ofBool c)).getLsbD i)` | `⊢ P (x.getLsbD i ^^ (y.getLsbD i ^^ BitVec.carry i x y c))` |

**R9 · `rw [BitVec.getLsbD_ofFnLE]`** changes the **goal**: bit `i` of `ofFnLE f` becomes `f` at `i`, inside an
`if` because `f` only accepts indices below `w`. Placeholders: `(f : Fin w → Bool) (i : Nat)`.

| Before | After |
|---|---|
| `⊢ P ((BitVec.ofFnLE f).getLsbD i)` | `⊢ P (if h : i < w then f ⟨i, h⟩ else false)` |

**R10 · `rw [dif_pos hi]`** changes the **goal**: an `if h : p then … else …` becomes its `then` part, given a
proof `hi : p`. Placeholders: `(f : Fin w → Bool) (i : Nat) (hi : i < w)`.

| Before | After |
|---|---|
| `⊢ P (if h : i < w then f ⟨i, h⟩ else false)` | `⊢ P (f ⟨i, hi⟩)` |

**R11 · `rw [Bool.xor_assoc]`** changes the **goal**. The lemma is `(a ^^ b ^^ c) = (a ^^ (b ^^ c))`.
Placeholders: `(a b c : Bool)`.

| Before | After |
|---|---|
| `⊢ P (a ^^ b ^^ c)` | `⊢ P (a ^^ (b ^^ c))` |

### Worked combination

**W2: a word given by `ofFnLE`, compared bit by bit.** The word whose bits are `!x.getLsbD i` is `~~~x`
(bitwise not). The states after R7, R9 and R10:

```lean-goal
⊢ (BitVec.ofFnLE fun i => !x.getLsbD ↑i).getLsbD i = (~~~x).getLsbD i
⊢ (if h : i < w then !x.getLsbD ↑⟨i, h⟩ else false) = (~~~x).getLsbD i
⊢ (!x.getLsbD ↑⟨i, hi⟩) = (~~~x).getLsbD i
```

`rw` and `rfl` see through `↑⟨i, hi⟩`; you do not have to remove it.

---

## Part 3 · `rcSum_value`

Statement: `(rcSum x y c).toNat + (rcCarry x y c w).toNat * 2 ^ w = x.toNat + y.toNat + c.toNat`. Read as
numbers, the sum word plus the carry out (weight `2 ^ w`) is the exact sum: nothing is lost. The two earlier
theorems turn this into a statement about `Nat`.

### From words to numbers

**R12 · `have hc := c.toNat_le`** changes the **context**: it adds the bound `c.toNat ≤ 1`, which `omega` does
not know for a Bool. The goal stays the same. Placeholders: `(c : Bool) (G : Prop)`. For a word `x : BitVec w`
you need no such step: `omega` knows `x.toNat < 2 ^ w` by itself.

| Before | After |
|---|---|
| `⊢ G` | `hc : c.toNat ≤ 1 ⊢ G` |

**R13 · `rw [BitVec.carry_width]`** changes the **goal**: the carry out of the whole word becomes a comparison
of numbers. Placeholders: `(x y : BitVec w) (c : Bool)`.

| Before | After |
|---|---|
| `⊢ P (BitVec.carry w x y c)` | `⊢ P (decide (x.toNat + y.toNat + c.toNat ≥ 2 ^ w))` |

**R14 · `rw [BitVec.toNat_add]`** changes the **goal**: `toNat` of a word sum becomes a sum of numbers mod
`2 ^ w`. Placeholders: `(x y : BitVec w)`. A sum of three words needs it twice.

| Before | After |
|---|---|
| `⊢ P (x + y).toNat` | `⊢ P ((x.toNat + y.toNat) % 2 ^ w)` |

**R15 · `BitVec.toNat_setWidth`, then `BitVec.toNat_ofBool`** change the **goal**: the carry-in word becomes
the number `c.toNat`, mod `2 ^ w`. Placeholders: `(c : Bool)`.

| Before | After `rw [BitVec.toNat_setWidth]` | After `rw [BitVec.toNat_ofBool]` |
|---|---|---|
| `⊢ P (BitVec.setWidth w (BitVec.ofBool c)).toNat` | `⊢ P ((BitVec.ofBool c).toNat % 2 ^ w)` | `⊢ P (c.toNat % 2 ^ w)` |

**R16 · `rw [← Nat.add_mod]`** changes the **goal**. The lemma is `(a + b) % n = (a % n + b % n) % n`; right to
left, the inner `%`s disappear. Placeholders: `(a b n : Nat)`.

| Before | After |
|---|---|
| `⊢ P ((a % n + b % n) % n)` | `⊢ P ((a + b) % n)` |

### Did it overflow?

**R17 · `by_cases h : p`** changes the **goal list**: the same goal twice, first with `h : p`, then with
`h : ¬p`. Placeholders: `(a b : Nat) (G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : a ≥ b ⊢ G`, `h : ¬a ≥ b ⊢ G` |

**R18 · `decide_eq_true h`, `decide_eq_false h`** change the **goal**: a decided comparison becomes `true` (from
`h : p`) or `false` (from `h : ¬p`). Then `Bool.toNat_true` and `Bool.toNat_false` give the number, `1` or `0`; `omega` needs this step too.
Placeholders: `(a b : Nat)`.

| Before | After `rw [decide_eq_… h]` | After `rw [Bool.toNat_…]` |
|---|---|---|
| `h : a ≥ b ⊢ P (decide (a ≥ b)).toNat` | `⊢ P true.toNat` | `⊢ P 1` |
| `h : ¬a ≥ b ⊢ P (decide (a ≥ b)).toNat` | `⊢ P false.toNat` | `⊢ P 0` |

**R19 · `rw [Nat.mod_eq_sub_mod h]`** changes the **goal**. The lemma is `a ≥ n → a % n = (a - n) % n`: it takes
one `n` off. Placeholders: `(a n : Nat) (h : a ≥ n)`.

| Before | After |
|---|---|
| `⊢ P (a % n)` | `⊢ P ((a - n) % n)` |

**R20 · `rw [Nat.mod_eq_of_lt]`** changes the **goal list**. The lemma is `a < n → a % n = a`, so the goal is
rewritten and a side goal `a < n` is added. Write `rw [Nat.mod_eq_of_lt (by omega)]` to prove the side goal
immediately. Placeholders: `(a n : Nat)`.

| Before | After |
|---|---|
| `⊢ P (a % n)` | `⊢ P a`, `⊢ a < n` |

### Worked combination

**W3: a `%` that wraps at most once.** For `ha : a < 2 * n`, the claim is
`a % n = if a ≥ n then a - n else a`. Split with R17. In the first case, R19 and then R20 give:

```lean-goal
⊢ (a - n) % n = if a ≥ n then a - n else a
⊢ a - n = if a ≥ n then a - n else a
```

The side goal of R20 is `a - n < n`; `omega` proves it from `ha` and `h`.

---

## Traps

- `rw` cannot rewrite under a binder. In `if h : i < w then … else false` the index `⟨i, h⟩` uses the bound
  `h`, so `rw` finds nothing to rewrite there with a lemma about bit `i`. Drop the `if` first (R10).
- Splitting on one input bit is not enough in Part 1: `simp` then stops at a goal such as
  `(y.getLsbD i || k && !y.getLsbD i) = (y.getLsbD i || k)`, with `k` the carry. Split on both bits.
- The sum bits in `rcSum` are grouped to the left, and R8 groups to the right. The two sides look equal but
  are not, until R11.
- `omega` treats `2 ^ w` as an unknown number, which is fine here. About `a % 2 ^ w` it only knows
  `a % 2 ^ w < 2 ^ w`, not how it relates to `a`. Remove every `%` first (R16, R19, R20).
- `omega` knows `x.toNat < 2 ^ w` for a word `x : BitVec w`, but not `c.toNat ≤ 1` for a Bool `c`. Add R12
  before you split. Without it, the side goal of R20 in the overflow case fails.
- `omega` does not evaluate `true.toNat` or `false.toNat`. Rewrite them to `1` and `0` first (R18).
- `rw [BitVec.toNat_add]` rewrites one sum. The inner `(x + y).toNat` needs a second one.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induct on the bit index | `induction i with \| zero => … \| succ i ih => …` | R1 |
| unfold a recursive definition one step | `rw [f]` | R2 |
| library carry at `0` / at `i + 1` | `rw [BitVec.carry_zero]` / `rw [BitVec.carry_succ]` | R3, R4 |
| Bool fact | `cases a <;> cases b <;> simp` | R5, R6 |
| words → bits | `apply BitVec.eq_of_getLsbD_eq; intro i hi` | R7 |
| bit `i` of `x + y + carry in` | `rw [BitVec.getLsbD_add_add_bool hi]` | R8 |
| bit `i` of `ofFnLE f` | `rw [BitVec.getLsbD_ofFnLE, dif_pos hi]` | R9, R10 |
| regroup a xor to the right | `rw [Bool.xor_assoc]` | R11 |
| `c.toNat ≤ 1` for `omega` | `have hc := c.toNat_le` | R12 |
| carry out → comparison | `rw [BitVec.carry_width]` | R13 |
| `toNat` of a sum / of the carry-in word | `rw [BitVec.toNat_add]` / `rw [BitVec.toNat_setWidth, BitVec.toNat_ofBool]` | R14, R15 |
| merge inner `%`s | `rw [← Nat.add_mod]` | R16 |
| overflow or not | `by_cases h : a ≥ b` | R17 |
| `(decide p).toNat → 1` / `→ 0` | `rw [decide_eq_true h, Bool.toNat_true]` / `rw [decide_eq_false h, Bool.toNat_false]` | R18 |
| take one `n` off a `%` / drop the `%` | `rw [Nat.mod_eq_sub_mod h]` / `rw [Nat.mod_eq_of_lt (by omega)]` | R19, R20 |
