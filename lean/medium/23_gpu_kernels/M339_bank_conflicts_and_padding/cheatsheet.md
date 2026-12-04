# M339 · Bank conflicts: odd strides and the +1 padding trick: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (E001–E033) and E176: `Nat` `/` and `%`, `Nat.add_mul_mod_self_left`, and the
topic's lane numbering (a warp is 32 lanes, `lane = threadIdx.x % 32`). **New here:** the shared-memory
bank model (`bank a = a % 32` on word addresses), "conflict-free" as `Function.Injective` over the 32
lanes, congruences `a ≡ b [MOD n]` and their cancellation laws, `Nat.Coprime`, and proof by
contradiction with a collision witness.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal. In entries that add a hypothesis, `P : Prop` is the whole goal
  and does not change; `k` only finishes the example.
- Placeholders are written as Lean binders: `(m n : ℕ)`, `{α β : Type}` (any types), `(i j : Fin m)`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `l : Fin 32` | a lane number 0, …, 31 |
| `↑l` | the lane as a natural number (`l.val`) |
| `Function.Injective f` | different inputs give different outputs: `∀ ⦃a b⦄, f a = f b → a = b` |
| `ConflictFree addr` | `Function.Injective fun l => bank (addr l)`: the 32 lanes hit 32 different banks |
| `(fun l => e) a` | the function applied to `a`, not yet reduced; it is `e` with `l := a` (R7, R8) |
| `a ≡ b [MOD n]` | `Nat.ModEq n a b`: same remainder, by definition `a % n = b % n` (R9) |
| `Odd n` | `∃ k, n = 2 * k + 1`; for `ℕ` the same as `n % 2 = 1` (R11) |
| `Nat.Coprime m n`, `m.Coprime n` | `m` and `n` share no factor: `m.gcd n = 1` (both spellings are the same thing) |
| `¬A` | `A → False` |
| `case mp`, `case mpr` | the `→` and the `←` direction of an `↔` (R1) |
| `0 = 16` (with `Fin 32` lanes) | the false equation `(0 : Fin 32) = 16` (R5, R6) |

---

## Part 1 · `strided_conflictFree_iff`

Statement: the strided warp read `smem[base + s * lane]` is conflict-free iff the stride `s` is odd.
(→) by contradiction: an even stride sends lanes 0 and 16 to the same bank, because `16 * s` is then a
multiple of 32. (←) two lanes with equal banks give `base + s·a ≡ base + s·b (mod 32)`; cancel `base`,
then cancel `s`, which is allowed because an odd `s` is coprime to `32 = 2^5`; two lanes below 32 that
are congruent mod 32 are equal.

### Two directions, and proof by contradiction

**R1 · `constructor`** on `A ↔ B` changes the **goal list**: one goal for each direction, named `mp`
(`A → B`) and `mpr` (`B → A`). Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R2 · `by_contra h`** changes the **goal and the context**: to prove `G`, assume `h : ¬G` and prove
`False`. Placeholders: `(G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : ¬G ⊢ False` |

### Unfolding and arithmetic

**R3 · `simp only [d]`** changes the **goal**: a defined name is replaced by its body. Placeholders:
`(x : ℕ)`, with the guide's `sq x = x * x`. Give several names at once: `simp only [d₁, d₂]`.

| Before | After |
|---|---|
| `⊢ P (sq x)` | `⊢ P (x * x)` |

**R4 · `omega`** **closes** a goal of linear arithmetic over `ℕ` or `ℤ`, using the hypotheses. It
understands `%` and `/` by a numeral, and a product with a numeral factor (`n * 4`). A product of two
variables (`s * ↑a`) is beyond it. Placeholders: `(m n : ℕ)`.

| Before | After |
|---|---|
| `h : n % 2 = 0 ⊢ (m + n * 4) % 8 = m % 8` | no goals |

### Injective functions

**R5 · `have e := hf hxy`** changes the **context**. A proof `hf : Function.Injective f` is a function:
given `hxy : f x = f y` it returns `x = y`. Lean finds `x` and `y` from the type of `hxy`.
Placeholders: `{α β : Type} (f : α → β) (x y : α)`.

| Before | After |
|---|---|
| `hf : Function.Injective f, hxy : f x = f y ⊢ P` | `e : x = y ⊢ P` |

**R6 · `exact absurd h hn`** **closes** any goal, from `h : A` and `hn : ¬A`. When `A` is a closed
statement about small numbers, such as `(1 : Fin 8) = 5`, write `hn` as `(by decide)`: `decide`
evaluates it and proves `¬A`. Placeholders: `(G : Prop)`.

| Before | After |
|---|---|
| `e : 1 = 5 ⊢ G` | no goals |

**R7 · `intro a b hab`** on `Function.Injective f` changes the **goal and the context**: `Injective`
is a `∀ a b, f a = f b → a = b`, so `intro` takes the two inputs and the equation. It sees through a
definition whose body is `Function.Injective …` (here the guide's `OneToOne`). When `f` is a `fun`,
`hab` is printed un-reduced. Placeholders: `(f : ℕ → ℕ)`, with `OneToOne f = Function.Injective fun n
=> f n + 1`.

| Before | After |
|---|---|
| `⊢ OneToOne f` | `a b : ℕ, hab : (fun n => f n + 1) a = (fun n => f n + 1) b ⊢ a = b` |

**R8 · `simp only [d] at h`** changes the **context**: R3 applied to the hypothesis `h`; it also
reduces `(fun n => …) a`. Use it to read a hypothesis; a lemma applied to `h` does not need it, since
Lean unfolds definitions when it checks an argument (R9). Placeholders: `(a b : ℕ)`.

| Before | After |
|---|---|
| `hab : (fun n => sq n) a = (fun n => sq n) b ⊢ P` | `hab : a * a = b * b ⊢ P` |

### Congruences

**R9 · `Nat.ModEq`**: `a ≡ b [MOD n]` is **by definition** `a % n = b % n`. So a proof of one is
accepted as a proof of the other, `have h' : a ≡ b [MOD n] := h` changes the **context**, and a lemma
that wants a congruence accepts `h` directly. Placeholders: `(n a b : ℕ)`.

| Before | After |
|---|---|
| `h : a % n = b % n ⊢ P` | `h' : a ≡ b [MOD n] ⊢ P` |

**R10 · `Nat.ModEq.add_left_cancel' c`** changes the **context**. The lemma is
`c + a ≡ c + b [MOD n] → a ≡ b [MOD n]`: a common summand on the left cancels. The `c` is explicit,
so you name the summand that goes. Placeholders: `(n a b c : ℕ)`.

| Before | After `have h' := Nat.ModEq.add_left_cancel' c h` |
|---|---|
| `h : c + a ≡ c + b [MOD n] ⊢ P` | `h' : a ≡ b [MOD n] ⊢ P` |

**R11 · `Nat.odd_iff`** is the lemma `Odd n ↔ n % 2 = 1`; `.mpr` turns a remainder fact into
`Odd n`. Placeholders: `(n : ℕ)`.

| Before | After `have h := Nat.odd_iff.mpr hn` |
|---|---|
| `hn : n % 2 = 1 ⊢ P` | `h : Odd n ⊢ P` |

**R12 · `Nat.coprime_two_left`** is the lemma `Nat.Coprime 2 n ↔ Odd n`; `.mpr` turns `Odd n` into
coprimality with 2. Placeholders: `(n : ℕ)`.

| Before | After `have h := Nat.coprime_two_left.mpr hn` |
|---|---|
| `hn : Odd n ⊢ P` | `h : Nat.Coprime 2 n ⊢ P` |

**R13 · `Nat.Coprime.pow_left k`** is the lemma `Nat.Coprime m n → Nat.Coprime (m ^ k) n`. Lean prints
`Nat.Coprime m n` as `m.Coprime n` when `m` is a variable. With a stated type, `m ^ k` may be written as
its value: `have h : Nat.Coprime 8 n := Nat.Coprime.pow_left 3 h2` is accepted, since `2 ^ 3`
computes to `8` (W3). Placeholders: `(m n k : ℕ)`.

| Before | After `have h := Nat.Coprime.pow_left k hm` |
|---|---|
| `hm : m.Coprime n ⊢ P` | `h : (m ^ k).Coprime n ⊢ P` |

**R14 · `Nat.ModEq.cancel_left_of_coprime`** is the lemma
`m.gcd c = 1 → c * a ≡ c * b [MOD m] → a ≡ b [MOD m]`: a factor coprime to the modulus cancels.
`Nat.Coprime m c` is by definition `m.gcd c = 1`, so it fits the first argument. The factor must be on
the **left** of each product. Placeholders: `(m a b c : ℕ)`.

| Before | After `have h' := Nat.ModEq.cancel_left_of_coprime hc h` |
|---|---|
| `hc : m.Coprime c, h : c * a ≡ c * b [MOD m] ⊢ P` | `h' : a ≡ b [MOD m] ⊢ P` |

### From a congruence to equal lanes

**R15 · `Nat.ModEq.eq_of_lt_of_lt`** is the lemma `a ≡ b [MOD m] → a < m → b < m → a = b`: below the
modulus, a remainder is the number itself. For `i : Fin m`, the bound is `i.isLt : ↑i < m`.
Placeholders: `(m : ℕ) (i j : Fin m)`.

| Before | After `have e := Nat.ModEq.eq_of_lt_of_lt h i.isLt j.isLt` |
|---|---|
| `h : ↑i ≡ ↑j [MOD m] ⊢ P` | `e : ↑i = ↑j ⊢ P` |

**R16 · `apply Fin.ext`** changes the **goal**: two elements of `Fin n` are equal when their values in
`ℕ` are. Placeholders: `(n : ℕ) (i j : Fin n)`.

| Before | After |
|---|---|
| `⊢ i = j` | `⊢ ↑i = ↑j` |

### Worked combinations (W1–W4, on objects that are not the exercise's)

**W1 · not injective: two inputs with the same value.** Squares mod 5: `1·1 % 5 = 1 = 4·4 % 5`.
`intro hf` (a `¬` is a `→ False`), prove the collision `hcol` (here by `decide`), then R5 and R6 in one
line: `exact absurd (hf hcol) (by decide)`.

```lean-goal
⊢ ¬Function.Injective fun x => ↑x * ↑x % 5
⊢ False
```

**W2 · cancel an offset, then a factor, mod 9.** From `h : (c + 2 * a) % 9 = (c + 2 * b) % 9`:
`have h1 : 2 * a ≡ 2 * b [MOD 9] := Nat.ModEq.add_left_cancel' c h` (R9 and R10 together: `h` is
accepted as a congruence), then `exact Nat.ModEq.cancel_left_of_coprime (by norm_num) h1` (R14; `norm_num`
proves `Nat.gcd 9 2 = 1`). The goal stays the same while the context grows:

```lean-goal
⊢ a ≡ b [MOD 9]
```

**W3 · odd means coprime to a power of two.** R11 → R12 → R13 with `k = 3`; the goal is stated with
`8`, and `exact Nat.Coprime.pow_left 3 h2` is accepted because `2 ^ 3` computes to `8`.

```lean-goal
⊢ Nat.Coprime 8 n
```

**W4 · congruent indices of `Fin 8` are equal.** R16, then R15 as the `exact`:

```lean-goal
⊢ i = j
⊢ ↑i = ↑j
```

---

## Part 2 · `column_read_padding`

Statement: the shared-memory matrix transpose (NVIDIA's `transpose.cu`, `TILE_DIM = 32`) writes a
tile by rows and reads it by columns, `tile[threadIdx.x][threadIdx.y + j]`: lane `l` reads
`tile[l][c]`. With the padded pitch 33 (`transposeNoBankConflicts`, `tile[TILE_DIM][TILE_DIM+1]`)
the read is conflict-free; with pitch 32 (`transposeCoalesced`) every lane hits bank `bank c`.
Padding works because `33` is odd: the column read is a strided read with stride = pitch, so Part 1
applies. Split the `∧` with `refine ⟨?_, ?_⟩` (TACTIC_STATES).

**R17 · `exact h.2 hb`** **closes** the goal `A` from `h : A ↔ B` and `hb : B`. `h.2` is `h.mpr : B → A`,
and `h.1` (`h.mp`) goes the other way. The `h` can be a theorem applied to arguments,
`(thm x y).2 hb`. `exact` compares types up to unfolding definitions, so the goal only has to unfold to
the same term as `A` (W5). Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `h : A ↔ B, hb : B ⊢ A` | no goals |

**R18 · `rw [Nat.add_mul_mod_self_left]`** changes the **goal**. The lemma is
`(x + y * z) % y = x % y`: a multiple of the modulus, written `modulus * z` on the right of a sum,
drops out. The rewrite hits the first `(x + y * z) % y` in the goal; a plain `c % 32` does not fit
(`c` is not a sum). Placeholders: `(x y z : ℕ)`.

| Before | After |
|---|---|
| `⊢ P ((x + y * z) % y)` | `⊢ P (x % y)` |

**W5 · `exact` an `↔` theorem at a function that unfolds to the same thing.** The guide proves
`evenAt_shifted_iff k : EvenAt (shifted k) ↔ k % 2 = 0`, with `shifted k n = k + 2 * n`. The goal is
about `fun n => evenSlot n (2 * k)`, and `evenSlot n k = k + 2 * n` takes its arguments in the other
order. Both unfold to `fun n => 2 * k + 2 * n`, so
`exact (evenAt_shifted_iff (2 * k)).2 (by omega)` closes it:

```lean-goal
⊢ EvenAt fun n => evenSlot n (2 * k)
```

---

## Traps

- `decide` cannot prove Part 1: `base` and `s` are variables ("Expected type must not contain free
  variables"). `omega` cannot either: after unfolding, the lanes appear as `s * ↑a`, a product of two
  variables. The cancellation of `s` is number theory (R14), not arithmetic.
- `simp`, `simp_all`, `grind`, `aesop`, `norm_num`, `exact?` and `try?` all fail on both theorems.
  On Part 1 they fail even when told to unfold `ConflictFree`, `bank`, `strided`.
- Part 2 has a second route: `simp [ConflictFree, bank, tileAddr, Function.Injective, Fin.ext_iff]`
  then `omega` closes it with no Part 1. That works only because the stride is the numeral 33, so
  `33 * ↑a` is linear. It proves the one pitch 33; Part 1 is the reason padding works for every odd
  pitch, and it has no such shortcut (`s * ↑a` is a product of two variables).
- `omega` also fails at the end of (←) on `h2 : ↑a ≡ ↑b [MOD 32]`: it does not unfold `≡`. Use R16, R15.
- In (→), `omega` needs the lanes as numbers: unfold `bank` and `strided` first (R3). The goal then
  shows `s * ↑0` and `s * ↑16`, which `omega` reads as `0` and `16 * s`.
- `by_contra hs` gives `hs : ¬s % 2 = 1`, not `s % 2 = 0`. `omega` uses it as it is.
- `h hcol` is `(0 : Fin 32) = 16`, printed `0 = 16`. It is false, but it is not `False`: close the goal
  with `absurd … (by decide)` (R6).
- `Nat.ModEq.cancel_left_of_coprime` wants `c * a` with the factor on the left, which is why the
  spec writes `s * l.val`. With `a * c` you would need `Nat.ModEq.cancel_right_of_coprime`.
- `Nat.Coprime.pow_left 5 …` has type `Nat.Coprime (2 ^ 5) s`. State the `have` with `32`, and Lean
  accepts it (R13); without a stated type, `hc` keeps the `2 ^ 5`, which still works in R14.
- `exact Fin.ext h` needs `h : ↑a = ↑b`; a congruence `↑a ≡ ↑b [MOD 32]` is not enough (R15 first).
- Part 2: `exact (strided_conflictFree_iff c 33).2 rfl` works because `fun l => tileAddr 33 ↑l c` and
  `strided c 33` unfold to the same function. `rw [strided_conflictFree_iff]` fails: the goal does
  not literally contain `ConflictFree (strided _ _)`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| split `A ↔ B` | `constructor` | R1 |
| prove by contradiction | `by_contra h` | R2 |
| unfold a definition (goal / hypothesis) | `simp only [d]` / `simp only [d] at h` | R3, R8 |
| linear `ℕ` arithmetic with `%` by a numeral | `omega` | R4 |
| use `hf : Function.Injective f` | `hf hxy : x = y` | R5 |
| close any goal from `h : A`, `¬A` decidable | `exact absurd h (by decide)` | R6 |
| prove `Function.Injective f` | `intro a b hab` | R7 |
| `a % n = b % n` as `a ≡ b [MOD n]` | use it as is | R9 |
| cancel `c +` in a congruence | `Nat.ModEq.add_left_cancel' c h` | R10 |
| `n % 2 = 1` → `Odd n` → `Nat.Coprime 2 n` | `Nat.odd_iff.mpr`, `Nat.coprime_two_left.mpr` | R11, R12 |
| coprime to `m` → coprime to `m ^ k` | `Nat.Coprime.pow_left k h` | R13 |
| cancel a coprime factor `c *` | `Nat.ModEq.cancel_left_of_coprime hc h` | R14 |
| congruent and both `< m` → equal | `Nat.ModEq.eq_of_lt_of_lt h i.isLt j.isLt` | R15 |
| `i = j` in `Fin n` → `↑i = ↑j` | `apply Fin.ext` | R16 |
| use the `←` of an `↔` theorem | `exact (thm x y).2 hb` | R17 |
| `(x + y * z) % y` → `x % y` | `rw [Nat.add_mul_mod_self_left]` | R18 |
| split `A ∧ B` | `refine ⟨?_, ?_⟩` | TACTIC_STATES |
| see the state | infoview | |
