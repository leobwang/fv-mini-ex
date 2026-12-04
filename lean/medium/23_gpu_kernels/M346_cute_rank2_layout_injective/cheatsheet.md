# M346 · CuTe rank-2 layouts: non-overlapping strides are injective: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (E001–E033), E176 (`Nat` `/` and `%`, `Nat.add_mul_div_left`) and M339
(`Function.Injective`, a collision witness). **New here:** CuTe `(shape):(stride)` layouts as
functions on `Fin s0 × Fin s1`; opening an injectivity goal on pairs; reading the outer coordinate of an
offset by division and the inner one by cancellation; equal pairs from equal coordinates (`Prod.ext`,
`Fin.ext`); `0 < n` from an element of `Fin n` (`Fin.pos`); composing injective functions with `Prod.swap`; building `Fin` elements for a collision.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal. In entries that add a hypothesis, `P : Prop` is the whole goal
  and does not change; `k` or `c` only finishes the example.
- Placeholders are written as Lean binders: `(m n : ℕ)`, `{α β : Type}` (any types), `(i : Fin n)`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin s0 × Fin s1` | coordinates `(c0, c1)` with `c0 < s0` and `c1 < s1` |
| `(s0, s1):(d0, d1)` | CuTe's notation for a layout: shape `(s0, s1)`, stride `(d0, d1)` |
| `layout s0 s1 d0 d1` | the CuTe layout `(s0, s1):(d0, d1)`: `(c0, c1) ↦ d0 * c0 + d1 * c1` |
| `c.1`, `c.2` | the first and second component of the pair `c` (mode 0 and mode 1) |
| `↑a0` | the coordinate `a0 : Fin s0` as a natural number (`a0.val`) |
| `a0.isLt` | the proof `↑a0 < s0` that every `a0 : Fin s0` carries |
| `⟨k, ⋯⟩` | the element `k` of `Fin n`; `⋯` hides the proof of `k < n` |
| `Function.Injective f` | different inputs give different outputs: `∀ ⦃a b⦄, f a = f b → a = b` |
| `g ∘ f` | the composition, `(g ∘ f) x = g (f x)` |
| `Prod.swap` | `Prod.swap (x, y) = (y, x)` |
| `x / y`, `x % y` | `Nat` quotient (rounded down) and remainder |
| `¬A` | `A → False` |

---

## Part 1 · `layout_injective`

Statement: if `0 < d0` and `d0 * (s0 - 1) < d1`, the layout `(s0, s1):(d0, d1)` is injective. In words:
the inner mode's offsets `d0 * c0` all lie in `[0, d1)`, so the offset `d0 * c0 + d1 * c1` is a
"remainder plus `d1` times a quotient". Dividing by `d1` reads off `c1`; then `d0 * c0` is what is
left, and `d0 > 0` cancels.

### Opening an injectivity goal on pairs

**R1 · `rintro ⟨a0, a1⟩ ⟨b0, b1⟩ hab`** on `Function.Injective f` changes the **goal and the context**.
`Injective f` is `∀ a b, f a = f b → a = b`; with pair inputs, the patterns `⟨a0, a1⟩` take each pair
apart as it comes in. Placeholders: `{α β γ : Type} (f : α × β → γ)`.

| Before | After |
|---|---|
| `⊢ Function.Injective f` | `a0 : α, a1 : β, b0 : α, b1 : β, hab : f (a0, a1) = f (b0, b1) ⊢ (a0, a1) = (b0, b1)` |

**R2 · `simp only [d] at h`** changes the **context**: the definition `d` is unfolded in `h`, and
`(x, y).1`, `(x, y).2` are computed. Placeholders: `(w r q r' q' : ℕ)`, with the guide's
`tick w p = p.1 + w * p.2`.

| Before | After |
|---|---|
| `h : tick w (r, q) = tick w (r', q') ⊢ P` | `h : r + w * q = r' + w * q' ⊢ P` |

### Bounding a scaled index

**R3 · `Nat.le_sub_one_of_lt`** is the lemma `a < b → a ≤ b - 1`. Fed `i.isLt : ↑i < n`, it gives the
largest value of a `Fin n` index. Placeholders: `(n : ℕ) (i : Fin n)`.

| Before | After `have h := Nat.le_sub_one_of_lt i.isLt` |
|---|---|
| `i : Fin n ⊢ P` | `h : ↑i ≤ n - 1 ⊢ P` |

**R4 · `Nat.mul_le_mul_left k`** is the lemma `m ≤ n → k * m ≤ k * n`. The factor `k` is the explicit
argument and goes on the left. Placeholders: `(k m n : ℕ)`.

| Before | After `have h := Nat.mul_le_mul_left k hmn` |
|---|---|
| `hmn : m ≤ n ⊢ P` | `h : k * m ≤ k * n ⊢ P` |

**R5 · `lt_of_le_of_lt`** is the lemma `a ≤ b → b < c → a < c`. Placeholders: `(a b c : ℕ)`.

| Before | After `have h := lt_of_le_of_lt hab hbc` |
|---|---|
| `hab : a ≤ b, hbc : b < c ⊢ P` | `h : a < c ⊢ P` |

**R6 · `Nat.zero_lt_of_lt`** is the lemma `a < b → 0 < b`: anything above some number is positive.
Placeholders: `(a b : ℕ)`.

| Before | After `have h := Nat.zero_lt_of_lt hab` |
|---|---|
| `hab : a < b ⊢ P` | `h : 0 < b ⊢ P` |

### Reading the outer coordinate: divide both sides

**R7 · `have e : g x = g y := by rw [hxy]`** changes the **context**: it applies the same operation to
both sides of `hxy : x = y`. Inside, `rw [hxy]` turns every `x` into `y`, which leaves `g y = g y`, and
`rw` closes that by itself. Placeholders: `(x y d : ℕ)`, with `g` the division by `d`.

| Before | After |
|---|---|
| `hxy : x = y ⊢ P` | `e : x / d = y / d ⊢ P` |

**R8 · `rw [Nat.add_mul_div_left _ _ hy]`** changes the **goal** (or, with `at e`, the hypothesis
`e`). The lemma is `Nat.add_mul_div_left x z : 0 < y → (x + y * z) / y = x / y + z`: a multiple of the
divisor, written `y * z` on the right of a sum, comes out of the quotient. The `_ _` let `rw` find `x`
and `z`; it fixes them at the **first** match and rewrites only that term. In Part 1, `e` has two
quotients, `(d0 * ↑a0 + d1 * ↑a1) / d1` and `(d0 * ↑b0 + d1 * ↑b1) / d1`. The first `rw` hits the
left one (it comes first), and the right one has different summands, so a second `rw` is needed (W1).
Placeholders: `(x y z : ℕ) (hy : 0 < y)`.

| Before | After |
|---|---|
| `⊢ P ((x + y * z) / y)` | `⊢ P (x / y + z)` |

**R9 · `rw [Nat.div_eq_of_lt hab]`** changes the **goal**. The lemma is `a < b → a / b = 0`. Placeholders:
`(a b : ℕ) (hab : a < b)`.

| Before | After |
|---|---|
| `⊢ P (a / b)` | `⊢ P 0` |

**R10 · `omega`** **closes** a goal of linear arithmetic over `ℕ` or `ℤ`, using the hypotheses. Here it
finishes `0 + m = 0 + n ⊢ m = n`, and in Part 2 it proves the side conditions `1 * (s0 - 1) < s0`
(from `hs0 : 0 < s0`); in Part 3 it proves the `Fin` bounds such as `s0 - 1 < s0` and `1 < s0` (from `hs : 2 ≤ s0`).
Placeholders: `(m n : ℕ)`.

| Before | After |
|---|---|
| `e : 0 + m = 0 + n ⊢ m = n` | no goals |

### Reading the inner coordinate: cancel

**R11 · `rw [h] at h'`** changes the **context**: the left side of `h` is replaced by its right side
inside `h'`. Placeholders: `(a b c : ℕ) (h : a = b)`.

| Before | After |
|---|---|
| `h : a = b, h' : c + a = 7 ⊢ P` | `h : a = b, h' : c + b = 7 ⊢ P` |

**R12 · `Nat.add_right_cancel`** is the lemma `n + m = k + m → n = k`: an equal last summand cancels.
Placeholders: `(n m k : ℕ)`.

| Before | After `have e := Nat.add_right_cancel h` |
|---|---|
| `h : n + m = k + m ⊢ P` | `e : n = k ⊢ P` |

**R13 · `Nat.eq_of_mul_eq_mul_left`** is the lemma `0 < n → n * m = n * k → m = k`: a positive factor on
the left cancels. Placeholders: `(n m k : ℕ) (hn : 0 < n)`.

| Before | After `have e := Nat.eq_of_mul_eq_mul_left hn h` |
|---|---|
| `hn : 0 < n, h : n * m = n * k ⊢ P` | `e : m = k ⊢ P` |

### Equal pairs from equal coordinates

**R14 · `Fin.ext`** is the lemma `↑i = ↑j → i = j`: two elements of `Fin n` are equal when their values
in `ℕ` are. Placeholders: `(n : ℕ) (i j : Fin n)`.

| Before | After `exact Fin.ext h` |
|---|---|
| `h : ↑i = ↑j ⊢ i = j` | no goals |

**R15 · `Prod.ext`** is the lemma `p.1 = q.1 → p.2 = q.2 → p = q`. On `(a0, a1) = (b0, b1)` its two
inputs are `a0 = b0` and `a1 = b1`; with `Fin` coordinates, each is a `Fin.ext` (R14). Placeholders:
`{α β : Type} (a0 b0 : α) (a1 b1 : β)`.

| Before | After `exact Prod.ext h0 h1` |
|---|---|
| `h0 : a0 = b0, h1 : a1 = b1 ⊢ (a0, a1) = (b0, b1)` | no goals |

### Worked combinations (W1–W3, on objects that are not the exercise's)

**W1 · a clock tick `r + w * q` with `r < w` determines `q`.** R6 gives `hw : 0 < w`, R7 divides both
sides of `h`, then R8 twice: the first `rw` rewrites the left quotient, the second the right one.
R9 twice and R10 finish. The goal stays `q = q'`; the hypothesis `e` changes:

| Step | State |
|---|---|
| `have e : … := by rw [h]` (R7) | `e : (r + w * q) / w = (r' + w * q') / w ⊢ q = q'` |
| first `rw [Nat.add_mul_div_left _ _ hw] at e` (R8) | `e : r / w + q = (r' + w * q') / w ⊢ q = q'` |
| second `rw [Nat.add_mul_div_left _ _ hw] at e` (R8) | `e : r / w + q = r' / w + q' ⊢ q = q'` |
| `rw [Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr'] at e` (R9) | `e : 0 + q = 0 + q' ⊢ q = q'` |

**W2 · a scaled index stays below a bound.** For `i : Fin n` and `h : 3 * (n - 1) < m`, one line:
`exact lt_of_le_of_lt (Nat.mul_le_mul_left 3 (Nat.le_sub_one_of_lt i.isLt)) h` (R3 → R4 → R5).

```lean-goal
⊢ 3 * ↑i < m
```

**W3 · once the quotients agree, the remainders do too.** From `hq : q = q'` and
`h : 2 * r + w * q = 2 * r' + w * q'`: `rw [hq] at h` (R11), then
`exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel h)` (R12, R13).

| Before | After `rw [hq] at h` |
|---|---|
| `h : 2 * r + w * q = 2 * r' + w * q' ⊢ r = r'` | `h : 2 * r + w * q' = 2 * r' + w * q' ⊢ r = r'` |

---

## Part 2 · `left_right_injective`

Statement: LayoutLeft `(s0, s1):(1, s0)` and LayoutRight `(s0, s1):(s1, 1)` are injective, for every
`s0`, `s1`. Read mode 0 (`c0`) as the row and mode 1 (`c1`) as the column of an `s0 × s1` matrix.
LayoutLeft stores entry `(c0, c1)` at `c0 + s0 * c1`: the entries of one column are adjacent, so it is
**column-major** (Fortran order). LayoutRight stores it at `s1 * c0 + c1`: the entries of one row are
adjacent, so it is **row-major** (C order). CuTe enumerates coordinates **colexicographically**, with
`c0` changing fastest (`(0,0), (1,0), …, (s0-1,0), (0,1), …`), so mode 0 is the innermost mode and
LayoutLeft is CuTe's default.

There is no hypothesis `0 < s0`. Part 1's side condition `1 * (s0 - 1) < s0` needs it (at `s0 = 0` it
is false), but when `s0 = 0` there are no coordinates and injectivity holds for free. So open the goal
with `intro x y hxy` first (R1 without the patterns): the coordinate `x` itself proves `0 < s0` (R17).
LayoutLeft is then Part 1 applied to `hxy`. LayoutRight is not: its inner stride `s1` is the big one, and
Part 1 would need `s1 * (s0 - 1) < 1`. But LayoutRight is LayoutLeft of the swapped shape `(s1, s0)`,
read through `Prod.swap`. Split the `∧` with `refine ⟨?_, ?_⟩` (TACTIC_STATES).

**R16 · `exact thm x y hx hy`** **closes** the goal when `thm`'s conclusion unfolds to it. `exact`
compares types up to unfolding definitions, so `Q alias5` is accepted for `Q (lin 1 5)` when
`alias5 = lin 1 5`. `Nat.one_pos : 0 < 1`; `(by omega)` proves a side condition on the spot (R10).
Placeholders: `(Q : (ℕ → ℕ) → Prop)` and `thm : ∀ a b, 0 < a → a * 4 < b → Q (lin a b)`.

| Before | After `exact thm 1 5 Nat.one_pos (by omega)` |
|---|---|
| `⊢ Q alias5` | no goals |

**R17 · `i.pos`** (the lemma `Fin.pos : (i : Fin n) → 0 < n`) changes the **context**. `Fin 0` has no
elements, so any `i : Fin n` shows that `n` is positive. On a pair `x : Fin s0 × Fin s1`, write
`x.1.pos : 0 < s0` and `x.2.pos : 0 < s1`. Placeholders: `(n : ℕ) (i : Fin n)`.

| Before | After `have h := i.pos` |
|---|---|
| `i : Fin n ⊢ P` | `h : 0 < n ⊢ P` |

**R18 · `funext c`** changes the **goal and the context**: two functions are equal when they agree at
every input. Placeholders: `{α β : Type} (f g : α → β)`.

| Before | After |
|---|---|
| `⊢ f = g` | `c : α ⊢ f c = g c` |

**R19 · `simp [d]` on `(g ∘ Prod.swap) c`** changes the **goal**: it unfolds `d`, computes the
composition and the swap (`(g ∘ Prod.swap) c` is `g (c.2, c.1)`), takes the pair apart, and drops `1 *`.
Placeholders: `(c : ℕ × ℕ)`, with the guide's `wt p = 1 * p.1 + 3 * p.2`.

| Before | After |
|---|---|
| `⊢ P ((wt ∘ Prod.swap) c)` | `⊢ P (c.2 + 3 * c.1)` |

**R20 · `rw [add_comm]`** **closes** `a + b = b + a`. The lemma `add_comm : a + b = b + a` is fixed at
the first sum (the left side) and turns it around; both sides are then the same, and `rw` closes the
goal. `simp` does not do this step: it leaves the two orders as they are. Placeholders: `(a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ a + b = b + a` | no goals |

**R21 · `Function.Injective.comp`** is the lemma `Injective g → Injective f → Injective (g ∘ f)`, used
with dot notation: `hg.comp hf`. Note the order: the function applied **last** comes first.
Placeholders: `{α β γ : Type} (g : β → γ) (f : α → β)`.

| Before | After `exact hg.comp hf` |
|---|---|
| `hg : Function.Injective g, hf : Function.Injective f ⊢ Function.Injective (g ∘ f)` | no goals |

**R22 · `Prod.swap_injective`** is the fact `Function.Injective Prod.swap`. Placeholders:
`{α β : Type}`.

| Before | After `exact Prod.swap_injective` |
|---|---|
| `⊢ Function.Injective Prod.swap` | no goals |

**W4 · a function equals another read through `Prod.swap`.** With `code p = 2 ^ p.1 + 3 ^ p.2` and
`edoc p = 3 ^ p.1 + 2 ^ p.2`: `funext c` (R18), `simp [edoc, code]` (R19), `rw [add_comm]` (R20).

```lean-goal
⊢ edoc = code ∘ Prod.swap
⊢ edoc c = (code ∘ Prod.swap) c
⊢ 3 ^ c.1 + 2 ^ c.2 = 2 ^ c.2 + 3 ^ c.1
```

**W5 · … so it is injective when `code` is.** `rw [edoc_eq]` replaces the function, then
`exact hcode.comp Prod.swap_injective` (R21, R22).

```lean-goal
⊢ Function.Injective edoc
⊢ Function.Injective (code ∘ Prod.swap)
```

**W6 · a theorem that needs `0 < n`, used where no hypothesis gives it.** With
`dblInj (n : ℕ) (hn : 0 < n) : Injective fun i : Fin n => 2 * ↑i`: `intro x y hxy`, `have hn := x.pos` (R17),
`exact dblInj n hn hxy` (R16). The goal stays `x = y`; the context gains `hn`:

```lean-goal
⊢ Function.Injective fun i => 2 * ↑i
⊢ x = y
```

---

## Part 3 · `hypotheses_needed`

Statement: for `2 ≤ s0`, the layouts `(s0, 2):(d0, d0 * (s0 - 1))` and `(s0, 2):(0, d1)` are not
injective. The first shows that `<` in Part 1 cannot become `≤`: the last inner coordinate `(s0 - 1, 0)`
and the first outer one `(0, 1)` both land at `d0 * (s0 - 1)`. The second shows that `0 < d0` is
needed even though `0 * (s0 - 1) < d1` holds for every `d1 > 0`: `(0, 0)` and `(1, 0)` both land at `0`.

**R23 · `intro hf`** on `¬A` changes the **goal and the context**: `¬A` is `A → False`, so `intro`
assumes `A`. Placeholders: `(A : Prop)`.

| Before | After |
|---|---|
| `⊢ ¬A` | `hf : A ⊢ False` |

**R24 · `⟨k, by omega⟩ : Fin n`** builds the element `k` of `Fin n` from the number `k` and a proof of
`k < n`. Inside a `have`, `by omega` sees the hypotheses (here `hn : 2 ≤ n`). Lean prints the result as
`⟨k, ⋯⟩`. In a pair whose type is known, numerals such as `0`, `1` in `Fin 2` need no proof.
Placeholders: `(n : ℕ) (hn : 2 ≤ n) (P : Fin n → Prop)`.

| Before | After `exact h ⟨n - 1, by omega⟩` |
|---|---|
| `h : ∀ (i : Fin n), P i ⊢ P ⟨n - 1, ⋯⟩` | no goals |

**R25 · `have e := hf hcol`** changes the **context**. A proof `hf : Function.Injective f` is a
function: given `hcol : f x = f y` it returns `x = y`. Placeholders: `{α β : Type} (f : α → β) (x y : α)`.

| Before | After |
|---|---|
| `hf : Function.Injective f, hcol : f x = f y ⊢ P` | `e : x = y ⊢ P` |

**R26 · `simp at e`** **closes** the goal when `e` simplifies to `False`. On an equation of pairs `simp`
compares the components (`Prod.mk.injEq`), and it decides `0 = 1` in `Fin 2` and `⟨0, ⋯⟩ = ⟨1, ⋯⟩`
in `Fin n` (`Fin.mk.injEq`). One false component makes `e` `False`. Placeholders: `(n : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `e : (⟨0, ⋯⟩, 0) = (⟨0, ⋯⟩, 1) ⊢ G` | no goals |

**W7 · not injective: halving on `Fin n` sends `0` and `1` to `0`.** `intro hf` (R23), `have hcol`
with `⟨0, by omega⟩` and `⟨1, by omega⟩` (R24, proved by `simp`), `have e := hf hcol` (R25),
`simp at e` (R26):

```lean-goal
⊢ ¬Function.Injective fun i => ↑i / 2
⊢ False
```

---

## Traps

- `simp`, `simp_all`, `aesop`, `grind`, `norm_num`, `decide`, `omega`, `linarith`, `nlinarith`,
  `positivity`, `fun_prop`, `exact?` and `try?` all fail on each of the three theorems; `simp`,
  `simp_all`, `grind` and `aesop` fail even when told to unfold `layout`, `layoutLeft`, `layoutRight`
  and `Function.Injective`. `decide` does close the concrete `¬Function.Injective (layout 2 2 1 1)`,
  which is why Part 3 is stated for every `s0 ≥ 2`.
- `omega` cannot read off `↑a1 = ↑b1` from `hab`, `ha`, `hb`: it treats `d1 * ↑a1` as an unknown of its
  own, unrelated to `↑a1`. It does finish the last step `0 + ↑a1 = 0 + ↑b1`.
- `nlinarith [a0.isLt]` does not find the bound `d0 * ↑a0 < d1` either (the `s0 - 1` is `Nat`
  subtraction); build it with R3 → R4 → R5.
- One `rw [Nat.add_mul_div_left _ _ hd1] at e` rewrites only the left quotient (R8). Without the second
  one, `Nat.div_eq_of_lt hb` finds no `d0 * ↑b0 / d1` to rewrite ("Did not find an occurrence of the
  pattern d0 * ↑b0 / d1").
- The bound needs `0 < d0` nowhere, but the cancellation does: with `d0 = 0` every inner coordinate lands
  at `0` (Part 3). `Nat.eq_of_mul_eq_mul_left h0` is where `h0` is used.
- `↑a0 ≤ s0 - 1` is `Nat` subtraction. It is fine here because `a0 : Fin s0` forces `s0 ≥ 1`; R3 takes
  `a0.isLt` and handles it.
- Plain `intro x y hxy` also works, but leaves `x y : Fin s0 × Fin s1` whole, and `simp only [layout]`
  then shows `x.1`, `x.2`; `rintro ⟨a0, a1⟩ ⟨b0, b1⟩ hab` names the four coordinates at once (R1).
- `Function.Injective.comp` wants the outer function's injectivity first: `hg.comp hf` proves
  `Injective (g ∘ f)`, and `g ∘ f` applies `f` first.
- Part 2 has no `0 < s0`. Without `have hs0 := x.1.pos` (R17), `(by omega)` cannot prove
  `1 * (s0 - 1) < s0` ("omega could not prove the goal"): at `s0 = 0` it is false. The same holds
  if you `exact layout_injective … (by omega)` before `intro`, since there is no `x` yet.
- LayoutRight: `exact (…).comp Prod.swap_injective hxy` fails without `rw [e]` first.
  `s1 * c0 + 1 * c1` and `1 * c1 + s1 * c0` are equal, but not by unfolding, so Lean reports
  "Application type mismatch": `hxy` has type `layoutRight s0 s1 x = layoutRight s0 s1 y` but is expected
  to have type `(layout s1 s0 1 s1 ∘ Prod.swap) x = (layout s1 s0 1 s1 ∘ Prod.swap) y`; `e` does the
  reordering.
- `rw` already closes `x = x`: after `rw [add_comm]` there is nothing left, and a trailing `rfl` fails
  with "No goals".

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| open `Injective f` on pairs | `rintro ⟨a0, a1⟩ ⟨b0, b1⟩ hab` | R1 |
| unfold a definition in a hypothesis | `simp only [d] at h` | R2 |
| `↑i ≤ n - 1` from `i : Fin n` | `Nat.le_sub_one_of_lt i.isLt` | R3 |
| multiply a `≤` on the left | `Nat.mul_le_mul_left k h` | R4 |
| chain `≤` then `<` | `lt_of_le_of_lt h₁ h₂` | R5 |
| `0 < b` from `a < b` | `Nat.zero_lt_of_lt h` | R6 |
| apply `/ d` to both sides of `x = y` | `have e : x / d = y / d := by rw [h]` | R7 |
| `(x + y * z) / y` → `x / y + z` | `rw [Nat.add_mul_div_left _ _ hy] at e` (once per quotient) | R8 |
| `a / b` → `0` when `a < b` | `rw [Nat.div_eq_of_lt h] at e` | R9 |
| linear arithmetic, side conditions | `omega`, `(by omega)` | R10 |
| rewrite inside a hypothesis | `rw [h] at h'` | R11 |
| cancel `+ m` / a positive factor `n *` | `Nat.add_right_cancel h` / `Nat.eq_of_mul_eq_mul_left hn h` | R12, R13 |
| equal pairs of `Fin` coordinates | `exact Prod.ext (Fin.ext h0) (Fin.ext h1)` | R15, R14 |
| reuse a theorem on an alias | `exact thm x y Nat.one_pos (by omega) hxy` | R16 |
| `0 < n` from `i : Fin n` | `have hn := i.pos` (`x.1.pos` on a pair) | R17 |
| function equality | `funext c` | R18 |
| compute `(g ∘ Prod.swap) c` | `simp [names]` | R19 |
| `a + b = b + a` | `rw [add_comm]` | R20 |
| injective through a swap | `rw [e]; exact hg.comp Prod.swap_injective` | R21, R22 |
| split `A ∧ B` | `refine ⟨?_, ?_⟩` | TACTIC_STATES |
| prove `¬A` | `intro hf` | R23 |
| an element of `Fin n` | `⟨k, by omega⟩` | R24 |
| use `hf : Injective f` on a collision | `have e := hf hcol` | R25 |
| a false equation of pairs closes the goal | `simp at e` | R26 |
| see the state | infoview | |
