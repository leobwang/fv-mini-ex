# H191 · Extended Hamming codes are SECDED (and (72,64) is one): cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033) and E169's ECC notation (bits in `ZMod 2`, a word as
`Fin n → ZMod 2`, a flip as `+ Pi.single j 1`, `revert` then `decide`). M322 (a SECDED(8,4) decoder
proved by `decide`) helps but is not needed. **New here:** the general extended Hamming code of length
`2 ^ r`, where `decide` no longer applies because `r` is a variable: sums over `Fin (2 ^ r)` and their
linearity, sums with one nonzero term, binary digits (`Nat.testBit`) and the fact that a number below
`2 ^ r` is fixed by its lowest `r` digits, reasoning about a `List.find?` search, and padding a short
word into a longer code with `Fin.castLE`.

**The model (topic 21's ECC).** A bit is `ZMod 2 = {0, 1}`; `+` is XOR and `1 + 1 = 0`. A word of the
code with `r` check rows is `c : Fin (2 ^ r) → ZMod 2`. Positions are counted from 0 in Lean. Lean
position `j ≥ 1` is Hamming position `j` (counted from 1): its binary digits say which check rows see
it. Lean position 0 has no digit set, so no check row sees it; it holds the overall-parity bit. (E169
and M322 used `Fin 7`/`Fin 8` with Lean position `j` = Hamming position `j + 1`; here the extra
position 0 makes the two numberings agree.)

| Object | What it is |
|---|---|
| `syn r c i` | check row `i : Fin r`: the XOR of `c j` over the positions `j` whose binary digit `i` is 1. As a function of `i`, the syndrome |
| `par r c` | the XOR of all `2 ^ r` bits: the overall parity |
| `IsCode r c` | `syn r c = 0 ∧ par r c = 0`: `c` is a codeword |
| `c + Pi.single j 1` | `c` with bit `j` flipped |
| `decode r y` | parity 1: search positions 0, 1, … for the first `j` whose digits equal the syndrome, answer `.corrected j` (`.detected` if none). Parity 0: `.ok` if the syndrome is 0, else `.detected` |
| `pad c` | a 72-bit word `c : Fin 72 → ZMod 2` as a word of the `r = 7` code: bits 0–71 copied, bits 72–127 zero |
| `Fin.castLE h j` | `j : Fin 72` as an element of `Fin (2 ^ 7)`, same number (`h : 72 ≤ 2 ^ 7`) |

Why SECDED holds: one flip at `j` adds the digits of `j` to the syndrome and 1 to the parity, so the
search finds `j`. Two flips at `i ≠ j` add 1 + 1 = 0 to the parity and the XOR of their digits, which is
nonzero, to the syndrome. The (72,64) code here is the shortened extended Hamming code: the `r = 7` code
restricted to positions below 72. Its check bits sit at positions 0, 1, 2, 4, 8, 16, 32 and 64, which
leaves 64 data bits. This count is not proved here. It is one SECDED code that fits the 72-bit word
(64 data + 8 check bits) of a JEDEC DDR4 ECC DIMM. JEDEC fixes only that layout; the check code is the
memory controller's choice, often a Hsiao code, which this problem does not model.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp only`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : β → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal. `G` is any goal.
- Placeholders are written as Lean binders. `{ι β : Type}` are any types. A bracket such as `[Zero β]` is
  a requirement on `β` (a *type class*); `ZMod 2` and every number type meet `[Zero β]`, `[Add β]` and
  `[AddCommMonoid β]`. `[DecidableEq ι]` (equality can be tested) holds for `Fin n` and `ℕ`, and
  `[Fintype ι]` (finitely many elements) for `Fin n`.
- The guide's own objects: `evens v`, the XOR of the bits at the even positions 0 and 2 of a 4-bit word
  `v : Fin 4 → ZMod 2`; `InRange n := 2 ≤ n ∧ n ≤ 5`; and a toy verdict function `verdict` (W5).
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin (2 ^ r) → ZMod 2` | a word of `2 ^ r` bits; `c j` is the bit at position `j` |
| `∑ j, f j` | the sum over all `j` of a finite type (here `Fin (2 ^ r)`); in `ZMod 2` this is the XOR. Lean renames the bound variable freely (`∑ x, …` after `simp`) |
| `↑j` | `j : Fin n` as a natural number |
| `(↑j).testBit ↑i = true` | binary digit `i` of `j` is 1 (digit 0 is the lowest). `testBit` returns a `Bool`, so a condition shows as `… = true` |
| `(c + e) j` | the sum of two words, at position `j` (R2) |
| `Pi.single j 1 b` | bit `b` of the one-flip word: `1` if `b = j`, else `0` (R7, R8) |
| `0 x` | the zero word, at `x` (R35) |
| `Finset.univ` | the set of all elements of a finite type; `∑ j, f j` sums over it |
| `List.finRange n` | the list `[0, 1, …, n - 1]` of all elements of `Fin n` |
| `List.find? p l` | `l.find? p`: `some x` for the first `x` in `l` with `p x = true`, or `none` |
| `decide p` | the `Bool` that is `true` exactly when the proposition `p` holds |
| `match … with \| some j => … \| none => …` | `decode`'s branch on the search result; it reduces once the result is `some j` |
| `Res.corrected j` | the verdict `.corrected j`, printed with its type's name |
| `Fin.castLE ⋯ j` | `j` seen in a bigger `Fin`; `⋯` is the proof `72 ≤ 2 ^ 7`, hidden |
| `case pos`, `case neg` | the goals with `h : p` and with `h : ¬p` (`by_cases`) |
| `case none`, `case some` | the two goals of `rcases h : e with _ \| k` |
| `case false`, `case true` | the two goals of `cases` on a `Bool` term |
| `inst✝ : Decidable p` | an instance argument without a name you can type |

---

## Part 1 · `syn_par_add` (milestone 1)

Statement: `syn r (c + e) = syn r c + syn r e ∧ par r (c + e) = par r c + par r e`. The syndrome and
the parity are linear: the received word is codeword plus error, so each splits into the codeword's part
(0) and the error's part.

**R1 · `rw [d]`** changes the **goal**: one application of the definition `d` becomes its body. `rw`
unfolds the first application it finds, with those arguments, everywhere it occurs. An application to
other arguments needs its own `rw [d]`: `syn r (c + e)`, `syn r c` and `syn r e` take three. In the
exercise: `rw [syn, syn, syn]`, `rw [par]`, `rw [decode]`. Placeholders: `(v w : Fin 4 → ZMod 2)`, with
the guide's `evens`.

| Before | After `rw [evens]` | After `rw [evens]` again |
|---|---|---|
| `⊢ P (evens v) (evens w)` | `⊢ P (∑ k, if ↑k % 2 = 0 then v k else 0) (evens w)` | `⊢ P (∑ k, if ↑k % 2 = 0 then v k else 0) (∑ k, if ↑k % 2 = 0 then w k else 0)` |

**R2 · `Pi.add_apply`** changes the **goal**: `(f + g) x = f x + g x`, so the sum of two functions,
evaluated at `x`, is the sum of the values. In the exercise: `(syn r c + syn r e) i` on the right side of
the syndrome goal. Placeholders: `{ι β : Type} [Add β] (f g : ι → β) (x : ι)`.

| Before | After |
|---|---|
| `⊢ P ((f + g) x)` | `⊢ P (f x + g x)` |

**R3 · `simp only [Pi.add_apply]`** changes the **goal**: R2 under the binder `k` of a sum. `rw
[Pi.add_apply]` fails there with *Did not find an occurrence of the pattern*: the pattern would have to
mention the bound variable `k`, which `rw` cannot do. `simp only` rewrites under binders. Placeholders:
`(f g : Fin 4 → ZMod 2)`.

| Before | After |
|---|---|
| `⊢ P (∑ k, (f + g) k)` | `⊢ P (∑ x, (f x + g x))` |

**R4 · `simp only [ite_add_zero]`** changes the **goal**. The lemma is `ite_add_zero : (if p then a + b
else 0) = (if p then a else 0) + (if p then b else 0)`. It too is used under the sum's binder, so with
`simp only`. Placeholders: `(p : Fin 4 → Prop) [DecidablePred p] (f g : Fin 4 → ZMod 2)`.

| Before | After |
|---|---|
| `⊢ P (∑ k, if p k then f k + g k else 0)` | `⊢ P (∑ x, ((if p x then f x else 0) + if p x then g x else 0))` |

**R5 · `rw [Finset.sum_add_distrib]`** changes the **goal**: `∑ k, (f k + g k) = ∑ k, f k + ∑ k, g k`. Here
`rw` works, since the pattern is the whole sum. Placeholders: `{ι M : Type} [Fintype ι] [AddCommMonoid M]
(f g : ι → M)`.

| Before | After |
|---|---|
| `⊢ P (∑ k, (f k + g k))` | `⊢ P (∑ x, f x + ∑ x, g x)` |

**W1: `evens` of a sum of three words.** `rw [evens, evens, evens, evens]` (R1), then R3 and R4 in one
`simp only [Pi.add_apply, ite_add_zero]`:

```lean-goal
⊢ evens (u + v + w) = evens u + evens v + evens w
⊢ (∑ k, if ↑k % 2 = 0 then (u + v + w) k else 0) = ((∑ k, if ↑k % 2 = 0 then u k else 0) + ∑ k, if ↑k % 2 = 0 then v k else 0) + ∑ k, if ↑k % 2 = 0 then w k else 0
⊢ ∑ x, (((if ↑x % 2 = 0 then u x else 0) + if ↑x % 2 = 0 then v x else 0) + if ↑x % 2 = 0 then w x else 0) = ((∑ k, if ↑k % 2 = 0 then u k else 0) + ∑ k, if ↑k % 2 = 0 then v k else 0) + ∑ k, if ↑k % 2 = 0 then w k else 0
```

`rw [Finset.sum_add_distrib, Finset.sum_add_distrib]` (R5 twice, once per `+` inside the sum) closes it.
The milestone has two words, not three, and an equation of functions: there `funext i` comes first, and
`rw [Pi.add_apply]` (R2) evaluates the right side at `i`.

---

## Part 2 · `syn_par_single` (milestone 2)

Statement: `syn r (Pi.single j 1) = (fun i : Fin r => if (j : ℕ).testBit i then (1 : ZMod 2) else 0) ∧
par r (Pi.single j 1) = 1`. A single flip at `j` has syndrome "the binary digits of `j`", and parity 1.

**R6 · `rw [Finset.sum_eq_single_of_mem a ha]`** changes the **goal list**. The lemma is
`a ∈ s → (∀ b ∈ s, b ≠ a → f b = 0) → ∑ x ∈ s, f x = f a`. The sum becomes its term at `a`, and a side
goal asks that every other term be `0`. For a sum over a whole finite type, `s` is `Finset.univ` and `ha` is
`Finset.mem_univ a`. Placeholders: `(f : Fin 4 → ZMod 2) (a : Fin 4)`.

| Before | After |
|---|---|
| `⊢ P (∑ k, f k)` | `⊢ P (f a)`, `⊢ ∀ b ∈ Finset.univ, b ≠ a → f b = 0` |

**R7 · `rw [Pi.single_eq_same]`** changes the **goal**: `Pi.single j x j = x`, the flip at `j`, read at
`j`. Placeholders: `{ι β : Type} [DecidableEq ι] [Zero β] (j : ι) (x : β)`.

| Before | After |
|---|---|
| `⊢ P (Pi.single j x j)` | `⊢ P x` |

**R8 · `rw [Pi.single_eq_of_ne hb]`** changes the **goal**: `b ≠ j → Pi.single j x b = 0`. The hypothesis
`hb : b ≠ j` comes first. Placeholders: as in R7, plus `(b : ι) (hb : b ≠ j)`.

| Before | After |
|---|---|
| `⊢ P (Pi.single j x b)` | `⊢ P 0` |

**R9 · `rw [ite_self]`** changes the **goal**: `(if p then a else a) = a`. Both branches agree, so the
condition no longer matters. Placeholders: `{β : Type} (p : Prop) [Decidable p] (a : β)`.

| Before | After |
|---|---|
| `⊢ P (if p then a else a)` | `⊢ P a` |

**R10 · `rw [Finset.sum_pi_single']`** changes the **goal**: `∑ k ∈ s, Pi.single a x k = if a ∈ s then x
else 0`. Placeholders: `(a : Fin 4) (x : ZMod 2)`, with `s = Finset.univ`.

| Before | After |
|---|---|
| `⊢ P (∑ k, Pi.single a x k)` | `⊢ P (if a ∈ Finset.univ then x else 0)` |

**R11 · `rw [if_pos hc]`** changes the **goal**: `hc : c → (if c then a else b) = a`. In the exercise:
`if_pos (Finset.mem_univ j)`, `if_pos hp1`, and `if_pos rfl` (for the condition `0 = 0`). Placeholders:
`{β : Type} (c : Prop) [Decidable c] (hc : c) (a b : β)`.

| Before | After |
|---|---|
| `⊢ P (if c then a else b)` | `⊢ P a` |

**R12 · `rw [if_neg hc]`** changes the **goal**: `hc : ¬c → (if c then a else b) = b`. Written `rw
[if_neg]` with no argument, it rewrites and then adds the goal `¬c` to the goal list. In the exercise:
`if_neg (by decide)` for `¬(0 : ZMod 2) = 1`, and a bare `if_neg` for the syndrome test. Placeholders: as
in R11, with `(hc : ¬c)`.

| Before | After |
|---|---|
| `⊢ P (if c then a else b)` | `⊢ P b` |

**W2: a one-flip word picks one bit out of a dot product.** For `w : Fin 4 → ZMod 2`, the sum
`∑ k, Pi.single j 1 k * w k` is `w j`. `rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]` (R6)
gives two goals:

```lean-goal
⊢ ∑ k, Pi.single j 1 k * w k = w j
⊢ Pi.single j 1 j * w j = w j
⊢ ∀ b ∈ Finset.univ, b ≠ j → Pi.single j 1 b * w b = 0
```

The first closes with `rw [Pi.single_eq_same, one_mul]` (R7, then `one_mul : 1 * a = a`). The second
with `intro b _ hb` and `rw [Pi.single_eq_of_ne hb, zero_mul]` (R8, then `zero_mul : 0 * a = 0`). In the
milestone the term sits inside an `if` instead of a product, and R9 plays the part of `zero_mul`.

---

## Part 3 · `eq_of_testBit` (milestone 3)

Statement: for `a b : Fin (2 ^ r)`, if `(a : ℕ).testBit t = (b : ℕ).testBit t` for every `t : Fin r`,
then `a = b`. A position is fixed by its `r` lowest binary digits, because its higher digits are all 0.

**R13 · `apply Fin.ext`** changes the **goal**: equality in `Fin n` becomes equality of the values in ℕ.
Placeholders: `(n : ℕ) (a b : Fin n)`.

| Before | After |
|---|---|
| `⊢ a = b` | `⊢ ↑a = ↑b` |

**R14 · `apply Nat.eq_of_testBit_eq`** changes the **goal**. The lemma is `(∀ i, x.testBit i =
y.testBit i) → x = y`: two numbers whose binary digits all agree are equal. Follow it with `intro t`.
Placeholders: `(x y : ℕ)`.

| Before | After |
|---|---|
| `⊢ x = y` | `⊢ ∀ (i : ℕ), x.testBit i = y.testBit i` |

**R15 · `by_cases h : p`** changes the **goal list and the context**: two goals, one with `h : p` and one
with `h : ¬p`. In the exercise: `by_cases ht : t < r` and `by_cases hk : (k : ℕ) < 72`. Placeholders:
`(t r : ℕ) (P : Prop)`.

| Before | After |
|---|---|
| `⊢ P` | `ht : t < r ⊢ P`, `ht : ¬t < r ⊢ P` |

**R16 · `⟨t, ht⟩`** is a **term**: the element of `Fin r` with value `t`, built from `t : ℕ` and
`ht : t < r`. `h ⟨t, ht⟩` applies a statement about all of `Fin r` at `t`. Its value `↑⟨t, ht⟩` is `t`
itself, so `exact h ⟨t, ht⟩` closes a goal about `t`. Placeholders: `(r t : ℕ) (ht : t < r)
(Q : ℕ → Prop) (h : ∀ i : Fin r, Q i)`; it closes `⊢ Q t`.

**R17 · `Nat.pow_le_pow_right`** changes the **context**, used in a `have`. The lemma is
`0 < n → i ≤ j → n ^ i ≤ n ^ j`. `(by norm_num)` proves `0 < 2`, and `(by omega)` proves `r ≤ t` from
`ht : ¬t < r`. Placeholders: `(r t : ℕ) (ht : ¬t < r)`.

| Before | After `have hr : 2 ^ r ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)` |
|---|---|
| `ht : ¬t < r ⊢ G` | `hr : 2 ^ r ≤ 2 ^ t ⊢ G` |

**R18 · `rw [Nat.testBit_lt_two_pow hx]`** changes the **goal**. The lemma is `x < 2 ^ i →
x.testBit i = false`: digit `i` of a number below `2 ^ i` is 0. In the exercise the hypothesis is
`(by omega)`. `omega` treats `2 ^ r` and `2 ^ t` as unknowns. It still proves `↑a < 2 ^ t` from `hr`
and the bound `↑a < 2 ^ r` that every `a : Fin (2 ^ r)` carries. Placeholders: `(x i : ℕ)
(hx : x < 2 ^ i)`, `(P : Bool → Prop)`.

| Before | After |
|---|---|
| `⊢ P (x.testBit i)` | `⊢ P false` |

**W3: a number below `2 ^ 3` has digit 0 at every `t ≥ 3`.** For `x t : ℕ`, `hx : x < 2 ^ 3` and
`ht : 3 ≤ t`:

```lean-goal
⊢ x.testBit t = false
```

`have h8 : 2 ^ 3 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht` (R17), then
`rw [Nat.testBit_lt_two_pow (by omega)]` (R18) closes it: `omega` gets `x < 2 ^ t` from `hx` and `h8`.
In the milestone the bound comes from `a : Fin (2 ^ r)` and the case hypothesis is `¬t < r`.

---

## Part 4 · `find_eq_some` (milestone 4)

Statement: if `j`'s digits match `s` at every row (`hj : ∀ i, ((j : ℕ).testBit i ↔ s i = 1)`), then the
search `(List.finRange (2 ^ r)).find? (fun k => decide (∀ i, ((k : ℕ).testBit i ↔ s i = 1)))` returns
`some j`. This is exactly `decode`'s search, with the syndrome `syn r y` replaced by any `s`.

**R19 · `rcases h : e with _ | k`** changes the **goal list and the context**. `e` is an `Option`, such as
a `find?` result. You get one goal for `none` and one for `some k`, and `h` records which case holds.
Write `e` in full: in the exercise it is the search with its predicate, as in the statement.
Placeholders: `(l : List ℕ) (p : ℕ → Bool) (P : Option ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (List.find? p l)` | `h : List.find? p l = none ⊢ P none`, `k : ℕ, h : List.find? p l = some k ⊢ P (some k)` |

**R20 · `rw [List.find?_eq_none] at h`** changes the **context**. The lemma is `l.find? p = none ↔ ∀ x ∈ l,
¬p x = true`: the search found nothing, so nothing in the list passes. Placeholders: as in R19.

| Before | After |
|---|---|
| `h : List.find? p l = none ⊢ G` | `h : ∀ x ∈ l, ¬p x = true ⊢ G` |

**R21 · `List.mem_finRange`** is a **term**: `List.mem_finRange x : x ∈ List.finRange n`, for every
`x : Fin n`. It feeds the `∈` premise of R20's `h`. Placeholders: `(p : Fin 4 → Bool) (j : Fin 4)`.

| Before | After `have hj := h j (List.mem_finRange j)` |
|---|---|
| `h : ∀ x ∈ List.finRange 4, ¬p x = true ⊢ ¬p j = true` | `hj : ¬p j = true ⊢ ¬p j = true` |

**R22 · `rw [decide_eq_true_eq] at h`** changes the **context**. The lemma is `(decide p = true) = p`, so
it removes the `decide` that the search's test wraps around a proposition. It works inside `¬` too.
Placeholders: `(p : Prop) [Decidable p]`.

| Before | After |
|---|---|
| `h : decide p = true ⊢ p` | `h : p ⊢ p` |

**R23 · `absurd`** **closes** any goal: `absurd : a → ¬a → b`. Use it as `exact absurd ha hna` once you hold
a fact and its negation. In the exercise: `exact absurd hj hn`, and `exact absurd hs2 (by decide)` with
`hs2 : 0 = 1`. Placeholders: `(a G : Prop) (ha : a) (hna : ¬a)`; it closes `⊢ G`.

**R24 · `List.find?_some`** changes the **context**, used in a `have`. The lemma is `l.find? p = some a →
p a = true`: what the search returns passes the test. Placeholders: `(l : List ℕ) (p : ℕ → Bool) (a : ℕ)`.

| Before | After `have ha := List.find?_some h` |
|---|---|
| `h : List.find? p l = some a ⊢ p a = true` | `ha : p a = true ⊢ p a = true` |

**R25 · `rw [Bool.eq_iff_iff]`** changes the **goal**: `a = b ↔ (a = true ↔ b = true)`. A `Bool`
equation such as `(↑k).testBit ↑t = (↑j).testBit ↑t` becomes an `↔` between the two `= true` facts.
Then `hk t` and `hj t` (both `↔`s) can rewrite it. Placeholders: `(a b : Bool)`.

| Before | After |
|---|---|
| `⊢ a = b` | `⊢ a = true ↔ b = true` |

**W4a: a search that some element passes is not `none`.** For `p : Fin n → Bool` and `ha : p a = true`:
`intro h`, then R20 at `h`:

| Before | After `intro h` | After `rw [List.find?_eq_none] at h` |
|---|---|---|
| `⊢ List.find? p (List.finRange n) ≠ none` | `h : List.find? p (List.finRange n) = none ⊢ False` | `h : ∀ x ∈ List.finRange n, ¬p x = true ⊢ False` |

`exact h a (List.mem_finRange a) ha` (R21) closes it.

**W4b: what a search returns passes its test.** From
`h : List.find? (fun x => decide (↑x = m)) (List.finRange n) = some k`, R24 and then R22 at `hk`; the
goal stays `↑k = m`:

| After `have hk := List.find?_some h` | After `rw [decide_eq_true_eq] at hk` |
|---|---|
| `hk : decide (↑k = m) = true ⊢ ↑k = m` | `hk : ↑k = m ⊢ ↑k = m` |

`exact hk` closes it.

The milestone needs both halves, after R19 splits the search into its `none` and `some k` cases; and
there `hk` gives `k`'s digits, not its value, so milestone 3 turns it into `k = j`.

---

## Part 5 · `pad_add_single` (milestone 5)

Statement: `pad (c + Pi.single j 1) = pad c + Pi.single (Fin.castLE (by norm_num) j) 1`. A flip at `j` of
the 72-bit word is a flip at the same number `j` of the padded 128-bit word. Plan: `funext k`, then R15 on
`(k : ℕ) < 72`, then `simp [pad, hk, Pi.single_apply, Fin.ext_iff]` (R26, R27) on both goals.

**R26 · `Pi.single_apply`** changes the **goal**: `Pi.single j x k = if k = j then x else 0`, the flip
at `j` read at any position `k`. With `simp` it turns every such read in the goal into an `if`, so
`simp` can then split the `if`s against the case hypothesis `hk`. Placeholders: `(j k : Fin 4)
(x : ZMod 2)`.

| Before | After |
|---|---|
| `⊢ P (Pi.single j x k)` | `⊢ P (if k = j then x else 0)` |

**R27 · `simp only [Fin.ext_iff]`** changes the **goal**: `a = b ↔ ↑a = ↑b`. Comparing `Fin`s as numbers
lets `k : Fin (2 ^ 7)` be compared with `j : Fin 72`, whose types differ. `Fin.castLE` keeps the value
(`↑(Fin.castLE h j) = ↑j`, which `simp` knows). Inside an `if` condition, use it through `simp`.
Placeholders: `(n : ℕ) (a b : Fin n) (x y : ZMod 2)`.

| Before | After |
|---|---|
| `⊢ P (if a = b then x else y)` | `⊢ P (if ↑a = ↑b then x else y)` |

**R28 · `omega`** **closes** linear facts over ℕ, and it knows the bound `↑j < n` of every `j : Fin n`. In
the milestone the `¬k < 72` goal ends as `⊢ ¬↑k = ↑j`. It holds because `↑j < 72 ≤ ↑k`. Placeholders:
`(k : Fin 16) (j : Fin 10) (hk : ¬↑k < 10)`.

| Before | After |
|---|---|
| `hk : ¬↑k < 10 ⊢ ¬↑k = ↑j` | (closed) |

---

## Part 6 · `secded`

Statement: for a codeword `c` (`hc : IsCode r c`), `decode r c = .ok`; for every `j`,
`decode r (c + Pi.single j 1) = .corrected j`; and for `i ≠ j`,
`decode r (c + Pi.single i 1 + Pi.single j 1) = .detected`.

**R29 · `obtain ⟨h1, h2⟩ := h`** changes the **context**: `h : A ∧ B` becomes `h1 : A` and `h2 : B`. It sees
through a definition whose body is an `∧` (`IsCode r c`, here `InRange n`). `⟨h1, h2, h3⟩` takes apart
`A ∧ B ∧ C` (the conclusion of `secded`, in Part 7). The form `obtain ⟨t, ht⟩ : ∃ t, Q t := by …` first
proves the `∃` in the indented block, then takes it apart. Placeholders: `(n : ℕ) (h : InRange n)`.

| Before | After |
|---|---|
| `h : InRange n ⊢ G` | `h1 : 2 ≤ n, h2 : n ≤ 5 ⊢ G` |

**R30 · `rw [zero_add]`** changes the **goal**: `0 + a = a`. After milestone 1 and `hs` (or `hp`), the
codeword's part is `0`; `zero_add` drops it. Placeholders: `(a : ZMod 2)`.

| Before | After |
|---|---|
| `⊢ P (0 + a)` | `⊢ P a` |

**R31 · `by_contra h`** changes the **goal and the context**: to prove `G`, assume `h : ¬G` and prove
`False`. Placeholders: `(Q : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ ∃ t, Q t` | `h : ¬∃ t, Q t ⊢ False` |

**R32 · `push Not at h`** changes the **context**: it moves `¬` inward, `¬∃` becoming `∀ ¬` and `¬≠`
becoming `=`. Write `push Not`, not `push_neg`. Placeholders: `(a b : ℕ → Bool)`.

| Before | After |
|---|---|
| `h : ¬∃ t, a t ≠ b t ⊢ G` | `h : ∀ (t : ℕ), a t = b t ⊢ G` |

**R33 · `cases e`** on a `Bool` term changes the **goal list**. Every `e` in the goal becomes `false` in one
goal and `true` in the other. With no variable left in the goal, `decide` can check each case. In the
exercise: `cases (j : ℕ).testBit i <;> decide`, and two digits at once with `cases … <;> cases … <;>
decide`. Placeholders: `(n t : ℕ)`.

| Before | After |
|---|---|
| `⊢ ((if n.testBit t = true then 1 else 0) + if n.testBit t = true then 1 else 0) = 0` | `⊢ ((if false = true then 1 else 0) + if false = true then 1 else 0) = 0`, `⊢ ((if true = true then 1 else 0) + if true = true then 1 else 0) = 0` |

**R34 · `revert h`** changes the **context and the goal**: `h : A` leaves the context, and the goal becomes
`A → B`. Do it before R33 so that the case split also rewrites the digit inside `h`. Placeholders:
`(A B : Prop) (h : A)`.

| Before | After |
|---|---|
| `h : A ⊢ B` | `⊢ A → B` |

**R35 · `Pi.zero_apply`** changes the **goal**: `(0 : ι → β) x = 0`, the zero word at `x` is `0`.
Placeholders: `{ι β : Type} [Zero β] (x : ι)`.

| Before | After |
|---|---|
| `⊢ P (0 x)` | `⊢ P 0` |

**W5: unfold a verdict function and pick its branch.** `verdict v o := if v = 1 then (match o with | some k
=> k | none => 9) else 0`. On `o = some 2`, `rw [verdict]` already reduces the `match`:

```lean-goal
⊢ verdict v (some 2) = 2
⊢ (if v = 1 then 2 else 0) = 2
```

`rw [if_pos hv]` (R11) then closes it. In `secded`, after `rw [find_eq_some …]` the `match` on `some j`
reduces in the same way, and the goal closes.

**W6: two different numbers differ in some digit.** R31, R32, then R14 as a term:

```lean-goal
⊢ ∃ t, a.testBit t ≠ b.testBit t
⊢ False
```

`exact hab (Nat.eq_of_testBit_eq h)`. In `secded` the digit must be a row `t : Fin r`, so milestone 3
replaces `Nat.eq_of_testBit_eq`.

**W7: a digit known to be 1, plus 1, is 0.** For `h : a.testBit t = true`: R34, then R33 and `decide` on
the two goals:

```lean-goal
⊢ (if a.testBit t = true then 1 else 0) + 1 = 0
⊢ a.testBit t = true → (if a.testBit t = true then 1 else 0) + 1 = 0
```

`cases a.testBit t <;> decide`. In the `false` case the reverted hypothesis is `false = true`, and
`decide` sees that the implication holds. In `secded` two digits are split, and the hypothesis is `≠`.

---

## Part 7 · `secded_72_64`

Statement: for a 72-bit word `c` with `hc : IsCode 7 (pad c)`, the three facts of `secded` hold, with
the flip at `j : Fin 72` corrected at `Fin.castLE _ j`. Take `secded 7 (pad c) hc` apart (R29).
Then rewrite each received word with milestone 5: once for one flip, twice for two (the outer flip first).

**R36 · `rw [Fin.castLE_inj] at h`** changes the **context**: `Fin.castLE h a = Fin.castLE h b ↔ a = b`.
Seen in the bigger `Fin`, two elements are equal only if they were equal before. It rewrites an
equation, so for the goal `Fin.castLE ⋯ i ≠ Fin.castLE ⋯ j` first `intro h`. Placeholders:
`(a b : Fin 3)`, with `3 ≤ 5`.

| Before | After |
|---|---|
| `h : Fin.castLE ⋯ a = Fin.castLE ⋯ b ⊢ a = b` | `h : a = b ⊢ a = b` |

---

## Traps

- `decide` cannot prove `secded`: `r` is a variable (*Expected type must not contain free variables*). It
  only checks fixed instances such as `r = 3`. Here it finishes small closed goals: `¬(0 : ZMod 2) = 1`,
  `0 + 1 + 1 = 0`, and the four digit cases after R33.
- `rw [Pi.add_apply]` or `rw [ite_add_zero]` inside a sum: *Did not find an occurrence of the pattern*.
  Use `simp only [...]` (R3, R4).
- `have hs1 : syn r (c + Pi.single j 1) = fun i => if (j : ℕ).testBit i then 1 else 0` without types is a
  *Type mismatch*. Lean reads `i` as a number and the `1` as a natural number. Write
  `fun i : Fin r => if (j : ℕ).testBit i then (1 : ZMod 2) else 0`.
- In milestone 3, `rw [Nat.testBit_lt_two_pow (by omega)]` without `hr : 2 ^ r ≤ 2 ^ t` in the context
  fails with *omega could not prove the goal*: to `omega`, `2 ^ r` and `2 ^ t` are unrelated unknowns
  (R17 first).
- In `secded`, `cases (i : ℕ).testBit t <;> cases (j : ℕ).testBit t <;> decide` without `revert ht` first
  fails: *Tactic `decide` proved that the proposition … is false*. Then `ht` stays in the context, and
  the cases where both digits agree are false (R34).
- `rw [Fin.castLE_inj]` on the goal `Fin.castLE ⋯ i ≠ Fin.castLE ⋯ j`: *Did not find an occurrence of the
  pattern*. `≠` hides the equation; `intro h` first (R36).
- `rw [if_neg]` with no argument leaves `¬c` as a goal after the rewritten goal. In `secded` that is the
  `¬syn r … = 0` goal, which you prove with `hs2`.
- `rw [syn]` unfolds one application only. After `rw [syn]` the goal still shows `syn r c` and `syn r e`
  (R1).
- Milestone 1 at `c + Pi.single i 1 + Pi.single j 1`: `+` groups to the left, so the first rewrite
  `(syn_par_add r _ _).1` splits off the outer flip `j`, and `(syn_par_add r c _).1` then splits `c`
  from the flip `i`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold `syn`, `par`, `decode` | `rw [syn, syn, syn]` (once per argument) | R1 |
| sum of functions at a point | `rw [Pi.add_apply]` | R2 |
| the same under a `∑` binder | `simp only [Pi.add_apply]` | R3 |
| split `if p then a + b else 0` | `simp only [ite_add_zero]` | R4 |
| sum of sums → two sums | `rw [Finset.sum_add_distrib]` | R5 |
| keep one term of a sum | `rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]` | R6 |
| the flip at `j`, read at `j` / at `b ≠ j` | `rw [Pi.single_eq_same]` / `rw [Pi.single_eq_of_ne hb]` | R7, R8 |
| both branches equal | `rw [ite_self]` | R9 |
| sum of a single flip | `rw [Finset.sum_pi_single']` | R10 |
| take the `then` / `else` branch | `rw [if_pos h]` / `rw [if_neg h]`, `rw [if_neg]` | R11, R12 |
| `Fin` equality → ℕ equality | `apply Fin.ext` | R13 |
| equal digits → equal numbers | `apply Nat.eq_of_testBit_eq` | R14 |
| split on a condition | `by_cases ht : t < r` | R15 |
| a `Fin r` from `t` and `t < r` | `⟨t, ht⟩` | R16 |
| `2 ^ r ≤ 2 ^ t` | `Nat.pow_le_pow_right (by norm_num) (by omega)` | R17 |
| high digit is 0 | `rw [Nat.testBit_lt_two_pow (by omega)]` | R18 |
| split on a search result | `rcases h : e with _ \| k` | R19 |
| search found nothing | `rw [List.find?_eq_none] at h` | R20 |
| every position is in the list | `List.mem_finRange j` | R21 |
| drop `decide … = true` | `rw [decide_eq_true_eq] at h` | R22 |
| a fact and its negation | `exact absurd ha hna` | R23 |
| the result passes the test | `have hk := List.find?_some h` | R24 |
| `Bool` equation → `↔` | `rw [Bool.eq_iff_iff]` | R25 |
| a flip read at any `k` → an `if` | `Pi.single_apply`, in `simp [pad, hk, Pi.single_apply, Fin.ext_iff]` | R26 |
| compare `Fin`s as numbers | `simp only [Fin.ext_iff]` (or in the `simp` above) | R27 |
| finish with `Fin` bounds | `omega` | R28 |
| take an `∧` / `∃` apart | `obtain ⟨hs, hp⟩ := hc`, `obtain ⟨t, ht⟩ : ∃ t, … := by …` | R29 |
| drop the codeword's `0 +` | `rw [zero_add]` | R30 |
| prove by contradiction | `by_contra h` | R31 |
| `¬∃ … ≠ …` → `∀ … = …` | `push Not at h` | R32 |
| split a digit | `cases (j : ℕ).testBit i <;> decide` | R33 |
| take a hypothesis along | `revert ht` | R34 |
| the zero word at a point | `rw [Pi.zero_apply]` | R35 |
| `castLE` is injective | `rw [Fin.castLE_inj] at h` | R36 |
| see the state | infoview | |
