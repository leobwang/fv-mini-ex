# H201 · CuTe rank-n layouts: injectivity and compact bijections: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (E001–E033), E176 (`Nat` `/` and `%`) and M346 (rank-2 layouts; reading a
coordinate off an offset by division). **New here:** layouts of any rank as lists of modes; induction
on the mode list while splitting the coordinate list (wrong lengths are `False`); recursive `Prop`
definitions unfolded by `simp only`, `obtain` and `⟨…⟩`; the decode "remainder `r < d` plus `d` times
a block" by `/` and `%`; Mathlib's `Set.InjOn`, `Set.MapsTo`, `Set.SurjOn`, `Set.BijOn`, `Set.Iio`
and the image `f '' s`; building a preimage from `x / d` and `x % d`.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal. In entries that add a hypothesis, `P : Prop` is the whole goal
  and does not change; `k` only finishes the example.
- Placeholders are written as Lean binders: `(x y : ℕ)`, `(xs : List ℕ)`, `{α : Type}` (any type).
- The guide's stand-ins: `tot xs` is the sum of a list (`tot (x :: xs) = tot xs + x`), and
  `PwLe xs ys` says two lists have the same length and `xs` is below `ys` entry by entry (its last
  line `| _, _ => False` handles different lengths, as `Valid` does).
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Layout`, `List (ℕ × ℕ)` | a layout: its modes `(s, d)` (shape, stride), OUTERMOST first |
| `(s, d) :: ms` | the layout whose outermost mode is `(s, d)`, with the inner modes `ms` |
| `a :: cs`, `[a, b]` | a coordinate list with head `a` (the outermost coordinate); the list of `a` then `b` |
| `[(4, 5), (4, 1)]` | CuTe's `(4,4):(1,5)` (printed innermost first), stored outermost first |
| `offset ms c` | CuTe's `L(c)`: `Σ d_k * c_k`; on a cons, `offset ms cs + d * a` |
| `size ms` | `Π s_k`; it is `(List.map Prod.fst ms).prod` once unfolded, `s * size ms` on a cons |
| `(s, d).1` | the first component, `s` |
| `{c \| Valid ms c}` | the set of valid coordinates |
| `c ∈ {c \| Q c}` | the same as `Q c` (R16) |
| `Set.InjOn f s` | `f` is injective on `s`: `c ∈ s → c' ∈ s → f c = f c' → c = c'` |
| `Set.MapsTo f s t` | `f` sends every element of `s` into `t` |
| `Set.SurjOn f s t` | every element of `t` is `f c` for some `c ∈ s`; written `t ⊆ f '' s` |
| `Set.BijOn f s t` | all three: `MapsTo ∧ InjOn ∧ SurjOn` |
| `f '' s` | the image `{f c \| c ∈ s}` |
| `Set.Iio b` | `{x \| x < b}`, in `ℕ` the numbers `0, 1, …, b - 1` |
| `x / d`, `x % d` | `Nat` quotient (rounded down) and remainder |
| `case cons.nil` | the goal where the first list split was `cons` and the second `nil` |

---

## Part 1 · `offset_injOn`

Statement: if `NonOverlap ms`, then `offset ms` is injective on the valid coordinates. In words: on a
cons, `offset` is `offset ms cs + d * a`. The remainder `offset ms cs` is at most `maxOff ms`
(milestone 1), which is below `d`, so dividing by `d` reads off `a`, and what is left is `offset ms cs`
(milestone 2). Then the induction hypothesis gives `cs`.

### Induction on the modes, splitting the coordinate list

**R1 · `induction l generalizing n with | nil => ?_ | cons a l ih => ?_`** changes the **goal list and
the context**. Two goals: `l = []` and `l = a :: l`. `generalizing n` takes `n` out before the induction,
so `ih` holds for every `n`. In milestone 1 generalize the coordinate `c`; in milestone 5 the value `x`.
A hypothesis about `l` already in the context comes along: in Part 1, `ih : NonOverlap ms → …`.
Placeholders: `{α : Type} (P : List α → ℕ → Prop) (l : List α) (n : ℕ)`.

| Before | After |
|---|---|
| `l : List α, n : ℕ ⊢ P l n` | `n : ℕ ⊢ P [] n`, `a : α, l : List α, ih : ∀ (n : ℕ), P l n, n : ℕ ⊢ P (a :: l) n` |

**R2 · `obtain ⟨s, d⟩ := m`** changes the **context**: the head mode `m : ℕ × ℕ` becomes its shape `s`
and stride `d`, so the definitions can take their `(s, d) :: ms` line. Placeholders:
`(P : ℕ × ℕ → Prop) (m : ℕ × ℕ)`.

| Before | After |
|---|---|
| `m : ℕ × ℕ ⊢ P m` | `s d : ℕ ⊢ P (s, d)` |

**R3 · `rcases c with _ | ⟨a, cs⟩`** changes the **goal list**: one goal for `c = []`, one for
`c = a :: cs`. Two in a row, `rcases c with … <;> rcases c' with …`, give four goals. Placeholders:
`(P : List ℕ → Prop) (c : List ℕ)`.

| Before | After |
|---|---|
| `c : List ℕ ⊢ P c` | `⊢ P []`, `a : ℕ, cs : List ℕ ⊢ P (a :: cs)` |

**R4 · `simp [D] at h`** **closes** the goal when `h` unfolds to `False`. A coordinate shorter or longer
than the layout falls to the last line of `Valid`, `| _, _ => False`. Placeholders:
`(x : ℕ) (xs : List ℕ) (h : PwLe (x :: xs) [])`.

| Before | After |
|---|---|
| `h : PwLe (x :: xs) [] ⊢ P` | (closed) |

**R5 · `simp only [D] at h`** changes the **context**: `h` is unfolded by one equation of `D`. On two
conses, a two-list definition takes its middle line, so `h` becomes an `∧`. It works the same on a
function: `simp only [offset] at he`. Placeholders: `(x y : ℕ) (xs ys : List ℕ)`.

| Before | After |
|---|---|
| `h : PwLe (x :: xs) (y :: ys) ⊢ P` | `h : x ≤ y ∧ PwLe xs ys ⊢ P` |

**R6 · `simp only [f, g]`** changes the **goal**: each function is unfolded by its equation on a cons.
Placeholders: `(x y : ℕ) (xs ys : List ℕ) (P : ℕ → ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (tot (x :: xs)) (tot (y :: ys))` | `⊢ P (tot xs + x) (tot ys + y)` |

### Milestone 1 · `offset_le`: the largest offset

**R7 · `Nat.add_le_add`** **closes** a sum inequality from its two halves:
`a ≤ b → c ≤ d → a + c ≤ b + d`. Placeholders: `(a b c d : ℕ)`.

| Before | After |
|---|---|
| `hab : a ≤ b, hcd : c ≤ d ⊢ a + c ≤ b + d` | (closed by `exact Nat.add_le_add hab hcd`) |

**R8 · `Nat.mul_le_mul_left k`** gives `m ≤ n → k * m ≤ k * n`; the factor `k` is explicit. Give it
`(by omega)` to prove `a ≤ s - 1` from `a < s` on the spot. Placeholders: `(k a s : ℕ)`.

| Before | After |
|---|---|
| `ha : a < s ⊢ k * a ≤ k * (s - 1)` | (closed by `exact Nat.mul_le_mul_left k (by omega)`) |

### Milestone 2 · `cancel`: remainder plus `d` times a block

**R9 · `have e : g x = g y := by rw [hxy]`** changes the **context**: it applies the same operation to
both sides of `hxy : x = y`. Placeholders: `(x y d : ℕ)`.

| Before | After |
|---|---|
| `hxy : x = y ⊢ P` | `e : x % d = y % d ⊢ P` |

**R10 · `rw [Nat.add_mul_div_left _ _ hy]`** changes the **goal** (or `at e`): the lemma is
`0 < y → (x + y * z) / y = x / y + z`. **Which occurrence:** `_ _` are filled from the first match,
which is the left side of `e1`, and only that term is rewritten. Write the lemma twice to also do the
right side (W2 shows both steps). Placeholders: `(x y z : ℕ) (hy : 0 < y)`.

| Before | After |
|---|---|
| `hy : 0 < y ⊢ P ((x + y * z) / y)` | `⊢ P (x / y + z)` |

**R11 · `rw [Nat.div_eq_of_lt hab]`** changes the **goal**: `a < b → a / b = 0`. Placeholders:
`(a b : ℕ) (hab : a < b)`.

| Before | After |
|---|---|
| `hab : a < b ⊢ P (a / b)` | `⊢ P 0` |

**R12 · `rw [Nat.add_mul_mod_self_left]`** changes the **goal**: `(x + y * z) % y = x % y`, a multiple
of `y` drops out. No hypothesis is needed. As in R10, the first `rw` takes the first match only.
Placeholders: `(x y z : ℕ)`.

| Before | After |
|---|---|
| `⊢ P ((x + y * z) % y)` | `⊢ P (x % y)` |

**R13 · `rw [Nat.mod_eq_of_lt hab]`** changes the **goal**: `a < b → a % b = a`. Placeholders:
`(a b : ℕ) (hab : a < b)`.

| Before | After |
|---|---|
| `⊢ P (a % b)` | `⊢ P a` |

**W2: the clock decode.** `r + 60 * m = r' + 60 * m'` with `r, r' < 60` (seconds, minutes). After R9,
the two R10 steps rewrite the left and then the right quotient, and R11 sends `r / 60`, `r' / 60` to 0:

| After | `e` |
|---|---|
| R9 | `e : (r + 60 * m) / 60 = (r' + 60 * m') / 60 ⊢ m = m'` |
| first R10 (left side) | `e : r / 60 + m = (r' + 60 * m') / 60 ⊢ m = m'` |
| second R10 (right side) | `e : r / 60 + m = r' / 60 + m' ⊢ m = m'` |
| R11, R11 | `e : 0 + m = 0 + m' ⊢ m = m'` |

Then `omega`.

### The injectivity proof

**R14 · `obtain ⟨h1, h2⟩ := h`** changes the **context**: when `h`'s definition is an `∧` on these
arguments (`NonOverlap ((s, d) :: ms)`, `Compact ((s, d) :: ms)`,
`Valid ((s, d) :: ms) (a :: cs)`), `obtain` unfolds it and splits it.
Placeholders: `(x y : ℕ) (xs ys : List ℕ)`.

| Before | After |
|---|---|
| `h : PwLe (x :: xs) (y :: ys) ⊢ P` | `h1 : x ≤ y, h2 : PwLe xs ys ⊢ P` |

**R15 · `intro c hc c' hc' he`** on `Set.InjOn f s` changes the **goal and the context**. `Set.InjOn f s`
is `∀ ⦃c⦄, c ∈ s → ∀ ⦃c'⦄, c' ∈ s → f c = f c' → c = c'`. Placeholders:
`(f : List ℕ → ℕ) (Q : List ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ Set.InjOn f {c \| Q c}` | `c : List ℕ, hc : c ∈ {c \| Q c}, c' : List ℕ, hc' : c' ∈ {c \| Q c}, he : f c = f c' ⊢ c = c'` |

**R16 · `simp only [Set.mem_setOf_eq] at hc`** changes the **context**: `(a ∈ {x | p x}) = p a`. Put it
in the same `simp only` as the definition (`simp only [Set.mem_setOf_eq, Valid] at hc hc'`).
Placeholders: `(Q : List ℕ → Prop) (c : List ℕ)`.

| Before | After |
|---|---|
| `hc : c ∈ {c \| Q c} ⊢ P` | `hc : Q c ⊢ P` |

**R17 · `h1.trans_lt h2`** (`LE.le.trans_lt`) is the term `a ≤ b → b < c → a < c`. In Part 1 it turns
milestone 1 and `hd : maxOff ms < d` into the bound `offset ms cs < d` that milestone 2 needs.

| Before | After |
|---|---|
| `h1 : a ≤ b, h2 : b < c ⊢ a < c` | (closed by `exact h1.trans_lt h2`) |

**R18 · `obtain ⟨rfl, h⟩ := k`** changes the **context**: `k : a = b ∧ Q` is split, and the pattern `rfl`
replaces `b` by `a` everywhere (`b` disappears). Placeholders: `(a b : ℕ) (Q : Prop)`.

| Before | After |
|---|---|
| `k : a = b ∧ Q ⊢ P a b` | `h : Q ⊢ P a a` |

**R19 · `rw [ih hx hy he]`** **closes** the goal. `ih : Set.InjOn f {c | Q c}` takes `hx : Q x` where
`x ∈ {c | Q c}` is expected (they unfold to the same thing) and gives `x = y`; `rw` turns
`a :: x = a :: y` into `a :: y = a :: y` and closes it. Placeholders: `(a : ℕ) (x y : List ℕ)`.

| Before | After |
|---|---|
| `ih : Set.InjOn f {c \| Q c}, hx : Q x, hy : Q y, he : f x = f y ⊢ a :: x = a :: y` | (closed) |

**W1: induction on one list, splitting the other** (`PwLe xs ys → tot xs ≤ tot ys`). After R1 and
the `nil` case, `rcases ys` (R3) gives a mismatched case that R4 closes and the case below; R5 unfolds
`h` to `h : x ≤ y ∧ PwLe xs ys`, and R6 the goal:

```lean-goal
⊢ tot (x :: xs) ≤ tot (y :: ys)
⊢ tot xs + x ≤ tot ys + y
```

Then `exact Nat.add_le_add (ih ys h.2) h.1` (R7).

---

## Part 2 · `compact_bijOn`

Statement: if `Compact ms`, then `offset ms` is a bijection from the valid coordinates onto
`Set.Iio (size ms)`. In words: compact strides give `maxOff ms + 1 = size ms` (milestone 3), so every
offset is below `size ms` (maps into) and each stride is above the inner `maxOff` (milestone 4, then
Part 1: injective). Both milestones need every shape positive; they get it from a valid coordinate
`hv : Valid ms c` (its entry `a < s` makes `s` positive), and in the MapsTo and InjOn parts such a `hc`
is in the context. Onto: the preimage of `x` has head coordinate `x / d` and the rest a preimage of
`x % d` (milestone 5).

### Reusing Part 1

**R20 · `exact h hc hc' he`** with `h : Set.InjOn f s` **closes** `c = c'`: a `Set.InjOn` proof is a
function of the two memberships and the equal values. In Part 2, `h` is
`offset_injOn ms (compact_nonOverlap ms c hc h)`. Placeholders: `(f : List ℕ → ℕ) (s : Set (List ℕ))`.

| Before | After |
|---|---|
| `h : Set.InjOn f s, hc : c ∈ s, hc' : c' ∈ s, he : f c = f c' ⊢ c = c'` | (closed) |

### Milestones 3 and 4 · `maxOff_compact`, `compact_nonOverlap`

Milestones 3 and 4 split `c` (R3), close `c = []` with R4, and split `hv` into `ha : a < s` and
`hv : Valid ms cs` (R14), exactly as Part 1 does.

**R21 · `change G'`** changes the **goal** to `G'`, which must be the same as the goal up to unfolding
definitions. `change G' at h` does it to `h`. Use it to see one step of `maxOff`, `size` or `offset` on
a cons while keeping `size ms` folded (`simp only [size]` would unfold `size ms` too; see Traps).
Placeholders: `(x : ℕ) (xs : List ℕ)`.

| Before | After |
|---|---|
| `⊢ P (tot (x :: xs))` | `⊢ P (tot xs + x)` |

**R22 · `obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩`** changes the **context**: `s` is replaced
by `k + 1` everywhere. The `by omega` needs a fact in the context that makes `s` positive: `0 < s`, or
`ha : a < s` as in milestone 3. Placeholders: `(a s : ℕ) (ha : a < s)`.

| Before | After |
|---|---|
| `ha : a < s ⊢ P s` | `k : ℕ, ha : a < k + 1 ⊢ P (k + 1)` |

**R23 · `rw [Nat.add_sub_cancel]`** changes the **goal**: `n + m - m = n`. Placeholders: `(n m : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (n + m - m)` | `⊢ P n` |

**R24 · `exact ⟨p1, p2⟩`** **closes** a goal whose definition is an `∧` on these arguments
(`NonOverlap ((s, d) :: ms)`, `Valid ((s, d) :: ms) (a :: cs)`). Inside a larger `⟨…⟩`, write the pair
in its own brackets: `⟨x / d :: cs, ⟨h1, h2⟩, ?_⟩`. A definition that is `True` closes with `trivial`.
Placeholders: `(x y : ℕ) (xs ys : List ℕ)`.

| Before | After |
|---|---|
| `h1 : x ≤ y, h2 : PwLe xs ys ⊢ PwLe (x :: xs) (y :: ys)` | (closed) |

### The bijection

**R25 · `refine ⟨?_, ?_, ?_⟩`** on `Set.BijOn f s t` changes the **goal list**: `Set.BijOn f s t` is
`Set.MapsTo f s t ∧ Set.InjOn f s ∧ Set.SurjOn f s t`. Placeholders:
`(f : List ℕ → ℕ) (s : Set (List ℕ)) (t : Set ℕ)`.

| Before | After |
|---|---|
| `⊢ Set.BijOn f s t` | `⊢ Set.MapsTo f s t`, `⊢ Set.InjOn f s`, `⊢ Set.SurjOn f s t` |

**R26 · `intro c hc`** on `Set.MapsTo f s t` changes the **goal and the context**: `Set.MapsTo f s t` is
`∀ ⦃c⦄, c ∈ s → f c ∈ t`.

| Before | After |
|---|---|
| `⊢ Set.MapsTo f s t` | `c : List ℕ, hc : c ∈ s ⊢ f c ∈ t` |

**R27 · `rw [Set.mem_Iio]`** changes the **goal**: `x ∈ Set.Iio b ↔ x < b`. Then `omega` can use it.
Placeholders: `(x b : ℕ)`.

| Before | After |
|---|---|
| `⊢ x ∈ Set.Iio b` | `⊢ x < b` |

**R28 · `intro x hx`** on `Set.SurjOn f s t` changes the **goal and the context**: `Set.SurjOn f s t` is
`t ⊆ f '' s`, so the goal becomes membership in the image.

| Before | After |
|---|---|
| `⊢ Set.SurjOn f s t` | `x : ℕ, hx : x ∈ t ⊢ x ∈ f '' s` |

**R29 · `exact ⟨c, hc, e⟩`** **closes** `x ∈ f '' s`, which is `∃ c, c ∈ s ∧ f c = x` (`Set.mem_image`).
`hc : Q c` is accepted for `c ∈ {c | Q c}`. Placeholders: `(Q : List ℕ → Prop) (x : ℕ) (c : List ℕ)`.

| Before | After |
|---|---|
| `hc : Q c, e : f c = x ⊢ x ∈ f '' {c \| Q c}` | (closed) |

### Milestone 5 · `compact_surj`: building a preimage

**R30 · `Nat.pos_of_ne_zero (by rintro rfl; simp at hx)`** is a proof of `0 < d`.
`Nat.pos_of_ne_zero : n ≠ 0 → 0 < n`; inside, `rintro rfl` assumes `d = 0` and puts `0` for `d`, and
then `hx : x < s * 0` is `False`. Placeholders: `(x s d : ℕ) (hx : x < s * d)`.

| Before | After `have hpos : 0 < d := …` |
|---|---|
| `hx : x < s * d ⊢ P` | `hpos : 0 < d ⊢ P` |

**R31 · `Nat.mod_lt x hy`** is `0 < y → x % y < y`. **R32 · `(Nat.div_lt_iff_lt_mul hk).2`** is
`0 < k → x < n * k → x / k < n` (the `↔` read right to left). **R33 · `Nat.mod_add_div m k`** is
`m % k + k * (m / k) = m`: remainder plus width times quotient, the shape of `offset` on a cons.

| Before | After |
|---|---|
| `hy : 0 < y ⊢ x % y < y` | (closed by R31) |
| `hk : 0 < k, hx : x < n * k ⊢ x / k < n` | (closed by R32) |
| `⊢ m % k + k * (m / k) = m` | (closed by R33) |

**W3: every time below 24 h is some (hours, minutes).** `refine ⟨x / 60, x % 60, ?_, ?_, ?_⟩` leaves
three goals, closed by R32, R31 and R33:

```lean-goal
⊢ x / 60 < 24
⊢ x % 60 < 60
⊢ x % 60 + 60 * (x / 60) = x
```

---

## Part 3 · `padded_injOn_not_surjOn`

Statement: `padded = [(4, 5), (4, 1)]`, CuTe's `(4,4):(1,5)`: a 4×4 column-major tile with leading
dimension 5. It is non-overlapping, so Part 1 makes it injective; but it is not compact, and the
offset 4 (the padding word after the first column) is never reached.

**R34 · `obtain ⟨c, hc, e⟩ := h hy`** with `h : Set.SurjOn f s t` changes the **context**: `hy : y ∈ t`
gives a preimage `c` of `y`. Build `hy` on the spot with `(show (2 : ℕ) ∈ Set.Iio 5 by decide)`.
Placeholders: `(f : List ℕ → ℕ) (Q : List ℕ → Prop)`.

| Before | After |
|---|---|
| `h : Set.SurjOn f {c \| Q c} (Set.Iio 5) ⊢ False` | `c : List ℕ, hc : c ∈ {c \| Q c}, e : f c = 2 ⊢ False` |

**R35 · `rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨x, cs⟩⟩⟩`** changes the **goal list**: four goals, for `c` of
length 0, 1, 2, and 3 or more. Each `_ | ⟨…⟩` splits the tail once more. Placeholders:
`(P : List ℕ → Prop) (c : List ℕ)`.

| Before | After |
|---|---|
| `c : List ℕ ⊢ P c` | `⊢ P []`, `a : ℕ ⊢ P [a]`, `a b : ℕ ⊢ P [a, b]`, `a b x : ℕ, cs : List ℕ ⊢ P (a :: b :: x :: cs)` |

**W4: a value that is never reached.** `PwLe c [1, 2]` and `tot c = 4`: R35 with
`<;> simp [PwLe, tot] at hc e` closes every length but 2 (R4), and `omega` closes the last goal:

| Before | After `rcases … <;> simp … at hc e` |
|---|---|
| `hc : PwLe c [1, 2], e : tot c = 4 ⊢ False` | `a b : ℕ, hc : a ≤ 1 ∧ b ≤ 2, e : b + a = 4 ⊢ False` |

---

## Traps

- The three spec theorems end with `:=` inside the frozen region; the hole is the `sorry` on the
  next line. Write `by` there, after `-- END SPEC`, then the indented tactics. Without it Lean reads
  the first tactic as a term: "Unknown identifier `induction`", then "unexpected token 'with';
  expected command". (The milestones already have `:= by`.)
- `./check lean H201` prints only the last 25 lines of Lean's output. When a proof fails, those can be
  the checker's dumps of the frozen definitions (`def H201.Compact … List.brecOn …`), with the real
  error cut off above them. Run `./check -v lean H201` to see every line, or
  `lake env lean <file>` from `lean/`.
- The layout list is OUTERMOST first, the reverse of CuTe's printed order. `[(4, 5), (4, 1)]` is
  `(4,4):(1,5)`, and the coordinate `[a, b]` has offset `b + 5 * a`.
- Milestone 1 and 5 need `generalizing`: without `generalizing c`, `ih` is about the original `c` only,
  and the tail `cs` is a different list.
- In the `nil` case of Part 1, `simp only [Set.mem_setOf_eq, Valid] at hc hc'` is not enough: it closes
  the three mismatched cases but leaves `⊢ [] = []`. `simp_all [Valid]` closes all four.
- `simp only [size]` unfolds every `size`, so `size ms` becomes `(List.map Prod.fst ms).prod` and
  `ih`'s `size ms` no longer matches. Use `change … = s * size ms` (R21) instead.
- In milestone 3, `rw [hd, ← e]`: `hd` turns `d` into `size ms`, then `← e` turns EVERY `size ms`
  into `maxOff ms + 1`, both the one from `d` and the one on the right side. That is what you want.
- `rw` only rewrites the instance it filled from the first match (R10, R12): one `rw` per side.
- `rw` already closes `x = x`: after `rw [ih …]` there is nothing left, and a trailing `rfl` fails with
  "No goals".
- `Compact` alone does not give `NonOverlap`: `[(2, 0), (0, 1)]` is compact but `maxOff [(0, 1)] = 0`
  is not below the stride 0, and a shape 0 makes `maxOff ms + 1 = size ms` false. So milestones 3 and
  4 take a valid coordinate `hv : Valid ms c`, which forces every shape positive. Part 2 itself needs
  no such hypothesis: with a shape 0 there is no valid coordinate and `size ms = 0`, and in its MapsTo
  and InjOn parts `hc` is the valid coordinate to pass on.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on the modes, IH for every `c` | `induction ms generalizing c with \| nil => … \| cons m ms ih => …` | R1 |
| name the head mode | `obtain ⟨s, d⟩ := m` | R2 |
| split a coordinate list | `rcases c with _ \| ⟨a, cs⟩` | R3 |
| a wrong-length case | `simp [Valid] at hc` | R4 |
| unfold one step at a cons | `simp only [Valid] at hc`, `simp only [offset, maxOff]` | R5, R6 |
| add two `≤` / scale a `≤` | `Nat.add_le_add h1 h2`, `Nat.mul_le_mul_left d h` | R7, R8 |
| apply `/ d` or `% d` to both sides | `have e : x / d = y / d := by rw [h]` | R9 |
| `(r + d * c) / d`, `(r + d * c) % d` | `rw [Nat.add_mul_div_left _ _ hd]`, `rw [Nat.add_mul_mod_self_left]` | R10, R12 |
| `r / d → 0`, `r % d → r` when `r < d` | `Nat.div_eq_of_lt hr`, `Nat.mod_eq_of_lt hr` | R11, R13 |
| split a definition that is an `∧` | `obtain ⟨h1, h2⟩ := h` | R14 |
| open `Set.InjOn` | `intro c hc c' hc' he` | R15 |
| `c ∈ {c \| Q c}` → `Q c` | `simp only [Set.mem_setOf_eq] at hc` | R16 |
| `a ≤ b` and `b < c` | `h1.trans_lt h2` | R17 |
| use `a = b ∧ Q`, substituting | `obtain ⟨rfl, h⟩ := k` | R18 |
| use the InjOn hypothesis | `rw [ih hno hc.2 hc'.2 hr]` | R19 |
| use an InjOn proof | `exact h hc hc' he` | R20 |
| see one step of a definition | `change G'`, `change G' at h` | R21 |
| `s = k + 1` from `0 < s` or `a < s` | `obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩` | R22 |
| `n + m - m → n` | `rw [Nat.add_sub_cancel]` | R23 |
| build a definition that is an `∧` | `exact ⟨h1, h2⟩` | R24 |
| split `Set.BijOn` | `refine ⟨?_, ?_, ?_⟩` | R25 |
| open `Set.MapsTo`, `∈ Set.Iio` | `intro c hc`, `rw [Set.mem_Iio]` | R26, R27 |
| open `Set.SurjOn`, close `x ∈ f '' s` | `intro x hx`, `exact ⟨c, hc, e⟩` | R28, R29 |
| `0 < d` from `x < s * d` | `Nat.pos_of_ne_zero (by rintro rfl; simp at hx)` | R30 |
| remainder, quotient, recombine | `Nat.mod_lt`, `(Nat.div_lt_iff_lt_mul h).2`, `Nat.mod_add_div` | R31–R33 |
| a preimage from `Set.SurjOn` | `obtain ⟨c, hc, e⟩ := h (show 4 ∈ Set.Iio n by decide)` | R34 |
| lists of length exactly 2 | `rcases c with _ \| ⟨a, _ \| ⟨b, _ \| ⟨x, cs⟩⟩⟩` | R35 |
| linear arithmetic | `omega` | E011 (assumed) |
| see the state | infoview | |
