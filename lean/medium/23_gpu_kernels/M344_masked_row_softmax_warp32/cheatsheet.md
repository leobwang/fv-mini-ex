# M344 · Row softmax on a 32-lane warp with −∞ padding: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (E001–E033) and E175 (`Real.exp`, the softmax reference point `m`). **New here:**
Triton's masked load `tl.load(…, mask=offs < N, other=-float('inf'))` modelled as a 32-lane vector in
`WithBot ℝ`, where `⊥` is −∞; the masked exponential `expm`; Mathlib's two finite maxima, `Finset.sup`
(needs a least element `⊥`) and `Finset.sup'` (needs a nonempty set); pinning a max with `le_antisymm`;
and splitting a sum over `Fin 32` into `Fin N` live lanes and `Fin (32 − N)` padded lanes.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`apply`/`exact`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before
and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket is a requirement on it:
  `[PartialOrder α]` (a `≤` that is antisymmetric; `ℝ`, `ℕ`, `WithBot ℝ` qualify), `[SemilatticeSup α]`
  (any two elements have a max; the same three qualify), `[OrderBot α]` (a least element `⊥`; `ℕ` and
  `WithBot ℝ` qualify, `ℝ` does **not**).
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `WithBot ℝ` | the reals plus one new element `⊥` below all of them: −∞ |
| `⊥` | bottom, here −∞: the value of a padded lane |
| `↑a` with `a : ℝ` in `WithBot ℝ` | the real `a` as an element of `WithBot ℝ` (Lean's name: `WithBot.some a`) |
| `WithBot.some ∘ x` | the function `i ↦ ↑(x i)`; `(f ∘ g) i` is `f (g i)` |
| `Finset.univ` | the set of all elements of a finite type: all 32 lanes, or all N entries of the row |
| `Finset.univ.sup f` | the max of `f` over all lanes; `⊥` if there are none |
| `Finset.univ.sup' ⋯ f` | the max of `f` over a nonempty set; `⋯` hides the proof that it is nonempty |
| `∀ b ∈ s, f b ≤ a` | every term `f b` with `b` in `s` is at most `a` |
| `↑l` with `l : Fin 32` | the natural number `l` (its value, `l.val`) |
| `⟨↑i, h⟩` | the index with value `i` in `Fin n`; `h : ↑i < n` proves it is in range |
| `if h : c then a else b` | an `if` whose `then` branch may use `h : c` (Lean calls it `dite`) |
| `h✝` | a hypothesis whose name you cannot type (made by `split`) |
| `Fin.cast h i` | `i` moved to `Fin b` along `h : a = b`; same value |
| `Fin.castAdd b i` | `i : Fin a` seen in `Fin (a + b)`; value `i` (a live lane) |
| `Fin.natAdd a j` | `j : Fin b` seen in `Fin (a + b)`; value `a + j` (a padded lane) |
| `expm v m` | `tl.exp(v - m)` on one lane: `0` for `v = ⊥`, `Real.exp (a - m)` for `v = ↑a` |
| `![-1]` | the vector `Fin 1 → ℝ` with the single entry −1 |
| `case a`, `case isTrue`, `case isFalse` | the goals made by `apply le_antisymm` and `split` |

---

## Part 1 · `warp_max`

Statement: for a row `x` of `N` reals, `0 < N ≤ 32`, the `WithBot` max of the 32 lanes,
`Finset.univ.sup (lanes x)`, equals the row max `Finset.univ.sup' ⋯ x` cast into `WithBot ℝ`. The
padded lanes are `⊥`, so they never win the max. Prove the two inequalities. For `≤`, check each lane:
a live lane is a row entry, a padded lane is `⊥`. For `≥`, check each row entry: it sits in some lane.

**R1 · `apply le_antisymm`** changes the **goal list**: an equation becomes two inequalities. The lemma is
`le_antisymm : a ≤ b → b ≤ a → a = b`. Placeholders: `{α : Type} [PartialOrder α] (a b : α)`.

| Before | After |
|---|---|
| `⊢ a = b` | `⊢ a ≤ b`, `⊢ b ≤ a` |

**R2 · `apply Finset.sup_le`** changes the **goal**: "the max is at most `a`" becomes "every term is at most
`a`". The lemma is `Finset.sup_le : (∀ b ∈ s, f b ≤ a) → s.sup f ≤ a`. Follow it with `intro l _` to take
one lane. Placeholders: `{α β : Type} [SemilatticeSup α] [OrderBot α] (s : Finset β) (f : β → α) (a : α)`.
The left side must already be a `sup`: on `↑(sup' …) ≤ sup …` the `apply` fails ("could not unify"), so in
the `≥` half use R8 first.

| Before | After |
|---|---|
| `⊢ s.sup f ≤ a` | `⊢ ∀ b ∈ s, f b ≤ a` |

**R3 · `unfold d`** changes the **goal**: the defined name is replaced by its body. On `lanes x l` the body
is `if h : ↑l < N then ↑(x ⟨↑l, h⟩) else ⊥`. `rw [lanes]` does the same here. Placeholders: the guide's
`clip n k = if k < n then k else n`.

| Before | After |
|---|---|
| `⊢ P (clip n k)` | `⊢ P (if k < n then k else n)` |

**R4 · `split`** changes the **goal list and the context**: a goal with an `if` becomes two goals, one per
branch, and each gets the condition, or its negation, as `h✝`. `split_ifs with h` does the same and names
the hypothesis `h`. Placeholders: `(c : Prop) [Decidable c] (a : c → ℕ) (b : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (if h : c then a h else b)` | `h✝ : c ⊢ P (a h✝)`, `h✝ : ¬c ⊢ P b` |

**R5 · `rw [WithBot.coe_le_coe]`** changes the **goal**: a comparison of two cast reals becomes a
comparison in `ℝ`. The lemma is `WithBot.coe_le_coe : ↑a ≤ ↑b ↔ a ≤ b`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ ↑a ≤ ↑b` | `⊢ a ≤ b` |

**R6 · `exact Finset.le_sup' f (Finset.mem_univ i)`** **closes** `f i ≤ Finset.univ.sup' H f`: every term
is at most the max. The lemma is `Finset.le_sup' f : b ∈ s → f b ≤ s.sup' ⋯ f`, and
`Finset.mem_univ i : i ∈ Finset.univ`. It works in `ℝ` only: on the `WithBot` goal `↑(x …) ≤ ↑(sup' …)`
it gives "Type mismatch", so apply R5 first. Placeholders: `(n : ℕ) (f : Fin n → ℝ) (i : Fin n)`.

**R7 · `exact bot_le`** **closes** `⊥ ≤ a`: a padded lane is below everything. Placeholders:
`(a : WithBot ℝ)`.

**R8 · `rw [Finset.coe_sup']`** changes the **goal**: the cast of a max in `ℝ` becomes a `WithBot` max of
cast terms, which R2 can take apart. The lemma is
`Finset.coe_sup' : ↑(s.sup' H f) = s.sup (WithBot.some ∘ f)`. Placeholders:
`{β : Type} (s : Finset β) (H : s.Nonempty) (f : β → ℝ)`.

| Before | After |
|---|---|
| `⊢ P ↑(s.sup' H f)` | `⊢ P (s.sup (WithBot.some ∘ f))` |

**R9 · `rw [Function.comp_apply]`** changes the **goal**: `(f ∘ g) x` becomes `f (g x)`. After R8 and R2 the
row entry reads `(WithBot.some ∘ x) i`; this turns it into `↑(x i)`. Placeholders:
`{α β γ : Type} (f : β → γ) (g : α → β) (x : α)`.

| Before | After |
|---|---|
| `⊢ P ((f ∘ g) x)` | `⊢ P (f (g x))` |

**R10 · `omega`** **closes** `↑i < 32` from `i : Fin n` and `hn : n ≤ 32`: it knows `↑i < n` by itself.
Use it inside an index, `⟨i.val, by omega⟩ : Fin 32`, to name the lane that holds row entry `i`.
Placeholders: `(n : ℕ) (hn : n ≤ 32) (i : Fin n)`.

**R11 · `simp`** on a `dite` whose condition it can prove changes the **goal**: it proves `↑i < n`
(`Fin.is_lt`), takes the `then` branch (`dif_pos`) and turns `⟨↑i, h⟩` back into `i` (`Fin.eta`). On the
exercise, write `simp [lanes]` so the name is unfolded first; it then proves
`lanes x ⟨i.val, _⟩ = ↑(x i)`. Placeholders: `(n : ℕ) (f : Fin n → ℝ) (b : ℝ) (i : Fin n)`.

| Before | After |
|---|---|
| `⊢ P (if h : ↑i < n then f ⟨↑i, h⟩ else b)` | `⊢ P (f i)` |

**R12 · `exact Finset.le_sup (Finset.mem_univ _)`** **closes** `f b ≤ s.sup f`: the `OrderBot` version of R6.
The lemma is `Finset.le_sup : b ∈ s → f b ≤ s.sup f`. It needs the goal's left side to be literally
`f b` with the same `f` as in `s.sup f`. That is why the skeleton rewrites `↑(x i)` into `lanes x ⟨↑i, _⟩`
with `rw [← hl]` first. Placeholders: `(s : Finset ℕ) (f : ℕ → WithBot ℝ) (b : ℕ) (hb : b ∈ s)`.

**W1 · a vector with one live lane, `≤` half.** `oneLane a` holds `↑a` in lane 2 of 4 and `⊥` elsewhere.
R2, `intro l _`, R3, R4, then `le_rfl` for the live lane and R7 for the padded ones:

```lean-goal
⊢ Finset.univ.sup (oneLane a) ≤ ↑a
⊢ ∀ b ∈ Finset.univ, oneLane a b ≤ ↑a
⊢ oneLane a l ≤ ↑a
⊢ (if l = 2 then ↑a else ⊥) ≤ ↑a
```

**W2 · the `≥` half.** Name the lane's value, `hl : oneLane a 2 = ↑a` (by `simp [oneLane]`), then
`rw [← hl]`. It rewrites the only `↑a` in the goal. `Finset.univ.sup (oneLane a)` contains no `↑a`,
because `oneLane a` is never applied there. R12 closes the goal. With W1 and R1, the max is `↑a`.

```lean-goal
⊢ ↑a ≤ Finset.univ.sup (oneLane a)
⊢ oneLane a 2 ≤ Finset.univ.sup (oneLane a)
```

---

## Part 2 · `warp_sum`

Statement: for `N ≤ 32` and every reference point `m`,
`∑ l : Fin 32, expm (lanes x l) m = ∑ i, Real.exp (x i - m)`: `tl.sum(tl.exp(row - m))` over the warp is
the row's sum. The padded lanes give `expm ⊥ m = 0`. The work is to cut the 32 lanes into the `N` live
ones and the `32 − N` padded ones. `Fin.sum_univ_add` does that cut, but only on a sum over
`Fin (a + b)`, and `32` is not of that form. So first rewrite `32` as `N + (32 − N)` (R13, R14).

**R13 · `Nat.add_sub_cancel'`** is the lemma `n ≤ m → n + (m - n) = m`. With `h32 : N ≤ 32`,
`Nat.add_sub_cancel' h32 : N + (32 - N) = 32`, the equation R14 needs. Placeholders:
`(n : ℕ) (hn : n ≤ 8)`.

| Before | After `rw [Nat.add_sub_cancel' hn]` |
|---|---|
| `⊢ P (n + (8 - n))` | `⊢ P 8` |

**R14 · `rw [← Fin.sum_congr' _ h]`** changes the **goal**: a sum over `Fin b` becomes a sum over `Fin a`,
given `h : a = b`. Each term is read through `Fin.cast h`, which keeps the value. The lemma is
`Fin.sum_congr' f h : ∑ i, f (Fin.cast h i) = ∑ i, f i`. **Which sum it hits:** the type of `h` fixes
`b`, so only a sum over `Fin b` matches. In the exercise `h : N + (32 - N) = 32`, so the lane sum over
`Fin 32` is rewritten and the row sum over `Fin N` is left alone. Placeholders:
`(n : ℕ) (hn : n + (8 - n) = 8) (f : Fin 8 → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i)` | `⊢ P (∑ i, f (Fin.cast hn i))` |

**R15 · `rw [Fin.sum_univ_add]`** changes the **goal**: a sum over `Fin (a + b)` becomes the first `a`
terms plus the last `b`. The lemma is
`Fin.sum_univ_add : ∑ i, f i = ∑ i, f (Fin.castAdd b i) + ∑ i, f (Fin.natAdd a i)`. On a sum over `Fin 32`
it fails with "Did not find an occurrence of the pattern ∑ i, ?f i": apply R14 first. Placeholders:
`(a b : ℕ) (f : Fin (a + b) → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i)` | `⊢ P (∑ i, f (Fin.castAdd b i) + ∑ i, f (Fin.natAdd a i))` |

**R16 · `simp`** reads `Fin.cast`, `Fin.castAdd` and `Fin.natAdd` indices. It rewrites their values
(`Fin.val_cast`, `Fin.val_castAdd`, `Fin.val_natAdd`) to `i` and `a + j`, and then decides `↑i < a` (true)
and `a + ↑j < a` (false), which picks the `then` or `else` branch of `lanes`. The guide shows the value
step with `simp only`. Placeholders: `(a b : ℕ) (hab : a + b = 8) (i : Fin a) (j : Fin b)`.

| Before | After |
|---|---|
| `⊢ P ↑(Fin.cast hab (Fin.castAdd b i)) ↑(Fin.cast hab (Fin.natAdd a j))` | `⊢ P (↑i) (a + ↑j)` |

**R17 · `simp [g]` for a `g` defined by cases on `WithBot`** changes the **goal**: `g ⊥` and `g ↑a` are
evaluated by the two equations of the definition. `expm` is such a `g`, with two arguments. Without
`expm` in the `simp` list, the goal keeps `expm (↑(x i)) m` and `expm ⊥ m`. Placeholders: the guide's
`g ⊥ = 0`, `g ↑a = Real.exp a`.

| Before | After `simp only [g]` |
|---|---|
| `⊢ P (g ⊥ + g ↑a)` | `⊢ P (0 + Real.exp a)` |

**W3 · zero padding is harmless for a sum.** An 8-lane integer vector with the first 3 lanes live and the
rest padded with 0 sums to the row sum. R14 with `show 3 + 5 = 8 by rfl`, then R15, then `simp` (R16, R11)
closes the goal:

```lean-goal
⊢ (∑ l, if h : ↑l < 3 then v ⟨↑l, h⟩ else 0) = ∑ i, v i
⊢ (∑ i, if h : ↑(Fin.cast ⋯ i) < 3 then v ⟨↑(Fin.cast ⋯ i), h⟩ else 0) = ∑ i, v i
```

In the exercise, `simp [lanes, expm]` after R14 and R15 closes the goal the same way: the live lanes give
`Real.exp (x i - m)` and the padded lanes give `expm ⊥ m = 0`.

---

## Part 3 · `zero_pad_wrong`

Statement: with `other = 0.0` instead of −∞, the max is wrong. For the one-entry row `![-1]`
(N = 1), the zero-padded lanes hold `-1, 0, 0, …, 0`, so their max is `0`, while the row max is `-1`.
`0` is not a lower bound for every real, so it cannot stand for −∞ in a max. For a sum it is fine (W3),
which is why GEMM loads pad with 0. Compute the zero-padded max as a fact `h1 : … = 0` (R1, R18, R19),
then `rw [h1]`. `norm_num` evaluates the row max of `![-1]` to `-1` by itself (R20) and closes `0 ≠ -1`.
Without `rw [h1]` it stops at `¬Finset.univ.sup' ⋯ (lanesZero ![-1]) = -1`: it cannot compute the
max over 32 lanes.

**R18 · `apply Finset.sup'_le`** changes the **goal**: R2 for `sup'`. The lemma is
`Finset.sup'_le H f : (∀ b ∈ s, f b ≤ a) → s.sup' H f ≤ a`. Placeholders:
`{β : Type} (s : Finset β) (H : s.Nonempty) (f : β → ℝ) (a : ℝ)`.

| Before | After |
|---|---|
| `⊢ s.sup' H f ≤ a` | `⊢ ∀ b ∈ s, f b ≤ a` |

**R19 · `apply Finset.le_sup'_of_le _ hb`** changes the **goal**: to show the max is at least `a`, pick one
term. The lemma is `Finset.le_sup'_of_le f : b ∈ s → a ≤ f b → a ≤ s.sup' ⋯ f`; the `_` is `f`, which
Lean reads off the goal. Pick a lane that really holds `0`: lane `1`. Lane `0` holds `-1` and leaves
the false goal `1 ≤ 0` after `simp`. Placeholders: `(n : ℕ) (f : Fin n → ℝ) (i : Fin n) (a : ℝ)`.

| Before | After `apply Finset.le_sup'_of_le _ (Finset.mem_univ i)` |
|---|---|
| `⊢ a ≤ Finset.univ.sup' H f` | `⊢ a ≤ f i` |

**R20 · `norm_num`** changes the **goal**: a max over `Fin 1` becomes its one term. It uses
`Finset.univ_unique` (`univ = {default}`), `Matrix.cons_val_fin_one` (`![c] i = c`) and
`Finset.sup'_const` (the max of a constant is that constant); `simp` does the same. In the exercise it
runs inside `0 ≠ …` and then also decides `0 ≠ -1`. Placeholders: `(c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (Finset.univ.sup' H ![c])` | `⊢ P c` |

**W4, W5 · a max over 4 lanes holding `-3, 0, 0, 0` is 0.** `≤`: R18, `intro l _`, then
`fin_cases l <;> simp`. `≥`: R19 at lane 1, then `simp`. With R1, the max is 0.

```lean-goal
⊢ Finset.univ.sup' ⋯ ![-3, 0, 0, 0] ≤ 0
⊢ ∀ b ∈ Finset.univ, ![-3, 0, 0, 0] b ≤ 0
⊢ 0 ≤ Finset.univ.sup' ⋯ ![-3, 0, 0, 0]
⊢ 0 ≤ ![-3, 0, 0, 0] 1
```

---

## Traps

- `simp`, `simp_all`, `aesop`, `grind`, `exact?`, `try?`, and `simp [lanes, expm]` prove none of the three
  theorems. On Part 2, `simp [lanes, expm]` alone stops at one sum over `Fin 32` with a `match` inside:
  it cannot drop the padded lanes until R14 and R15 have split them off.
- `rw [Fin.sum_univ_add]` on the lane sum fails ("Did not find an occurrence of the pattern"): `32` is
  not syntactically `a + b`. Apply R14 first, which turns `Fin 32` into `Fin (N + (32 - N))`.
- After R14 and R15, `simp [lanes]` without `expm` leaves
  `∑ x_1, expm (↑(x x_1)) m + ↑(32 - N) * expm ⊥ m`. Add `expm`, the masked exponential's definition.
- `exact Finset.le_sup' x (Finset.mem_univ _)` on `↑(x ⟨↑l, h✝⟩) ≤ ↑(Finset.univ.sup' ⋯ x)` gives
  "Type mismatch": the lemma is about `ℝ`, the goal about `WithBot ℝ`. Apply R5 first.
- In the `≥` half, `apply Finset.sup_le` fails ("could not unify"): the left side is a cast `sup'`, not a
  `sup`. Apply R8 first.
- After R8 and R2 the term is `(WithBot.some ∘ x) i`, not `↑(x i)`, so `rw [← hl]` fails with "Did not
  find an occurrence of the pattern ↑(x i)". Apply R9 first: `rw [Function.comp_apply, ← hl]`.
- `rw [← hl]` rewrites every `↑(x i)` in the goal. Here there is only the one on the left, because
  `Finset.univ.sup (lanes x)` keeps `lanes` folded. Do not `unfold lanes` before it.
- Lane `i` as a `Fin 32` index is `⟨i.val, by omega⟩`. `omega` needs `h32 : N ≤ 32` in the context. It is
  there in `warp_max`, and `warp_max` is false without it: entries past lane 31 would never be loaded.
- In Part 3, the lane you give R19 must hold `0`: lane `0` holds `-1` and leaves `1 ≤ 0`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `a = b` from two `≤` | `apply le_antisymm` | R1 |
| `s.sup f ≤ a`, term by term | `apply Finset.sup_le`, `intro b _` | R2 |
| `s.sup' H f ≤ a`, term by term | `apply Finset.sup'_le`, `intro b _` | R18 |
| unfold a definition | `unfold d` (or `rw [d]`) | R3 |
| case on an `if h : c then … else …` | `split` (or `split_ifs with h`) | R4 |
| `↑a ≤ ↑b` in `WithBot ℝ` → `a ≤ b` | `rw [WithBot.coe_le_coe]` | R5 |
| a term is below the max (ℝ) | `exact Finset.le_sup' f (Finset.mem_univ i)` | R6 |
| a term is below the max (`WithBot`) | `exact Finset.le_sup (Finset.mem_univ _)` | R12 |
| `⊥ ≤ a` | `exact bot_le` | R7 |
| cast of a `sup'` → `sup` of casts | `rw [Finset.coe_sup']` | R8 |
| `(f ∘ g) x` → `f (g x)` | `rw [Function.comp_apply]` | R9 |
| a lane index from `i : Fin N`, `N ≤ 32` | `⟨i.val, by omega⟩` | R10 |
| take the `then` branch of a provable `dite` | `simp [d]` | R11 |
| `N + (32 - N) = 32` | `Nat.add_sub_cancel' h32` | R13 |
| sum over `Fin 32` → over `Fin (N + (32 - N))` | `rw [← Fin.sum_congr' _ h]` | R14 |
| sum over `Fin (a + b)` → first `a` + last `b` | `rw [Fin.sum_univ_add]` | R15 |
| values of `Fin.cast`/`castAdd`/`natAdd` | `simp` | R16 |
| evaluate `expm ⊥ m`, `expm ↑a m` | `simp [expm]` | R17 |
| max ≥ `a` via one term `f b` | `apply Finset.le_sup'_of_le _ (Finset.mem_univ b)` | R19 |
| max over `Fin 1` → its one term | `norm_num` (or `simp`) | R20 |
| see the state | infoview | |
