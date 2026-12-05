# H208 · Causal strategies earn nothing on a fair coin (and the discrete Ito isometry): cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033); finite sums `∑` and `Finset.sum_congr`, as in the
topic's mediums. M352 (no look-ahead) introduced strategies that receive only a prefix of the path.
Mind the index: there the step-`t` prefix is `Fin (t + 1) → E` (events `0, …, t`), because M352's
position at `t` earns the move from `t` to `t + 1`, which comes after event `t`. Here the move at
step `t` *is* flip `t`, so the step-`t` prefix must stop before it: `Fin t → Bool` (flips
`0, …, t-1`). Seeing flip `t` is exactly the look-ahead that `peekPnl` uses. **New here:**
`Function.update` (change a function at one point), dependent `Fin` prefixes, pairing terms of a sum
with `Finset.sum_involution`, and expanding a square of a sum into a double sum.

**Trading notions used:**

| Word | Meaning here |
|---|---|
| path `ω : Path n` | one outcome of `n` fair coin flips, `ω t : Bool` for `t : Fin n = {0, …, n-1}` |
| move `X ω t` | the mid-price change at step `t`, in ticks: `+1` if `ω t = true`, `-1` if not |
| position `pos t p` | signed lots held over step `t`; `> 0` long, `< 0` short |
| causal (non-anticipating) | the step-`t` position sees only `pre ω t`, the flips `0, …, t-1`; built into the type |
| PnL `pnl pos ω` | `∑ t, position × move`: what holding those positions earns along the path, at the mid |
| fair coin, expectation | all `2^n` paths equally likely; the expectation is `∑ ω` divided by `2^n` |
| martingale transform | `pnl` is one: a causal bet on fair increments. (1) says its expectation is 0 |
| Itô isometry (discrete) | (2): `E[pnl²] = E[∑ t, pos²]`; the risk of the strategy is its total squared exposure |
| look-ahead, peek | using flip `t` to set the step-`t` position; `peekPnl` holds `X ω t` itself |
| arbitrage | a strategy with `pnl ≥ 0` on every path and `> 0` on at least one |

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`/`apply`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before
and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[Fintype α]` is a
  requirement on `α` (a *type class*). Each entry says which familiar types meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Path n` | `Fin n → Bool`, a path of `n` flips (an `abbrev`, so Lean finds it is finite) |
| `Fin ↑t → Bool` | a prefix: one flip for each `i < t`. `↑t` is the number of `t : Fin n` |
| `⟨↑i, ⋯⟩ : Fin n` | the number of `i : Fin ↑t`, repacked as an index below `n` (`⋯` is the hidden proof) |
| `if ω t = true then 1 else -1` | how Lean prints `if ω t then 1 else -1` for a `Bool` |
| `!b` | Boolean "not" |
| `Function.update f a v` | the function `f` with its value at `a` replaced by `v` |
| `∑ x, f x` | the sum over every value of a finite type (`Finset.univ`, the full set) |
| `∑ x ∈ s, f x` | the sum over a finite set `s` |
| `∑ y, ∑ x, …` | after `Finset.sum_comm`, Lean renames bound variables to `x`, `y`, `x_1`, `j` |
| `n • c` | `n` copies of `c` added up (`n * c` for numbers) |
| `case refine_1`, `case h₀` | the names of the goals produced by `refine` / a lemma's arguments |
| `h✝`, `a✝`, `ha✝` | an unnamed hypothesis: you cannot use it by name |

---

## Part 1 · `pre_flipAt` (milestone 1)

Statement: flipping coin `t` does not change what a strategy sees at any step `s ≤ t`. `pre (flipAt t ω) s`
reads only coordinates `< s ≤ t`, and `flipAt t ω = Function.update ω t (!ω t)` differs from `ω` only at `t`.

**R1 · `funext i`** changes the **goal and the context**: two functions are equal when they agree at every
point. Placeholders: `{α β : Type} (f g : α → β)`.

| Before | After |
|---|---|
| `⊢ f = g` | `i : α ⊢ f i = g i` |

**R2 · `rw [Function.update_of_ne]`** changes the **goal list**. The lemma is
`b ≠ a → Function.update f a v b = f b`: reading the updated function away from `a` gives the old value.
The goal is rewritten and a side goal `b ≠ a` is added. Placeholders:
`{α β : Type} [DecidableEq α] (f : α → β) (a b : α) (v : β)` (`DecidableEq α`: equality on `α` can be
tested, as on `Fin n`).

| Before | After |
|---|---|
| `⊢ P (Function.update f a v b)` | `⊢ P (f b)`, `⊢ b ≠ a` |

**R3 · `rw [ne_eq, Fin.ext_iff, Fin.val_mk]`** changes the **goal**: an inequality between indices becomes an
inequality between their numbers. `ne_eq : (a ≠ b) = ¬(a = b)`, `Fin.ext_iff : a = b ↔ ↑a = ↑b`,
`Fin.val_mk : ↑⟨k, hk⟩ = k`. Placeholders: `(n k : ℕ) (hk : k < n) (t : Fin n)`.

| Before | After `ne_eq` | After `Fin.ext_iff` | After `Fin.val_mk` |
|---|---|---|---|
| `⊢ ⟨k, hk⟩ ≠ t` | `⊢ ¬⟨k, hk⟩ = t` | `⊢ ¬↑⟨k, hk⟩ = ↑t` | `⊢ ¬k = ↑t` |

**R4 · `omega`** **closes** a linear goal over `ℕ`/`ℤ`. For every `i : Fin ↑s` in the context it knows
`↑i < ↑s`, and it reads `s ≤ t` on `Fin n` as `↑s ≤ ↑t`. It does not look inside `↑⟨↑i, ⋯⟩`, so use R3 first.

| Before | After |
|---|---|
| `h : s ≤ t, i : Fin ↑s ⊢ ¬↑i = ↑t` | no goals |

---

## Part 2 · `X_flipAt` (milestone 2)

Statement: after flipping coin `t`, the move at `t` changes sign and every other move stays.

**R5 · `by_cases h : p`** changes the **goal list**: one goal becomes two, one with `h : p` and one with
`h : ¬p`. Placeholders: `(p G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : p ⊢ G`, `h : ¬p ⊢ G` |

**R6 · `subst h`** changes the **context and the goal**: with `h : a = b` and `b` a variable, `b` is replaced
by `a` everywhere and `h` disappears. Placeholders: `{α : Type} (a b : α)`. In the milestone, `h : s = t`
removes `t`, so the goal mentions `flipAt s ω` and `if s = s`.

| Before | After |
|---|---|
| `h : a = b ⊢ P a b` | `⊢ P a a` |

**R7 · `cases hb : b`** changes the **goal list**: one goal per value of the `Bool` `b`, with `hb` saying which.
Placeholders: `(b : Bool)`. When `b` is an expression such as `ω s` that the goal only shows inside `X`, the
goal looks unchanged: pass `hb` to `simp` so it can use it.

| Before | After |
|---|---|
| `⊢ P b` | `hb : b = false ⊢ P false`, `hb : b = true ⊢ P true` |

**R8 · `Function.update_self`** changes the **goal**: reading the updated function at the updated point gives
the new value. `simp` uses it by itself. Placeholders as in R2.

| Before | After |
|---|---|
| `⊢ P (Function.update f a v a)` | `⊢ P v` |

---

## Part 3 · `X_mul_X` (milestone 3)

Statement: `X ω t * X ω t = 1`, since `(±1)² = 1`.

**R9 · `unfold up`** changes the **goal**: the defined name is replaced by its body. Placeholders: the guide's
`up (b : Bool) : ℤ := if b then 1 else -1`.

| Before | After |
|---|---|
| `⊢ P (up b)` | `⊢ P (if b = true then 1 else -1)` |

**R10 · `split`** changes the **goal list**: a goal containing `if c then x else y` becomes one goal per branch,
with the condition (or its negation) as an unnamed hypothesis. Placeholders: `(b : Bool)`.

| Before | After |
|---|---|
| `⊢ P (if b = true then 1 else -1)` | `h✝ : b = true ⊢ P 1`, `h✝ : ¬b = true ⊢ P (-1)` |

---

## Part 4 · `sum_mul_X_eq_zero` (milestone 4)

Statement: if `G` gives the same value on `ω` and on `flipAt t ω` (it ignores coin `t`), then
`∑ ω, G ω * X ω t = 0`. The paths come in pairs `{ω, flipAt t ω}`, and the two terms of a pair cancel.

**R11 · `refine Finset.sum_involution (fun a _ => g a) ?_ ?_ ?_ ?_`** changes the **goal list**: to show a sum is
`0`, pair its terms with a map `g`. Four goals: each pair cancels; `g` moves every `a` whose term is non-zero;
`g` stays in the set; `g` undoes itself. Placeholders: `{α : Type} [Fintype α] (f : α → ℤ) (g : α → α)`
(`Fintype α`: `α` is finite, as `Path n` and `Bool × Bool` are).

| Before | After |
|---|---|
| `⊢ ∑ a, f a = 0` | `⊢ ∀ a ∈ Finset.univ, f a + f (g a) = 0`, `⊢ ∀ a ∈ Finset.univ, f a ≠ 0 → g a ≠ a`, `⊢ ∀ a ∈ Finset.univ, g a ∈ Finset.univ`, `⊢ ∀ a ∈ Finset.univ, g (g a) = a` |

**R12 · `rw [if_pos hc]`, `rw [if_neg hc]`** change the **goal**: an `if` whose condition you can prove (or
refute) becomes its branch. For `if t = t then …` write `if_pos rfl`. Placeholders:
`{α : Type} (c : Prop) [Decidable c] (x y : α)`.

| Before | After |
|---|---|
| `hc : c ⊢ P (if c then x else y)` | `⊢ P x` |
| `hc : ¬c ⊢ P (if c then x else y)` | `⊢ P y` |

**R13 · `have := congrFun he a`, `have := congrArg f he`** change the **context**: from an equation `he` they
add a consequence named `this`. `congrFun he a`: from an equation of functions `he : f = g`, the equation at
the point `a`. `congrArg f he`: from any equation `he : x = y`, the equation `f x = f y`; with `f := Prod.snd`
it compares the second coordinates of two pairs (W1). Placeholders: `{α β : Type} (f g : α → β) (a : α)`, and
`(x y : α × β)` for the pair example. In the milestone, the point is `t`: a path equal to its own flip would
satisfy `flipAt t ω t = ω t`.

| Before | After |
|---|---|
| `he : f = g ⊢ G` | `this : f a = g a ⊢ G` |
| `he : x = y ⊢ G` | `this : x.2 = y.2 ⊢ G` |

**R14 · `simp at h`** changes the **context**, and here **closes** the goal: when `h` simplifies to `False`,
any goal follows. Placeholders: `(b : Bool)`. In the milestone, `simp [flipAt] at this` turns
`flipAt t ω t = ω t` into `(!ω t) = ω t` (R8), which is `False`.

| Before | After |
|---|---|
| `h : (!b) = b ⊢ G` | no goals |

**R15 · `Finset.mem_univ a`** **closes** `a ∈ Finset.univ`: every value lies in the full set.

| Before | After |
|---|---|
| `⊢ a ∈ Finset.univ` | no goals |

**R16 · `Function.update_idem`, `Function.update_eq_self`** change the **goal**: updating twice at the same
point is updating once with the last value; updating at `a` with the old value `f a` changes nothing. With
`Bool.not_not` (`!!b = b`) they show `flipAt t (flipAt t ω) = ω`; `simp [flipAt]` applies all three.

| Before | After |
|---|---|
| `⊢ P (Function.update (Function.update f a v) a w)` | `⊢ P (Function.update f a w)` |
| `⊢ P (Function.update f a (f a))` | `⊢ P f` |

**W1: pairing on two coins.** In the guide, `g` sees only the first of two coins on `Bool × Bool`, and the
map `(ω.1, !ω.2)` flips the second. R11 leaves, first of four:

```lean-goal
⊢ ∀ a ∈ Finset.univ, g a.1 * up a.2 + g (a.1, !a.2).1 * up (a.1, !a.2).2 = 0
```

`cases ω.2 <;> simp [up]` closes it. In the second goal, after `intro ω _ _ he`, the hypothesis is
`he : (ω.1, !ω.2) = ω`: an equation of pairs, not of functions, so use R13's `congrArg Prod.snd he` (not
`congrFun`). It adds `this : (ω.1, !ω.2).2 = ω.2`, which `simp at this` (R14) reduces to `False`. The third
goal is R15, the fourth `simp`.

---

## Part 5 · `cross_zero` (milestone 5)

Statement: for `s < t`, `∑ ω, pos s (pre ω s) * X ω s * (pos t (pre ω t) * X ω t) = 0`. Flip the **later**
coin `t`: `pre ω s`, `X ω s` and `pre ω t` stay (milestones 1 and 2), `X ω t` changes sign. So milestone 4
applies with `G ω = pos s (pre ω s) * X ω s * pos t (pre ω t)`.

When you write `sum_mul_X_eq_zero t (fun ω => …) (by …)`, Lean puts `flipAt t ω` into the `fun` before
showing the `by` goal, so you see `pos s (pre (flipAt t ω) s) * …` directly, ready for `rw`.

**R17 · `hst.le`, `hst.ne`, `le_rfl`** are ready-made facts to pass as lemma arguments: from `hst : s < t`,
`hst.le : s ≤ t` and `hst.ne : s ≠ t`; and `le_rfl : t ≤ t`. So `pre_flipAt hst.le` and `pre_flipAt le_rfl`
are milestone 1 at `s` and at `t`, and `if_neg hst.ne` picks the `else` branch of milestone 2. Placeholders:
`{α : Type} [PartialOrder α] (s t : α)`.

| Before | After |
|---|---|
| `hst : s < t ⊢ s ≤ t ∧ s ≠ t ∧ t ≤ t` | no goals (`exact ⟨hst.le, hst.ne, le_rfl⟩`) |

**R18 · `apply Finset.sum_congr rfl`** changes the **goal**: two sums over the same set are equal if their terms
are. Use it when two sums differ only by how a product is bracketed (`a * b * (c * d)` vs `a * b * c * d`),
then `intro x _` and `ring`. Placeholders: `{α : Type} (s : Finset α) (f g : α → ℤ)`.

| Before | After |
|---|---|
| `⊢ ∑ x ∈ s, f x = ∑ x ∈ s, g x` | `⊢ ∀ x ∈ s, f x = g x` |

---

## Part 6 · `pnl_sum_zero`

Statement: `∑ ω, pnl pos ω = 0`. Swap the sums (steps outside, paths inside), and each inner sum is
milestone 4 with `G ω = pos t (pre ω t)`.

**R19 · `rw [Finset.sum_comm]`** changes the **goal**: the two sums of a double sum change places. `rw`
rewrites the **first** double sum it finds (and identical copies), not the others. Placeholders:
`{α β : Type} [Fintype α] [Fintype β] (f : α → β → ℤ)`.

| Before | After |
|---|---|
| `⊢ P (∑ x, ∑ y, f x y)` | `⊢ P (∑ y, ∑ x, f x y)` |

**R20 · `apply Finset.sum_eq_zero`** changes the **goal**: a sum is `0` if every term is. Placeholders:
`{α : Type} (s : Finset α) (f : α → ℤ)`.

| Before | After |
|---|---|
| `⊢ ∑ i ∈ s, f i = 0` | `⊢ ∀ x ∈ s, f x = 0` |

---

## Part 7 · `ito_isometry`

Statement: `∑ ω, pnl pos ω ^ 2 = ∑ ω, ∑ t, pos t (pre ω t) ^ 2`. Expand the square into a double sum over
`(s, t)`, move the path sum inside, keep the diagonal `t = s` (where `X * X = 1`) and kill the rest
(milestone 5, and its mirror image for `t < s`).

**R21 · `sq`** changes the **goal**: `a ^ 2 = a * a`. Placeholders: `(a : ℤ)`.

| Before | After |
|---|---|
| `⊢ P (a ^ 2)` | `⊢ P (a * a)` |

**R22 · `Finset.sum_mul_sum`** changes the **goal**: a product of two sums becomes one double sum,
`(∑ i, f i) * (∑ j, g j) = ∑ i, ∑ j, f i * g j`. Placeholders:
`{α β : Type} (s : Finset α) (t : Finset β) (f : α → ℤ) (g : β → ℤ)`.

| Before | After |
|---|---|
| `⊢ P ((∑ i ∈ s, f i) * ∑ j ∈ t, g j)` | `⊢ P (∑ i ∈ s, ∑ j ∈ t, f i * g j)` |

**R23 · `rw [Finset.sum_eq_single a]`** changes the **goal list**: a sum becomes its term at `a`, plus two side
goals: every other term is `0`, and `a ∉ s → f a = 0` (over `Finset.univ` that is impossible: R15 with
R26). Placeholders: `{α : Type} [Fintype α] (f : α → ℤ) (a : α)`.

| Before | After |
|---|---|
| `⊢ P (∑ x, f x)` | `⊢ P (f a)`, `⊢ ∀ b ∈ Finset.univ, b ≠ a → f b = 0`, `⊢ a ∉ Finset.univ → f a = 0` |

**R24 · `mul_mul_mul_comm`** changes the **goal**: `a * b * (c * d) = a * c * (b * d)`. On a diagonal term
`p * X * (p * X)` it gives `p * p * (X * X)`, ready for milestone 3. Placeholders: `(a b c d : ℤ)`.

| Before | After |
|---|---|
| `⊢ P (a * b * (c * d))` | `⊢ P (a * c * (b * d))` |

**R25 · `rcases lt_or_gt_of_ne hab with h | h`** changes the **goal list**: from `hab : a ≠ b` two goals, one with
`h : a < b` and one with `h : b < a`. Placeholders: `{α : Type} [LinearOrder α] (a b : α)` (`Fin n` is a
linear order).

| Before | After |
|---|---|
| `hab : a ≠ b ⊢ G` | `h : a < b ⊢ G`, `h : b < a ⊢ G` |

**R26 · `exact absurd hp hn`** **closes** any goal from `hp : p` and `hn : ¬p`.

| Before | After |
|---|---|
| `hp : p, hn : ¬p ⊢ G` | no goals |

**W2: keep the diagonal of a 3×3 table.** With `hoff : ∀ i j, i ≠ j → c i j = 0`, R18 then R23:

```lean-goal
⊢ ∑ i, ∑ j, c i j = ∑ i, c i i
⊢ ∀ x ∈ Finset.univ, ∑ j, c x j = c x x
```

**W3: the square of a sum is a double sum.** `simp only [sq, Finset.sum_mul_sum]` turns
`∑ k, (∑ i, b k i) ^ 2` into `∑ k, ∑ i, ∑ j, b k i * b k j` under the outer sum, where `rw` could not reach
(the inner sum depends on the bound `k`).

---

## Part 8 · `lookahead_vs_causal`

Statement: the look-ahead position earns exactly `n` on every path, and no causal strategy is an arbitrage.
The second part is (1) in disguise: a sum of non-negative terms with one positive term is positive, not `0`.

**R27 · `refine ⟨fun a => ?_, ?_⟩`** changes the **goal list**: splits `(∀ a, P a) ∧ Q` and introduces `a` in
the first goal. Placeholders: `{α : Type} (P : α → Prop) (Q : Prop)`.

| Before | After |
|---|---|
| `⊢ (∀ (a : α), P a) ∧ Q` | `a : α ⊢ P a`, `⊢ Q` |

**R28 · `Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`** change the **goal**: a sum of a constant
over `Fin n` is `n • c`. `simp` does the whole chain, and closes `∑ _i : Fin n, (1 : ℤ) = n`. Placeholders:
`(n : ℕ) (c : ℤ)`.

| Before | After `sum_const` | After `card_univ` | After `card_fin` |
|---|---|---|---|
| `⊢ P (∑ _i, c)` | `⊢ P (Finset.univ.card • c)` | `⊢ P (Fintype.card (Fin n) • c)` | `⊢ P (n • c)` |

| Before | After `simp` |
|---|---|
| `⊢ ∑ _i, 1 = ↑n` | no goals |

**R29 · `rintro ⟨a, ha, b, hb⟩`** changes the **goal and the context**: `¬X` is `X → False`, so it introduces
the `∃`/`∧` pieces and leaves `False`. Placeholders: `{α β : Type} (P : α → Prop) (Q : α → β → Prop)`.

| Before | After |
|---|---|
| `⊢ ¬∃ a, P a ∧ ∃ b, Q a b` | `a : α, ha : P a, b : β, hb : Q a b ⊢ False` |

**R30 · `apply Finset.sum_pos'`** changes the **goal list**: a sum is positive if every term is `≥ 0` and some
term is `> 0`. Placeholders: `{α : Type} (s : Finset α) (f : α → ℤ)`. As a term:
`Finset.sum_pos' (fun ω _ => hnn ω) ⟨ω, Finset.mem_univ _, hω⟩`.

| Before | After |
|---|---|
| `⊢ 0 < ∑ i ∈ s, f i` | `⊢ ∀ i ∈ s, 0 ≤ f i`, `⊢ ∃ i ∈ s, 0 < f i` |

---

## Traps

- **The proof starts with `by`.** Tactics only run after `by`. Replacing `sorry` with `unfold pnl` directly
  gives ``Unknown identifier `unfold` `` (with `induction`, ``Unknown identifier `induction` ``).
- **A FAIL with no Lean error in sight: run `./check -v lean H208`.** The short report shows the last 25 lines,
  which are the checker's own probes (`#print axioms`, elaborated definitions); Lean's real errors come
  before them. `-v` prints everything.
- **`rw [Finset.sum_comm]` hits the first double sum only.** In `ito_isometry`, once both sides are double
  sums, a second `rw [Finset.sum_comm]` swaps the same side back. Swap the right side first, while it is the
  only double sum (SKELETON step 1).
- **`omega` does not see through `↑⟨↑i, ⋯⟩`.** The side goal of R2 is `⟨↑i, ⋯⟩ ≠ t`, and `omega` alone fails on
  it. Strip the `Fin.mk` with R3 first.
- **`cases hω : ω s` seems to do nothing:** the goal shows `X (flipAt s ω) s`, not `ω s`. The information is in
  `hω`; give it to `simp` together with the definitions it must open.
- **Bracketing matters to `rw` and `exact`.** Milestone 4 gives `∑ ω, G ω * X ω t` with `G` a product, so its
  terms are `a * b * c * d`, while the spec writes `a * b * (c * d)`. Bridge with R18 and `ring`.
- **`flip` is already a Lean function.** The helper is called `flipAt` so it does not clash with `flip`.
- **Indices are `Fin n`, prefixes are `Fin ↑t`.** `pre ω t` has type `Fin ↑t → Bool`, a type that depends on
  `t`. Two prefixes are compared with `funext` (R1), never by their lengths.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| functions equal | `funext i` | R1 |
| read `Function.update f a v` away from / at `a` | `rw [Function.update_of_ne]` / `Function.update_self` | R2, R8 |
| `⟨k, hk⟩ ≠ t` → numbers | `rw [ne_eq, Fin.ext_iff, Fin.val_mk]` then `omega` | R3, R4 |
| split on a fact / a `Bool` / an `if` | `by_cases h : p` / `cases hb : b` / `split` | R5, R7, R10 |
| eliminate an equation `h : a = b` | `subst h` | R6 |
| unfold a definition | `unfold d` | R9 |
| pick an `if` branch | `rw [if_pos h]` / `rw [if_neg h]` / `if_pos rfl` | R12 |
| a sum cancels in pairs | `refine Finset.sum_involution (fun a _ => g a) ?_ ?_ ?_ ?_` | R11 |
| function equation at a point / both sides into `f` | `have := congrFun he a` / `have := congrArg f he` | R13 |
| hypothesis is absurd | `simp at h` / `exact absurd hp hn` | R14, R26 |
| `a ∈ Finset.univ` | `Finset.mem_univ a` | R15 |
| update twice, update with old value | `simp` (`Function.update_idem`, `Function.update_eq_self`) | R16 |
| `s ≤ t`, `s ≠ t`, `t ≤ t` from `hst : s < t` | `hst.le`, `hst.ne`, `le_rfl` | R17 |
| sums equal term by term | `apply Finset.sum_congr rfl` | R18 |
| swap a double sum | `rw [Finset.sum_comm]` | R19 |
| every term is `0` | `apply Finset.sum_eq_zero` | R20 |
| square of a sum → double sum | `simp only [sq, Finset.sum_mul_sum]` | R21, R22 |
| keep one term of a sum | `rw [Finset.sum_eq_single a]` | R23 |
| regroup `a * b * (c * d)` | `rw [mul_mul_mul_comm]` | R24 |
| `t ≠ s` → `t < s` or `s < t` | `rcases lt_or_gt_of_ne h with h \| h` | R25 |
| `(∀ a, P a) ∧ Q` | `refine ⟨fun a => ?_, ?_⟩` | R27 |
| sum of a constant | `simp` | R28 |
| unpack `¬∃ …` | `rintro ⟨a, ha, b, hb⟩` | R29 |
| sum is positive | `Finset.sum_pos'` | R30 |
| see the state | infoview | |
