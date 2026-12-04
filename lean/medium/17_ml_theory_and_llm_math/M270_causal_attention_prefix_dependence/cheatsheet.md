# M270 · Causal attention sees only the past, and stacking preserves it: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `intro`, `exact`, `apply` (E003),
induction on lists (E015), bounded quantifiers `∀ x ∈ xs` (E025), Prop-valued definitions (E030) and
`have` (E021). E151 and M263 introduced `unfold`, `Finset.sum_div` and `.ne'`
(`(Real.exp_pos a).ne' : rexp a ≠ 0`); this problem reuses them. **New here:** attention written with
Mathlib's matrices (`*ᵥ`, `⬝ᵥ`, `•`); sums over a filter `∑ k ∈ univ.filter (· ≤ t), …` and the
lemmas that move between a masked sum and a filtered one (`Finset.sum_filter`, `Finset.mem_filter`,
`Finset.sum_congr`, `Finset.sum_pos`); `split_ifs`; statements packaged as a `def` (`Causal`) and
used with `intro`, `apply` and `rw`; and induction on a `List`.

Why it matters: a decoder-only transformer must not let token `t` see tokens after it, or training
on whole sequences would leak the answer. The causal mask gives every key `j > t` the weight `0`.
Part 1 checks that the masked weights still sum to 1. Part 2 proves that the
attention output at `t` depends only on `X 0, …, X t`. Parts 3 and 4 show that a residual block with
a position-wise MLP keeps this, and so does any stack of such layers. Parts 3 and 4 together say a
whole decoder stack is causal, which is also why a KV cache that stores only past keys and values is
enough to compute the next token.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`, `have`, `refine` or `exact`. It says what
changes (**goal**, **context**, or **goal list**), lists the placeholders with their types, then shows
the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal. `G : Prop` is any goal; an entry that only adds a hypothesis
  shows the new hypothesis and leaves `⊢ G` alone, and `g : … → G` is only there to finish the example.
- "no goals" means the tactic closed the goal.
- Placeholders are written as Lean binders. `{m : ℕ}`, `Fin m`, `s : Fin m` and `f g : Fin m → ℝ`
  stand in for the exercise's `T`, `Fin T`, `t` and `X Y`: a position type, a query position and two
  inputs. Unlike M263, no `Fin (m + 1)` is needed: here the filter is nonempty because it contains
  `s`, not because the index type is.
- The guide's objects and the exercise's objects they stand in for:
  - `msk f s j = if j ≤ s then f j else 0` plays the role of `w` (a masked quantity) for R1, R2;
  - `Agree F` ("`F f` depends only on `f 0`") plays the role of `Causal T F` for R7, R13, R18;
  - `run fs a` (apply the functions of `fs` to the number `a`, first first) plays the role of
    `stack Fs X` for R17.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `X : Fin T → Fin d → ℝ` | `T` tokens, each a real vector of length `d`: `X t` is the vector of token `t` |
| `Matrix (Fin d) (Fin d) ℝ` | a real `d × d` matrix |
| `Wq *ᵥ X t` | matrix times vector: the query of token `t` (`open Matrix` makes `*ᵥ` parse) |
| `u ⬝ᵥ v` | the dot product `∑ i, u i * v i` |
| `Wq *ᵥ X t ⬝ᵥ Wk *ᵥ X k` | the score `(Wq *ᵥ X t) ⬝ᵥ (Wk *ᵥ X k)`, printed without the brackets |
| `c • v` | the number `c` times every entry of the vector `v` |
| `rexp t` | `Real.exp t`; you type `exp` under `open Real` |
| `∑ k with k ≤ t, f k` | `∑ k ∈ univ.filter (· ≤ t), f k`: the sum over the positions `k ≤ t` only |
| `k ∈ {x \| x ≤ t}` | `k ∈ univ.filter (· ≤ t)`; Lean prints the filter like a set, but it is still a `Finset`, and `Finset.mem_filter` (R10) opens it |
| `∀ j ≤ t, X j = Y j` | `∀ j, j ≤ t → X j = Y j`: the inputs agree on every position up to `t` |
| `Causal T F` | `∀ X Y t, (∀ j ≤ t, X j = Y j) → F X t = F Y t`: output `t` sees only inputs `0, …, t` |
| `stack (F :: Fs) X` | `stack Fs (F X)`: apply `F` first, then the rest; `stack [] X` is `X` |
| `x✝ : j ∈ univ` | an unnamed hypothesis (from `fun j _ => …`); you may ignore it |
| `case pos`, `case neg` | the two goals after `split_ifs`: the condition holds / fails |

---

## Part 1 · `weights_sum_one`

Statement: `∑ j, w Wq Wk X t j = 1`. The masked weights of one query `t` sum to 1. After `unfold w`
the sum is `∑ j, if j ≤ t then rexp (score Wq Wk X t j) / S else 0`, where `S` is the denominator
`∑ k with k ≤ t, rexp (score Wq Wk X t k)`.

**R1 · `unfold msk`** changes the **goal**: the defined name is replaced by its body, here an `if`.
`unfold` rewrites under `∑` too. Use it on `w`, `score` and `block` (`attn` needs no `unfold`, R9).
Placeholders: `{m : ℕ} (f : Fin m → ℝ) (s : Fin m)`.

| Before | After |
|---|---|
| `⊢ P (∑ j, msk f s j)` | `⊢ P (∑ j, if j ≤ s then f j else 0)` |

**R2 · `rw [← Finset.sum_filter]`** changes the **goal**. The lemma is
`Finset.sum_filter : ∑ a ∈ s with p a, f a = ∑ a ∈ s, if p a then f a else 0`; `←` uses it right to
left, so the `if … else 0` becomes a smaller index set. Placeholders: `{m : ℕ} (f : Fin m → ℝ) (s : Fin m)`.

| Before | After |
|---|---|
| `⊢ P (∑ j, if j ≤ s then f j else 0)` | `⊢ P (∑ a with a ≤ s, f a)` |

**R3 · `rw [← Finset.sum_div]`** changes the **goal**: a common denominator moves out of the sum,
here a filtered sum. `Finset.sum_div : (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a`. Placeholders:
`{m : ℕ} (f : Fin m → ℝ) (s : Fin m) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ j with j ≤ s, f j / c)` | `⊢ P ((∑ i with i ≤ s, f i) / c)` |

**R4 · `have hs := Finset.mem_filter.2 ⟨Finset.mem_univ s, le_rfl⟩`** changes the **context**.
`Finset.mem_filter : a ∈ s.filter p ↔ a ∈ s ∧ p a`; `.2` builds the membership from its two parts,
`Finset.mem_univ s : s ∈ univ` and `le_rfl : s ≤ s`. Write the type of `hs` (as in the guide) or use
the term directly as an argument. Placeholders: `{m : ℕ} (s : Fin m)`.

| Before | After |
|---|---|
| `⊢ G` | `hs : s ∈ {x \| x ≤ s} ⊢ G` |

**R5 · `have hS : 0 < ∑ k ∈ univ.filter (· ≤ s), exp (f k) := Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨s, hs⟩`**
changes the **context**. The lemma is `Finset.sum_pos : (∀ i ∈ A, 0 < f i) → A.Nonempty → 0 < ∑ i ∈ A, f i`.
`A.Nonempty` means `∃ x, x ∈ A`, so `⟨s, hs⟩` (a member and R4's proof) proves it. With the type of
`hS` written out, Lean can fill the `_` in `Real.exp_pos _`. Placeholders:
`{m : ℕ} (f : Fin m → ℝ) (s : Fin m) (hs : s ∈ univ.filter (· ≤ s))`.

| Before | After |
|---|---|
| `hs : s ∈ {x \| x ≤ s} ⊢ G` | `hS : 0 < ∑ k with k ≤ s, rexp (f k) ⊢ G` |

**R6 · `rw [div_self h]`** changes the **goal** and here **closes** it. `div_self : a ≠ 0 → a / a = 1`.
After the rewrite the goal is `1 = 1`, which `rw` closes with `rfl`. Get `h` from R5 with `hS.ne'`.
Placeholders: `(a : ℝ) (h : a ≠ 0)`.

| Before | After |
|---|---|
| `h : a ≠ 0 ⊢ a / a = 1` | no goals |

**W1: a strict mask `j < s`** (R2, R3, `rw [hsum]`, then R6 with `hc.ne'`, which closes the goal):

```lean-goal
⊢ (∑ j, if j < s then f j / c else 0) = 1
⊢ ∑ a with a < s, f a / c = 1
⊢ (∑ i with i < s, f i) / c = 1
⊢ c / c = 1
```

---

## Part 2 · `attn_causal`

Statement: `Causal T (attn Wq Wk Wv)`. If two inputs `X`, `Y` agree on positions `0, …, t`, the
attention outputs at `t` are equal. Two facts come first: the scores agree on every visible key
(`hs`), and so do the denominators (`hden`). Then compare the output sums term by term.

**R7 · `intro f g h`** changes the **goal and the context**. The goal `Agree F` is a `def` whose body
is `∀ f g, f 0 = g 0 → F f = F g`; `intro` looks through the definition by itself, so no `unfold` is
needed first. For `Causal T F`, write `intro X Y t h`. Placeholders: `(F : (ℕ → ℕ) → ℕ)`.

| Before | After |
|---|---|
| `⊢ Agree F` | `f g : ℕ → ℕ, h : f 0 = g 0 ⊢ F f = F g` |

**R8 · `rw [h s le_rfl]`** changes the **goal**. `h : ∀ j ≤ s, f j = g j` is a family of equations;
giving it the point `s` and the proof `le_rfl : s ≤ s` picks the equation `f s = g s`, and every
`f s` in the goal becomes `g s`. For a visible key, give `h k hk` with `hk : k ≤ s`. Placeholders:
`{m : ℕ} (f g : Fin m → ℝ) (s : Fin m)`.

| Before | After |
|---|---|
| `h : ∀ j ≤ s, f j = g j ⊢ P (f s)` | `⊢ P (g s)` |

**R9 · `refine Finset.sum_congr rfl (fun k hk => ?_)`** changes the **goal and the context**: an
equation between two sums over the same index set becomes an equation between their terms.
`Finset.sum_congr : s₁ = s₂ → (∀ x ∈ s₂, f x = g x) → s₁.sum f = s₂.sum g`; `rfl` says the index sets
are equal, and the new goal has the index `k` and `hk : k ∈ A`. Placeholders:
`{m : ℕ} (u v : Fin m → ℝ) (s : Fin m)`.

| Before | After |
|---|---|
| `⊢ ∑ k with k ≤ s, u k = ∑ k with k ≤ s, v k` | `k : Fin m, hk : k ∈ {x \| x ≤ s} ⊢ u k = v k` |

It also works when the sums are hidden behind a definition: with `tot u = ∑ k, u k`, the goal
`tot u = tot v` takes R9 directly, with no `unfold tot`. So in `attn_causal`, R9 opens the goal
`attn Wq Wk Wv X t = attn Wq Wk Wv Y t` without `unfold attn`.

| Before | After |
|---|---|
| `⊢ tot u = tot v` | `k : Fin m ⊢ u k = v k` |

**R10 · `rw [Finset.mem_filter] at hk`** changes the **context**: membership in the filter becomes the
pair "in `univ`, and `k ≤ s`". Then `hk.2 : k ≤ s`. Placeholders: `{m : ℕ} (k s : Fin m)`.

| Before | After |
|---|---|
| `hk : k ∈ {x \| x ≤ s} ⊢ G` | `hk : k ∈ univ ∧ k ≤ s ⊢ G` |

**R11 · `split_ifs with hj`** changes the **goal list**: a goal containing `if j ≤ s then a else b`
becomes two goals, one with `hj : j ≤ s` and `a`, one with `hj : ¬j ≤ s` and `b`. Every `if` on the
same condition is split at once, so both sides of an equation are handled together. Placeholders:
`{m : ℕ} (j s : Fin m) (a b c : ℝ) (P : ℝ → ℝ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (if j ≤ s then a else b) c` | `hj : j ≤ s ⊢ P a c`, `hj : ¬j ≤ s ⊢ P b c` |

**R12 · `rw [zero_smul]`** changes the **goal**: `zero_smul : 0 • v = 0`, zero times a vector is the
zero vector. Each `rw` rewrites one pattern, so the second side needs a second `rw [zero_smul]`, after
which `rw` closes `0 = 0`. Placeholders: `{n : ℕ} (u v : Fin n → ℝ)`.

| Before | After `rw [zero_smul]` | After `rw [zero_smul]` again |
|---|---|---|
| `⊢ 0 • u = 0 • v` | `⊢ 0 = 0 • v` | no goals |

**W2: two sums over a filter agree** (R9, R10, then R8 with `h k hk.2`, which closes the goal):

```lean-goal
⊢ ∑ k with k ≤ s, rexp (f k) = ∑ k with k ≤ s, rexp (g k)
⊢ rexp (f k) = rexp (g k)
```

| After R9 | After R10 |
|---|---|
| `hk : k ∈ {x \| x ≤ s} ⊢ rexp (f k) = rexp (g k)` | `hk : k ∈ univ ∧ k ≤ s ⊢ rexp (f k) = rexp (g k)` |

---

## Part 3 · `block_causal`

Statement: `Causal T (block Wq Wk Wv φ)`, where `block … X t = φ (X t + attn Wq Wk Wv X t)`: add the
attention output to the token (the residual connection), then apply the same map `φ` (the MLP) at
every position. Use `attn_causal`. After R7 and `unfold block` (R1) the goal is
`φ (X t + attn Wq Wk Wv X t) = φ (Y t + attn Wq Wk Wv Y t)`; R8 handles `X t`.

**R13 · `rw [hF f g h]`** changes the **goal**. `hF : Agree F` is a `def` with a `∀` body, so it can be
used like a function: `hF f g h : F f = F g`. A theorem works the same way:
`attn_causal Wq Wk Wv X Y t h : attn Wq Wk Wv X t = attn Wq Wk Wv Y t`. Placeholders:
`(F : (ℕ → ℕ) → ℕ) (hF : Agree F) (f g : ℕ → ℕ) (h : f 0 = g 0)`.

| Before | After |
|---|---|
| `hF : Agree F ⊢ P (F f)` | `⊢ P (F g)` |

---

## Part 4 · `stack_causal`

Statement: if every layer in the list `Fs` is causal, so is `stack Fs` (apply them in order). The
proof is an induction on `Fs`. In the `cons F Fs` step, two causal maps are chained: if `X` and `Y`
agree up to `t`, then `F` makes `F X` and `F Y` agree up to `t` (at each `j ≤ t`, using only inputs
up to `j`), and that is what `stack Fs` needs.

**R14 · `induction l with | nil => … | cons a l ih => …`** changes the **goal list**: one goal for the
empty list and one for `a :: l`. The hypothesis `h` about `l` is generalized by itself: in the `cons`
goal, `ih` asks for `h` on the tail, and `h` now talks about `a :: l`. Placeholders:
`{β : Type} (R : β → Prop) (Q : List β → Prop) (l : List β) (h : ∀ a ∈ l, R a)`.

| Before | After |
|---|---|
| `h : ∀ a ∈ l, R a ⊢ Q l` | `h : ∀ a ∈ [], R a ⊢ Q []`, `ih : (∀ a ∈ l, R a) → Q l, h : ∀ a_1 ∈ a :: l, R a_1 ⊢ Q (a :: l)` |

**R15 · `List.mem_cons_self : a ∈ a :: l`** changes the **context** when used in a `have`: the head is in
the list, so `h a List.mem_cons_self` gives the fact for the head. Placeholders:
`{β : Type} (R : β → Prop) (a : β) (l : List β)`.

| Before | After |
|---|---|
| `h : ∀ b ∈ a :: l, R b ⊢ G` | `ha : R a ⊢ G` |

**R16 · `List.mem_cons_of_mem a hb : b ∈ a :: l`** (from `hb : b ∈ l`) changes the **context** when
used in a `have`: `fun b hb => h b (List.mem_cons_of_mem a hb)` turns a fact about every member of
`a :: l` into one about every member of the tail `l`, which is what `ih` asks for. Placeholders:
as in R15.

| Before | After |
|---|---|
| `h : ∀ b ∈ a :: l, R b ⊢ G` | `hl : ∀ b ∈ l, R b ⊢ G` |

**R17 · `exact` sees through one step of a list recursion.** By the definition, `run [] a` is `a` and
`run (f :: fs) a` is `run fs (f a)`. `exact` and `apply` accept a fact about the right-hand form as
a proof of the left-hand one, with no `unfold`. The same holds for `stack [] X t` (it is `X t`) and
`stack (F :: Fs) X t` (it is `stack Fs (F X) t`). Placeholders:
`(f : ℕ → ℕ) (fs : List (ℕ → ℕ)) (a : ℕ)`.

| Before | After `exact h` |
|---|---|
| `h : P a ⊢ P (run [] a)` | no goals |
| `h : P (run fs (f a)) ⊢ P (run (f :: fs) a)` | no goals |

With `apply` instead of `exact` (Placeholders: also `(Q : Prop)`), the hypothesis that is still
missing becomes the goal:

| Before | After `apply h` |
|---|---|
| `h : Q → P (run fs (f a)) ⊢ P (run (f :: fs) a)` | `⊢ Q` |

**R18 · `apply hF f g`** changes the **goal**: `hF f g : f 0 = g 0 → F f = F g` concludes the goal,
so `apply` leaves its hypothesis as the new goal. With `hFs : Causal T (stack Fs)`,
`apply hFs (F X) (F Y) t` turns `stack (F :: Fs) X t = stack (F :: Fs) Y t` into
`∀ j ≤ t, F X j = F Y j` (R17 lets `apply` match). Placeholders: as in R13.

| Before | After |
|---|---|
| `hF : Agree F ⊢ F f = F g` | `⊢ f 0 = g 0` |

**R19 · `hi.trans hj`** **closes** `i ≤ s` from `hi : i ≤ j` and `hj : j ≤ s` (`le_trans`): an input
position `i` the layer reads for output `j ≤ s` is itself `≤ s`. Placeholders: `{m : ℕ} (i j s : Fin m)`.

| Before | After |
|---|---|
| `hi : i ≤ j, hj : j ≤ s ⊢ i ≤ s` | no goals |

**W3: an `Agree` layer fed into another** (R7, then R18 twice, then `exact h`). The goal after R7 shows
the composite `fun f => G (F f)` unapplied; `apply` sees through it as `exact` does:

```lean-goal
⊢ Agree fun f => G (F f)
⊢ (fun f => G (F f)) f = (fun f => G (F f)) g
⊢ F f 0 = F g 0
⊢ f 0 = g 0
```

---

## Traps

- `positivity` does not prove `0 < ∑ k ∈ univ.filter (· ≤ t), …`: it fails with "failed to prove
  strict positivity, but it would be possible to prove nonnegativity", because a filter may be
  empty. Use `Finset.sum_pos` with the member `t` (R4, R5).
- `rw [h]` or `rw [hs k …]` cannot reach the summation variable `k` inside `∑ k …`. With
  `h : ∀ j ≤ s, f j = g j`, `rw [h]` on a sum of `exp (f k)` fails with "Did not find an occurrence of
  the pattern `f ?j`". Go term by term with `Finset.sum_congr` (R9) and rewrite inside.
- Do not try to replace `X` by `Y` everywhere in `attn_causal`: for a masked key `j > t` the vectors
  `Wv *ᵥ X j` and `Wv *ᵥ Y j` may differ. Only the weight `0` makes those terms equal (R11, R12).
- A visible key needs both the numerator and the denominator rewritten. The numerator is one term
  (`hs j hj`); the denominator is a sum (`hden`), proved before with R9.
- After `rw [Finset.mem_filter] at hk` the fact you want is `hk.2`, not `hk`.
- `hs : ∀ k ≤ t, …` must be proved with `t` and `X Y` fixed but `k` free (`intro k hk` inside its
  `have`). Then one `have` serves both `hden` and the visible-key goal.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| expose a definition | `unfold w` / `unfold score` / `unfold block` | R1 |
| `∑ j, if j ≤ t then … else 0` → filtered sum | `rw [← Finset.sum_filter]` | R2 |
| `∑ … , f k / c` → `(∑ …, f k) / c` | `rw [← Finset.sum_div]` | R3 |
| `t ∈ univ.filter (· ≤ t)` | `Finset.mem_filter.2 ⟨Finset.mem_univ t, le_rfl⟩` | R4 |
| `0 <` a sum over a nonempty filter | `Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨t, ht⟩` | R5 |
| `S / S` → `1` | `rw [div_self hS.ne']` | R6 |
| open a `Causal` goal | `intro X Y t h` | R7 |
| `X t` → `Y t`, `X k` → `Y k` | `rw [h t le_rfl]`, `rw [h k hk]` | R8 |
| equal sums, term by term | `refine Finset.sum_congr rfl (fun k hk => ?_)` | R9 |
| `k ∈ filter` → `k ≤ t` | `rw [Finset.mem_filter] at hk`, then `hk.2` | R10 |
| split on the mask | `split_ifs with hj` | R11 |
| `0 • v` → `0` | `rw [zero_smul, zero_smul]` | R12 |
| use `Causal` as an equation | `rw [attn_causal Wq Wk Wv X Y t h]` | R13 |
| induction on the list | `induction Fs with \| nil => … \| cons F Fs ih => …` | R14 |
| fact for the head | `h F List.mem_cons_self` | R15 |
| fact for the tail | `fun G hG => h G (List.mem_cons_of_mem F hG)` | R16 |
| `stack [] X t`, `stack (F :: Fs) X t` | nothing: `exact` / `apply` see through | R17 |
| goal is a `Causal` conclusion | `apply hFs (F X) (F Y) t` | R18 |
| `i ≤ j → j ≤ t → i ≤ t` | `hi.trans hj` | R19 |
| rewrite several equations | `rw [hs j hj, hden, h j hj]` | TACTIC_STATES |
