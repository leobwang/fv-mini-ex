# M271 · Attention without positions is permutation-equivariant: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `funext` (E022) and `have` (E021).
E151 introduced `softmax` (`softmax x i = exp (x i) / ∑ j, exp (x j)`) and `unfold`; E074 introduced the
matrix-vector product `*ᵥ`. **New here:** permutations `Equiv.Perm`, reordering a vector as `X ∘ σ`,
reindexing a finite sum by a permutation (`Fintype.sum_equiv`), `congr 1`, and proving a definitional
equation with `rfl` so that `rw` can use it.

Why it matters: self-attention with no positional encoding only sees the tokens as a bag. Reorder the
input tokens by `σ` and every output is reordered the same way (Part 2): attention cannot tell which token
came first. Pooling the outputs with a sum then forgets the order completely (Part 3). That is why
transformers add positional information (M272, RoPE). The reason is that every sum over keys, including
softmax's denominator (Part 1), is a sum over all positions, and such a sum does not care about order.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`, `refine`, `have` or `exact`. It says what changes
(**goal**, **context**, or **goal list**), lists the placeholders with their types, then shows the proof
state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal. `G : Prop` is any goal; an entry that only adds a hypothesis shows
  the new hypothesis and leaves `⊢ G` alone.
- "no goals" means the tactic closed the goal.
- Placeholders are written as Lean binders. `{ι : Type} [Fintype ι]` is any finite index type (`Fin 3`,
  `Fin (n + 1)`, `Bool`), which a `∑ j` over all indices needs. `{V : Type} [AddCommMonoid V]` is any type
  whose elements can be added, such as `ℝ` or the vectors `Fin d → ℝ`; `[Module ℝ V]` adds `c • v`.
- Which guide object plays which role:
  - `e : Equiv.Perm ι` plays `σ`, and `f`, `y` play the input `x` or `X`;
  - `nrm f i = f i / ∑ j, f j` plays `softmax` for `unfold` (R1);
  - `wsum F = ∑ j, F j` plays `attnFull` in R4 (a defined name whose body is a sum);
  - `dsc y a j = y a * y j` plays `score` (a score of `j` seen from `a`), and `N` plays `softmax`, with
    `hN : ∀ z, N (z ∘ ⇑e) = N z ∘ ⇑e` playing `softmax_comp_perm` (R6–R7);
  - in Part W, `mean` (W1) and `wavg N y a = ∑ j, N (fun j => dsc y a j) j • y j` (W2) stand in for
    softmax and attention.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin (T + 1)` | the positions `0, …, T` of the tokens: at least one, which softmax needs |
| `X : Fin (T + 1) → Fin d → ℝ` | one real vector of length `d` per position: the token embeddings |
| `Equiv.Perm (Fin (T + 1))` | a permutation `σ`: a bijection from positions to positions |
| `⇑σ` | `σ` used as a function (`⇑` is Lean's coercion arrow); you type `σ` |
| `X ∘ ⇑σ` | the reordered input: the token at position `j` is `X (σ j)` |
| `(f ∘ g) x` | `f (g x)`, not yet unfolded |
| `rexp t` | `Real.exp t`; you type `exp` under `open Real` |
| `∑ j, f j` | the sum of `f j` over every position `j` |
| `Wv *ᵥ v` | the matrix `Wv` times the vector `v` |
| `u ⬝ᵥ v` | the dot product `∑ k, u k * v k` |
| `c • v` | the real number `c` times every entry of the vector `v` |
| `softmax fun j => s j` | `softmax (fun j => s j)`: Lean drops the parentheses around a final `fun` argument, so `(softmax fun j => s j) j` is `softmax (fun j => s j) j` |
| `case e_a` | a goal that `congr 1` made for one argument |

---

## Part 1 · `softmax_comp_perm`

Statement: `softmax (x ∘ σ) = softmax x ∘ σ`. Reordering the logits reorders the probabilities the same
way. Start with `funext i` (TACTIC_STATES), which gives `softmax (x ∘ ⇑σ) i = (softmax x ∘ ⇑σ) i`. The two
numerators are `exp (x (σ i))` on both sides. The denominators are `∑ j, exp (x (σ j))` and
`∑ j, exp (x j)`: the same terms in another order. That reordering is the whole proof.

**R1 · `unfold nrm`** changes the **goal**: the defined name becomes its body. The argument `f ∘ ⇑e` is
pasted in as it is, and on the right the body stays inside `(… ∘ ⇑e) i`. Placeholders:
`{ι : Type} [Fintype ι] (f : ι → ℝ) (e : Equiv.Perm ι) (i : ι)`, `P : ℝ → ℝ → Prop`. Use
`unfold softmax` in the exercise.

| Before | After |
|---|---|
| `⊢ P (nrm (f ∘ ⇑e) i) ((nrm f ∘ ⇑e) i)` | `⊢ P ((f ∘ ⇑e) i / ∑ j, (f ∘ ⇑e) j) (((fun i => f i / ∑ j, f j) ∘ ⇑e) i)` |

**R2 · `congr 1`** changes the **goal list**: a goal `F u = F v` becomes `u = v`, one goal per argument
that differs. Arguments that are already equal (here `a = a`) are closed on the spot, and so is a goal
that is already a hypothesis. It unfolds `(fun i => …) ∘ ⇑e` at `i` by itself to find the `/` (second
row), which is what the right side of Part 1 looks like after R1. Placeholders: `(a b c : ℝ)`, and
`{ι : Type} (e : Equiv.Perm ι) (i : ι)` in the second row.

| Before | After |
|---|---|
| `⊢ a / b = a / c` | `⊢ b = c` |
| `⊢ a / b = ((fun x => a / c) ∘ ⇑e) i` | `⊢ b = c` |

**R3 · `exact Fintype.sum_equiv e _ _ (fun _ => rfl)`** **closes** `∑ i, f (e i) = ∑ i, f i`. The lemma is
`Fintype.sum_equiv (e : ι ≃ κ) (f : ι → M) (g : κ → M) (h : ∀ x, f x = g (e x)) : ∑ x, f x = ∑ x, g x`:
two sums agree when their terms match up through a bijection `e`. The two `_` are the summands, which
Lean reads off the goal, and `rfl` proves each `f x = g (e x)`. A permutation `e : Equiv.Perm ι` is a
bijection `ι ≃ ι`. It works on `(f ∘ ⇑e) i` too, since `rfl` unfolds `∘`. Placeholders:
`{ι : Type} [Fintype ι] (f : ι → ℝ) (e : Equiv.Perm ι)`.

| Before | After |
|---|---|
| `⊢ ∑ i, rexp (f (e i)) = ∑ i, rexp (f i)` | no goals |
| `⊢ ∑ i, (f ∘ ⇑e) i = ∑ i, f i` | no goals |

**W1: a permuted vector has the same mean.** `mean y = (∑ i, y i) / Fintype.card ι`. `unfold mean` (R1),
then `congr 1` (R2) keeps only the sums, and R3 closes the goal:

```lean-goal
⊢ mean (y ∘ ⇑e) = mean y
⊢ (∑ i, (y ∘ ⇑e) i) / ↑(Fintype.card (Fin (m + 1))) = (∑ i, y i) / ↑(Fintype.card (Fin (m + 1)))
⊢ ∑ i, (y ∘ ⇑e) i = ∑ i, y i
```

---

## Part 2 · `attnFull_comp_perm`

Statement: `attnFull Wq Wk Wv (X ∘ σ) = attnFull Wq Wk Wv X ∘ σ`. The output for the reordered input at
position `t` is the original output at position `σ t`. After `funext t`, both sides are sums over the key
position `j`. Match the term at `j` on the left with the term at `σ j` on the right (R4). The left term's
weights are softmax of the scores `score Wq Wk (X ∘ σ) t j`, which by definition are
`score Wq Wk X (σ t) (σ j)`: the reordered scores. Say so with `rfl` (R5), rewrite (R6), and then
Part 1 applies (R7).

**R4 · `refine Fintype.sum_equiv e _ _ (fun j => ?_)`** changes the **goal and the context**: an equation
between two sums becomes one equation between terms, `F j = G (e j)`, with a new `j` in the context. It
is R3 with the term proof left to you (`?_`). Use it when the terms are not equal by `rfl`. It sees
through a definition whose body is a sum, and through `∘`, so `unfold` is not needed first (the second
row: `wsum F = ∑ j, F j`). Placeholders: `{ι V : Type} [Fintype ι] [AddCommMonoid V] (F : ι → V)
(e : Equiv.Perm ι)`, and `G : ι → V` (first row) or `G : ι → ι → V` with a position `(a : ι)` (second row).

| Before | After |
|---|---|
| `⊢ ∑ j, F j = ∑ j, G j` | `j : ι ⊢ F j = G (e j)` |
| `⊢ wsum F = ((fun a => wsum (G a)) ∘ ⇑e) a` | `j : ι ⊢ F j = G (e a) (e j)` |

**R5 · `have hs : (fun j => …) = (fun j => …) ∘ ⇑e := rfl`** changes the **context**: it adds `hs`. `rfl`
proves an equation whose two sides become the same term once definitions are unfolded. Here both sides
at `j` are `y (e a) * y (e j)`. You state the form you need, and Lean checks that it means the same
thing. Placeholders: `{ι : Type} (y : ι → ℝ) (e : Equiv.Perm ι) (a : ι)`, `G : Prop`.

| Before | After |
|---|---|
| `⊢ G` | `hs : (fun j => dsc (y ∘ ⇑e) a j) = (fun j => dsc y (e a) j) ∘ ⇑e ⊢ G` |

**R6 · `rw [hs]`** with `hs : (fun j => …) = φ` changes the **goal**: that whole `fun` is replaced by `φ`.
`rw` matches by form, so the `fun j => …` must appear in the goal letter for letter, here as the
argument of `N`. Placeholders: as in R5, plus `(b : ι) (N : (ι → ℝ) → ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (N (fun j => dsc (y ∘ ⇑e) a j) b)` | `⊢ P (N ((fun j => dsc y (e a) j) ∘ ⇑e) b)` |

**R7 · `rw [hN]`** with `hN : ∀ z, N (z ∘ ⇑e) = N z ∘ ⇑e` changes the **goal**. `hN` has the shape of a
theorem proved earlier in the file (here, Part 1). `rw` finds `z` itself, but only when the argument of
`N` is written as `_ ∘ ⇑e`, which R6 arranged. Placeholders: `{ι : Type} (e : Equiv.Perm ι) (z : ι → ℝ)
(b : ι) (N : (ι → ℝ) → ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (N (z ∘ ⇑e) b)` | `⊢ P ((N z ∘ ⇑e) b)` |

**R8 · `rfl`** **closes** a goal whose sides differ only by `∘`. `rw` tries `rfl` after rewriting too, but
only up to *reducible* definitions, and `∘` is not one of them, so a goal like this one survives the
`rw`. The tactic `rfl` unfolds `∘`. Placeholders: `{ι V : Type} [AddCommMonoid V] [Module ℝ V]
(F : ι → ℝ) (v : ι → V) (e : Equiv.Perm ι) (j : ι)`.

| Before | After |
|---|---|
| `⊢ (F ∘ ⇑e) j • (v ∘ ⇑e) j = F (e j) • v (e j)` | no goals |

**W2: if `N` commutes with permutations, so does `wavg N`.** `wavg N y a = ∑ j, N (fun j => dsc y a j) j • y j`
has the shape of `attnFull`, with scalar values `y j`. The chain is `funext a`, R4, R5, `rw [hs, hN]`
(R6 → R7), R8. The states before R4, after R4, and after the `rw`:

```lean-goal
⊢ wavg N (y ∘ ⇑e) a = (wavg N y ∘ ⇑e) a
⊢ N (fun j => dsc (y ∘ ⇑e) a j) j • (y ∘ ⇑e) j = N (fun j => dsc y (e a) j) (e j) • y (e j)
⊢ ((N fun j => dsc y (e a) j) ∘ ⇑e) j • (y ∘ ⇑e) j = N (fun j => dsc y (e a) j) (e j) • y (e j)
```

---

## Part 3 · `sum_attnFull_comp_perm`

Statement: `∑ t, attnFull Wq Wk Wv (X ∘ σ) t = ∑ t, attnFull Wq Wk Wv X t`. Sum pooling (mean pooling
without the constant factor `1 / (T + 1)`) ignores the order of the tokens. `rw [attnFull_comp_perm]` (TACTIC_STATES,
`rw [h]`) turns the left side into `∑ t, (attnFull Wq Wk Wv X ∘ ⇑σ) t`, and R3 closes the goal, exactly
as in its second row.

---

## Traps

- `unfold softmax` before `congr 1`. On the folded goal `softmax (x ∘ ⇑σ) i = (softmax x ∘ ⇑σ) i`,
  `congr 1` compares the arguments of `softmax` instead and leaves the false goals `i = σ i` and
  `x ∘ ⇑σ = x`.
- `rw [Equiv.sum_comp σ]` fails with "Did not find an occurrence of the pattern `∑ i, ?g (σ i)`": Lean
  cannot guess the summand. `exact Equiv.sum_comp σ _` fails too ("typeclass instance problem is stuck").
  Use `Fintype.sum_equiv σ _ _ …` (R3, R4), or write the summand out and close with `exact`:
  `exact Equiv.sum_comp σ (fun j => exp (x j))`. Even with the summand written out,
  `rw [Equiv.sum_comp σ (fun j => exp (x j))]` still fails: it looks for `∑ i, rexp (x (σ i))`, and the
  goal shows `∑ j, rexp ((x ∘ ⇑σ) j)`, which means the same but has another form.
- `rw [softmax_comp_perm]` straight after R4 fails ("Did not find an occurrence of the pattern
  `softmax (?x ∘ ⇑?σ)`"): the goal has `softmax (fun j => score Wq Wk (X ∘ ⇑σ) t j)`, which means the
  same but has another form. Restate it with R5 and rewrite with R6 first.
- After `rw [hs, softmax_comp_perm]` the goal is still open: `rw` does not unfold `∘` (R8). Finish with
  `rfl`.
- `congr 1` also closes a goal that matches a hypothesis. If it leaves nothing for your `exact h`, that is
  why (R2).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| function equality → one index | `funext i` | TACTIC_STATES |
| expose a definition | `unfold softmax` | R1 |
| `a / b = a / c` → `b = c` | `congr 1` | R2 |
| `∑ i, f (σ i) = ∑ i, f i` | `exact Fintype.sum_equiv σ _ _ (fun _ => rfl)` | R3 |
| two sums → one term `F j = G (σ j)` | `refine Fintype.sum_equiv σ _ _ (fun j => ?_)` | R4 |
| restate a function in the form `_ ∘ σ` | `have hs : (fun j => …) = (fun j => …) ∘ σ := rfl` | R5 |
| rewrite that function | `rw [hs]` | R6 |
| use an earlier theorem | `rw [softmax_comp_perm]`, `rw [attnFull_comp_perm]` | R7, TACTIC_STATES |
| sides that differ only by `∘` | `rfl` | R8 |
