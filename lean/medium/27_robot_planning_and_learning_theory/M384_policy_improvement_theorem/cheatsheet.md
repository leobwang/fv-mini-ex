# M384 · The policy improvement theorem: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** finite Markov decision processes (MDPs) as a
structure, the pointwise order on functions `S → ℝ`, sums and maxima over a finite type, and the "look at the
worst state" argument with `Finite.exists_min`.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`), not the transition function `M.P`. The step changes only the
  part inside `P (…)`, wherever it sits in a larger goal.
- An entry that changes only the context has the goal `G`, which stands for any goal.
- Placeholders are written as Lean binders. `{ι : Type} [Fintype ι]` is any finite type; your state type `S` is
  one. `[Nonempty ι]` says that `ι` has at least one element.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `M.P s a s'` | the probability that action `a` in state `s` leads to state `s'` |
| `M.R s a`, `M.γ` | the reward for action `a` in state `s`; the discount, `0 ≤ M.γ < 1` |
| `M.P_nonneg`, `M.P_sum`, `M.γ_nonneg`, `M.γ_lt_one` | the facts stored in `M`: probabilities are `≥ 0` and add up to 1; `0 ≤ γ`; `γ < 1` |
| `qval M V s a` | reward now plus `γ` times the expected value `V` of the next state |
| `evalOp M π V` | the function `s ↦ qval M V s (π s)`: one evaluation step for the policy `π` |
| `evalOp M π V = V` | `V` is the value of `π`: an equation between functions |
| `bellman M V s` | the largest `qval M V s a` over all actions `a` |
| `V ≤ V'` for `V V' : S → ℝ` | `V s ≤ V' s` for every state `s` (R1) |
| `∑ s', f s'` | the sum of `f` over all states |
| `Finset.univ.sup' ⋯ f` | the largest value of `f` over the whole finite type; `⋯` hides the proof that it is nonempty |
| `π'`, `V'`, `s'` | ordinary names. `π'` is the new policy, `V'` its value, `s'` a next state |

---

## Part 1 · `policy_improvement`

Statement: let `V` be the value of `π` and `V'` the value of `π'`. If `qval M V s (π s) ≤ qval M V s (π' s)` in
every state, then `V ≤ V'`. The hypothesis is about one step and uses only `V`. The conclusion is about following
`π'` forever.

The argument: let `d` be the smallest gap `V' s - V s`, reached at `m`. One step of the two value equations at
`m` bounds `d` from below by `γ` times an average of gaps, and that average is at least `d`. So `d ≥ γ * d`, and
`γ < 1` gives `d ≥ 0`.

### From functions to one state

**R1 · `intro i`** changes the **goal and the context**: for functions, `f ≤ g` means `∀ i, f i ≤ g i` by
definition, so `intro` works. Placeholders: `{ι : Type} (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ f ≤ g` | `i : ι ⊢ f i ≤ g i` |

**R2 · `have : Nonempty ι := ⟨i⟩`** changes the **context**: an element of `ι` proves that `ι` is nonempty. Lean
then finds the fact by itself wherever a lemma asks for `[Nonempty ι]`. Placeholders: `{ι : Type} (i : ι)`.

| Before | After |
|---|---|
| `⊢ G` | `this : Nonempty ι ⊢ G` |

**R3 · `obtain ⟨m, hm⟩ := Finite.exists_min f`** changes the **context**: it gives an index `m` where `f` is
smallest. You may write `f` on the spot, as in `Finite.exists_min fun x => g x - f x`. Placeholders:
`{ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `m : ι, hm : ∀ (x : ι), f m ≤ f x ⊢ G` |

### Using the value equations

**R4 · `have h := congrFun e i`** changes the **context**: equal functions have equal values at `i`.
`(congrFun e i).symm` is the same equation read from right to left. Placeholders:
`{ι : Type} (f g : ι → ℝ) (e : f = g) (i : ι)`.

| Before | After |
|---|---|
| `⊢ G` | `h : f i = g i ⊢ G` |

**R5 · `have h : T := e`, with `T` written out** changes the **context**. Lean accepts `e` when its statement
becomes `T` after unfolding definitions, so no `unfold` is needed. Use it to state a value equation with the
sum visible. Placeholders: `(f : ℕ → ℝ) (i : ℕ) (e : cube f i = 8)`, with
`def cube f := fun i => f i * f i * f i`.

| Before | After |
|---|---|
| `⊢ G` | `h : f i * f i * f i = 8 ⊢ G` |

**R6 · `e.symm.trans_le h`** is a proof of `b ≤ c`, from `e : a = b` and `h : a ≤ c`: it replaces the left side
of `h`. As a `have`, it changes the **context**. Placeholders: `(a b c : ℝ)`. The two copies of `a` only need to
be equal by definition: `evalOp M π V s` and `qval M V s (π s)` match.

| Before | After |
|---|---|
| `⊢ G` | `h' : b ≤ c ⊢ G` |

### Weighted sums

**R7 · `calc`** changes the **goal list**: one goal per link. Write `calc a = b := proof`, then
`_ ≤ c := proof` on the next line, where `_` is the previous right side. A proof written `?_` is left as a goal.
Placeholders: `(a b c d : ℝ)`.

| Before | After |
|---|---|
| `⊢ a ≤ d` | `⊢ a = b`, `⊢ b ≤ c`, `⊢ c = d` |

**R8 · `rw [← Finset.sum_mul]`** changes the **goal**. The lemma is `(∑ i, w i) * c = ∑ i, w i * c`, and right to
left it pulls the constant out. If the weights add up to 1, continue with that fact and `one_mul : 1 * a = a`.
Placeholders: `{ι : Type} [Fintype ι] (w : ι → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, w i * c)` | `⊢ P ((∑ i, w i) * c)` |

**R9 · `refine Finset.sum_le_sum fun i _ => ?_`** changes the **goal and the context**: compare two sums term by
term. The unnamed `_` is the proof that `i` is in the index set. Placeholders:
`{ι : Type} [Fintype ι] (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ ∑ i, f i ≤ ∑ i, g i` | `i : ι ⊢ f i ≤ g i` |

**R10 · `refine mul_le_mul_of_nonneg_left ?_ hc`** changes the **goal**: it cancels the common left factor `c`.
Placeholders: `(a b c : ℝ) (hc : 0 ≤ c)`. For a probability, `hc` is `M.P_nonneg _ _ _`.

| Before | After |
|---|---|
| `⊢ c * a ≤ c * b` | `⊢ a ≤ b` |

**R11 · `mul_sub`, then `Finset.sum_sub_distrib`** changes the **goal**: a weighted sum of differences becomes a
difference of weighted sums. `rw` cannot rewrite under a `∑`, so `mul_sub` goes through `simp only`, which may
rename the summation variable. `simp only [mul_sub, Finset.sum_sub_distrib]` does both, and closes the goal if
the two sides now agree. Placeholders: `{ι : Type} [Fintype ι] (w f g : ι → ℝ)`.

| Before | After `simp only [mul_sub]` | After `rw [Finset.sum_sub_distrib]` |
|---|---|---|
| `⊢ P (∑ i, w i * (f i - g i))` | `⊢ P (∑ x, (w x * f x - w x * g x))` | `⊢ P (∑ x, w x * f x - ∑ x, w x * g x)` |

### Inequalities between numbers

**R12 · `have h' := mul_le_mul_of_nonneg_left h hc`** changes the **context**: the lemma of R10, used forward. It
multiplies the inequality `h` by `c`. Placeholders: `(a b c : ℝ) (hc : 0 ≤ c) (h : a ≤ b)`.

| Before | After |
|---|---|
| `⊢ G` | `h' : c * a ≤ c * b ⊢ G` |

**R13 · `linarith`** **closes** an inequality that follows from the context by adding hypotheses and scaling them
by numbers. It multiplies out first and then treats a product such as `c * p` as one unknown; a whole sum `∑ …`
is an unknown too. So it proves the goal below from `h1 : x = r + c * p` and `h2 : y ≤ r + c * q`. Write
`linarith [e]` to give it one more fact `e`.

| Before | After |
|---|---|
| `⊢ c * (p - q) ≤ x - y` | no goals |

**R14 · `nlinarith [h]`** **closes** an inequality that needs a product of two facts. It assumes the negated goal,
multiplies pairs of facts from your list and the negated goal, and then runs `linarith`. Below,
`hc : c < 1` and `h : c * x ≤ x`: the product of `0 < 1 - c` and the negated goal `x < 0` contradicts `h`.
Placeholders: `(c x : ℝ)`.

| Before | After |
|---|---|
| `⊢ 0 ≤ x` | no goals |

### Worked combinations (W1–W2, on objects that are not the exercise's)

**W1: a lower bound for a weighted sum** by R8 (left to right), R9, R10. The weights `w` have no fixed total, so
the total stays in the bound:

```lean-goal
⊢ (∑ i, w i) * b ≤ ∑ i, w i * x i
⊢ ∑ i, w i * b ≤ ∑ i, w i * x i
⊢ w i * b ≤ w i * x i
⊢ b ≤ x i
```

**W2: looking at the smallest value** by R2, R3, R12, R14, R13. Every value of `f : ι → ℝ` is at least `c` times
some value of `f`, with `0 ≤ c < 1`. Then no value is negative: at the smallest one, `f m`, the hypothesis gives
`c * f m ≤ f m`.

---

## Part 2 · `greedy_improvement`

Statement: let `V` be the value of `π` and `V'` the value of `π'`. If `π'` picks a best action under `V` in every
state (`qval M V s (π' s) = bellman M V s`), then `V ≤ V'`. It follows from Part 1.

**R15 · `refine thm fun i => ?_`** changes the **goal and the context**: it applies a proved theorem and leaves its
last hypothesis, at one `i`. Give the earlier arguments in order, as in `thm x y h1 h2 fun i => ?_`. Arguments in
`{…}` are left out. Placeholders: `{ι : Type} (f g : ι → ℝ) (G : Prop) (thm : (∀ i, f i ≤ g i) → G)`.

| Before | After |
|---|---|
| `⊢ G` | `i : ι ⊢ f i ≤ g i` |

**R16 · `rw [e i]`** changes the **goal**: an equation that holds for every index is used at `i`. Placeholders:
`{ι : Type} (f g : ι → ℝ) (e : ∀ i, f i = g i) (i : ι)`.

| Before | After |
|---|---|
| `⊢ P (f i)` | `⊢ P (g i)` |

**R17 · `have h := Finset.le_sup' f (Finset.mem_univ a)`** changes the **context**: one value of `f` is at most
the maximum. `Finset.mem_univ a` proves that `a` is in the index set. Since `bellman` is such a maximum by
definition, `exact Finset.le_sup' …` also closes a goal of the form `… ≤ bellman M V s`. Placeholders:
`{α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) (a : α)`.

| Before | After |
|---|---|
| `⊢ G` | `h : f a ≤ Finset.univ.sup' ⋯ f ⊢ G` |

---

## Traps

- `Finite.exists_min` without R2 fails with `failed to synthesize instance of type class Nonempty S`.
- Take the minimum of the gap `V' x - V x`, not of `V'` or `V`. Subtracting the two value equations gives a
  relation between gaps, so the minimum must be of the gap. With the minimum of `V'`, `hm s'` is only
  `V' m ≤ V' s'`, and the middle link of `hsum` needs `V' m - V m ≤ V' s' - V s'`.
- `have h1 := (congrFun hV' m).symm` gives `V' m = evalOp M π' V' m`. The sum is hidden inside `evalOp`, and
  `linarith` cannot see it. Write the statement out (R5).
- `rw [← hV]` turns every `V` into `evalOp M π V`, also the one inside the sum. Use the equation at one state
  (R4) instead.
- `hV` at `m` speaks of the action `π m`, but `h1` speaks of `π' m`. Only `himp m` lets you compare the two: after
  it, the rewards cancel and the weights are the same.
- `linarith` does not multiply `M.γ < 1` by an unknown, so it fails on `h0`. `nlinarith` without
  `[M.γ_lt_one]` fails too: `M.γ < 1` is stored in `M`, not in the context.
- `rw` with a lemma about `sup'` does not find the maximum inside `bellman M V s`. `exact` does (R17).
- The theorem needs no `[Nonempty S]`: with no states, `V ≤ V'` holds trivially. In the proof, the state `s`
  from R1 supplies the fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `V ≤ V'` → one state | `intro s` | R1 |
| `S` is nonempty | `have : Nonempty S := ⟨s⟩` | R2 |
| the state with the smallest gap | `obtain ⟨m, hm⟩ := Finite.exists_min fun x => V' x - V x` | R3 |
| equation of functions → at one state | `congrFun e i`, `(congrFun e i).symm` | R4 |
| show the sum inside a definition | `have h : (statement written out) := e` | R5 |
| replace the left side of `≤` | `e.symm.trans_le h` | R6 |
| chain inequalities | `calc a = b := …` then `_ ≤ c := …` | R7 |
| weights that add up to 1 | `rw [← Finset.sum_mul, M.P_sum, one_mul]` | R8 |
| compare sums term by term | `refine Finset.sum_le_sum fun i _ => ?_` | R9 |
| cancel a probability | `refine mul_le_mul_of_nonneg_left ?_ (M.P_nonneg _ _ _)` | R10 |
| split a sum of differences | `simp only [mul_sub, Finset.sum_sub_distrib]` | R11 |
| multiply a fact by `γ` | `mul_le_mul_of_nonneg_left h M.γ_nonneg` | R12 |
| linear finish | `linarith`, `linarith [hm s]` | R13 |
| use `γ < 1` in a product | `nlinarith [M.γ_lt_one]` | R14 |
| apply a proved theorem | `refine thm x y h1 h2 fun i => ?_` | R15 |
| use `∀ i, f i = g i` at `i` | `rw [e i]` | R16 |
| one action ≤ the best action | `Finset.le_sup' f (Finset.mem_univ a)` | R17 |
