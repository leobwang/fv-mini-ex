# H225 · Policy iteration terminates with an optimal policy: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). M384 (the policy improvement theorem) is a good warm-up: milestone 1
here is the same argument for any two functions. **New here:** a finite Markov decision process (MDP) as a
structure, iterates `f^[k]`, strictly increasing sequences indexed by `Fin (N + 1)`, and the pigeonhole principle for
finite types.

The argument in four sentences:

- *Improvement:* a greedy step never lowers the value of a policy. If the policy changes, the value rises strictly in
  some state.
- *No repetition:* so, as long as the policies keep changing, all of them are different.
- *Pigeonhole:* there are only finitely many policies, so the changes stop after at most that many rounds.
- *Optimality:* a policy that no longer changes is a best answer to its own value. That is the Bellman equation, and
  it makes the policy at least as good as every other one.

The theorem assumes that `Vof` and `improve` with the stated properties are given. Both exist: M382 proves that every
policy has exactly one value, and the end of `solution.lean` (a spoiler) builds an `improve` that keeps ties.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (such as `P : ℝ → Prop`), not the transition function `M.P`. The step changes only
  the part inside `P (…)`, wherever it sits in a larger goal.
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
| `evalOp M π V s` | `qval M V s (π s)`: one evaluation step for the policy `π` |
| `bellman M V s` | the largest `qval M V s a` over all actions `a` |
| `Vof π`, `Vof π s` | the value of the policy `π`, a function `S → ℝ`; its number in state `s` |
| `improve π`, `improve π s` | the next policy; its action in state `s` |
| `V ≤ W` for `V W : S → ℝ` | `V s ≤ W s` for every state `s` (R1) |
| `V < W` for `V W : S → ℝ` | `V ≤ W`, and `V s < W s` for at least one state `s` (R21) |
| `f^[k] x` | `f` applied `k` times to `x`; `f^[0] x` is `x` |
| `Fin (N + 1)`, `↑i` | the type of the numbers `0, …, N`; `↑i` is the number behind `i` |
| `i.castSucc`, `i.succ` | for `i : Fin N`: the numbers `i` and `i + 1` as elements of `Fin (N + 1)` |
| `StrictMono f` | `f` is strictly increasing: `i < j` gives `f i < f j` |
| `Function.Injective f` | `f` never takes the same value twice: `f i = f j` gives `i = j` |
| `Fintype.card (S → A)` | the number of functions from `S` to `A`, so the number of policies |
| `[DecidableEq S]` | equality of states can be tested. Lean needs this to count the policies |
| `Finset.univ.sup' ⋯ f` | the largest value of `f` over the whole finite type; `⋯` hides the proof that it is nonempty |
| `a✝ : s' ∈ Finset.univ` | a leftover fact without content: every state is in the set of all states |

---

## Part 1 · `comparison` (milestone 1)

Statement: suppose that `X` is at most, and `Y` at least, what one step of `π` makes of it: `X s ≤ qval M X s (π s)`
and `qval M Y s (π s) ≤ Y s` in every state. Then `X ≤ Y`. The value of `π` satisfies both with equality. You use
this lemma twice, in milestones 2 and 5.

The argument: let `d` be the smallest gap `Y s - X s`, reached at `m`. One step at `m` bounds `d` from below by `γ`
times an average of gaps, and that average is at least `d`. So `d ≥ γ * d`, and `γ < 1` gives `d ≥ 0`.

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

**R4 · `have h : T := e i`, with `T` written out** changes the **context**. Lean accepts `e i` when its statement
becomes `T` after unfolding definitions, so no `unfold` is needed. Use it to get the sum inside `qval` into view.
Placeholders: `(f : ℕ → ℝ) (i : ℕ) (e : ∀ j, cube f j ≤ 8)`, with `def cube f := fun i => f i * f i * f i`.

| Before | After |
|---|---|
| `⊢ G` | `h : f i * f i * f i ≤ 8 ⊢ G` |

### Weighted sums

**R5 · `calc`** changes the **goal list**: one goal per link. Write `calc a = b := proof`, then
`_ < c := proof` on the next line, where `_` is the previous right side. Links may mix `=`, `≤` and `<`; one `<`
makes the whole chain a `<` (milestone 3 needs that). A proof written `?_` is left as a goal. Placeholders:
`(a b c d : ℝ)`.

| Before | After |
|---|---|
| `⊢ a < d` | `⊢ a = b`, `⊢ b < c`, `⊢ c ≤ d` |

**R6 · `rw [← Finset.sum_mul]`** changes the **goal**. The lemma is `(∑ i, w i) * c = ∑ i, w i * c`, and right to
left it pulls the constant out. If the weights add up to 1, continue with that fact and `one_mul : 1 * a = a`.
Placeholders: `{ι : Type} [Fintype ι] (w : ι → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, w i * c)` | `⊢ P ((∑ i, w i) * c)` |

**R7 · `refine Finset.sum_le_sum fun i _ => ?_`** changes the **goal and the context**: compare two sums term by
term. The unnamed `_` is the proof that `i` is in the index set. Placeholders:
`{ι : Type} [Fintype ι] (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ ∑ i, f i ≤ ∑ i, g i` | `i : ι ⊢ f i ≤ g i` |

**R8 · `refine mul_le_mul_of_nonneg_left ?_ hc`** changes the **goal**: it cancels the common left factor `c`.
Placeholders: `(a b c : ℝ) (hc : 0 ≤ c)`. For a probability, `hc` is `M.P_nonneg _ _ _`.

| Before | After |
|---|---|
| `⊢ c * a ≤ c * b` | `⊢ a ≤ b` |

**R9 · `mul_sub`, then `Finset.sum_sub_distrib`** changes the **goal**: a weighted sum of differences becomes a
difference of weighted sums. `rw` cannot rewrite under a `∑`, so `mul_sub` goes through `simp only`, which may
rename the summation variable. `simp only [mul_sub, Finset.sum_sub_distrib]` does both, and closes the goal if
the two sides now agree. Placeholders: `{ι : Type} [Fintype ι] (w f g : ι → ℝ)`.

| Before | After `simp only [mul_sub]` | After `rw [Finset.sum_sub_distrib]` |
|---|---|---|
| `⊢ P (∑ i, w i * (f i - g i))` | `⊢ P (∑ x, (w x * f x - w x * g x))` | `⊢ P (∑ x, w x * f x - ∑ x, w x * g x)` |

### Inequalities between numbers

**R10 · `have h' := mul_le_mul_of_nonneg_left h hc`** changes the **context**: the lemma of R8, used forward. It
multiplies the inequality `h` by `c`. Placeholders: `(a b c : ℝ) (hc : 0 ≤ c) (h : a ≤ b)`.

| Before | After |
|---|---|
| `⊢ G` | `h' : c * a ≤ c * b ⊢ G` |

**R11 · `linarith`** **closes** an inequality that follows from the context by adding hypotheses and scaling them
by numbers. It multiplies out first and then treats a product such as `c * p` as one unknown; a whole sum `∑ …`
is an unknown too. So it proves the goal below from `h1 : x = r + c * p` and `h2 : y ≤ r + c * q`. Write
`linarith [e]` to give it one more fact `e`.

| Before | After |
|---|---|
| `⊢ c * (p - q) ≤ x - y` | no goals |

**R12 · `nlinarith [h]`** **closes** an inequality that needs a product of two facts. It assumes the negated goal,
multiplies pairs of facts from the context, your list and the negated goal, and then runs `linarith`. The list is for
facts that are not in the context, such as a field of a structure or a library lemma. Below, `D.c_lt_one : D.c < 1`
is a field of `D`, and the context has only `h : D.c * x ≤ x`. So `nlinarith` alone fails, and
`nlinarith [D.c_lt_one]` works: the product of `0 < 1 - D.c` and the negated goal `x < 0` contradicts `h`.
Placeholders: `(D : Damper) (x : ℝ)`, where the structure `Damper` has the fields `c : ℝ` and `c_lt_one : c < 1`.

| Before | After |
|---|---|
| `⊢ 0 ≤ x` | no goals |

### Worked combinations (W1, W2, on objects that are not the exercise's)

**W1: looking at the smallest value** by R2, R3, R10, R12, R11. Every value of `f : ι → ℝ` is at least `c` times
some value of `f`, with `0 ≤ c < 1`. Then no value is negative: at the smallest one, `f m`, the hypothesis gives
`c * f m ≤ f m`. Here `c < 1` is a hypothesis in the context, so `nlinarith` needs no list.

**W2: a lower bound for a weighted sum** by R6 (left to right), R7, R8. The weights `w` have no fixed total, so
the total stays in the bound:

```lean-goal
⊢ (∑ i, w i) * b ≤ ∑ i, w i * x i
⊢ ∑ i, w i * b ≤ ∑ i, w i * x i
⊢ w i * b ≤ w i * x i
⊢ b ≤ x i
```

---

## Part 2 · `improve_mono` (milestone 2)

Statement: `Vof π ≤ Vof (improve π)`. One improvement step never makes the policy worse in any state. It is
milestone 1 for the policy `improve π`.

**R13 · `refine thm (fun i => ?_) (fun i => ?_)`** changes the **goal list and the context**: it applies a proved
theorem and leaves its two `∀` hypotheses as goals, each at one `i`. Give the earlier arguments first, as in
`thm x y (fun i => ?_) (fun i => ?_)`. Arguments in `{…}` are left out; Lean reads them off the goal. Placeholders:
`{ι : Type} (f g : ι → ℝ) (G : Prop) (thm : (∀ i, f i ≤ 0) → (∀ i, 0 ≤ g i) → G)`.

| Before | After |
|---|---|
| `⊢ G` | `i : ι ⊢ f i ≤ 0`, `i : ι ⊢ 0 ≤ g i` |

**R14 · `have h := congrFun e i`** changes the **context**: equal functions have equal values at `i`. The value
equation at one state is `congrFun (hVof π) s`. It says `evalOp M π (Vof π) s = Vof π s`, and Lean also accepts it
as `qval M (Vof π) s (π s) = Vof π s`, because `evalOp` unfolds to that. `(congrFun e i).symm` is the same equation
read from right to left. Placeholders: `{ι : Type} (f g : ι → ℝ) (e : f = g) (i : ι)`.

| Before | After |
|---|---|
| `⊢ G` | `h : f i = g i ⊢ G` |

**R15 · `e.symm.trans_le h`** is a proof of `b ≤ c`, from `e : a = b` and `h : a ≤ c`: it replaces the left side
of `h`. As a `have`, it changes the **context**. Placeholders: `(a b c : ℝ)`. The two copies of `a` only need to
be equal by definition: `evalOp M π V s` and `qval M V s (π s)` match.

| Before | After |
|---|---|
| `⊢ G` | `h' : b ≤ c ⊢ G` |

**R16 · `e.le`, `e.ge`** turn an equation into an inequality. From `e : a = b`, `e.le` proves `a ≤ b`, and `e.ge`
proves `b ≤ a`. As a `have`, each changes the **context**. Placeholders: `(a b : ℝ)`.

| Before | After `have h1 := e.le` | After `have h2 := e.ge` |
|---|---|---|
| `⊢ G` | `h1 : a ≤ b ⊢ G` | `h2 : b ≤ a ⊢ G` |

---

## Part 3 · `improve_strict` (milestone 3)

Statement: if `improve π ≠ π`, then `Vof π < Vof (improve π)`. This is the only place that uses the tie rule `hkeep`.

**R17 · `obtain ⟨i, hi⟩ := Function.ne_iff.mp hne`** changes the **context**: two different functions differ at some
index. The lemma is `f ≠ g ↔ ∃ i, f i ≠ g i`, and `.mp` uses it from left to right. Placeholders:
`{ι α : Type} (f g : ι → α) (hne : f ≠ g)`.

| Before | After |
|---|---|
| `⊢ G` | `i : ι, hi : f i ≠ g i ⊢ G` |

**R18 · `by_contra h`, then `not_lt.mp h`** changes the **goal and the context**: assume the opposite and look for a
contradiction. `not_lt.mp` turns `¬a < b` into `b ≤ a`. A goal `False` is closed by applying a `hs : x ≠ y` to a
proof of `x = y`, because `x ≠ y` means `x = y → False`. Placeholders: `(a b : ℝ)`.

| Before | After `by_contra h` | After `have h' := not_lt.mp h` |
|---|---|---|
| `⊢ a < b` | `h : ¬a < b ⊢ False` | `h' : b ≤ a ⊢ False` |

**R19 · `unfold f`** changes the **goal**: the name of a definition becomes its body, everywhere in the goal.
Placeholders: `(a b : ℝ)`, with `def twice (x : ℝ) : ℝ := x + x`.

| Before | After |
|---|---|
| `⊢ twice a ≤ twice b` | `⊢ a + a ≤ b + b` |

**R20 · `gcongr with i _`** changes the **goal list**: when the two sides have the same shape, it keeps only the parts
that differ. It goes through `+`, `*` and `∑`. A factor in front must not be negative: `gcongr` finds `hc : 0 ≤ c` in
the context, and what it cannot find becomes a goal. `with i _` names the summation index and skips the name of
`i ∈ Finset.univ`. Placeholders: `{ι : Type} [Fintype ι] (r c : ℝ) (hc : 0 ≤ c) (w f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ r + c * ∑ i, w i * f i ≤ r + c * ∑ i, w i * g i` | `i : ι ⊢ 0 ≤ w i`, `i : ι ⊢ f i ≤ g i` |

**R21 · `refine Pi.lt_def.mpr ⟨hle, i, ?_⟩`** changes the **goal**: `f < g` for functions becomes a strict inequality
at one index of your choice. The lemma is `f < g ↔ f ≤ g ∧ ∃ i, f i < g i`, and `.mpr` uses it from right to left.
Placeholders: `{ι : Type} (f g : ι → ℝ) (hle : f ≤ g) (i : ι)`.

| Before | After |
|---|---|
| `⊢ f < g` | `⊢ f i < g i` |

---

## Part 4 · `chain_injective` (milestone 4)

Statement: let `improve : Pol → Pol` raise `val` strictly whenever it changes its argument. If the iterates
`improve^[0] π0, …, improve^[N] π0` are all still changed by `improve`, then they are pairwise different. `Pol` is any
type, so nothing about MDPs can distract you.

**R22 · `rw [Fin.strictMono_iff_lt_succ]`** changes the **goal**: a sequence on `Fin (n + 1)` is strictly increasing
as soon as every element is smaller than the next one. Follow it with `intro i`. Placeholders:
`{n : ℕ} (u : ℕ → ℝ)`; the values may also be functions such as `S → ℝ`.

| Before | After `rw` | After `intro i` |
|---|---|---|
| `⊢ StrictMono fun i => u ↑i` | `⊢ ∀ (i : Fin n), u ↑i.castSucc < u ↑i.succ` | `i : Fin n ⊢ u ↑i.castSucc < u ↑i.succ` |

**R23 · `simp only [Fin.val_castSucc, Fin.val_succ]`** changes the **goal**: the two neighbours become the numbers
`↑i` and `↑i + 1`. Placeholders: `{n : ℕ} (i : Fin n) (P : ℕ → ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P ↑i.castSucc ↑i.succ` | `⊢ P (↑i) (↑i + 1)` |

**R24 · `rw [Function.iterate_succ_apply']`** changes the **goal**: `n + 1` applications of `f` are one more `f` on
the outside. The version without the prime puts it on the inside, `f^[n] (f x)`. Placeholders:
`{α : Type} (f : α → α) (n : ℕ) (x : α)`.

| Before | After |
|---|---|
| `⊢ P (f^[n + 1] x)` | `⊢ P (f (f^[n] x))` |

**R25 · `have h := hm.injective`** changes the **context**: a strictly increasing function never repeats a value.
Placeholders: `{n : ℕ} (u : Fin n → ℝ) (hm : StrictMono u)`.

| Before | After |
|---|---|
| `⊢ G` | `h : Function.Injective u ⊢ G` |

**R26 · `refine Function.Injective.of_comp (f := v) ?_`** changes the **goal**: `u` is injective if `v ∘ u` is, where
`v ∘ u` means "first `u`, then `v`". If the values differ, the arguments differ. With a finished proof `h` in place
of `?_`, Lean works out `v` by itself, and `(f := v)` can go. Placeholders:
`{α β γ : Type} (u : α → β) (v : β → γ)`.

| Before | After |
|---|---|
| `⊢ Function.Injective u` | `⊢ Function.Injective (v ∘ u)` |

### Worked combination (W3, on an object that is not the exercise's)

**W3: the step `x ↦ 2 * x + 1` from 0 never repeats a number** by R22, R23, R24, `omega`, R25. The numbers themselves
increase, so R26 is not needed there.

---

## Part 5 · `stable_optimal` (milestone 5)

Statement: if `improve π = π`, then `bellman M (Vof π) = Vof π`, and `Vof π' ≤ Vof π` for every policy `π'`.

**R27 · `rw [e] at h`** changes the **context**: it rewrites a hypothesis instead of the goal. Placeholders:
`{α : Type} (a b : α) (e : a = b) (P : α → Prop)`.

| Before | After |
|---|---|
| `h : P a ⊢ G` | `h : P b ⊢ G` |

**R28 · `h.trans_eq e`** is a proof of `a ≤ c`, from `h : a ≤ b` and `e : b = c`: it replaces the right side of `h`.
As a `have`, it changes the **context**. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h' : a ≤ c ⊢ G` |

**R29 · `funext i`, then `apply le_antisymm`** changes the **goal list and the context**: an equation between
functions becomes an equation at one index, then two inequalities. Placeholders: `{ι : Type} (f g : ι → ℝ)`.

| Before | After `funext i` | After `apply le_antisymm` |
|---|---|---|
| `⊢ f = g` | `i : ι ⊢ f i = g i` | `⊢ f i ≤ g i`, `⊢ g i ≤ f i` |

**R30 · `refine Finset.sup'_le _ _ fun a _ => ?_`** changes the **goal and the context**: a maximum is at most `b` if
every value is. Since `bellman` is such a maximum by definition, this also works on a goal `bellman M V s ≤ b`.
Placeholders: `{α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) (b : ℝ)`.

| Before | After |
|---|---|
| `⊢ Finset.univ.sup' ⋯ f ≤ b` | `a : α ⊢ f a ≤ b` |

**R31 · `have h := Finset.le_sup' f (Finset.mem_univ a)`** changes the **context**: one value of `f` is at most
the maximum. `Finset.mem_univ a` proves that `a` is in the index set. `exact Finset.le_sup' …` also closes a goal of
the form `… ≤ bellman M V s`; there `f` is `qval M V s`. Placeholders:
`{α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) (a : α)`.

| Before | After |
|---|---|
| `⊢ G` | `h : f a ≤ Finset.univ.sup' ⋯ f ⊢ G` |

---

## Part 6 · `policy_iteration_terminates`

Statement: from any `π0` there is a round `k`, at most the number of policies, after which the policy no longer
changes. Its value solves `bellman M V = V`, and it is at least the value of every policy in every state. Milestones 3
and 4 give the `k`, milestone 5 gives the rest.

**R32 · `push Not at h`** changes the **context**: it moves the negation inside. "There is no `k ≤ n` with …" becomes
"for every `k ≤ n`, not …". Placeholders: `{α : Type} (f : ℕ → α) (x : α) (n : ℕ)`.

| Before | After |
|---|---|
| `h : ¬∃ k ≤ n, f k = x ⊢ G` | `h : ∀ k ≤ n, f k ≠ x ⊢ G` |

**R33 · `have h := Fintype.card_le_of_injective u hu`** changes the **context**: the pigeonhole principle. If `u`
never repeats a value, its target has at least as many elements as its source. You can write `_` for `u`; Lean reads
it off `hu`. Placeholders: `{α β : Type} [Fintype α] [Fintype β] (u : α → β) (hu : Function.Injective u)`.

| Before | After |
|---|---|
| `⊢ G` | `h : Fintype.card α ≤ Fintype.card β ⊢ G` |

**R34 · `rw [Fintype.card_fin]`** changes the **goal**: `Fin n` has `n` elements. Write `rw [Fintype.card_fin] at h`
to use it in a hypothesis (R27). Placeholders: `(n : ℕ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (Fintype.card (Fin n))` | `⊢ P n` |

**R35 · `omega`** **closes** a goal of linear arithmetic over `ℕ` or `ℤ`. It also closes `False` when the hypotheses
contradict each other. Anything it does not know, such as `Fintype.card α`, counts as one unknown number. Below,
`h : Fintype.card α + 1 ≤ Fintype.card α`.

| Before | After |
|---|---|
| `⊢ False` | no goals |

### Worked combination (W4, on an object that is not the exercise's)

**W4: three switches with two positions each** by R33, R34, R35. The function `u : Fin 3 → Bool` cannot be injective:
R33 gives `3 ≤ 2` once both cardinalities are computed.

---

## Traps

- Without the tie rule `hkeep` the theorem is false. If two actions are equally good everywhere, a greedy `improve`
  may swap them in every round, and no round is stable. So `hgreedy` alone cannot prove milestone 3.
- `Finite.exists_min` without R2 fails with `failed to synthesize instance of type class Nonempty S`. The theorem
  needs no `[Nonempty S]`: the state `s` from R1 supplies the fact.
- `have h1 := hX m` leaves the sum hidden inside `qval`, and `linarith` cannot see it. Write the statement out (R4).
- `linarith` does not multiply `M.γ < 1` by an unknown, so it fails on `h0`. `nlinarith` without
  `[M.γ_lt_one]` fails too: `M.γ < 1` is stored in `M`, not in the context.
- `gcongr` on a goal with `qval` fails with `gcongr did not make progress`. Unfold `qval` first (R19). Without
  `hγ : 0 ≤ M.γ` in the context you get a third goal, `0 ≤ M.γ`, before the other two.
- R24 before R23 fails: `Did not find an occurrence of the pattern`. The goal has `↑i.succ`, not yet `↑i + 1`.
- Without the prime, `Function.iterate_succ_apply` leads to `improve^[↑i] (improve π0)`, and `hstrict` does not fit.
- Give milestone 4 a named fact `hstrict` with its type written out. With
  `chain_injective (fun π hne => improve_strict …) h`, Lean guesses the wrong `val` and reports
  `Application type mismatch`.
- `omega` does not know how many elements `Fin (n + 1)` has. Use R34 first.
- `rw` with a lemma about `sup'` does not find the maximum inside `bellman M V s`. `exact` and `refine` do (R30, R31).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `X ≤ Y` → one state | `intro s` | R1 |
| `S` is nonempty | `have : Nonempty S := ⟨s⟩` | R2 |
| the state with the smallest gap | `obtain ⟨m, hm⟩ := Finite.exists_min fun x => Y x - X x` | R3 |
| show the sum inside a definition | `have h : (statement written out) := e m` | R4 |
| chain relations | `calc a = b := …` then `_ < c := …` | R5 |
| weights that add up to 1 | `rw [← Finset.sum_mul, M.P_sum, one_mul]` | R6 |
| compare sums term by term | `refine Finset.sum_le_sum fun i _ => ?_` | R7 |
| cancel a probability | `refine mul_le_mul_of_nonneg_left ?_ (M.P_nonneg _ _ _)` | R8 |
| split a sum of differences | `simp only [mul_sub, Finset.sum_sub_distrib]` | R9 |
| multiply a fact by `γ` | `mul_le_mul_of_nonneg_left h M.γ_nonneg` | R10 |
| linear finish | `linarith`, `linarith [hm s]` | R11 |
| use `γ < 1` in a product | `nlinarith [M.γ_lt_one]` | R12 |
| apply a lemma, keep its hypotheses as goals | `refine thm x y (fun s => ?_) (fun s => ?_)` | R13 |
| the value equation at one state | `congrFun (hVof π) s` | R14 |
| replace the left / right side of `≤` | `e.symm.trans_le h` / `h.trans_eq e` | R15, R28 |
| equation → `≤` / `≥` | `e.le` / `e.ge` | R16 |
| a state where two policies differ | `obtain ⟨s, hs⟩ := Function.ne_iff.mp hne` | R17 |
| prove `a < b` by contradiction | `by_contra h`, then `not_lt.mp h` | R18 |
| keep only what differs | `unfold qval`, then `gcongr with s' _` | R19, R20 |
| `f < g` from `f ≤ g` and one state | `refine Pi.lt_def.mpr ⟨hle, s, ?_⟩` | R21 |
| strictly increasing on `Fin (N + 1)` | `rw [Fin.strictMono_iff_lt_succ]; intro i` | R22 |
| neighbours as numbers | `simp only [Fin.val_castSucc, Fin.val_succ]` | R23 |
| one more round, on the outside | `rw [Function.iterate_succ_apply']` | R24 |
| `↑i ≤ N` for `i : Fin N` | `i.isLt.le` | |
| increasing values → different arguments | `hm.injective`, `Function.Injective.of_comp h` | R25, R26 |
| rewrite a hypothesis | `rw [e] at h` | R27 |
| equation of functions → two inequalities | `funext s`, `apply le_antisymm` | R29 |
| the best action is at most `b` | `Finset.sup'_le _ _ fun a _ => …` | R30 |
| one action ≤ the best action | `Finset.le_sup' f (Finset.mem_univ a)` | R31 |
| negation inside `∃` | `push Not at h` | R32 |
| pigeonhole | `Fintype.card_le_of_injective _ hinj` | R33 |
| size of `Fin n`, then the contradiction | `rw [Fintype.card_fin] at h`, `omega` | R34, R35 |
