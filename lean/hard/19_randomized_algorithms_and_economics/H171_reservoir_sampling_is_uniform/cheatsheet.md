# H171 · Reservoir sampling picks a uniform item: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). M289 (the naive shuffle) is useful preparation: it counts draws
for one fixed distribution. **New here:** Mathlib's discrete distributions (`PMF`) with `map` and `bind`, a
uniform draw whose size `n` is a variable, the split of `Fin (k + 1)` into the last index and the old ones, and
cancellation in `ℝ≥0∞`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ≥0∞ → Prop`, or another type). The step changes only the part inside
  `P (…)`, wherever it sits in a larger goal. `G : Prop` is any goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket is a requirement on it:
  `[Fintype α]` says that `α` is finite, `[DecidableEq α]` that equality on it can be decided. `Fin k` meets both.
- Two entries use toys of the guide. `blink n : PMF Bool` draws `j` from `Fin (n + 3)` and gives `true` only for
  `j = 1`. `spin n : PMF Bool` is a fair coin turned over `n` times; one turn is
  `PMF.pure (!b)`, which gives the other side `!b` with probability `1`.
- "no goals" means the tactic closed the goal.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `ℝ≥0∞` | the real numbers `≥ 0` together with `∞`; the type of a PMF's probabilities |
| `∞`, `⊤` | infinity; you can type either one |
| `(reservoir n) i` | the probability that item `i` is the kept one after items `0, …, n` |
| `(pick n s) i` | the probability that item `i` is kept after item `n + 1`, if it was `s` before |
| `PMF.pure a` | the distribution that gives `a` with probability `1`; so `reservoir 0` is certainly item `0` |
| `PMF.uniformOfFintype α` | the distribution that gives every element of the finite type `α` the same probability |
| `PMF.map f p` | draw `a` from `p`, output `f a` (you may type `p.map f`) |
| `p.bind f` | draw `a` from `p`, then draw the result from the distribution `f a` |
| `Fin k` | the numbers `0, …, k - 1` |
| `Fin.last k` | the number `k`, as an element of `Fin (k + 1)` |
| `s.castSucc` | the number `s`, as an element of `Fin (k + 1)` instead of `Fin k` |
| `∑' (a : α), f a` | a possibly infinite sum (`tsum`) |
| `∑ a, f a` | a finite sum over all elements of the type |
| `{a \| q a}.card` | how many `a` satisfy `q`; the same set as `Finset.univ.filter fun a => q a` |
| `m • c` | `c` added to itself `m` times, with `m : ℕ` |
| `↑(n + 2)` | the natural number `n + 2` as an element of `ℝ≥0∞`; you type `((n + 2 : ℕ) : ℝ≥0∞)` |
| `Sᶜ` | the complement of the set `S` |

---

## Part 1 · `take_new`

Milestone 1: whatever `s` is, `pick n s` gives the new index `Fin.last (n + 1)` with probability `1/(n + 2)`.
Every draw has the same weight, so a probability is (number of favourable draws) times (weight of one draw).

### From a probability to a count

**R1 · `rw [d]`** changes the **goal**: a defined name is replaced by its body. For a definition by cases such
as `reservoir`, it works when the argument is visibly `0` or `n + 1`. Placeholders: `(n : ℕ)`, and `blink`.

| Before | After |
|---|---|
| `⊢ P (blink n)` | `⊢ P (PMF.map (fun j => if j = 1 then true else false) (PMF.uniformOfFintype (Fin (n + 3))))` |

**R2 · `rw [PMF.map_apply]`** changes the **goal**: the probability of `b` is the sum of `p a` over the draws `a`
with output `b`. Note the order `b = f a`. Placeholders: `{α β : Type} (p : PMF α) (f : α → β) (b : β)`.

| Before | After |
|---|---|
| `⊢ P ((PMF.map f p) b)` | `⊢ P (∑' (a : α), if b = f a then p a else 0)` |

**R3 · `rw [tsum_fintype]`** changes the **goal**: over a finite type, `∑'` is an ordinary finite sum.
Lean may rename the summation variable (`a`, `b`, `x`); that changes nothing. Placeholders: `{α : Type} [Fintype α] (f : α → ℝ≥0∞)`.

| Before | After |
|---|---|
| `⊢ P (∑' (a : α), f a)` | `⊢ P (∑ b, f b)` |

**R4 · `simp only [PMF.uniformOfFintype_apply]`** changes the **goal**: each element has probability one over the
size of the type. `simp only` works under `∑`, where `rw` does not. Placeholders:
`{α : Type} [Fintype α] [Nonempty α] (f : α → ℝ≥0∞)`.

| Before | After |
|---|---|
| `⊢ P (∑ a, (PMF.uniformOfFintype α) a * f a)` | `⊢ P (∑ x, (↑(Fintype.card α))⁻¹ * f x)` |

**R5 · `rw [← Finset.sum_filter]`** changes the **goal**: terms that are `0` leave the sum. Placeholders:
`{α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (f : α → ℝ≥0∞)`.

| Before | After |
|---|---|
| `⊢ P (∑ a, if p a then f a else 0)` | `⊢ P (∑ a with p a, f a)` |

**R6 · `rw [Finset.sum_const]`** changes the **goal**: a sum of equal terms is their number times the term.
Placeholders: `{α : Type} (S : Finset α) (c : ℝ≥0∞)`.

| Before | After |
|---|---|
| `⊢ P (∑ _a ∈ S, c)` | `⊢ P (S.card • c)` |

### Finding the set of draws

**R7 · `ext j`** changes the **goal and the context**: two finite sets are equal when they have the same members.
Placeholders: `{α : Type} (S T : Finset α)`.

| Before | After |
|---|---|
| `⊢ S = T` | `j : α ⊢ j ∈ S ↔ j ∈ T` |

**R8 · `by_cases hj : j = a`** changes the **goal list**: one goal where `hj` holds, one where it does not.
Placeholders: `{α : Type} (a j : α)`.

| Before | After |
|---|---|
| `⊢ G` | `hj : j = a ⊢ G`, `hj : ¬j = a ⊢ G` |

**R9 · `simp [hj, hbc]`** **closes** a membership statement about a filtered set. `hj` tells it which branch the
`if` takes; what remains must follow from the other facts you give. Here `b = c` remains, and `hbc` refutes it.
Placeholders: `{k : ℕ} {β : Type} [DecidableEq β] (a j : Fin k) (b c : β)`.

| Before | After |
|---|---|
| `hbc : b ≠ c, hj : ¬j = a ⊢ j ∈ {j \| b = if j = a then b else c} ↔ j ∈ {a}` | no goals |

**R10 · `have h1 := Fin.castSucc_ne_last s`, `have h2 := h1.symm`, `have h3 := Ne.symm h`** change the **context**: an old index is not the
new last one. `.symm` turns `x ≠ y` into `y ≠ x`. In a `simp` list, write `(Fin.castSucc_ne_last s).symm`.
For a hypothesis `h : ¬x = y`, as `split_ifs` gives it (R14), write `Ne.symm h`. Placeholders: `(k : ℕ) (s : Fin k)`,
and for the second row `{α : Type} (x y : α)`.

| Before | After |
|---|---|
| `⊢ G` | `h1 : s.castSucc ≠ Fin.last k, h2 : Fin.last k ≠ s.castSucc ⊢ G` |
| `h : ¬x = y ⊢ G` | `h : ¬x = y, h3 : y ≠ x ⊢ G` |

### Evaluating the count

**R11 · `rw [Finset.card_singleton]`, `rw [Finset.card_empty]`, `rw [Finset.card_compl]`** change the **goal**: the
sizes of `{a}`, `∅` and a complement. The last one gives a subtraction in `ℕ`. Placeholders:
`{α : Type} (a : α)`, and for `card_compl` also `[Fintype α] [DecidableEq α] (S : Finset α)`.

| Before | After |
|---|---|
| `⊢ P {a}.card` | `⊢ P 1` |
| `⊢ P ∅.card` | `⊢ P 0` |
| `⊢ P Sᶜ.card` | `⊢ P (Fintype.card α - S.card)` |

**R12 · `rw [Fintype.card_fin]`** changes the **goal**: `Fin k` has `k` elements. Placeholders: `(k : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (Fintype.card (Fin k))` | `⊢ P k` |

**R13 · `rw [one_smul]`, `rw [zero_smul]`, `rw [nsmul_eq_mul]`** change the **goal**: they remove `•`. Use the first
two when the count is `1` or `0`, and the third for any other count. Placeholders: `(k : ℕ) (c : ℝ≥0∞)`.

| Before | After |
|---|---|
| `⊢ P (1 • c)` | `⊢ P c` |
| `⊢ P (0 • c)` | `⊢ P 0` |
| `⊢ P (k • c)` | `⊢ P (↑k * c)` |

---

## Part 2 · `keep_old`

Milestone 2: `pick n s` gives the old index `t.castSucc` with probability `(n + 1)/(n + 2)` if `t` was the sample
(`s = t`), and `0` if it was not. The route is that of Part 1, with one set of draws for each case.

**R14 · `split_ifs with h`** changes the **goal list**: one goal per branch of an `if`, with the condition or its
negation as `h`. Placeholders: `(q : Prop) [Decidable q] (x y z : ℝ≥0∞)`.

| Before | After |
|---|---|
| `⊢ x = if q then y else z` | `h : q ⊢ x = y`, `h : ¬q ⊢ x = z` |

**R15 · `rfl`** **closes** an equation whose two sides compute to the same thing. `k + 3 - 1` computes to `k + 2`.
Placeholders: `(k : ℕ) (c : ℝ≥0∞)`.

| Before | After |
|---|---|
| `⊢ ↑(k + 3 - 1) * c = ↑(k + 2) * c` | no goals |

---

## Part 3 · `res_step`

Milestone 3: if `reservoir n` is uniform, `reservoir (n + 1)` gives every index probability `1/(n + 2)`. This is
a sum over the old sample `x`: (probability of `x`) times (probability that `x` leads to `i`).

### The two-stage draw

**R16 · `have h0 : … ≠ 0 := by simp`, `have ht : … ≠ ⊤ := by finiteness`** change the **context**: they add the two
conditions for cancelling a number in `ℝ≥0∞`. `finiteness` proves goals `… ≠ ⊤`. Placeholders: `(k : ℕ)`, with
the statements `((k + 3 : ℕ) : ℝ≥0∞) ≠ 0` and `((k + 3 : ℕ) : ℝ≥0∞) ≠ ⊤`.

| Before | After |
|---|---|
| `⊢ G` | `h0 : ↑(k + 3) ≠ 0, ht : ↑(k + 3) ≠ ∞ ⊢ G` |

**R17 · `rw [PMF.bind_apply]`** changes the **goal**: add up, over the first draw `a`, the probability of `a` times
the probability that the second stage gives `b`. Placeholders: `{α β : Type} (p : PMF α) (f : α → PMF β) (b : β)`.

| Before | After |
|---|---|
| `⊢ P ((p.bind f) b)` | `⊢ P (∑' (a : α), p a * (f a) b)` |

**R18 · `cases i using Fin.lastCases with`** changes the **goal list**: an index of `Fin (k + 1)` is the last one,
or `t.castSucc` for some `t : Fin k`. The two branches are `| last => …` and `| cast t => …`. Placeholders:
`(k : ℕ) (P : Fin (k + 1) → Prop) (i : Fin (k + 1))`.

| Before | After |
|---|---|
| `i : Fin (k + 1) ⊢ P i` | `⊢ P (Fin.last k)`, `t : Fin k ⊢ P t.castSucc` |

**R19 · `simp only [hf]`** changes the **goal**: it uses a proved statement `hf : ∀ a, f a = g a` inside a sum. In the
exercise `hf` is milestone 1 or 2, by name. Placeholders: `{α : Type} [Fintype α] (f g : α → ℝ≥0∞) (c : ℝ≥0∞)`.

| Before | After |
|---|---|
| `⊢ P (∑ a, c * f a)` | `⊢ P (∑ x, c * g x)` |

### All terms equal, or one term left

**R20 · `rw [Finset.card_univ]`** changes the **goal**: the set of all elements is as large as the type. You meet
`Finset.univ.card` after R6 on a sum over a whole type. Placeholders: `{α : Type} [Fintype α]`.

| Before | After |
|---|---|
| `⊢ P Finset.univ.card` | `⊢ P (Fintype.card α)` |

**R21 · `simp only [mul_ite, mul_zero]`** changes the **goal**: a factor in front of an `if` goes into both branches,
and `c * 0` becomes `0`. Placeholders: `(q : Prop) [Decidable q] (c x : ℝ≥0∞)`.

| Before | After |
|---|---|
| `⊢ P (c * if q then x else 0)` | `⊢ P (if q then c * x else 0)` |

**R22 · `rw [Finset.sum_ite_eq']`, then `rw [if_pos (Finset.mem_univ a)]`** change the **goal**: a sum in which only
the term `x = a` is not `0` is that term. The first lemma leaves the condition "`a` is in the set we sum over",
which is true for `Finset.univ`. Placeholders: `{α : Type} [Fintype α] [DecidableEq α] (a : α) (c : ℝ≥0∞)`.

| Before | After `rw [Finset.sum_ite_eq']` | After `rw [if_pos (Finset.mem_univ a)]` |
|---|---|---|
| `⊢ P (∑ x, if x = a then c else 0)` | `⊢ P (if a ∈ Finset.univ then c else 0)` | `⊢ P c` |

### Cancelling in `ℝ≥0∞`

**R23 · `rw [← mul_assoc]`** changes the **goal**: the brackets move to the first two factors, so that R24 finds them
next to each other. Placeholders: `(a b c : ℝ≥0∞)`.

| Before | After |
|---|---|
| `⊢ P (a * (b * c))` | `⊢ P (a * b * c)` |

**R24 · `rw [ENNReal.mul_inv_cancel h0 ht]` or `rw [ENNReal.inv_mul_cancel h0 ht]`, then `rw [one_mul]`** change the
**goal**: a number and its inverse cancel, if the number is neither `0` nor `∞` (R16). The two lemmas differ in
the order of the factors. Placeholders: `(a c : ℝ≥0∞) (h0 : a ≠ 0) (ht : a ≠ ⊤)`.

| Before | After the cancel lemma | After `rw [one_mul]` |
|---|---|---|
| `⊢ P (a * a⁻¹ * c)` | `⊢ P (1 * c)` | `⊢ P c` |
| `⊢ P (a⁻¹ * a * c)` | `⊢ P (1 * c)` | `⊢ P c` |

---

## Part 4 · `res_uniform`

Statement: for every `n`, `reservoir n` is the uniform distribution on `Fin (n + 1)`. The theorem ends in `:=`, so a
tactic proof starts with `by`: replace `sorry` with `by`, and write the tactics indented below it.

**R25 · `induction n with`** changes the **goal list**: the branches are `| zero => …` and `| succ n ih => …`, and `ih`
is the claim for `n`. Placeholders: `(P : ℕ → Prop) (n : ℕ)`.

| Before | After |
|---|---|
| `n : ℕ ⊢ P n` | `⊢ P 0`, `ih : P n ⊢ P (n + 1)` |

**R26 · `ext i`** changes the **goal and the context**: two distributions are equal when they give every `i` the same
probability. Placeholders: `{α : Type} (p q : PMF α)`.

| Before | After |
|---|---|
| `⊢ p = q` | `i : α ⊢ p i = q i` |

**R27 · `fin_cases i`** changes the **goal and the context**: `Fin (0 + 1)` has one element, so there is one goal, and
`i` is gone. `(fun i => i) ⟨0, ⋯⟩` is how Lean prints the index `0`. Placeholders: `(P : Fin (0 + 1) → Prop)`.

| Before | After |
|---|---|
| `i : Fin (0 + 1) ⊢ P i` | `⊢ P ((fun i => i) ⟨0, ⋯⟩)` |

**R28 · `simp [d]`** **closes** a goal that is a computation once the definition `d` is unfolded. Here `d` is `spin`,
and `spin 0` is the fair coin.

| Before | After |
|---|---|
| `⊢ (spin 0) true = 2⁻¹` | no goals |

### Worked combinations (W1–W4, on objects that are not the exercise's)

**W1: one lucky draw.** The probability that `blink n` gives `true`. First the set of draws, `hc` (R7–R9); then R1 to
R6 turn the first goal below into the second; then `rw [hc]`, R11, R13, R12 finish:

```lean-goal
⊢ (blink n) true = (↑(n + 3))⁻¹
⊢ {a | true = if a = 1 then true else false}.card • (↑(Fintype.card (Fin (n + 3))))⁻¹ = (↑(n + 3))⁻¹
```

**W2: all the other draws.** For `blink n false` the set is a complement, so its size is a subtraction. The last goal
before `rfl` (R15):

```lean-goal
⊢ ↑(n + 3 - 1) * (↑(n + 3))⁻¹ = ↑(n + 2) * (↑(n + 3))⁻¹
```

**W3: one term survives, and its factor cancels.** R21, R22, R23, then R24 closes the goal:

```lean-goal
⊢ (∑ x, ↑(k + 3) * if x = a then (↑(k + 3))⁻¹ * c else 0) = c
⊢ (∑ x, if x = a then ↑(k + 3) * ((↑(k + 3))⁻¹ * c) else 0) = c
⊢ ↑(k + 3) * ((↑(k + 3))⁻¹ * c) = c
⊢ ↑(k + 3) * (↑(k + 3))⁻¹ * c = c
```

**W4: a distribution that every step keeps.** Turning a fair coin over leaves it fair. After R25, the case `succ`
starts with `rw [spin, ih]`: unfold one step, then replace `spin n` by the uniform distribution.

---

## Traps

- `rw [PMF.uniformOfFintype_apply]` after R3 fails with ``Tactic `rewrite` failed: Did not find an occurrence of the
  pattern``: the weight is under `∑ b`, and it depends on `b`. Use `simp only` (R4). In the last step of
  `res_uniform` there is no sum, and `rw` works.
- `rw [hc]` needs the set as the goal has it. `PMF.map_apply` writes `output = f draw`, so state `hc` with
  `Fin.last (n + 1) = if …`, not `(if …) = Fin.last (n + 1)`.
- `simp` does not turn these `≠` facts round for you. If it stops at `¬Fin.last (n + 1) = s.castSucc`, the fact you
  gave has its sides the other way (R10). The same happens in `keep_old` for `s ≠ t`: it stops at `¬t = s`, while
  `h` says `¬s = t`. Give it `Ne.symm h`.
- `↑(n + 1)` and `↑n + 1` are different text for `rw`. State `h0` and `ht` with `((n + 1 : ℕ) : ℝ≥0∞)`, or R24
  reports that it did not find `(↑n + 1) * (↑n + 1)⁻¹`.
- `mul_inv_cancel₀`, the lemma for `ℝ`, does not apply in `ℝ≥0∞`, because `∞ * ∞⁻¹ = 0`. That is why the
  `ENNReal` lemmas also ask for `ht`.
- `Finset.sum_ite_eq` (without `'`) is for `if a = x`. The sum in `res_step` has `if x = t`: use the version
  with `'` (R22).
- `rw [reservoir]` on `reservoir n` with a variable `n` reports `Failed to rewrite using equation theorems`. It
  needs `reservoir 0` or `reservoir (n + 1)`, that is, a case of the induction.
- In `res_step`, unfold before you use `hn`: the goal contains `reservoir (n + 1)`, and `reservoir n` appears only
  after `rw [reservoir]`.
- Counting starts at 0: `reservoir n` has seen `n + 1` items, and `pick n` handles item `n + 1`, after which
  `n + 2` items have been seen. That is why the draw is from `Fin (n + 2)`.
- Plain `simp` does not prove the milestones. Milestones 1 and 2 do have short `simp` proofs, with a hand-picked
  list of lemmas. Do the count at least once: it shows which draws keep which item, and that is the reason the
  algorithm works.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a definition | `rw [d]` | R1 |
| probability after `map` → finite sum | `rw [PMF.map_apply, tsum_fintype]` | R2, R3 |
| probability after `bind` → finite sum | `rw [PMF.bind_apply, tsum_fintype]` | R17, R3 |
| uniform weights, also under `∑` | `simp only [PMF.uniformOfFintype_apply]` | R4 |
| sum with an `if` → count • weight | `rw [← Finset.sum_filter, Finset.sum_const]` | R5, R6 |
| name a set of draws | `have hc : (Finset.univ.filter fun j : Fin k => …) = S`, then `ext j`, `by_cases hj : j = a` | R7, R8 |
| finish its two cases | `simp [hj, facts]` | R9, R10 |
| size of a set | `rw [Finset.card_singleton]`, or `card_empty`, `card_compl`, `card_univ` | R11, R20 |
| size of `Fin k` | `rw [Fintype.card_fin]` | R12 |
| remove `•` | `rw [one_smul]` / `rw [zero_smul]` / `rw [nsmul_eq_mul]` | R13 |
| one goal per branch of an `if` | `split_ifs with h` | R14 |
| `k + 3 - 1` against `k + 2` | `rfl` | R15 |
| last index or old index | `cases i using Fin.lastCases with` | R18 |
| use a `∀` fact under `∑` | `simp only [hf]` | R19 |
| only one term is not 0 | `simp only [mul_ite, mul_zero]`, `rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ a)]` | R21, R22 |
| cancel in `ℝ≥0∞` | `h0`, `ht`, then `rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]` | R16, R23, R24 |
| induction on the number of items | `induction n with` | R25 |
| equal distributions → equal probabilities | `ext i` | R26 |
| one index only, then compute | `fin_cases i`, `simp [d]` | R27, R28 |
| see the state | infoview | |
