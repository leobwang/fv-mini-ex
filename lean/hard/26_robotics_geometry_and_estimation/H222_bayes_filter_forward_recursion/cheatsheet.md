# H222 · The recursive Bayes filter computes the exact trajectory posterior: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). [M379](../../../medium/26_robotics_geometry_and_estimation/M379_markov_localization_step/problem.lean)
is one normalized step of this filter; it helps, but it is not needed. **New here:** sums over *functions*
`Fin (t + 1) → Fin n` (trajectories), sums with a condition, and `Fin.snoc`, which makes a function one entry longer.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`, wherever it sits in a larger
  goal.
- `G` is a whole goal that the step leaves alone (`G : Prop`).
- `{ι : Type} [Fintype ι]` is any type with finitely many elements. `Fin n` is one, and so is
  `Fin (t + 1) → Fin n`, the type of trajectories.
- `[DecidablePred p]` says that Lean can test the condition `p`. It holds for `x k = j` in `Fin n`.

## Reading the goals

| You see | It means |
|---|---|
| `x : Fin (t + 1) → Fin n` | a trajectory: `t + 1` cells, at the times `0, …, t` |
| `∑ x, joint π0 T L t x` | the sum over all trajectories |
| `∑ x with x (Fin.last t) = j, f x` | the sum over the trajectories whose last cell is `j` |
| `∑ x, ∑ x with x (Fin.last t) = x, f x` | two different `x` with one name: the outer `x`, which is also the one after `=`, is a cell; the inner one is a trajectory. Hover over an `x` to see its type |
| `k.castSucc`, `k.succ` | for `k : Fin t`: the numbers `k` and `k + 1`, as elements of `Fin (t + 1)` |
| `Fin.last t` | the number `t`, as an element of `Fin (t + 1)` |
| `t.succ` | the natural number `t + 1` |
| `↑k` | the natural number behind an index `k` |
| `Fin.snoc x j` | the function `x` with one more entry `j` at the end |
| `x_1`, `j_1` | a bound variable that Lean renamed |
| `a✝`, `n✝` | a variable or hypothesis that got no name from you. The dagger `✝` means that you cannot type the name in a proof |
| `![1, -1]` | a function on `Fin 2`, given by the list of its values: `![1, -1] 0` is `1`, and `![1, -1] 1` is `-1` |
| `a / ∑ i, f i / s` | `a / (∑ i, (f i / s))`: `∑` reaches over the `/` behind it |

---

## Part 1 · `alpha_eq_sum_joint`

Statement: the recursion $\alpha_0(j) = \pi_0(j) L_0(j)$,
$\alpha_{t+1}(j) = L_{t+1}(j) \sum_i \alpha_t(i)\, T_{ij}$ computes the total weight of all trajectories
$x_0, \dots, x_t$ with $x_t = j$. The proof is an induction on $t$. A trajectory with one more step is a prefix and a
last cell, and its weight is the weight of the prefix times one factor.

### Milestone 1, `sum_joint_zero`: one-cell trajectories

**R1 · `rw [Finset.sum_filter]`** changes the **goal**: a condition on the summation index becomes an `if` in the
term. Placeholders: `{ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p] (f : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i with p i, f i)` | `⊢ P (∑ a, if p a then f a else 0)` |

**R2 · `rw [← e.sum_comp]`** changes the **goal**: a sum over `β` becomes a sum over `α`. Here `e : α ≃ β` is an
*equivalence*, a function with an inverse. The lemma is `∑ i, g (e i) = ∑ i, g i`, used right to left.
`e.symm : β ≃ α` is the inverse. Placeholders:
`{α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ b, f b)` | `⊢ P (∑ i, f (e i))` |

**R3 · `Equiv.funUnique (Fin 1) (Fin n)`** is the equivalence `(Fin 1 → Fin n) ≃ Fin n`: a function on `Fin 1` has
one value. Its inverse `.symm` turns a cell into a one-cell function. `simp` changes the **goal**: it evaluates
that function. Placeholders: `(i : Fin n)`. `simp` also knows that a product over `Fin 0` is 1, and R15.

| Before | After |
|---|---|
| `⊢ P ((Equiv.funUnique (Fin 1) (Fin n)).symm i 0)` | `⊢ P i` |

### Milestone 2, `joint_snoc`: the weight of a longer trajectory

**R4 · `rw [← Fin.castSucc_zero]`** changes the **goal**: the index `0` is written as a `castSucc`, the form R5
needs. Placeholders: `(P : Fin (m + 2) → Prop)`.

| Before | After |
|---|---|
| `⊢ P 0` | `⊢ P (Fin.castSucc 0)` |

**R5 · `Fin.snoc_castSucc`, `Fin.snoc_last`** change the **goal**: an old entry of `Fin.snoc x a` is an entry of `x`,
and the last one is `a`. Placeholders: `{α : Type} (x : Fin m → α) (a : α) (k : Fin m)`.

| Before | After `simp only [Fin.snoc_castSucc]` | After `simp only [Fin.snoc_last]` |
|---|---|---|
| `⊢ P (Fin.snoc x a k.castSucc) (Fin.snoc x a (Fin.last m))` | `⊢ P (x k) (Fin.snoc x a (Fin.last m))` | `⊢ P (x k) a` |

**R6 · `simp only [D]`** changes the **goal**: it replaces a defined name by its body and puts the arguments in. For
a recursive definition such as `alpha` it takes one step, at `0` or at `t + 1`. Placeholders:
`(f : ℕ → ℝ) (m : ℕ)`, and `D` defined by `D f m := f 0 + f m`.

| Before | After |
|---|---|
| `⊢ P (D f m)` | `⊢ P (f 0 + f m)` |

**R7 · `rw [Fin.prod_univ_castSucc]`** changes the **goal**: the last factor of a product leaves it.
`Fin.sum_univ_castSucc` does the same for a sum. Placeholders: `(f : Fin (m + 1) → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∏ i, f i)` | `⊢ P ((∏ i, f i.castSucc) * f (Fin.last m))` |

**R8 · `Fin.succ_castSucc`, `Fin.succ_last`** change the **goal**: they reorder `succ` and `castSucc`, so that the
index has a form that R5 knows. Placeholders: `(k : Fin m)`.

| Before | After `simp only [Fin.succ_castSucc]` | After `simp only [Fin.succ_last]` |
|---|---|---|
| `⊢ P k.castSucc.succ (Fin.last m).succ` | `⊢ P k.succ.castSucc (Fin.last m).succ` | `⊢ P k.succ.castSucc (Fin.last m.succ)` |

**R9 · `Fin.val_castSucc`, `Fin.val_last`** change the **goal**: the natural number behind an index. Placeholders:
`(k : Fin m) (P : ℕ → ℕ → Prop)`.

| Before | After `simp only [Fin.val_castSucc]` | After `simp only [Fin.val_last]` |
|---|---|---|
| `⊢ P ↑k.castSucc ↑(Fin.last m)` | `⊢ P ↑k ↑(Fin.last m)` | `⊢ P (↑k) m` |

**R10 · `ring`** **closes** an equation that holds in every commutative ring. A `∑` or `∏` is one unknown number to
it. Placeholders: `(a b c : ℝ) (f : Fin m → ℝ)`. It closes

```lean-goal
⊢ a * ((∏ i, f i) * (b * c)) = (a * ∏ i, f i) * (c * b)
```

### Milestone 3, `sum_snoc`: re-indexing

**R11 · `Fin.snocEquiv fun _ => Fin n`** is the equivalence between pairs (last entry, prefix) and longer functions.
The argument `fun _ => Fin n` says that every entry lies in `Fin n`. By definition it is `Fin.snoc`, so `rfl`
**closes** the goal below. Placeholders: `(a : Fin n) (x : Fin m → Fin n)`.

```lean-goal
⊢ (Fin.snocEquiv fun x => Fin n) (a, x) = Fin.snoc x a
```

**R12 · `rw [Fintype.sum_prod_type]`** changes the **goal**: a sum over pairs becomes a double sum, with the first
component outside. Placeholders: `{α β : Type} [Fintype α] [Fintype β] (f : α × β → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ p, f p)` | `⊢ P (∑ x, ∑ y, f (x, y))` |

### The induction

**R13 · `induction t generalizing j with`**, then `| zero => …` and `| succ t ih => …`, changes the **goal list**: one
goal for 0, and one for `t + 1` with the induction hypothesis `ih`. Because of `generalizing j`, `ih` holds for
every `j`. Placeholders: `(Q : ℕ → Fin n → Prop) (t : ℕ) (j : Fin n)`. (The guide writes the tactic without
names, so the infoview shows `n✝` and `a✝`. In your proof, `| succ t ih` names them: `n✝` is your `t`, and `a✝` is
your `ih`.)

| Before | After |
|---|---|
| `t : ℕ, j : Fin n ⊢ Q t j` | `j : Fin n ⊢ Q 0 j`, `a✝ : ∀ (j : Fin n), Q n✝ j, j : Fin n ⊢ Q (n✝ + 1) j` |

**R14 · `rw [Finset.sum_comm]`** changes the **goal**: the two sums of a double sum change places. Placeholders:
`(K : Fin m → Fin n → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ j, ∑ i, K i j)` | `⊢ P (∑ y, ∑ x, K y x)` |

**R15 · `simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]`** changes the **goal**: if the `if` allows only one
index `a`, the sum is the term at `a`. The first lemma leaves the test `a ∈ Finset.univ` ("`a` is one of the
indices"), and the other two remove it. Use `Finset.sum_ite_eq'` for the test `i = a` and `Finset.sum_ite_eq` for
`a = i`, where `i` is the summation index. Placeholders: `(f : Fin n → ℝ) (a : Fin n)`.

| Before | After `simp only [Finset.sum_ite_eq']` | After `simp only [Finset.mem_univ, if_true]` |
|---|---|---|
| `⊢ P (∑ i, if i = a then f i else 0)` | `⊢ P (if a ∈ Finset.univ then f a else 0)` | `⊢ P (f a)` |

| Before | After `simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]` |
|---|---|
| `⊢ P (∑ i, if a = i then f i else 0)` | `⊢ P (f a)` |

**R16 · `simp only [h]`** changes the **goal**: with `h : ∀ i, f i = u i` it rewrites every `f _`, also under `∑`,
where `i` is a bound variable. `h` can be `ih` or a proved theorem. Placeholders:
`(f u : Fin n → ℝ) (j : Fin n)`.

| Before | After |
|---|---|
| `⊢ P (f j / ∑ i, f i)` | `⊢ P (u j / ∑ x, u x)` |

**R17 · `simp only [Finset.sum_mul, ite_mul, zero_mul]`** changes the **goal**: a factor behind the sum goes into the
sum, then into the `if`. Placeholders: as in R1, and `(c : ℝ)`.

| Before | After `simp only [Finset.sum_mul]` | After `simp only [ite_mul, zero_mul]` |
|---|---|---|
| `⊢ P ((∑ i, if p i then f i else 0) * c)` | `⊢ P (∑ i, (if p i then f i else 0) * c)` | `⊢ P (∑ x, if p x then f x * c else 0)` |

**R18 · `rw [Finset.mul_sum]`** changes the **goal**: a factor in front of the sum goes into it. Placeholders:
`{ι : Type} [Fintype ι] (c : ℝ) (f : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (c * ∑ i, f i)` | `⊢ P (∑ i, c * f i)` |

**R19 · `apply Finset.sum_congr rfl`** changes the **goal**: two sums over the same indices are equal if their terms
are. Continue with `intro i _`, where `_` is the proof that `i` is an index. Placeholders:
`{ι : Type} [Fintype ι] (f k : ι → ℝ)`.

| Before | After `apply Finset.sum_congr rfl` | After `intro i _` |
|---|---|---|
| `⊢ ∑ i, f i = ∑ i, k i` | `⊢ ∀ x ∈ Finset.univ, f x = k x` | `i : ι ⊢ f i = k i` |

### Worked combinations (not the exercise's objects)

**W1: append a number to a vector, and its sum of squares gets one more term.** R7 for sums, then R5 closes the
last goal:

```lean-goal
⊢ ∑ i, Fin.snoc x a i ^ 2 = ∑ i, x i ^ 2 + a ^ 2
⊢ ∑ i, Fin.snoc x a i.castSucc ^ 2 + Fin.snoc x a (Fin.last m) ^ 2 = ∑ i, x i ^ 2 + a ^ 2
```

**W2: adding up label by label is the same as adding up item by item.** Item `x` has weight `w x` and label
`g x : Fin n`, and label `i` has the price `c i`. R1 and R17 give the second goal, R14 the third, and R15 closes it:

```lean-goal
⊢ ∑ i, (∑ x with g x = i, w x) * c i = ∑ x, w x * c (g x)
⊢ (∑ x, ∑ x_1, if g x_1 = x then w x_1 * c x else 0) = ∑ x, w x * c (g x)
⊢ (∑ y, ∑ x, if g y = x then w y * c x else 0) = ∑ x, w x * c (g x)
```

**W3: split off the FIRST entry instead of the last.** `Fin.cons j x` is `x` with `j` in front, and `Fin.consEquiv` is
its equivalence. R2, R12, and `rfl` (as in R11) closes the last goal:

```lean-goal
⊢ ∑ y, f y = ∑ j, ∑ x, f (Fin.cons j x)
⊢ ∑ i, f ((Fin.consEquiv fun x => Fin n) i) = ∑ j, ∑ x, f (Fin.cons j x)
⊢ ∑ x, ∑ y, f ((Fin.consEquiv fun x => Fin n) (x, y)) = ∑ j, ∑ x, f (Fin.cons j x)
```

---

## Part 2 · `bel_eq_posterior`

Statement: the normalized filter equals Bayes' rule over trajectories. Three steps lead there. A positive total at
time `t + 1` needs a positive total at time `t` (milestone 4). So the divisions inside the recursion cancel, and
$\mathrm{bel}_t(j) = \alpha_t(j) / \sum_k \alpha_t(k)$ (milestone 5). By Part 1 the numerator is the weight of the
trajectories that end in `j`, and the denominator is the weight of all. R6, R13 and R16 return.

### Milestone 4, `total_pos_of_succ`: signs

**R20 · `mul_nonneg hx hy`** **closes** `0 ≤ x * y`. The lemma is `0 ≤ a → 0 ≤ b → 0 ≤ a * b`. With `exact` it also
closes `0 ≤ d` if `d` is such a product by definition, as `alpha π0 T L 0 i` is. Placeholders:
`(x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)`. It closes

```lean-goal
⊢ 0 ≤ x * y
```

**R21 · `Finset.sum_nonneg fun i _ => hf i`** **closes** `0 ≤ ∑ i, f i`. The `_` is the proof that `i` is an index.
Placeholders: `(f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i)`. It closes

```lean-goal
⊢ 0 ≤ ∑ i, f i
```

**R22 · `by_contra hn`** changes the **goal and the context**: it assumes the negation of the goal, and you look for a
contradiction. Placeholders: `(s : ℝ)`.

| Before | After |
|---|---|
| `⊢ 0 < s` | `hn : ¬0 < s ⊢ False` |

**R23 · `le_antisymm (not_lt.1 hn) hs`** **closes** `s = 0`. `not_lt.1` turns `¬0 < s` into `s ≤ 0`, and
`le_antisymm` is `a ≤ b → b ≤ a → a = b`. Placeholders: `(s : ℝ) (hn : ¬ 0 < s) (hs : 0 ≤ s)`. It closes

```lean-goal
⊢ s = 0
```

**R24 · `rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => hf i] at hz`** changes the **context**: if a sum of numbers
`≥ 0` is 0, every term is 0. Placeholders: `(f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i)`.

| Before | After |
|---|---|
| `hz : ∑ i, f i = 0 ⊢ G` | `hz : ∀ i ∈ Finset.univ, f i = 0 ⊢ G` |

**R25 · `simp [hz] at h`** **closes** the goal if `h` simplifies to something false. Here every `f i` becomes 0, the sum
becomes 0, and `h` becomes `0 < 0`. Add the names of definitions to the list when `h` hides the terms.
Placeholders: `(f c : Fin n → ℝ)`.

| Before | After |
|---|---|
| `hz : ∀ i ∈ Finset.univ, f i = 0, h : 0 < ∑ i, f i * c i ⊢ False` | no goals |

### Milestone 5, `bel_eq_alpha_div`: normalizing

**R26 · `simp only [div_mul_eq_mul_div]`** changes the **goal**: `a / s * c` becomes `a * c / s`, also under `∑`.
Placeholders: `(f c : Fin n → ℝ) (s : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i / s * c i)` | `⊢ P (∑ x, f x * c x / s)` |

**R27 · `rw [← Finset.sum_div]`** changes the **goal**: a sum of fractions with the same denominator becomes one
fraction. The lemma is `(∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a`, used right to left. Placeholders:
`(f : Fin n → ℝ) (s : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i / s)` | `⊢ P ((∑ i, f i) / s)` |

**R28 · `rw [mul_div_assoc]`** changes the **goal**: the division moves to the second factor. If both sides of an
equation then agree, `rw` closes it. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a * b / c)` | `⊢ P (a * (b / c))` |

**R29 · `rw [div_div_div_cancel_right₀ hs.ne']`** changes the **goal**: a common denominator cancels. The lemma needs
`s ≠ 0`; for `hs : 0 < s`, `hs.ne'` is that proof. Placeholders: `(a b s : ℝ) (hs : 0 < s)`.

| Before | After |
|---|---|
| `⊢ P (a / s / (b / s))` | `⊢ P (a / b)` |

### The theorem

**R30 · `rw [Finset.sum_fiberwise]`** changes the **goal**: every `i` belongs to exactly one group `k i = j`, so the
sum over the groups is the sum over all `i`. Placeholders: `{ι : Type} [Fintype ι] (k : ι → Fin n) (f : ι → ℝ)`.
If both sides of an equation then agree, `rw` closes it.

| Before | After |
|---|---|
| `⊢ P (∑ j, ∑ i with k i = j, f i)` | `⊢ P (∑ i, f i)` |

**R31 · `rw [← hS] at hZ`** changes the **context**: it rewrites `hZ` instead of the goal. Placeholders:
`(a b : ℝ) (hS : a = b)`.

| Before | After |
|---|---|
| `hZ : 0 < b ⊢ G` | `hZ : 0 < a ⊢ G` |

**R32 · `rw [thm c hc j]`** changes the **goal**: it rewrites with a theorem you already have. Give all its arguments,
in the order of its statement, hypotheses included. Placeholders:
`(f u : ℝ → ℕ → ℝ) (thm : ∀ c, 0 < c → ∀ j, f c j = u c j) (c : ℝ) (hc : 0 < c) (j : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (f c j)` | `⊢ P (u c j)` |

### Worked combinations (not the exercise's objects)

**W4: shares do not change when all weights are divided by the same `s > 0`.** R27 gives the second goal, and R29
closes it:

```lean-goal
⊢ f j / s / ∑ i, f i / s = f j / ∑ i, f i
⊢ f j / s / ((∑ i, f i) / s) = f j / ∑ i, f i
```

**W5: why the weights must be `≥ 0`.** With mixed signs the total can be 0 although the weights are not. Lean sets
`a / 0 = 0`, so the share of the weight 1 is 0:

```lean-goal
⊢ ![1, -1] 0 / ∑ i, ![1, -1] i = 0
```

After such a step `bel` is 0 everywhere and stays 0, while `alpha` still knows the weights and can have a positive
total later. `hπ`, `hT` and `hL` exclude this, and the theorem needs them.

`hZ` has another role: it gives the statement its meaning. It excludes readings that no trajectory can explain. Then
the posterior is `0 / 0`, which Lean calls 0 and which is not a probability. The equation would still hold, as
`0 = 0`, so the theorem is also provable without `hZ`: in milestone 5, split on whether the total at `t` is 0 instead
of using milestone 4. The skeleton uses `hZ`, which avoids that case split.

---

## Traps

- Replace the `sorry` of a spec theorem with `by …` on its own line; leave the `-- END SPEC` line alone. A `by` typed
  on the marker line becomes part of the comment.
- `induction t with` without `generalizing j`: `ih` is then about the one cell `j`, but the step sums over all
  previous cells. `simp only [alpha, ih, …]` reports `ih` as unused, and the sum of `alpha` values stays.
- R15 with the wrong lemma, or before R14, fails with `simp made no progress`. Look at the test: the variable of the
  INNER sum must stand alone on one side of the `=`.
- `simp only [Finset.sum_comm]` loops (`maximum recursion depth has been reached`): a swapped sum can be swapped
  again. Use `rw`, which swaps once.
- `have h0 : Fin.snoc x j 0 = x 0` fails with `Type mismatch`: entries of `Fin.snoc` may have different types, and Lean
  does not guess that they are all `Fin n`. Write `(Fin.snoc x j : Fin (t + 2) → Fin n) 0 = x 0`.
- R5 before R8 leaves terms such as `Fin.snoc x j x_1.castSucc.succ`: `Fin.snoc_castSucc` wants `castSucc` as the
  outermost step. Then `ring` fails.
- `ring` that prints `Try this: ring_nf` did not prove the goal as an identity. It then ran `ring_nf`, which rewrites
  both sides to a normal form, also inside a `∑`. Sometimes that closes the goal, and the message is no error: this
  happens after R18 without R19. R18, R19 and `ring` is the clean proof. Without R18 the factor stays in front of one
  `∑` only, and you get the error `unsolved goals`.
- In milestone 4, `simp [alpha, hz] at h` with `hz : ∑ k, … = 0` does not finish: `h` contains the single entries, not
  their total. Do R24 first.
- R27 before R26 fails with `Did not find an occurrence of the pattern`: in `∑ x, a x / s * c x` the division is not
  the last step.
- In milestone 5, `rw [hp]` gives no error, but it rewrites the numerator only; under `∑ k` the variable is bound. Use
  `simp only [bel, hp]`.
- `div_div_div_cancel_right` without `₀` is a lemma about groups. It does not match here, because 0 has no inverse
  in ℝ.
- Milestone 5 wants the total of `alpha`, and `hZ` is about the total of `joint`. Passing `hZ` as it is gives
  `Application type mismatch`. Do R31 first.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| condition under `∑` → `if` | `rw [Finset.sum_filter]` | R1 |
| re-index a sum | `rw [← e.sum_comp]` | R2 |
| functions on `Fin 1` ≃ values | `(Equiv.funUnique (Fin 1) (Fin n)).symm` | R3 |
| `0` as a `castSucc` | `rw [← Fin.castSucc_zero]` | R4 |
| entries of `Fin.snoc x a` | `simp only [Fin.snoc_castSucc, Fin.snoc_last]` | R5 |
| unfold definitions | `simp only [names]` | R6 |
| split off the last factor | `rw [Fin.prod_univ_castSucc]` | R7 |
| `k.castSucc.succ → k.succ.castSucc` | `simp only [Fin.succ_castSucc, Fin.succ_last]` | R8 |
| the number behind an index | `simp only [Fin.val_castSucc, Fin.val_last]` | R9 |
| reorder a product | `ring` | R10 |
| pairs (last, prefix) ≃ longer functions | `Fin.snocEquiv fun _ => Fin n` | R11 |
| sum over pairs → double sum | `rw [Fintype.sum_prod_type]` | R12 |
| induction for every `j` | `induction t generalizing j with` | R13 |
| `∑ j, ∑ i → ∑ i, ∑ j` | `rw [Finset.sum_comm]` | R14 |
| `∑ i, if i = a then f i else 0 → f a` | `simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]` | R15 |
| the same with the test `a = i` | `simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]` | R15 |
| rewrite under `∑` | `simp only [h]` | R16 |
| `(∑ i, if … ) * c`: `c` goes inside | `simp only [Finset.sum_mul, ite_mul, zero_mul]` | R17 |
| `c * ∑ i, f i → ∑ i, c * f i` | `rw [Finset.mul_sum]` | R18 |
| equal sums from equal terms | `apply Finset.sum_congr rfl`, `intro i _` | R19 |
| `0 ≤ x * y`, `0 ≤ ∑ i, f i` | `mul_nonneg hx hy`, `Finset.sum_nonneg fun i _ => hf i` | R20, R21 |
| assume the opposite | `by_contra hn` | R22 |
| `s = 0` from `¬ 0 < s` | `le_antisymm (not_lt.1 hn) hs` | R23 |
| sum is 0 → every term is 0 | `rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => hf i] at hz` | R24 |
| a false hypothesis | `simp [names, hz] at h` | R25 |
| `a / s * c → a * c / s` | `simp only [div_mul_eq_mul_div]` | R26 |
| `∑ i, f i / s → (∑ i, f i) / s` | `rw [← Finset.sum_div]` | R27 |
| `a * b / c → a * (b / c)` | `rw [mul_div_assoc]` | R28 |
| `(a / s) / (b / s) → a / b` | `rw [div_div_div_cancel_right₀ hs.ne']` | R29 |
| add up all groups | `rw [Finset.sum_fiberwise]` | R30 |
| rewrite a hypothesis | `rw [← hS] at hZ` | R31 |
| use a theorem with a hypothesis | `rw [thm c hc j]` | R32 |
| see the state | infoview | |
