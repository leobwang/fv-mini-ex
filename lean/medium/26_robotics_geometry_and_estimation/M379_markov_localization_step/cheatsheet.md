# M379 · One step of Markov localization is the exact Bayes posterior: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** Mathlib's finite sums `∑ i, f i` over `Fin n`,
and moving a factor, a denominator or a second `∑` in and out of them.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- `G` is a whole goal that the step leaves alone (`G : Prop`).
- `f`, `k`, `u : Fin n → ℝ` are `n` real numbers. `K : Fin m → Fin n → ℝ` is a table with `m` rows and `n`
  columns.

## Reading the goals

| You see | It means |
|---|---|
| `Fin n → ℝ` | one real number per cell; the cells are numbered `0, …, n - 1` |
| `T i j` | probability of ending in `j` when starting in `i`; row `i` is the start |
| `∑ i, f i` | the sum over all `i : Fin n` |
| `∑ x, ∑ i, b i * T i x` | the outer sum runs over `x`, the inner one over `i` |
| `∑ i, f i / s` | the sum of the fractions: `∑` reaches over `*` and `/` |
| `(∑ i, f i) / s` | the sum divided by `s`; here the parentheses matter |
| `predict T b j` | the predicted belief, applied to cell `j` |
| `∑ i ∈ s, f i` | (in lemma statements) the sum over a finite set `s`; `∑ i, f i` is the case `s = Finset.univ` |
| `a✝ : i ∈ Finset.univ` | "`i` is one of the indices": always true, not needed |

---

## Part 1 · `predict_isBelief`

Statement: if `b` is a belief and every row of `T` sums to 1, then $b'_j = \sum_i b_i T_{ij}$ is a belief. The
total is $\sum_j \sum_i b_i T_{ij} = \sum_i b_i \sum_j T_{ij} = \sum_i b_i = 1$.

### Taking apart, splitting, unfolding

**R1 · `obtain ⟨h1, h2⟩ := h`** changes the **context**: a conjunction becomes its two parts. It also opens a
definition whose body is `A ∧ B`, such as `Bounded x := 0 ≤ x ∧ x ≤ 5`. Placeholders: `(x : ℝ) (G : Prop)`.

| Before | After |
|---|---|
| `h : Bounded x ⊢ G` | `h1 : 0 ≤ x, h2 : x ≤ 5 ⊢ G` |

**R2 · `refine ⟨?_, ?_⟩`** changes the **goal list**: one goal per part. It opens such a definition too.
Placeholders: `(x : ℝ)`, and `Bounded` as in R1.

| Before | After |
|---|---|
| `⊢ Bounded x` | `⊢ 0 ≤ x`, `⊢ x ≤ 5` |

**R3 · `intro i`** changes the **goal and the context**: it names the index of a `∀`. Placeholders:
`(Q : Fin n → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ (i : Fin n), Q i` | `i : Fin n ⊢ Q i` |

**R4 · `simp only [D]`** changes the **goal**: it replaces a defined name by its body and puts the argument in.
Only the names you list are unfolded. Placeholders: `(f : Fin n → ℝ) (j : Fin n)`, and `D` defined by
`D f := fun j => f j + 3`.

| Before | After |
|---|---|
| `⊢ P (D f j)` | `⊢ P (f j + 3)` |

### Sums of numbers `≥ 0`, and swapping a double sum

**R5 · `Finset.sum_nonneg fun i _ => …`** **closes** `0 ≤ ∑ i, f i`. The lemma is
`(∀ i ∈ s, 0 ≤ f i) → 0 ≤ ∑ i ∈ s, f i`. Its argument takes an index `i` and a proof that `i` is in the index
set, which `_` ignores. Placeholders: `(f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i)`. With
`exact Finset.sum_nonneg fun i _ => hf i` it closes

```lean-goal
⊢ 0 ≤ ∑ i, f i
```

**R6 · `mul_nonneg hx hy`** **closes** `0 ≤ x * y`. The lemma is `0 ≤ a → 0 ≤ b → 0 ≤ a * b`. Placeholders:
`(x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)`. With `exact` it closes

```lean-goal
⊢ 0 ≤ x * y
```

**R7 · `rw [Finset.sum_comm]`** changes the **goal**: the two sums of a double sum change places. If both sides
of an equation then agree, `rw` closes it. Placeholders: `(K : Fin m → Fin n → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ j, ∑ i, K i j)` | `⊢ P (∑ y, ∑ x, K y x)` |

**R8 · `simp only [← Finset.mul_sum]`** changes the **goal**: a factor that does not depend on the summation
index leaves the sum. The lemma is `b * ∑ i ∈ s, f i = ∑ i ∈ s, b * f i`, and `←` uses it right to left.
`simp only` works under an outer `∑`; `rw` does not. Placeholders:
`(c : Fin m → ℝ) (K : Fin m → Fin n → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, ∑ j, c i * K i j)` | `⊢ P (∑ i, c i * ∑ j, K i j)` |

**R9 · `simp only [hK, mul_one]`** changes the **goal**: it uses `hK` for every `i`, then `a * 1 = a`. Lean may
rename a summation index (`i` to `x`); the sum is the same.
Placeholders: `(c : Fin m → ℝ) (K : Fin m → Fin n → ℝ) (hK : ∀ i, ∑ j, K i j = 1)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, c i * ∑ j, K i j)` | `⊢ P (∑ x, c x)` |

### Worked combination (not the exercise's objects)

**W1: a table whose `m` rows each sum to 1 has total `m`.** R7, then `simp only [hK]` as in R9; `simp` closes
the last goal (`↑m` is the natural number `m` as a real):

```lean-goal
⊢ ∑ j, ∑ i, K i j = ↑m
⊢ ∑ y, ∑ x, K y x = ↑m
⊢ ∑ x, 1 = ↑m
```

---

## Part 2 · `update_isBelief`

Statement: multiplying the predicted belief by the likelihood `L` and dividing by the total
$Z = \sum_k L_k b'_k$ gives a belief, if $Z > 0$. The new total is $\sum_j L_j b'_j / Z = Z / Z = 1$. R2, R3,
R4 and R6 return.

Here `L` is given. In a real localizer it comes from a sensor model: for a lidar, cast the beam from cell `j`
against the map and score how well the measured range fits the computed one.

**R10 · `obtain ⟨h1, _⟩ := thm x hx`** changes the **context**: it applies a theorem you already have to its
arguments and keeps the first part of the result. Placeholders:
`(A B : ℝ → Prop) (thm : ∀ x, 0 ≤ x → A x ∧ B x) (x : ℝ) (hx : 0 ≤ x)`.

| Before | After |
|---|---|
| `⊢ G` | `h1 : A x ⊢ G` |

**R11 · `div_nonneg hx hs.le`** **closes** `0 ≤ x / s`. The lemma is `0 ≤ a → 0 ≤ b → 0 ≤ a / b`. For
`hs : 0 < s`, `hs.le` is the proof of `0 ≤ s`. Placeholders: `(x s : ℝ) (hx : 0 ≤ x) (hs : 0 < s)`. With
`exact` it closes

```lean-goal
⊢ 0 ≤ x / s
```

**R12 · `rw [← Finset.sum_div]`** changes the **goal**: a sum of fractions with the same denominator becomes one
fraction. The lemma is `(∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a`, used right to left. Placeholders:
`(f : Fin n → ℝ) (s : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i / s)` | `⊢ P ((∑ i, f i) / s)` |

**R13 · `div_self hs.ne'`** **closes** `s / s = 1`. The lemma is `a ≠ 0 → a / a = 1`. For `hs : 0 < s`,
`hs.ne'` is the proof of `s ≠ 0`. Placeholders: `(s : ℝ) (hs : 0 < s)`. With `exact` it closes

```lean-goal
⊢ s / s = 1
```

### Worked combinations (not the exercise's objects)

**W2: shares of a known total add up to 1.** With `hf : ∑ i, f i = s` and `hs : 0 < s`: R12, `rw [hf]`, and R13
closes the last goal:

```lean-goal
⊢ ∑ i, f i / s = 1
⊢ (∑ i, f i) / s = 1
⊢ s / s = 1
```

**W5: why the total must be positive.** Lean sets `a / 0 = 0`. If every entry is 0, so is the total, and the
shares add up to `0`, not `1`. With `hf : ∀ i, f i = 0`, `simp [hf]` closes

```lean-goal
⊢ ∑ i, f i / ∑ k, f k = 0
```

For the robot: if every cell it can be in gives the reading likelihood 0, `update` returns the zero vector,
which is not a belief. `hZ` excludes this.

---

## Part 3 · `update_predict_eq_posterior`

Statement: `update` after `predict` equals Bayes' rule on the joint weights $b_i T_{ij} L_j$. First show
$L_k b'_k = \sum_i b_i T_{ik} L_k$ for every cell $k$ (`h`). It turns the numerator into the numerator of
`posterior`, and the denominator into the same double sum in the other order. The equation needs no hypothesis:
if the total is 0, both sides are `_ / 0 = 0`. Calling them P(end in `j` | the reading) needs a positive
total, as in Part 2. R3, R4 and R7 return.

**R14 · `rw [Finset.mul_sum]`** changes the **goal**: a factor goes into the sum. This is R8's lemma, left to
right. Placeholders: `(c : ℝ) (f : Fin n → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (c * ∑ i, f i)` | `⊢ P (∑ i, c * f i)` |

**R15 · `apply Finset.sum_congr rfl`** changes the **goal**: two sums over the same indices are equal if their
terms are. Continue with `intro i _`, where `_` is the proof that `i` is an index. Placeholders:
`(f k : Fin n → ℝ)`.

| Before | After `apply Finset.sum_congr rfl` | After `intro i _` |
|---|---|---|
| `⊢ ∑ i, f i = ∑ i, k i` | `⊢ ∀ x ∈ Finset.univ, f x = k x` | `i : Fin n ⊢ f i = k i` |

**R16 · `ring`** **closes** an equation that holds in every commutative ring, such as a product in another
order. Placeholders: `(x y z : ℝ)`. It closes

```lean-goal
⊢ x * (y * z) = z * x * y
```

**R17 · `simp only [h]`** changes the **goal**: with `h : ∀ k, f k = u k` it rewrites every `f _`, also under
`∑ k`, where `k` is a bound variable. Placeholders: `(f u : Fin n → ℝ) (j : Fin n)`.

| Before | After |
|---|---|
| `⊢ P (f j / ∑ k, f k)` | `⊢ P (u j / ∑ x, u x)` |

### Worked combinations (not the exercise's objects)

**W3: a fact about one column `k` of a table.** R14, R15, and R16 closes the last goal:

```lean-goal
⊢ c * ∑ i, K i k = ∑ i, K i k * c
⊢ ∑ i, c * K i k = ∑ i, K i k * c
⊢ c * K i k = K i k * c
```

**W4: use that fact for every `k`.** With `h : ∀ k, c * ∑ i, K i k = ∑ i, K i k * c`: R17, then R7, after
which `rw` closes the goal by itself:

```lean-goal
⊢ ∑ k, c * ∑ i, K i k = ∑ i, ∑ k, K i k * c
⊢ ∑ x, ∑ i, K i x * c = ∑ i, ∑ k, K i k * c
```

---

## Traps

- Replace `sorry` with `by …` on its own line; leave the `-- END SPEC` line alone. A `by` typed on the marker
  line becomes part of the comment.
- R8 before R7 fails with `simp made no progress`: in `∑ x, ∑ i, b i * T i x` the factor `b i` depends on the
  inner index `i`. Swap first.
- `rw [← Finset.mul_sum]` under an outer `∑` fails with `Did not find an occurrence of the pattern`. `rw` cannot
  rewrite a term that contains a bound variable. Use `simp only`.
- `simp only [Finset.sum_comm]` loops (`maximum recursion depth has been reached`): a swapped sum can be swapped
  again. Use `rw`, which swaps once.
- `rw [h]` in Part 3 gives no error, but it rewrites only the numerator: it fixes `k` as `j`, and `∑ k` stays as
  it was. Use `simp only [h]`.
- In Part 3, unfold `predict` inside the proof of `h` only. If you unfold it in the main goal too, `h` no longer
  matches and `simp only [h]` makes no progress.
- `ring` does not do R14 and R15 for you: it does not bring both sides to the same sum, and it does not
  swap the double sum at the end.
- `div_self hZ` and `div_self hZ.ne` are type mismatches: the lemma wants `Z ≠ 0`, `hZ` says `0 < Z`, and
  `hZ.ne` says `0 ≠ Z`. Write `hZ.ne'`.
- `div_self` before R12 fails: the goal is still a sum of fractions, `∑ x, _ / Z`, not `Z / Z`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| open a hypothesis `A ∧ B` | `obtain ⟨h1, h2⟩ := h` | R1 |
| prove `A ∧ B` | `refine ⟨?_, ?_⟩` | R2 |
| prove `∀ i, …` | `intro i` | R3 |
| unfold definitions | `simp only [names]` | R4 |
| `0 ≤ ∑ i, f i` | `Finset.sum_nonneg fun i _ => hf i` | R5 |
| `0 ≤ x * y` | `mul_nonneg hx hy` | R6 |
| `∑ j, ∑ i → ∑ i, ∑ j` | `rw [Finset.sum_comm]` | R7 |
| `∑ j, c * f j → c * ∑ j, f j` | `simp only [← Finset.mul_sum]` | R8 |
| use `∀ i, ∑ j, K i j = 1` | `simp only [hK, mul_one]` | R9 |
| one part of a proved theorem | `obtain ⟨h1, _⟩ := thm x hx` | R10 |
| `0 ≤ x / s` | `div_nonneg hx hs.le` | R11 |
| `∑ i, f i / s → (∑ i, f i) / s` | `rw [← Finset.sum_div]` | R12 |
| `s / s = 1` | `div_self hs.ne'` | R13 |
| `c * ∑ i, f i → ∑ i, c * f i` | `rw [Finset.mul_sum]` | R14 |
| equal sums from equal terms | `apply Finset.sum_congr rfl`, `intro i _` | R15 |
| reorder a product | `ring` | R16 |
| rewrite under `∑` | `simp only [h]` | R17 |
| see the state | infoview | |
