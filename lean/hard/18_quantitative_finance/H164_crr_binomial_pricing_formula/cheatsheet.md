# H164 · The Cox-Ross-Rubinstein formula: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033);
[E155](../../../easy/E155_risk_neutral_probability/problem.lean): the binomial conventions (`u`, `d`, `r`)
and the risk-neutral `q r u d = (1 + r - d) / (u - d)`;
[M282](../../../medium/18_quantitative_finance/M282_binomial_replication/problem.lean): the one-step price
`(q * V up + (1 - q) * V down) / (1 + r)` of a claim, which `euroV` applies once per period.

**New here:** induction on the number of periods for every stock price, sums over `Finset.range`
(splitting off the first or last term, rewriting inside a sum, comparing two sums term by term), binomial
coefficients `m.choose j` and Pascal's rule, and natural-number subtraction in exponents. The finance:

- **Multi-period binomial tree**: in each period the stock price is multiplied by `u` (up) or `d`
  (down). The tree *recombines*: up-down and down-up give the same price `u * d * s`, so after `m`
  periods only `m + 1` prices are possible, `u ^ j * d ^ (m - j) * s` for `j = 0, …, m` ups.
- **European claim**: a contract that pays `g S` at a fixed expiry date, where `S` is the stock price
  then; it cannot be exercised early. A call with strike `K` is `g S = max (S - K) 0`.
- **Backward induction**: the claim's value is known at expiry (`g`); one period earlier it is the
  one-step risk-neutral price of the two values that follow (M282). `euroV r u d g m s` repeats this
  `m` times, from expiry back to today, starting from stock price `s`.
- **Cox-Ross-Rubinstein (CRR) formula** (1979): the same value in closed form. It is the expected payoff
  under the risk-neutral probability, discounted by `(1 + r) ^ m`: the number of ups `j` has the binomial
  distribution, weight `(m choose j) q ^ j (1 - q) ^ (m - j)`, and pays `g (u ^ j * d ^ (m - j) * s)`.
- **`m.choose j`** ("m choose j"): the number of up/down paths of length `m` with exactly `j` ups.
  Pascal's rule `(m + 1).choose (j + 1) = m.choose j + m.choose (j + 1)` counts the paths of length
  `m + 1` by their first move. It is `0` when `j > m`.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`, or `P : ℕ → Prop` for natural numbers). The step
  changes only the part inside `P (…)`, wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `F G H : ℕ → ℝ` are any sequences of reals (the terms of a
  sum); `(n m k : ℕ)` are any natural numbers.
- The guide's own object is `grow a f n x`: double `x` at each of `n` steps, apply `f`, and divide by
  `1 + a` once per step. It is a recursion on `n` like `euroV`, but without the up/down branching, so it
  is not the exercise's object.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `euroV r u d g m s` | the claim's value with `m` periods left and the stock at `s` |
| `q r u d` | the risk-neutral up probability `(1 + r - d) / (u - d)` (any real number here) |
| `∑ j ∈ Finset.range (m + 1), e j` | `e 0 + e 1 + … + e m`: the sum over `j < m + 1`, that is `j ≤ m` |
| `∑ x ∈ …`, `∑ k ∈ …` | the same kind of sum: Lean renames the index after a rewrite; the name does not matter |
| `m.choose j` | the binomial coefficient "m choose j", a natural number |
| `↑(m.choose j)` | that natural number cast to a real (`(m.choose j : ℝ)` in source) |
| `m - j`, `m + 1 - (j + 1)` | natural-number subtraction: `0` when `j > m`. `m + 1 - (j + 1)` is `m - j` (R1) |
| `p ^ 0`, `(1 - p) ^ (m - 0)`, `m.choose 0` | edge terms after splitting off `j = 0`; `simp` turns them into `1`, `(1 - p) ^ m`, `1` (R18) |
| `case zero`, `case succ` | the two goals of `induction m` (R20) |
| `ih : ∀ (s : ℝ), euroV r u d g m s = …` | the induction hypothesis, for every stock price `s` (because of `generalizing s`) |
| `hj : j ∈ Finset.range (m + 1)` | the index of a sum lies in the range; R24 turns it into `j < m + 1` |
| `(fun j => e) j` | `e` with the argument put in for `j`; `rw` does this itself (R25) |

---

## Part 1 · `node_shift` (milestone 1)

Statement: for `j ≤ m`, an up move from the level-`m` node with `j` ups lands on the level-`m + 1` node
with `j + 1` ups, and a down move lands on the level-`m + 1` node with `j` ups:
`u ^ j * d ^ (m - j) * (u * s) = u ^ (j + 1) * d ^ (m + 1 - (j + 1)) * s` and
`u ^ j * d ^ (m - j) * (d * s) = u ^ j * d ^ (m + 1 - j) * s`. The work is in the exponents: they are
natural numbers, and `ring` treats `m - j` as a block it cannot open.

**R1 · `Nat.add_sub_add_right`** changes the **goal**: `n + k - (m + k) = n - m`, true for all natural
numbers. Placeholders: `(n m k : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (n + k - (m + k))` | `⊢ P (n - m)` |

**R2 · `Nat.sub_add_comm`** changes the **goal**: `Nat.sub_add_comm : k ≤ n → n + m - k = n - k + m`.
It needs `k ≤ n`: at `n = 0`, `m = 1`, `k = 1` the left side is `0`, the right side `1`. Write
`rw [Nat.sub_add_comm hk]`. Placeholders: `(n m k : ℕ) (hk : k ≤ n)`.

| Before | After |
|---|---|
| `hk : k ≤ n ⊢ P (n + m - k)` | `hk : k ≤ n ⊢ P (n - k + m)` |

**R3 · `ring`** **closes** an identity of commutative rings in which exponents are symbolic: it knows
`a ^ (n + 1) = a ^ n * a`. An exponent such as `n - k` is one block to it, so first make the exponents
on both sides match (R1, R2, R7). Placeholders: `(a b : ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ a ^ n * (a * b) = a ^ (n + 1) * b` | no goal |

---

## Part 2 · `coeff_pascal` (milestone 2)

Statement: the weight of the node with `j + 1` ups at level `m + 1` is `p` times the weight of `j` ups at
level `m` plus `1 - p` times the weight of `j + 1` ups at level `m`:
`C(m+1, j+1) p^(j+1) (1-p)^(m+1-(j+1)) = p · C(m, j) p^j (1-p)^(m-j) + (1-p) · C(m, j+1) p^(j+1) (1-p)^(m-(j+1))`.
It holds for every `j`, also past the top of the tree, where `m.choose (j + 1) = 0`.

**R4 · `Nat.choose_succ_succ'`** changes the **goal**: Pascal's rule
`(n + 1).choose (k + 1) = n.choose k + n.choose (k + 1)`. Placeholders: `(n k : ℕ)`.

| Before | After |
|---|---|
| `⊢ P ((n + 1).choose (k + 1))` | `⊢ P (n.choose k + n.choose (k + 1))` |

**R5 · `Nat.cast_add`** changes the **goal**: `↑(a + b) = ↑a + ↑b` for the cast `ℕ → ℝ`. After R4 the
sum sits inside a cast; this moves it out, so `ring` sees two terms. Placeholders: `(a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ P ↑(a + b)` | `⊢ P (↑a + ↑b)` |

**R6 · `rcases Nat.lt_or_ge a b with h | h`** changes the **goal list**: `Nat.lt_or_ge a b : a < b ∨ a ≥ b`;
the goal is proved once with `h : a < b` and once with `h : a ≥ b`. Placeholders: `(a b : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : a < b ⊢ G`, `h : a ≥ b ⊢ G` |

**R7 · `rw [show x = y by omega]`** changes the **goal**: proves a fact about natural numbers on the spot
and rewrites with it. `omega` proves linear facts about `ℕ` and `ℤ` from the hypotheses, and knows how
`-` on `ℕ` behaves; here it needs `hk : k < n`. Placeholders: `(n k : ℕ) (hk : k < n)`.

| Before | After |
|---|---|
| `hk : k < n ⊢ P (n - k)` | `hk : k < n ⊢ P (n - (k + 1) + 1)` |

**R8 · `Nat.choose_eq_zero_of_lt`** changes the **goal**: `Nat.choose_eq_zero_of_lt : n < k → n.choose k = 0`.
In Part 2's second case the `<` fact is `(by omega : m < j + 1)`. Placeholders: `(n k : ℕ) (hk : n < k)`.

| Before | After |
|---|---|
| `hk : n < k ⊢ P (n.choose k)` | `hk : n < k ⊢ P 0` |

**R9 · `Nat.cast_zero`** changes the **goal**: `((0 : ℕ) : ℝ) = 0`, printed `↑0`.

| Before | After |
|---|---|
| `⊢ P ↑0` | `⊢ P 0` |

**W1: a coefficient that vanishes past the top.** The guide proves
`(n.choose (k + 2) : ℝ) * a ^ (n - k) = (n.choose (k + 2) : ℝ) * a ^ 2 * a ^ (n - (k + 2))` the way Part 2
goes: R6 on `k + 1` and `n`; if `k + 1 < n`, R7 with `n - k = n - (k + 2) + 2`, then R3; otherwise R8 and
R9, then R3. After R6 both goals are still

```lean-goal
⊢ ↑(n.choose (k + 2)) * a ^ (n - k) = ↑(n.choose (k + 2)) * a ^ 2 * a ^ (n - (k + 2))
```

with `h : k + 1 < n` in the first and `h : k + 1 ≥ n` in the second.

---

## Part 3 · `pascal_step` (milestone 3)

Statement: for any `p : ℝ` and any `F : ℕ → ℝ`,
`p · Σ_{j≤m} w_m(j) F(j+1) + (1-p) · Σ_{j≤m} w_m(j) F(j) = Σ_{j≤m+1} w_{m+1}(j) F(j)`, where
`w_m(j) = C(m, j) p^j (1-p)^(m-j)`. In the exercise `p = q r u d` and `F j` is the payoff at the node with
`j` ups after `m + 1` periods: one period of backward induction, done on the weights. The proof is the
"shift and merge" of the binomial theorem: split off `j = 0` on the right, apply Part 2 to every other
term, and match what is left, sum by sum, after splitting off the edge terms.

### Splitting off a term

**R10 · `Finset.sum_range_succ'`** changes the **goal**: it splits off the FIRST term and shifts the
index: `∑ i ∈ range (n + 1), F i = ∑ i ∈ range n, F (i + 1) + F 0`. Placeholders: `(F : ℕ → ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i ∈ Finset.range (n + 1), F i)` | `⊢ P (∑ k ∈ Finset.range n, F (k + 1) + F 0)` |

**R11 · `Finset.sum_range_succ`** changes the **goal**: it splits off the LAST term:
`∑ i ∈ range (n + 1), F i = ∑ i ∈ range n, F i + F n`. Placeholders: `(F : ℕ → ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i ∈ Finset.range (n + 1), F i)` | `⊢ P (∑ x ∈ Finset.range n, F x + F n)` |

**R12 · `rw [l _ n]`: which sum gets rewritten** changes the **goal**: `rw` rewrites the FIRST sum,
reading left to right, that fits the lemma's left side (and every identical copy). An explicit size
argument narrows the fit: `Finset.sum_range_succ' _ (n + 1)` only fits a sum over `range (n + 1 + 1)`, so
it skips the sum over `range (n + 1)` in front of it. With `_ n` and several sums over `range (n + 1)`,
each `rw` takes the first one that is left. Placeholders: `(F G : ℕ → ℝ) (n : ℕ) (P : ℝ → ℝ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (∑ i ∈ Finset.range (n + 1), F i) (∑ i ∈ Finset.range (n + 1 + 1), G i)` | `⊢ P (∑ i ∈ Finset.range (n + 1), F i) (∑ k ∈ Finset.range (n + 1), G (k + 1) + G 0)` |

**W2: shift one sum down, the other up.** To prove
`∑ j ∈ range (n + 1), F (j + 1) + F 0 = ∑ j ∈ range (n + 1), F j + F (n + 1)`, the guide writes
`rw [Finset.sum_range_succ _ n, Finset.sum_range_succ' _ n]`: the first rewrite takes the left sum (the
first one), the second takes the right sum (the only one left over `range (n + 1)`). Then R19:

```lean-goal
⊢ ∑ x ∈ Finset.range n, F (x + 1) + F (n + 1) + F 0 = ∑ k ∈ Finset.range n, F (k + 1) + F 0 + F (n + 1)
```

### Working inside sums

**R13 · `simp only [h]`** changes the **goal**: it rewrites inside a sum, at every value of the index.
`rw [h]` cannot: there the index is a bound variable, and `rw` cannot rewrite a term that mentions it. In
Part 3, `simp only [coeff_pascal]` applies milestone 2 to every term. Placeholders:
`(F G H : ℕ → ℝ) (n : ℕ) (hF : ∀ j, F j = G j + H j)`.

| Before | After |
|---|---|
| `⊢ P (∑ j ∈ Finset.range n, F j)` | `⊢ P (∑ x ∈ Finset.range n, (G x + H x))` |

**R14 · `add_mul`, `Finset.sum_add_distrib`** change the **goal**: `(a + b) * c = a * c + b * c` inside the
sum, then `∑ (f + g) = ∑ f + ∑ g`. Placeholders: `(F G H : ℕ → ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (∑ j ∈ Finset.range n, (F j + G j) * H j)` | `⊢ P (∑ x ∈ Finset.range n, F x * H x + ∑ x ∈ Finset.range n, G x * H x)` |

**R15 · `mul_add`, `Finset.mul_sum`** change the **goal**: `a * (b + c) = a * b + a * c`, then
`Finset.mul_sum : a * ∑ i ∈ s, F i = ∑ i ∈ s, a * F i` moves a factor into a sum. Placeholders:
`(F : ℕ → ℝ) (a b : ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (a * (∑ i ∈ Finset.range n, F i + b))` | `⊢ P (∑ i ∈ Finset.range n, a * F i + a * b)` |

**R16 · `simp only [mul_assoc]`** changes the **goal**: every product is bracketed to the right, inside
sums too. Two sums whose terms differ only in their brackets become the same expression, so R19 closes the
goal in its first, strict pass. In this exercise `ring`'s fallback would also manage without it (see
R19), so R16 makes the last step clean rather than possible. Placeholders: `(F G : ℕ → ℝ) (a : ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i ∈ Finset.range n, a * F i * G i)` | `⊢ P (∑ x ∈ Finset.range n, a * (F x * G x))` |

### The edge terms

**R17 · `Nat.choose_succ_self`** changes the **goal**: `n.choose (n + 1) = 0`. It removes the top term that
R11 splits off the second right-hand sum. It is a default `simp` lemma, so R18 would remove that term too;
naming it in step 5 shows where the term goes. Placeholders: `(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (n.choose (n + 1))` | `⊢ P 0` |

**R18 · `simp`** changes the **goal**: it evaluates the edge terms (`Nat.choose_self`,
`Nat.choose_zero_right`, `Nat.sub_self`, `Nat.sub_zero`, `pow_zero`, the casts of `0` and `1`) and then
removes `0 * x`, `1 * x`, `x + 0`. Placeholders: `(n : ℕ) (x y : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (↑(n.choose n) * x ^ (n - n) * x + ↑0 * x + ↑(n.choose 0) * x ^ 0 * y ^ (n - 0))` | `⊢ P (x + y ^ n)` |

**R19 · `ring`** **closes** the goal when it is a ring identity in which every `∑ …` is treated as one
unknown. Its first, strict pass (`ring1`) counts two sums as the same unknown only when they are written
the same way (up to the name of the index): that is what R15 and R16 prepare. If that pass fails, `ring`
falls back to `ring_nf`, which also normalizes inside the sums and may still close the goal. Placeholders:
`(F : ℕ → ℝ) (a b : ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ a * b + ∑ i ∈ Finset.range n, F i = ∑ i ∈ Finset.range n, F i + b * a` | no goal |

---

## Part 4 · `crr_formula`

Statement: for all `m` and `s`,
`euroV r u d g m s = (∑ j ∈ range (m + 1), C(m, j) q^j (1-q)^(m-j) g(u^j d^(m-j) s)) / (1 + r)^m` with
`q = q r u d`. Induct on `m` for every `s`. One period back, `ih` at `u * s` and at `d * s` gives two
sums of level `m`; Part 1 renames their nodes as level-`m + 1` nodes, Part 3 merges them, and the two
discount factors combine.

### Induction on the number of periods

**R20 · `induction n generalizing x with | zero => … | succ n ih => …`** changes the **goal list** and the
**context**: one goal for `0`, one for `n + 1` with `ih`. `generalizing x` makes `ih` hold for every `x`,
which the step needs, since it uses `ih` at `u * s` and `d * s`, not at `s`. Arms `?_` leave both goals
open, so the infoview shows them; in the exercise the `zero` arm can be `simp [euroV]` right away.
Placeholders: `(A : ℕ → ℝ → Prop) (n : ℕ) (x : ℝ)`.

| Before | After |
|---|---|
| `⊢ A n x` | `⊢ A 0 x`, `ih : ∀ (x : ℝ), A n x ⊢ A (n + 1) x` |

**R21 · `rw [d]`** changes the **goal**: for a `def` by recursion on `ℕ`, `d (n + 1) x` becomes its
right-hand side (one step). In the exercise, `rw [euroV]` unfolds `euroV r u d g (m + 1) s`.
Placeholders: `(a : ℝ) (f : ℝ → ℝ) (n : ℕ) (x : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (grow a f (n + 1) x)` | `⊢ P (grow a f n (2 * x) / (1 + a))` |

**R22 · `rw [ih, ih]`** changes the **goal**: with `ih : ∀ x, A x = B x`, each `rw [ih]` finds the first
`A _`, fixes `x` to what it sees, and rewrites it. Two different arguments need two rewrites.
Placeholders: `(A B : ℝ → ℝ) (x y : ℝ) (P : ℝ → ℝ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (A x) (A y)` | `⊢ P (B x) (B y)` |

**W4: a closed form by induction.** The guide proves `grow a f n x = f (2 ^ n * x) / (1 + a) ^ n`: R20 with
`simp [grow]` for `zero`; in `succ`, `rw [grow, ih]` (R21, then R22 with a single `ih`, since there is only
one point to move) gives the first line below; `rw [show (2 : ℝ) ^ n * (2 * x) =
2 ^ (n + 1) * x by ring]` renames the point (as Part 1 does), giving the second; then R26 and R27 close it.

```lean-goal
⊢ f (2 ^ n * (2 * x)) / (1 + a) ^ n / (1 + a) = f (2 ^ (n + 1) * x) / (1 + a) ^ (n + 1)
⊢ f (2 ^ (n + 1) * x) / (1 + a) ^ n / (1 + a) = f (2 ^ (n + 1) * x) / (1 + a) ^ (n + 1)
```

### Comparing two sums term by term

**R23 · `apply Finset.sum_congr rfl`** changes the **goal**: two sums over the same range are equal if
their terms are, at every index in the range: the goal becomes `∀ x ∈ range n, F x = G x`. Follow it with
`intro j hj`. Placeholders: `(F G : ℕ → ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ ∑ j ∈ Finset.range n, F j = ∑ j ∈ Finset.range n, G j` | `⊢ ∀ x ∈ Finset.range n, F x = G x` |

**R24 · `rw [Finset.mem_range] at hj`** changes the **context**: `Finset.mem_range : j ∈ range n ↔ j < n`.
After it, `omega` can use `hj` (to give milestone 1 its `j ≤ m`). Placeholders: `(j n : ℕ)`.

| Before | After |
|---|---|
| `hj : j ∈ Finset.range n ⊢ j < n` | `hj : j < n ⊢ j < n` |

**W3: terms that agree only on the range.** `∑ j ∈ range (n + 1), F (n - j + 1) = ∑ j ∈ range (n + 1),
F (n + 1 - j)` is true because `j ≤ n` for every index in the range (for `j = n + 1` the two terms differ).
The guide uses R23, `intro j hj`, R24 and R2 with `(by omega : j ≤ n)`. After R24:

```lean-goal
⊢ F (n - j + 1) = F (n + 1 - j)
```

### Merging and discounting

**R25 · `rw [← thm a (fun j => …)]`** changes the **goal**: it rewrites with an instance of a theorem
whose argument is a function. Lean puts the `fun` in and simplifies `(fun j => e) j` to `e`, so the
pattern it looks for is the written-out sum. Read right to left, it replaces that sum by the theorem's
left side. In the exercise, the instance is milestone 3 with `p := q r u d` and
`F := fun j => g (u ^ j * d ^ (m + 1 - j) * s)`. Placeholders:
`(hT : ∀ G : ℕ → ℝ, G 0 + G 1 = ∑ j ∈ Finset.range 2, G j) (F : ℕ → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ j ∈ Finset.range 2, F (2 * j))` | `⊢ P (F (2 * 0) + F (2 * 1))` |

**R26 · `pow_succ`** changes the **goal**: `a ^ (n + 1) = a ^ n * a`. Write `rw [pow_succ (1 + a)]` to pick
the base when several powers fit. Placeholders: `(a : ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (a ^ (n + 1))` | `⊢ P (a ^ n * a)` |

**R27 · `div_div`** changes the **goal**: `div_div : a / b / c = a / (b * c)`; right to left, `rw [← div_div]`
splits a division by a product into two divisions. Placeholders: `(x D c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (x / (D * c))` | `⊢ P (x / D / c)` |

**R28 · `ring` after R26 and R27** **closes** the discount step: once both sides divide by `(1 + r) ^ m`
and then by `(1 + r)`, `ring` matches them. Before R26 and R27 it fails: it expands `(1 + c) ^ (n + 1)`
as a polynomial in `c` and can no longer see `(1 + c) ^ n` in it. Placeholders: `(b c y z : ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ (b * (y / (1 + c) ^ n) + (1 - b) * (z / (1 + c) ^ n)) / (1 + c) = (b * y + (1 - b) * z) / (1 + c) ^ n / (1 + c)` | no goal |

---

## Traps

- `ring` cannot open a natural-number difference: `d ^ (m - j) * d = d ^ (m + 1 - j)` is not a ring
  identity, and it is false at `j = m + 1`. Rewrite the exponents first (R1, R2, R7) and keep the
  hypothesis `j ≤ m` (or `j < m`) that makes the rewrite true.
- `rw [h]` cannot rewrite inside `∑ j ∈ …, …` when the rewrite mentions `j`: use `simp only [h]` (R13), or
  `Finset.sum_congr rfl` (R23) when the rewrite needs `j ∈ range (m + 1)`.
- Each `rw [Finset.sum_range_succ _ m]` hits the first sum over `range (m + 1)` that is left (R12). In
  Part 3 the order of the four rewrites decides which sum loses its top term and which its bottom term;
  the SKELETON gives the order.
- `rw [Finset.sum_range_succ']` without arguments would hit the left side's first sum; `_ (m + 1)` makes it
  hit the right side, the only sum over `range (m + 1 + 1)`.
- `simp only [coeff_pascal]` works because the term after R10 has the exponent `m + 1 - (k + 1)` exactly as
  milestone 2 states it. If you change milestone 2, keep that form, or `simp only` finds nothing.
- `ring1` (the strict pass of `ring`) sees `∑ i, p * (a i * F i)` and `∑ i, p * a i * F i` as two
  different unknowns and fails. `ring` then tries `ring_nf`, which brackets inside the sums and here
  still closes milestone 3 without step 5. Bracketing both the same way first (R16) makes the strict pass
  enough, which is easier to debug when something else is wrong.
- `ring` alone fails on the last step of Part 4: split `(1 + r) ^ (m + 1)` with R26 and the division with
  R27 first (R28).
- Without `generalizing s`, `ih` holds only at the starting `s`, and the step needs it at `u * s` and
  `d * s`.
- Nothing assumes `-1 < r` or `d < 1 + r < u`: the formula is an identity for all real `r`, `u`, `d`, and
  dividing by `0` gives `0` on both sides.

**Library shortcut.** Mathlib states the shift-and-merge over pairs `(i, k)` with `i + k = n` (the
"antidiagonal"), where no `ℕ` subtraction appears: `Finset.sum_antidiagonal_choose_succ_mul` splits
`∑ ij ∈ antidiagonal (n + 1), ↑((n + 1).choose ij.1) * f ij.1 ij.2` into two sums over `antidiagonal n`,
and `Finset.Nat.sum_antidiagonal_eq_sum_range_succ` turns `∑ ij ∈ antidiagonal n, f ij.1 ij.2` into
`∑ k ∈ range n.succ, f k (n - k)`. Reaching milestone 3 that way still takes several conversions (and
`n.choose ij.2` back to `n.choose ij.1`), so learn the taught route first.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| fix an exponent `m + 1 - (j + 1)` | `rw [Nat.add_sub_add_right]` | R1 |
| fix an exponent `m + 1 - j` with `j ≤ m` | `rw [Nat.sub_add_comm hj]` | R2 |
| any other `ℕ` fact, rewritten on the spot | `rw [show m - j = m - (j + 1) + 1 by omega]` | R7 |
| Pascal's rule | `rw [Nat.choose_succ_succ', Nat.cast_add]` | R4, R5 |
| `j < m` or `j ≥ m` | `rcases Nat.lt_or_ge j m with h \| h` | R6 |
| `m.choose k = 0` for `m < k` | `rw [Nat.choose_eq_zero_of_lt (by omega : m < k), Nat.cast_zero]` | R8, R9 |
| split off `j = 0` / the last term | `rw [Finset.sum_range_succ' _ n]` / `rw [Finset.sum_range_succ _ n]` | R10–R12 |
| rewrite every term of a sum | `simp only [h]` | R13 |
| split a sum of sums | `simp only [add_mul, Finset.sum_add_distrib]` | R14 |
| factor into a sum | `rw [mul_add, Finset.mul_sum]` | R15 |
| make two sums identical | `simp only [mul_assoc]` | R16 |
| top term `m.choose (m + 1)` | `Nat.choose_succ_self` | R17 |
| clean `p ^ 0`, `m - 0`, `m.choose m` | `simp` | R18 |
| finish with sums as unknowns | `ring` | R19 |
| induction for every `s` | `induction m generalizing s with \| zero => … \| succ m ih => …` | R20 |
| one period of `euroV` | `rw [euroV]` | R21 |
| use `ih` at two prices | `rw [ih, ih]` | R22 |
| compare two sums term by term | `apply Finset.sum_congr rfl; intro j hj; rw [Finset.mem_range] at hj` | R23, R24 |
| use milestone 3 backwards | `rw [← pascal_step (q r u d) m (fun j => …)]` | R25 |
| `/ (1 + r) ^ (m + 1)` → two divisions | `rw [pow_succ (1 + r), ← div_div]`, then `ring` | R26–R28 |
| see the state | infoview | |
