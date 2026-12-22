# M298 · Matching pennies has a unique Nash equilibrium: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** Mathlib's vectors `Fin 2 → ℝ` and matrices,
`⬝ᵥ` and `*ᵥ`, the set of mixed strategies `stdSimplex ℝ (Fin 2)`, pure strategies `Pi.single i 1`, and
`linarith`.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- To change hypotheses instead of the goal, write the same tactic with `at` and their names at the end:
  `rw [Fin.sum_univ_two] at hx hy`.
- Placeholders are written as Lean binders, for example `(v w : Fin 2 → ℝ)`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `x : Fin 2 → ℝ` | a vector with the two real entries `x 0` and `x 1` |
| `![a, b]` | the vector with entries `a`, `b` |
| `!![a, b; c, d]` | the matrix with rows `a b` and `c d` |
| `M *ᵥ v` | matrix times column vector; entry `i` is $\sum_j M_{ij} v_j$ |
| `v ⬝ᵥ w` | the dot product $\sum_i v_i w_i$ |
| `x ⬝ᵥ (A *ᵥ y)` | $\sum_{i,j} x_i A_{ij} y_j$: the expected value of `A i j` when `i` is drawn from `x` and, independently, `j` from `y` |
| `payoff x y` | that expected value for matching pennies: the row player's expected win. The column player's is `-payoff x y` |
| `IsNash x y` | Nash equilibrium: `x` and `y` are mixed strategies, no other `x'` raises `payoff x y`, and no other `y'` lowers it |
| `stdSimplex ℝ (Fin 2)` | the vectors with entries `≥ 0` and sum `1`: the mixed strategies |
| `∀ x' ∈ S, Q x'` | for every `x'`, if `x' ∈ S` then `Q x'`: a function of `x'` and a proof of `x' ∈ S` |
| `Pi.single i 1` | the vector with `1` at index `i` and `0` elsewhere: the pure strategy "always `i`" |
| `(fun i => i) ⟨0, ⋯⟩` | the index `0`, printed this way after `fin_cases` |
| `left✝` | a fact you did not name (pattern `_`); `linarith` can still use it |

---

## Part 1 · `payoff_eq`

Statement: `payoff x y = (x 0 - x 1) * (y 0 - y 1)`. The payoff of matching pennies is the product of the two
players' "leanings" towards index 0. Unfold the definitions until only entries are left, then use algebra.

The theorem ends in `:=`, so a tactic proof starts with `by`: replace `sorry` with `by`, and write the tactics
indented below it.

**R1 · `unfold d`** changes the **goal**: a defined name becomes its body. `unfold d e` does several, in order.
Placeholders: `B`, defined by `def B : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]`.

| Before | After |
|---|---|
| `⊢ P B` | `⊢ P !![2, 0; 0, 1]` |

**R2 · `simp only [dotProduct]`** changes the **goal**: a dot product becomes a sum. Placeholders:
`(v w : Fin 2 → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (v ⬝ᵥ w)` | `⊢ P (∑ i, v i * w i)` |

**R3 · `simp only [mulVec]`** changes the **goal**: entry `i` of `M *ᵥ v` becomes the dot product of row `i`
with `v`. The full name is `Matrix.mulVec`; the file has `open Matrix`. Follow it with R2. Placeholders:
`(M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (i : Fin 2)`.

| Before | After |
|---|---|
| `⊢ P ((M *ᵥ v) i)` | `⊢ P ((fun j => M i j) ⬝ᵥ v)` |

**R4 · `Fin.sum_univ_two`** changes the **goal**: a sum over `Fin 2` becomes two terms. Use it with `rw`, or
inside the list of a `simp only`. Placeholders: `(f : Fin 2 → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i)` | `⊢ P (f 0 + f 1)` |

**R5 · `simp`** changes the **goal**: entries of literal matrices and vectors become the numbers written there.
It also does arithmetic with `0` and `1`, and writes `1 / 2` as `2⁻¹`. Placeholders: `(a b c d : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (!![a, b; c, d] 1 0) (![a, b] 1)` | `⊢ P c b` |

**R6 · `ring`** **closes** an equation that holds in every commutative ring. It does not use hypotheses and
does not look inside literals, so evaluate the entries first (R5). Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ a * (b + -1) = a * b - a` | no goals |

**W1: R1, then R2–R4 in one `simp only`, then R5, R6**, on another game: `gain x y := x ⬝ᵥ (B *ᵥ y)`.

```lean-goal
⊢ gain x y = 2 * (x 0 * y 0) + x 1 * y 1
⊢ x ⬝ᵥ !![2, 0; 0, 1] *ᵥ y = 2 * (x 0 * y 0) + x 1 * y 1
⊢ x 0 * (!![2, 0; 0, 1] 0 0 * y 0 + !![2, 0; 0, 1] 0 1 * y 1) + x 1 * (!![2, 0; 0, 1] 1 0 * y 0 + !![2, 0; 0, 1] 1 1 * y 1) = 2 * (x 0 * y 0) + x 1 * y 1
⊢ x 0 * (2 * y 0) = 2 * (x 0 * y 0)
```

---

## Part 2 · `nash_iff`

Statement: `IsNash x y ↔ x = ![1 / 2, 1 / 2] ∧ y = ![1 / 2, 1 / 2]`. From left to right, use the
best-response conditions at the pure strategies: that is where a player would exploit an uneven opponent. From
right to left, check that against an even opponent every deviation pays the same.

### Taking the statement apart

**R7 · `constructor`** changes the **goal list**: an `↔` becomes its two directions. Placeholders:
`(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R8 · `rintro ⟨ha, hb, hc⟩`** changes the **goal and the context**: it introduces a hypothesis and splits it
at once. It looks through a definition, so `Trio` (and `IsNash`) need not be unfolded. Placeholders:
`(A B C G : Prop)`, `def Trio (A B C : Prop) : Prop := A ∧ B ∧ C`.

| Before | After |
|---|---|
| `⊢ Trio A B C → G` | `ha : A, hb : B, hc : C ⊢ G` |

**R9 · membership in `stdSimplex`** is by definition a pair: all entries `≥ 0`, and sum `1`. For a goal,
`constructor` changes the **goal list**. For a hypothesis, the pattern `⟨h0, h1⟩` changes the **context**; it
can sit inside a larger pattern, as in `rintro ⟨⟨h0, h1⟩, hb⟩`. Placeholders: `(p : Fin 2 → ℝ)`.

| Step | Before | After |
|---|---|---|
| `constructor` | `⊢ p ∈ stdSimplex ℝ (Fin 2)` | `⊢ ∀ (x : Fin 2), 0 ≤ p x`, `⊢ ∑ x, p x = 1` |
| `rintro ⟨h0, h1⟩` | `⊢ p ∈ stdSimplex ℝ (Fin 2) → G` | `h0 : ∀ (x : Fin 2), 0 ≤ p x, h1 : ∑ x, p x = 1 ⊢ G` |

### Testing against pure strategies

**R10 · `single_mem_stdSimplex ℝ i`** is a proof that the pure strategy `Pi.single i 1` is a mixed strategy.
**Closes** that goal, or serves as the argument `hp` in R11. Placeholders: `(i : Fin 2)`.

| Before | After |
|---|---|
| `⊢ Pi.single i 1 ∈ stdSimplex ℝ (Fin 2)` | no goals |

**R11 · `have h1 := h p hp`** changes the **context**: a statement about all `x ∈ S` is used at one `p`, with
`hp : p ∈ S`. Placeholders: `(S : Set (Fin 2 → ℝ)) (Q : (Fin 2 → ℝ) → Prop) (p : Fin 2 → ℝ)`, any goal `G`.

| Before | After |
|---|---|
| `h : ∀ x ∈ S, Q x, hp : p ∈ S ⊢ G` | `h : ∀ x ∈ S, Q x, hp : p ∈ S, h1 : Q p ⊢ G` |

**R12 · `simp at h1`** changes the **context**: `Pi.single 0 1 0` becomes `1`, `Pi.single 0 1 1` becomes `0`,
and the arithmetic with them is done. It may also move a subtracted term to the other side of `≤`.
Placeholders: `(a c : ℝ)`.

| Before | After |
|---|---|
| `h1 : (Pi.single 0 1 0 - Pi.single 0 1 1) * a ≤ c ⊢ G` | `h1 : a ≤ c ⊢ G` |

**W2: R10 and R11, then a payoff formula, then R12.** The bound `h` holds against every mixed strategy; it is
used at the pure strategy 0.

| Step | After |
|---|---|
| start | `h : ∀ x' ∈ stdSimplex ℝ (Fin 2), gain x' y ≤ c ⊢ 2 * y 0 ≤ c` |
| `have h0 := h (Pi.single 0 1) (single_mem_stdSimplex ℝ 0)` | `h0 : gain (Pi.single 0 1) y ≤ c ⊢ 2 * y 0 ≤ c` |
| `rw [gain_eq] at h0` | `h0 : 2 * (Pi.single 0 1 0 * y 0) + Pi.single 0 1 1 * y 1 ≤ c ⊢ 2 * y 0 ≤ c` |
| `simp at h0` | `h0 : 2 * y 0 ≤ c ⊢ 2 * y 0 ≤ c` |

**R13 · `linarith`** **closes** a goal `=`, `≤` or `<` that follows from the hypotheses by adding them up with
constant factors. It uses the whole context by itself. A product of variables such as `a * b` counts as one
unknown, so it may appear in several hypotheses and cancel. Placeholders: `(a b t : ℝ)`.

| Before | After |
|---|---|
| `h1 : t ≤ a * b, h2 : a * b ≤ 3, h3 : 3 ≤ t ⊢ t = 3` | no goals |

### Equations of vectors

**R14 · `ext i`, then `fin_cases i`** changes the **goal list**: two vectors are equal when both entries are.
For a goal that already starts with `∀ i`, use `intro i` in place of `ext i`. Placeholders:
`(v w : Fin 2 → ℝ)`.

| Before | After `ext i` | After `fin_cases i` |
|---|---|---|
| `⊢ v = w` | `i : Fin 2 ⊢ v i = w i` | `⊢ v ((fun i => i) ⟨0, ⋯⟩) = w ((fun i => i) ⟨0, ⋯⟩)`, `⊢ v ((fun i => i) ⟨1, ⋯⟩) = w ((fun i => i) ⟨1, ⋯⟩)` |

**W3: R14, then R5 on both goals, then R13.** With `h : p 0 = 3 * p 1` and `h1 : p 0 + p 1 = 1`:

| Before | After `ext i` | After `fin_cases i <;> simp` |
|---|---|---|
| `⊢ p = ![3 / 4, 1 / 4]` | `i : Fin 2 ⊢ p i = ![3 / 4, 1 / 4] i` | `⊢ p 0 = 3 / 4`, `⊢ p 1 = 4⁻¹` |

### From right to left

**R15 · `rintro ⟨rfl, rfl⟩`** changes the **goal and the context**: each equation `x = …` is used to replace
the variable `x` everywhere, and `x` disappears. Placeholders:
`(a b c d : ℝ) (P : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) (x y : Fin 2 → ℝ)`.

| Before | After |
|---|---|
| `⊢ x = ![a, b] ∧ y = ![c, d] → P x y` | `⊢ P ![a, b] ![c, d]` |

**R16 · `norm_num`** **closes** a goal made of numbers. It evaluates the entries of a literal vector, and a
sum of them, by itself.

| Before | After |
|---|---|
| `⊢ ∑ i, ![1 / 4, 3 / 4] i = 1` | no goals |

**W4: a literal vector is a mixed strategy**, by R9. The first goal needs `intro i; fin_cases i <;> norm_num`,
the second `norm_num`.

| Before | After `constructor` |
|---|---|
| `⊢ ![1 / 4, 3 / 4] ∈ stdSimplex ℝ (Fin 2)` | `⊢ ∀ (x : Fin 2), 0 ≤ ![1 / 4, 3 / 4] x`, `⊢ ∑ x, ![1 / 4, 3 / 4] x = 1` |

**W5: indifference.** Against `![1/3, 2/3]`, every mixed strategy `x` has the same `gain`. The formula, `simp`,
and the sum `h1 : x 0 + x 1 = 1` prove it. In game theory this is the *indifference principle*: a player mixes
only if the opponent makes both pure strategies pay the same.

| Before | After `rw [gain_eq]` | After `simp` |
|---|---|---|
| `⊢ gain x ![1 / 3, 2 / 3] = 2 / 3` | `⊢ 2 * (x 0 * ![1 / 3, 2 / 3] 0) + x 1 * ![1 / 3, 2 / 3] 1 = 2 / 3` | `⊢ 2 * (x 0 * 3⁻¹) + x 1 * (2 / 3) = 2 / 3` |

---

## Traps

- In Part 1, plain `simp` right after `unfold` does not write out the sums as entries. It leaves
  `vecHead x`, `vecHead (vecTail y)` and so on, which `ring` cannot match with `x 0`, `y 1`. Do the
  `simp only` of R2–R4 first.
- `ring` straight after that `simp only` stops with "Try this: ring_nf": it treats `!![1, -1; -1, 1] 0 0` as an
  unknown. Evaluate the entries first (R5).
- One `rw [payoff_eq]` rewrites one payoff. An inequality between two different payoffs needs
  `rw [payoff_eq, payoff_eq]`.
- `rw [payoff_eq] at hr` cannot reach `payoff x' y`, because `x'` is bound by the `∀`. It changes only
  `payoff x y`. Use `hr` at a strategy first (R11), then rewrite the result.
- `linarith` fails ("linarith failed to find a contradiction") while the inequalities still contain
  `Pi.single 0 1 0`. Run `simp at …` first (R12).
- `linarith` also fails on the row player's two inequalities alone. The equation for `y` needs the column
  player's as well: collect all four before you start.
- After `fin_cases i`, an entry of `![1 / 2, 1 / 2]` is still unevaluated, and `linarith` fails on it. Put
  `simp` in between, with `<;>` so that it runs on both goals.
- `![1, 0]` works as a pure strategy too, but then you prove its membership yourself (W4). `Pi.single 0 1`
  comes with a lemma (R10).
- The facts `0 ≤ x i` are never needed from left to right: the sums and the four inequalities suffice.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold definitions | `unfold d e` | R1 |
| `⬝ᵥ`, `*ᵥ` → entries | `simp only [dotProduct, mulVec, Fin.sum_univ_two]` | R2, R3, R4 |
| sum over `Fin 2` in hypotheses → two terms | `rw [Fin.sum_univ_two] at h1 h2` | R4 |
| entries of literals → numbers | `simp` | R5 |
| polynomial identity | `ring` | R6 |
| split `↔` | `constructor` | R7 |
| introduce and split a hypothesis | `rintro ⟨⟨h0, h1⟩, hb, hc⟩` | R8, R9 |
| prove membership in `stdSimplex` | `constructor`, then `intro i; fin_cases i <;> norm_num` and `norm_num` | R9, R16, W4 |
| use a `∀ x ∈ S` at a pure strategy | `have h1 := h (Pi.single 0 1) (single_mem_stdSimplex ℝ 0)` | R10, R11 |
| evaluate `Pi.single` in hypotheses | `simp at h1 h2` | R12 |
| linear consequence of the context | `linarith` | R13 |
| vector equation → entries → numbers | `ext i`, then `fin_cases i <;> simp <;> linarith` | R14, W3 |
| substitute `x = …` and `y = …` | `rintro ⟨rfl, rfl⟩` | R15 |
| numeric goal | `norm_num` | R16 |
| see the state | infoview | |
