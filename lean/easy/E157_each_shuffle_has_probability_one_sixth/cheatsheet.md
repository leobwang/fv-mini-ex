# E157 · A uniform shuffle of three cards: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** Mathlib's permutations (`Equiv.Perm`), its
probability mass functions (`PMF`), and the extended non-negative reals `ENNReal`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (the **goal**, or the
**goal list**), gives the lemma's statement, lists the placeholders with their types, then shows the proof
state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[Fintype α]` is a
  requirement on `α` (a *type class*). Each entry says which familiar types meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin 3` | the type `{0, 1, 2}`: the three cards, and also the three positions in the deck |
| `Equiv.Perm α` | the permutations of `α`: bijections `α ≃ α`. An ordering `σ` of the deck puts card `σ i` at position `i` |
| `ENNReal` (also written `ℝ≥0∞`) | the extended non-negative reals `[0, ∞]`, where probabilities take values |
| `PMF α` | a probability mass function on `α`: a weight in `ENNReal` for each point, the weights summing to 1 |
| `PMF.uniformOfFintype α` | the uniform PMF on a finite, non-empty type: every point has the same weight |
| `(PMF.uniformOfFintype α) a` | the weight of the point `a`; you write it without the parentheses |
| `Fintype.card α` | the number of elements of a finite type `α` |
| `n.factorial`, `Nat.factorial 3` | `n! = n · (n - 1) ⋯ 1`. Lean prints `Nat.factorial 3` when the argument is a numeral |
| `↑n` | a cast: here the natural number `n` read in `ENNReal` |
| `x⁻¹` | the inverse of `x` |

---

## Part 1 · `each_perm`

Statement: under the uniform distribution on orderings of three cards, every ordering `σ` has probability
`1 / 6`. Route: the weight is one over the number of orderings (R1), that number is a factorial (R2) of the
number of cards (R3), and the rest is arithmetic (R4).

**R1 · `rw [PMF.uniformOfFintype_apply]`** changes the **goal**. The lemma is
`PMF.uniformOfFintype α a = (↑(Fintype.card α))⁻¹`, the cast going `ℕ → ENNReal`. Placeholders:
`{α : Type} [Fintype α] [Nonempty α]` (finitely many elements, at least one; `Fin 3`, `Bool` and their
permutation types qualify), `(a : α)`.

| Before | After |
|---|---|
| `⊢ P ((PMF.uniformOfFintype α) a)` | `⊢ P (↑(Fintype.card α))⁻¹` |

**R2 · `rw [Fintype.card_perm]`** changes the **goal**. The lemma is
`Fintype.card (Equiv.Perm α) = (Fintype.card α).factorial`: a set of `n` things has `n!` permutations.
Placeholders: `{α : Type} [DecidableEq α] [Fintype α]` (equality can be decided, finitely many elements;
`Fin n` and `Bool` qualify).

| Before | After |
|---|---|
| `⊢ P (Fintype.card (Equiv.Perm α))` | `⊢ P (Fintype.card α).factorial` |

**R3 · `rw [Fintype.card_fin]`** changes the **goal**. The lemma is `Fintype.card (Fin n) = n`. Placeholders:
`(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (Fintype.card (Fin n))` | `⊢ P n` |

**R4 · `norm_num`** changes the **goal list**: it **closes** a goal made of numerals. It evaluates the
factorial of a numeral, moves the cast onto the result, and compares `⁻¹` with `/`.

| Before | After |
|---|---|
| `⊢ (↑(Nat.factorial 4))⁻¹ = 1 / 24` | no goals |

### Worked combination

**W1: the same route on `Bool`,** which has two permutations, the identity and the swap. R1, R2, then
`Fintype.card_bool : Fintype.card Bool = 2` in place of R3, then R4:

```lean-goal
⊢ (PMF.uniformOfFintype (Equiv.Perm Bool)) τ = 1 / 2
⊢ (↑(Fintype.card (Equiv.Perm Bool)))⁻¹ = 1 / 2
⊢ (↑(Fintype.card Bool).factorial)⁻¹ = 1 / 2
⊢ (↑(Nat.factorial 2))⁻¹ = 1 / 2
```

---

## Traps

- The order matters. Before R1 there is no `Fintype.card` in the goal, and before R2 the count is of
  `Equiv.Perm (Fin 3)`, not of `Fin 3`, so `rw` with R2 or R3 too early fails with "Did not find an occurrence
  of the pattern".
- `norm_num` or `simp` alone stops at `↑(Fintype.card (Equiv.Perm (Fin 3))) = 6`: neither uses R2 unless you
  name it.
- After R3, plain `simp` stops at `↑(Nat.factorial 3) = 6`. `norm_num` evaluates the factorial by itself;
  `simp` needs its definition, `simp [Nat.factorial]`.
- `decide` does not apply: `σ` is a variable, and `ENNReal` is built on the real numbers.
- `aesop` closes the theorem in one call. Do the `rw` chain anyway: it shows what each
  lemma does, and `aesop` gives you nothing to build on when it fails.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| uniform weight → `(card α)⁻¹` | `rw [PMF.uniformOfFintype_apply]` | R1 |
| number of permutations → factorial | `rw [Fintype.card_perm]` | R2 |
| `card (Fin n) → n` | `rw [Fintype.card_fin]` | R3 |
| `card Bool → 2` | `rw [Fintype.card_bool]` | W1 |
| factorials, casts and inverses of numerals | `norm_num` | R4 |
