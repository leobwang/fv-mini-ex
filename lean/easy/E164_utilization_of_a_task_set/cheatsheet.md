# E164 · Utilization of a periodic task set: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** the periodic task model (work `C i`, period
`T i`), and Mathlib's finite sums `∑ i, f i` over `Fin n`, vector literals `![a, b, c]` and casts `ℕ → ℚ`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw` or `simp only`. It says what changes (the **goal**, or
the **goal list**), gives the lemma's statement, lists the placeholders with their types, then shows the
proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[AddCommMonoid β]`
  is a requirement on `β` (a *type class*). Each entry says which familiar types meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin n` | the type `{0, 1, …, n - 1}`: the task indices |
| `C : Fin n → ℕ` | the work of each task: a job of task `i` needs `C i` time slots |
| `T : Fin n → ℕ` | the period of each task: task `i` releases a job every `T i` slots |
| `![4, 6, 12]` | the function `Fin 3 → ℕ` with values 4, 6, 12 at 0, 1, 2 |
| `![4, 6, 12] i` | its value at index `i`, counted from 0 |
| `∑ i, f i` | the sum of `f i` over all `i` of the index type |
| `↑k` | a cast: here the natural number `k` read in `ℚ`, the rational numbers |

---

## Part 1 · `utilization_three_tasks`

Statement: three tasks with work `![1, 2, 1]` and periods `![4, 6, 12]` have utilization `2 / 3`: together
they ask for two thirds of the processor's time. Route: open the definition (R1), write out the sum (R2),
read the vector entries (R3), and compute with fractions (R4).

**R1 · `rw [d]`** for a definition `d` changes the **goal**: `d` applied to its arguments becomes its body.
Placeholders: `(k : ℕ)`, and `d` is `def half (k : ℕ) : ℚ := (k : ℚ) / 2`.

| Before | After |
|---|---|
| `⊢ P (half k)` | `⊢ P (↑k / 2)` |

**R2 · `rw [Fin.sum_univ_three]`** changes the **goal**. The lemma is `∑ i, f i = f 0 + f 1 + f 2`, for a sum
over `Fin 3`. Placeholders: `{β : Type} [AddCommMonoid β]` (β has a commutative `+` with `0`; `ℕ`, `ℚ` and `ℝ`
qualify), `(f : Fin 3 → β)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i)` | `⊢ P (f 0 + f 1 + f 2)` |

**R3 · `simp only [Matrix.cons_val]`** changes the **goal**: every entry of a literal vector at a literal index
becomes its value. `Matrix.cons_val` is a *simproc*, a small program that `simp` runs, not an equation, so it
goes in `simp only [...]` and not in `rw [...]`. Placeholders: `{α : Type} (a b c : α)`.

| Before | After |
|---|---|
| `⊢ P (![a, b, c] 2)` | `⊢ P c` |

**R4 · `norm_num`** changes the **goal list**: it **closes** a goal made of numerals. It moves the casts away and
computes with exact fractions.

| Before | After |
|---|---|
| `⊢ ↑1 / ↑2 + ↑3 / ↑4 = 5 / 4` | no goals |

### Worked combination

**W1: the same route on a weighted score,** `score w x = ∑ i, w i * x i / 10`. The states before R1, after R1,
after R2 and after R3; R4 finishes:

```lean-goal
⊢ score ![2, 3, 5] ![4, 1, 6] = 41 / 10
⊢ ∑ i, ↑(![2, 3, 5] i) * ↑(![4, 1, 6] i) / 10 = 41 / 10
⊢ ↑(![2, 3, 5] 0) * ↑(![4, 1, 6] 0) / 10 + ↑(![2, 3, 5] 1) * ↑(![4, 1, 6] 1) / 10 + ↑(![2, 3, 5] 2) * ↑(![4, 1, 6] 2) / 10 = 41 / 10
⊢ ↑2 * ↑4 / 10 + ↑3 * ↑1 / 10 + ↑5 * ↑6 / 10 = 41 / 10
```

---

## Traps

- The order matters. Before R1 there is no `∑` in the goal, so `rw [Fin.sum_univ_three]` fails with "Did not
  find an occurrence of the pattern".
- `norm_num` right after R2 stops at `7 / 12 + ↑(![1, 2, 1] 2) / ↑(![4, 6, 12] 2) = 2 / 3`: it reads the entries
  at 0 and 1 but not the ones at 2. That is why R3 comes first.
- The cast must come before the division. In `ℕ`, `1 / 4` is `0`, so `((1 / 4 : ℕ) : ℚ)` is `0`. The definition
  writes `(C i : ℚ) / T i`: once `C i` is in `ℚ`, Lean casts `T i` too and divides in `ℚ`.
- Lean sets `x / 0 = 0`, so a task with period 0 would add nothing to the sum. The model needs `0 < T i`. The
  definition does not check it; here the periods are 4, 6 and 12.
- `rfl` and `decide` fail even though every number is concrete: neither gets through the arithmetic of `ℚ`. Use
  `norm_num`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| replace a definition by its body | `rw [d]` | R1 |
| sum over `Fin 3` → three terms | `rw [Fin.sum_univ_three]` | R2 |
| entries of `![a, b, c]` | `simp only [Matrix.cons_val]` | R3 |
| fractions and casts of numerals | `norm_num` | R4 |
| see the state | infoview | |
