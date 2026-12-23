# E187 · One Bellman backup on a two-state docking MDP: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** a finite Markov decision process as a structure
whose fields include proofs, the value functions `qval`, `evalOp` and `bellman`, and Mathlib's maximum over a
finite type, `Finset.sup'`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal. It is unrelated to the field `P` of an MDP, which always appears as `dock.P` or `M.P`.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[AddCommMonoid β]`
  is a requirement on `β` (a *type class*). Each entry says which familiar types meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `MDP (Fin 2) (Fin 2)` | a decision process with states `0, 1` and actions `0, 1` |
| `dock.P 0 1 s'` | the probability of landing in `s'` from state 0 under action 1 |
| `dock.R 0 1` | the reward for action 1 in state 0 |
| `dock.γ` | the discount factor of `dock` |
| `![0, 4]` | the function on `Fin 2` with value `0` at `0` and `4` at `1` (here: a value function) |
| `![![a, b], ![c, d]] i j` | entry `j` of row `i`, both counted from 0 |
| `∑ s', f s'` | the sum of `f` over all states |
| `Finset.univ` | the finite set of all elements of a type |
| `Finset.univ.sup' ⋯ f` | the maximum of `f` over all elements. `⋯` hides the proof that there is at least one |
| `max a b` | the larger of `a` and `b` (also written `a ⊔ b`) |
| `2⁻¹` | `1 / 2`, in the form `simp` prefers |

---

## Part 1 · `dock_q`

Statement: `qval dock ![0, 4] 0 1 = 1/2`. Trying to dock costs 1 now, and with probability 3/4 it reaches the state
worth 4, discounted by 1/2: $-1 + \tfrac12(\tfrac14\cdot 0 + \tfrac34\cdot 4) = \tfrac12$.

### Unfolding and sums

**R1 · `simp only [f]`** changes the **goal**: a function you defined, applied to its arguments, becomes its
body. Placeholders: `score` defined by `def score (m : Machine) (i j : Fin 2) : ℝ := m.cost i j + m.rate`, where
`Machine` is a structure with fields `cost` and `rate`.

| Before | After |
|---|---|
| `⊢ P (score m i j)` | `⊢ P (m.cost i j + m.rate)` |

**R2 · `rw [Fin.sum_univ_two]`** changes the **goal**: a sum over `Fin 2` becomes two terms. Placeholders:
`{β : Type} [AddCommMonoid β] (f : Fin 2 → β)` (β has a commutative `+` with `0`; `ℝ` qualifies).

| Before | After |
|---|---|
| `⊢ P (∑ i, f i)` | `⊢ P (f 0 + f 1)` |

### Reading numbers out of a concrete structure

`norm_num [dock]` (R6) does R3 and R4 by itself.

**R3 · `simp only [c]`** changes the **goal**: for a structure value `c`, a field `c.x` becomes what the
definition of `c` gives for `x`. Placeholders: `toy : Machine`, defined with `rate := 1/3`.

| Before | After |
|---|---|
| `⊢ P toy.rate` | `⊢ P (1 / 3)` |

**R4 · entry of a table, by `simp`** changes the **goal**. `simp` uses the `Matrix.cons_val_…` lemmas for this.
Placeholders: `{α : Type} (a b c d : α)`.

| Before | After |
|---|---|
| `⊢ P (![![a, b], ![c, d]] 0 1)` | `⊢ P b` |

### Closing

**R6 · `norm_num [c]`** **closes** a goal that is arithmetic once the names in the list are unfolded. It looks up
fields and table entries (R3, R4) and evaluates `+`, `*`, `/` and `max` of numerals. Placeholders: `toy` as in
R3, with `cost := ![![5, 6], ![7, 8]]`.

| Before | After |
|---|---|
| `⊢ toy.cost 0 1 * toy.rate = 2` | no goals |
| `⊢ max 3 (-1 + 1 / 3 * 15) = 4` | no goals |

**W1: a discounted average.** `w = ![1/3, 2/3]`, `x = ![6, 9]`. After R2, `norm_num [w, x]` (R6) closes the
second line:

```lean-goal
⊢ 5 + 1 / 2 * ∑ i, w i * x i = 9
⊢ 5 + 1 / 2 * (w 0 * x 0 + w 1 * x 1) = 9
```

---

## Part 2 · `dock_backup`

Statement: `bellman dock ![0, 4] 0 = 1/2`. The backup takes the best action: `max 0 (1/2)`, where waiting is worth 0
and docking 1/2. Unfold `bellman` (R1), expose the `max` (R5), then evaluate (R6, with `qval`, `dock` and R2 in its
list).

**R5 · `simp [Fin.univ_succ]`** changes the **goal**: the maximum of `f` over `Fin 2` becomes a `max` of two values.
`Fin.univ_succ` writes the set of all elements of `Fin (n + 1)` as `0` together with the successors, and `simp`
evaluates `Finset.sup'` on that explicit set. Placeholders: `(f : Fin 2 → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (Finset.univ.sup' ⋯ f)` | `⊢ P (max (f 0) (f 1))` |

**W2: the largest entry of a table.** `prize = ![3, 7]`. After R5, `norm_num [prize]` (R6) closes the second
line:

```lean-goal
⊢ Finset.univ.sup' ⋯ prize = 7
⊢ max (prize 0) (prize 1) = 7
```

---

## Traps

- `rw [Fin.univ_succ]` fails with "motive is not type correct": the hidden proof `⋯` inside `sup'` mentions
  `Finset.univ` as well. `simp` can rewrite both together (R5).
- There is no lemma `Fin.sup'_univ_two` to match `Fin.sum_univ_two`. Use R5 for a maximum, R2 for a sum.
- Without `Fin.univ_succ` in its list, `simp` does not turn `sup'` into a `max`.
- In Part 2, produce the `max` (R5) before evaluating. `norm_num [qval, dock, Fin.sum_univ_two]` on a goal that still
  contains `sup'` fails with "maximum recursion depth has been reached".
- A structure with proof fields (`P_nonneg`, `P_sum`, …) can only be built by proving them. That is done for you in
  `dock`, so its rows really are probability distributions. The proofs play no role in computing with `dock`.
- `simp` turns `1 / 2` into `2⁻¹`. `norm_num` treats the two as the same number.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a function | `simp only [f]` | R1 |
| sum over `Fin 2` → two terms | `rw [Fin.sum_univ_two]` | R2 |
| field of a concrete structure | `simp only [c]`, or `c` in the `norm_num` list | R3 |
| entry of `![![…], ![…]]` | `simp` | R4 |
| maximum over `Fin 2` → `max` | `simp [Fin.univ_succ]` | R5 |
| evaluate everything and finish | `norm_num [names, Fin.sum_univ_two]` | R6 |
