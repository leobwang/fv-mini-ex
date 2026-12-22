# E144 · Selection over UNION ALL keeps multiplicities: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), `rw`, and `if … then … else`. **New here:** Mathlib's
`Multiset` as an SQL table with duplicate rows, `Multiset.count` as the number of copies of a row, and
the operations `filter` (WHERE), `+` (UNION ALL) and `-` (EXCEPT ALL).

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℕ → Prop` unless the entry says otherwise). The step changes only
  the part inside `P (…)`, wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type of rows. `[DecidableEq α]` says that
  equality on `α` can be computed, and `[DecidablePred q]` that the condition `q` can. Rows
  `Fin n → ℕ` and conditions of the form `p s = true` with `p s : Bool` meet them; Lean finds this by itself.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Tuple n` | a row with `n` columns: `Fin n → ℕ`, so `t i` is the value in column `i`, counted from 0 |
| `Multiset (Tuple n)` | a bag of rows: copies count, order does not |
| `Multiset.count t A` | how many copies of the row `t` the table `A` has; 0 if it has none |
| `A + B` | `A UNION ALL B`: no duplicate is removed |
| `A - B` | `A EXCEPT ALL B`: each copy in `B` removes one copy from `A` |
| `Multiset.filter q A` | `SELECT * FROM A WHERE q`; you can also write `A.filter q` |
| `fun s => p s = true` | the condition "the test `p : Tuple n → Bool` accepts the row `s`" |
| `if c then x else y` | `x` when the proposition `c` holds, `y` otherwise |

---

## Part 1 · `count_select_unionAll`

Statement: for tables `A B : Multiset (Tuple n)`, a test `p : Tuple n → Bool` and a row `t`, the number of
copies of `t` in `(A UNION ALL B) WHERE p` is `count t A + count t B` if `p t = true`, and 0 otherwise.
Turn the `count` of a `filter` into an `if` (R1), then add the multiplicities (R2). R3 and R4 give a
second route.

### Reading off multiplicities

**R1 · `rw [Multiset.count_filter]`** changes the **goal**. The lemma is
`Multiset.count_filter : count a (filter q s) = if q a then count a s else 0`: a row that passes keeps all
its copies, a row that fails loses all of them. Placeholders:
`{α : Type} [DecidableEq α] (q : α → Prop) [DecidablePred q] (S : Multiset α) (a : α)`.

| Before | After |
|---|---|
| `⊢ P (Multiset.count a (Multiset.filter q S))` | `⊢ P (if q a then Multiset.count a S else 0)` |

**R2 · `rw [Multiset.count_add]`** changes the **goal**. The lemma is
`Multiset.count_add (a) (s t) : count a (s + t) = count a s + count a t`. It needs `+` directly under
`count`. Placeholders: `{α : Type} [DecidableEq α] (S T : Multiset α) (a : α)`.

| Before | After |
|---|---|
| `⊢ P (Multiset.count a (S + T))` | `⊢ P (Multiset.count a S + Multiset.count a T)` |

### The other route: filter each table first

**R3 · `rw [Multiset.filter_add]`** changes the **goal**. The lemma is
`Multiset.filter_add (p) (s t) : filter p (s + t) = filter p s + filter p t`: a WHERE over a UNION ALL can
run on each table separately. A query optimizer calls this *selection pushdown*. Placeholders:
`{α : Type} (q : α → Prop) [DecidablePred q] (S T : Multiset α)`, and `P : Multiset α → Prop`.

| Before | After |
|---|---|
| `⊢ P (Multiset.filter q (S + T))` | `⊢ P (Multiset.filter q S + Multiset.filter q T)` |

**R4 · `split_ifs with hc`** changes the **goal list and the context**: one goal where the condition `c`
holds and one where it fails. Each `if c then … else …` is replaced by the branch that applies, and all
`if`s with the same `c` are decided together. Placeholders: `(c : Prop) [Decidable c] (x y : ℕ)`, and
`P : ℕ → ℕ → Prop`.

| Before | After |
|---|---|
| `⊢ P (if c then x else 0) (if c then y else 0)` | `hc : c ⊢ P x y`, `hc : ¬c ⊢ P 0 0` |

### EXCEPT ALL

**R5 · `rw [Multiset.count_sub]`** changes the **goal**. The lemma is
`Multiset.count_sub (a) (s t) : count a (s - t) = count a s - count a t`. The `-` on the right is
subtraction on `ℕ`, which stops at 0 (`2 - 5 = 0`). The exercise does not need this one; W2 uses it.
Placeholders: `{α : Type} [DecidableEq α] (S T : Multiset α) (a : α)`.

| Before | After |
|---|---|
| `⊢ P (Multiset.count a (S - T))` | `⊢ P (Multiset.count a S - Multiset.count a T)` |

### Worked combinations (W1–W3, on statements that are not the exercise's)

**W1: a condition and its negation split a table without losing copies.** `S : Multiset ℕ`, and the two
conditions are `x < 5` and `¬x < 5`. Apply R2, then R1 once per filter:

```lean-goal
⊢ Multiset.count a (Multiset.filter (fun x => x < 5) S + Multiset.filter (fun x => ¬x < 5) S) = Multiset.count a S
⊢ Multiset.count a (Multiset.filter (fun x => x < 5) S) + Multiset.count a (Multiset.filter (fun x => ¬x < 5) S) = Multiset.count a S
⊢ ((if a < 5 then Multiset.count a S else 0) + if ¬a < 5 then Multiset.count a S else 0) = Multiset.count a S
```

Two `if`s are left, so split on the condition (R4). Each branch is a sum with 0:

```lean-goal
⊢ Multiset.count a S + 0 = Multiset.count a S
⊢ 0 + Multiset.count a S = Multiset.count a S
```

**W2: EXCEPT ALL undoes UNION ALL.** Apply R5, then R2; `Nat.add_sub_cancel : n + m - m = n` finishes. For
sets this fails: `(S ∪ T) \ T` loses the rows that `S` and `T` share.

```lean-goal
⊢ Multiset.count a (S + T - T) = Multiset.count a S
⊢ Multiset.count a (S + T) - Multiset.count a T = Multiset.count a S
⊢ Multiset.count a S + Multiset.count a T - Multiset.count a T = Multiset.count a S
```

**W3: concrete bags.** `decide` computes counts and compares bags of literals: `{7, 3, 7} + {7}` has three
copies of 7, `{7, 3, 7} = {3, 7, 7}`, and `{7, 3, 7} ≠ {3, 7}`.

---

## Traps

- Order matters: `rw [Multiset.count_add]` as the first step fails with "Did not find an occurrence of the
  pattern". There is a `filter` between `count` and `+`; remove it with R1, or move it inside with R3.
- After `rw [Multiset.count_filter, Multiset.count_add]` do not add `rfl`: `rw` already tried it and closed the
  goal, so the extra line gives the error "No goals to be solved".
- Plain `simp` applies R3 and R2 and then stops at a sum of two counted filters, because `Multiset.count_filter`
  is not in its default set. `simp [Multiset.count_filter]` stops at the two `if`s; finish with R4 and `rfl`.
- `+` is UNION ALL, not UNION. SQL's plain `UNION` also removes duplicates, so its counts do not add.
- `{7, 3, 7}` is a different object as a `Multiset ℕ` (three elements) and as a `Set ℕ` or `Finset ℕ` (two):
  write the type `({7, 3, 7} : Multiset ℕ)`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| copies of a row after a WHERE → an `if` | `rw [Multiset.count_filter]` | R1 |
| copies in a UNION ALL → a sum | `rw [Multiset.count_add]` | R2 |
| push a WHERE into both tables | `rw [Multiset.filter_add]` | R3 |
| decide an `if` by cases | `split_ifs with hc` | R4 |
| copies in an EXCEPT ALL → truncated difference | `rw [Multiset.count_sub]` | R5 |
| several rewrites in a row | `rw [l₁, l₂]` | R1, R2 |
| compute with concrete bags | `decide` | W3 |
| see the state | infoview | |
