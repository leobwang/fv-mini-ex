# E143 · Cascaded selections merge into one: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** relational algebra as a Lean datatype (`RA`,
`SetDB`, `evalSet`), and Mathlib's `Set`: equality by members, and membership in `{t | …}`.

## How to read an entry

Each entry is one tactic or one lemma used with `simp only`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : Prop → Prop` or `P : Set ℤ → Prop`). The step changes only the part
  inside `P (…)`, wherever it sits in a larger goal.
- "no goals" means the tactic closed the goal.
- R2 and W1 use the guide's toy language `Src` of sets of integers, with meaning `den : Src → Set ℤ`. In the
  exercise, `RA n` plays the role of `Src`, and `evalSet D` the role of `den`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## The model in one paragraph

A table with `n` columns is a set of tuples, and a tuple `t : Tuple n` is a function from column numbers
(`Fin n`, that is `0, …, n-1`) to values in `ℕ`. Columns have positions, not names. A query is a syntax tree
of type `RA n`, where `n` is the number of columns of its answer; `evalSet D q` computes the answer as a *set*,
so duplicates do not exist. This problem uses only `sel`; the other five constructors are part of the same
language:

| Query | In algebra | Its answer |
|---|---|---|
| `.rel r n` | R | the stored relation `D n r` |
| `.sel p q` | σ_p(q), SQL `WHERE` | the tuples `t` of `q` with `p t = true` |
| `.proj f q` | π_f(q), SQL `SELECT` of columns | every tuple `t ∘ f` with `t` in `q`: new column `i` is old column `f i` |
| `.prod q₁ q₂` | q₁ × q₂ | every `Fin.append u v` with `u` in `q₁`, `v` in `q₂`: the columns of `u`, then those of `v` |
| `.union q₁ q₂`, `.diff q₁ q₂` | q₁ ∪ q₂, q₁ − q₂ | set union, set difference |

The theorem is a rewrite rule that query optimizers use: one pass over the table instead of two.

## Reading the goals

| You see | It means |
|---|---|
| `RA.sel p q`, `.sel p q` | the same query; `.sel` is the short form where an `RA` is expected. The infoview prints `RA.sel` |
| `t ∈ evalSet D q` | the tuple `t` is in the answer of `q` on the database `D` |
| `{t \| c t}` | the set of all `t` that satisfy the condition `c t` |
| `p t = true` | the Boolean test `p` accepts `t`. `p : Tuple n → Bool` returns a `Bool`, so a proposition about it needs `= true` |
| `a && b` | *and* on `Bool`: the result is a `Bool` |
| `A ∧ B` | *and* on `Prop`: the result is a proposition |
| `(fun t => p t && p' t) t` | a function applied to `t`: the same as `p t && p' t`. `simp only` computes it by itself |

---

## Part 1 · `selection_cascade`

Statement: `evalSet D (.sel p (.sel p' q)) = evalSet D (.sel (fun t => p t && p' t) q)`: first keeping the
tuples that pass `p'` and then those that pass `p` gives the same set as keeping the tuples that pass both.
Take one tuple (R1), compute what membership means on each side (R2–R4), and compare the two conditions (R5).

**R1 · `ext x`** changes the **goal and the context**. It uses `Set.ext`, which says two sets are equal when
they have the same members. Placeholders: `{α : Type} (A B : Set α)`.

| Before | After |
|---|---|
| `⊢ A = B` | `x : α ⊢ x ∈ A ↔ x ∈ B` |

**R2 · `simp only [den]`** changes the **goal**: a function defined by one arm per constructor, applied to a
constructor, is replaced by the right side of that arm. `den e` with `e` a variable stays as it is, since no
arm applies. Nested constructors are all unfolded in one call. Placeholders:
`(p : ℤ → Bool) (e : Src)`, with the arm `| .drop p e => {x | x ∈ den e ∧ p x = false}`.

| Before | After |
|---|---|
| `⊢ P (den (Src.drop p e))` | `⊢ P {x \| x ∈ den e ∧ p x = false}` |

**R3 · `simp only [Set.mem_setOf_eq]`** changes the **goal**. The lemma is `(a ∈ {x | q x}) = q a`: being a
member of `{x | q x}` is the same as satisfying `q`. Placeholders: `{α : Type} (q : α → Prop) (a : α)`.

| Before | After |
|---|---|
| `⊢ P (a ∈ {x \| q x})` | `⊢ P (q a)` |

**R4 · `simp only [Bool.and_eq_true]`** changes the **goal**. The lemma is
`((a && b) = true) = (a = true ∧ b = true)`: it turns the Boolean *and* into the logical one.
Placeholders: `(a b : Bool)`.

| Before | After |
|---|---|
| `⊢ P ((a && b) = true)` | `⊢ P (a = true ∧ b = true)` |

**R5 · `tauto`** **closes** a goal that is true by the logic of `∧`, `∨`, `¬`, `→` and `↔` alone. It treats
everything else (`x ∈ S`, `f x = true`) as an unknown proposition and does not look inside. Placeholders:
`(A B C : Prop)`.

| Before | After |
|---|---|
| `⊢ A ∧ B ∧ C ↔ (C ∧ A) ∧ B` | no goals |

**W1: dropping from the common elements is dropping from one side first.** `ext x` (R1), `simp only [den]`
(R2), then `simp only [Set.mem_setOf_eq, Set.mem_inter_iff]` (R3; `Set.mem_inter_iff` says
`x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B` and is needed only here, because of the `∩`), then `tauto` (R5):

```lean-goal
⊢ den (Src.drop p (e₁.both e₂)) = den ((Src.drop p e₁).both e₂)
⊢ x ∈ den (Src.drop p (e₁.both e₂)) ↔ x ∈ den ((Src.drop p e₁).both e₂)
⊢ x ∈ {x | x ∈ den e₁ ∩ den e₂ ∧ p x = false} ↔ x ∈ {x | x ∈ den e₁ ∧ p x = false} ∩ den e₂
⊢ (x ∈ den e₁ ∧ x ∈ den e₂) ∧ p x = false ↔ (x ∈ den e₁ ∧ p x = false) ∧ x ∈ den e₂
```

---

## Traps

- `simp [evalSet]` without `ext t` first gets stuck on an equation between sets, with the right side split
  into an intersection `{x | …} ∩ {t | …}`. Start with `ext t`.
- `tauto` needs R2, R3 and R4 done first. It does not unfold `evalSet`, does not look inside `t ∈ {t | …}`, and
  sees `(p t && p' t) = true` as one unknown, unrelated to `p t = true`.
- `rw [evalSet]` unfolds one `evalSet` only: the outer one on the left side. `simp only [evalSet]` unfolds
  all of them.
- `rfl` fails, also after `ext t`: the two conditions are equivalent, but they are not the same expression.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| set equation → `↔` about one member | `ext t` | R1 |
| compute `evalSet D (.sel …)` | `simp only [evalSet]` | R2 |
| `a ∈ {x \| q x}` → `q a` | `simp only [Set.mem_setOf_eq]` | R3 |
| `(a && b) = true` → `a = true ∧ b = true` | `simp only [Bool.and_eq_true]` | R4 |
| several of these in one call | `simp only [d, l₁, l₂]` | R2–R4 |
| only `∧ ∨ ¬ → ↔` left | `tauto` | R5 |
| see the state | infoview | |
