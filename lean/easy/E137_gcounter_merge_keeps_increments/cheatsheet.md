# E137 · G-counter merge keeps every increment: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `rw`, `intro`, `apply` and `exact`. **New here:** the
lattice operation `⊔` on functions, comparing two finite sums term by term, and the CRDT conventions
that the replication problems of the distributed-systems topic use:

- **Replicas** are the elements of `Fin n`, the numbers `0, …, n - 1`.
- **A CRDT** (conflict-free replicated data type) is a data type copied on several replicas. Each
  replica updates its own copy without asking the others, and copies are combined later by a **merge**.
- **States are elements of a lattice**, an order in which any two elements `a`, `b` have a least upper
  bound `a ⊔ b`. Merge is that `⊔`. Here `a ≤ b` means "`b` has seen everything `a` has seen".
- **A G-counter** (grow-only counter) keeps one slot per replica, `c : Fin n → ℕ`. Replica `i` only
  increments slot `i`, so the larger of two copies of a slot is the more recent one. That is why the
  merge takes a maximum and not a sum, which would count the same increment twice.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`apply`/`exact`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- `{ι : Type} [Fintype ι]` is any type with finitely many elements, so that `∑ i, …` makes sense.
  `Fin n` qualifies.
- The guide's `cheapest p q = p ⊓ q` (two shops' price lists, combined by minimum) and
  `bill p = ∑ x, p x` play the role of the exercise's definitions.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `GCounter n` | another name for `Fin n → ℕ`: one number per replica |
| `a i` | slot `i` of state `a`: the increments made at replica `i` that `a` has seen |
| `a ⊔ b` | the least upper bound of `a` and `b`; for functions, the maximum in every slot |
| `(a ⊔ b) i` | slot `i` of that function |
| `merge a b i` | `(merge a b) i`: slot `i` of the merged state |
| `max x y` | the larger of `x` and `y`; for numbers, `x ⊔ y` is the same thing |
| `∑ i, c i` | the sum of `c i` over all `i : Fin n` |
| `∀ i ∈ Finset.univ, …` | for every `i` in the set of all indices, which is every `i` |

---

## Part 1 · `merge_apply`

Statement: `merge a b i = max (a i) (b i)`. The merge is defined on whole states; this says what it does
to one slot.

**R1 · `unfold D`** changes the **goal**: the defined name `D` is replaced by its body, everywhere in the
goal. Placeholders: `{ι : Type} (p q : ι → ℤ) (x : ι) (P : ℤ → Prop)`, with the guide's
`cheapest p q = p ⊓ q`.

| Before | After |
|---|---|
| `⊢ P (cheapest p q x)` | `⊢ P ((p ⊓ q) x)` |

In the exercise, `unfold merge` leaves `(a ⊔ b) i = max (a i) (b i)`.

**R2 · `rw [Pi.sup_apply]`** changes the **goal**. The lemma is `Pi.sup_apply : (f ⊔ g) i = f i ⊔ g i`: a
`⊔` of functions is computed index by index. On numbers `⊔` is `max`, and Lean prints it as `max`.
(`Pi` is Mathlib's name for facts about function types.) Placeholders:
`{ι : Type} (f g : ι → ℕ) (i : ι)`.

| Before | After |
|---|---|
| `⊢ P ((f ⊔ g) i)` | `⊢ P (max (f i) (g i))` |

`rw` tries `rfl` after rewriting, so when the two sides have become the same, it also closes the goal.

---

## Part 2 · `value_le_value_merge`

Statement: `value a ≤ value (merge a b)`. After merging in any other state `b`, a replica reports at least
what it reported before. Start with `unfold value` (R1), which gives
`∑ i, a i ≤ ∑ i, merge a b i`.

**R3 · `apply Finset.sum_le_sum`** changes the **goal**: to compare two sums over the same indices, compare
them term by term. The lemma is `(∀ i ∈ s, f i ≤ g i) → ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i`, and `∑ i, …` is the
case `s = Finset.univ`. Placeholders: `{ι : Type} [Fintype ι] (f g : ι → ℕ)`.

| Before | After |
|---|---|
| `⊢ ∑ i, f i ≤ ∑ i, g i` | `⊢ ∀ i ∈ Finset.univ, f i ≤ g i` |

**R4 · `intro i hi`** changes the **goal and the context**: it fixes one index `i`. `∀ i ∈ s, Q i` is short
for `∀ i, i ∈ s → Q i`, so there are two things to name, the index and the fact that it is in `s`.
Placeholders: `{ι : Type} (s : Finset ι) (Q : ι → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ i ∈ s, Q i` | `i : ι, hi : i ∈ s ⊢ Q i` |

The goal is now about one slot, `a i ≤ merge a b i`, and `rw [merge_apply]` applies: a theorem you have
proved can be used like a library lemma.

**R5 · `exact le_max_left a b`** **closes** the goal. The lemma is `le_max_left a b : a ≤ max a b`.
Placeholders: `{α : Type} [LinearOrder α] (a b : α)` (α has an order in which any two elements can be
compared; `ℕ` qualifies). `exact le_max_left _ _` also works: Lean fills the `_` from the goal.

| Goal | Closed by |
|---|---|
| `⊢ a ≤ max a b` | `exact le_max_left a b` |

**W1 · buying each item where it is cheapest costs at most the first shop's bill** (guide W1): the same
route for `⊓`, the greatest lower bound, which is `min` on numbers. The steps are R1, R3, R4, R1, then
`rw [Pi.inf_apply]` and `min_le_left`, the mirror images of R2 and R5.

```lean-goal
⊢ bill (cheapest p q) ≤ bill p
⊢ ∑ x, cheapest p q x ≤ ∑ x, p x
⊢ ∀ i ∈ Finset.univ, cheapest p q i ≤ p i
⊢ cheapest p q x ≤ p x
⊢ (p ⊓ q) x ≤ p x
⊢ min (p x) (q x) ≤ p x
```

**Shortcut.** `gcongr with i` does R3 and R4 in one step: it compares two expressions of the same shape by
comparing the parts that differ.

---

## Traps

- `rw [merge_apply]` before `intro i hi` fails: the `i` in `∑ i, …` or `∀ i ∈ …` is a bound variable, and
  `rw` cannot rewrite under it. Fix the slot first.
- `intro i` alone leaves `i ∈ Finset.univ → …` as the goal. Name the membership fact too (`intro i hi`),
  even though you never use it.
- `rw [Pi.sup_apply]` before `unfold merge` fails: `rw` does not look inside `merge`, so it sees no `⊔`.
- `simp` alone makes no progress on either theorem, because it does not unfold your definitions. Give it
  the names: `simp [merge]`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| replace a definition by its body | `unfold merge` / `unfold value` | R1 |
| `(f ⊔ g) i → max (f i) (g i)` | `rw [Pi.sup_apply]` | R2 |
| `∑ ≤ ∑` → term by term | `apply Finset.sum_le_sum` | R3 |
| fix one index of `∀ i ∈ s, …` | `intro i hi` | R4 |
| both of the last two in one step | `gcongr with i` | Part 2 |
| one slot of a merge | `rw [merge_apply]` | Part 1 |
| `a ≤ max a b` | `exact le_max_left _ _` | R5 |
| see the state | infoview | |
