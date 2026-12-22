# E146 · Trivial functional dependencies hold: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `intro`, `exact` and `have`.
**New here:** the database topic's model of functional dependencies, which the later dependency problems
reuse: attributes are a type `A`, attribute sets are `Finset A`, a tuple is a function `A → V`, and a
relation is a `Set (A → V)`, finite or not. On the Lean side: `∀ x ∈ S, …` over a finite set, and `S ⊆ T`
used as a function.

## How to read an entry

Each entry is one tactic. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P : α → Prop` is any property of an element, and `G : Prop` is any goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type.
- `Below S f c` is the guide's own predicate, `∀ x ∈ S, f x ≤ c`: `c` is an upper bound for `f` on `S`. It
  stands in for the exercise's definitions, which are also `∀` statements behind a name.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `A`, `V` | the type of attributes (column names) and the type of values |
| `t : A → V` | a tuple (row); `t a` is its value in column `a` |
| `R : Set (A → V)` | a relation (table): a set of tuples |
| `X Y : Finset A` | finite sets of attributes |
| `Agree X t u` | `∀ a ∈ X, t a = u a`: the two rows are equal in every column of `X` |
| `SatFD R X Y` | the functional dependency X → Y holds in `R`: rows of `R` that agree on `X` agree on `Y` |
| `∀ x ∈ S, P x` | short for `∀ x, x ∈ S → P x` |
| `Y ⊆ X` | every element of `Y` is in `X` |

---

## Part 1 · `trivial_fd_holds`

Statement: if `Y ⊆ X`, then `SatFD R X Y` for every relation `R`. Rows that agree on all of `X` agree on
any part of `X`. For example, with columns `name` and `city`, {name, city} → {city} holds in every table.
Open both definitions with `intro`, then feed the hypotheses to each other.

### Opening the goal

**R1 · `intro x hx`** on a bounded `∀` changes the **goal and the context**: `x` and its membership proof
`hx` enter the context. It takes two names, because `∀ x ∈ S, P x` is `∀ x, x ∈ S → P x`.
Placeholders: `{α : Type} (S : Finset α) (P : α → Prop)`; `S` may also be a `Set α`, as `R` is in `SatFD`.

| Before | After |
|---|---|
| `⊢ ∀ x ∈ S, P x` | `x : α, hx : x ∈ S ⊢ P x` |

**R2 · `intro x hx`** on a defined predicate changes the **goal and the context** in the same way. The goal
does not start with `∀`, but `intro` unfolds the name to find one. Placeholders:
`{α : Type} (S : Finset α) (f : α → ℤ) (c : ℤ)`.

| Before | After |
|---|---|
| `⊢ Below S f c` | `x : α, hx : x ∈ S ⊢ f x ≤ c` |

### Using the hypotheses

**R3 · `have hT := hST hx`** changes the **context**: it adds `hT : x ∈ T`. A proof of `S ⊆ T` is a function
from proofs of `x ∈ S` to proofs of `x ∈ T`. Its argument `x` is implicit, so you give only `hx`.
Placeholders: `{α : Type} (S T : Finset α) (x : α)`.

| Before | After |
|---|---|
| `hST : S ⊆ T, hx : x ∈ S ⊢ G` | `hT : x ∈ T ⊢ G` |

**R4 · `have e := h x hx`** changes the **context**: it adds the fact that `h` gives for `x`. A proof of a
`∀ x ∈ S, …` statement, even behind a name, is a function of the element and its membership proof. Here `x`
is explicit, so you give both. If the fact is the goal itself, write `exact h x hx`. Placeholders:
`{α : Type} (S : Finset α) (f : α → ℤ) (c : ℤ) (x : α)`.

| Before | After |
|---|---|
| `h : Below S f c, hx : x ∈ S ⊢ G` | `e : f x ≤ c ⊢ G` |

**W1 · a bound on `T` gives any larger bound on a part `S` of `T`** (guide W1): `intro x hx` (R2),
`have hT := hST hx` (R3), `have e := h x hT` (R4), then `exact le_trans e hcd`.

| Start | After R2 | After R3 | After R4 |
|---|---|---|---|
| `⊢ Below S f d` | `x : α, hx : x ∈ S ⊢ f x ≤ d` | `hT : x ∈ T ⊢ f x ≤ d` | `e : f x ≤ c ⊢ f x ≤ d` |

---

## Traps

- `hYX a haY` fails: the element is implicit in `⊆` (R3). Write `hYX haY`. In `h a haX` it is explicit (R4).
- `h a haY` fails with a type mismatch: `h` needs `a ∈ X`, and `haY` says `a ∈ Y`. Use `hYX` first.
- The proof never uses `t ∈ R` or `u ∈ R`. That is expected: a trivial dependency holds for any two tuples,
  so it says nothing about `R`. You still have to introduce both proofs to get past them.
- X → Y in the text is a functional dependency between attribute sets, not Lean's `→`. In Lean it is
  written `SatFD R X Y`.
- `simp` and `aesop` do not unfold `SatFD` or `Agree` by themselves. `intro` does.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| open `∀ x ∈ S, …` | `intro x hx` | R1 |
| open `SatFD R X Y` | `intro t ht u hu h` | R1, R2 |
| open `Agree Y t u` | `intro a haY` | R1, R2 |
| `a ∈ Y` to `a ∈ X`, from `hYX : Y ⊆ X` | `have haX := hYX haY` | R3 |
| use `h : Agree X t u` at `a` | `h a haX` | R4 |
| see the state | infoview | |
