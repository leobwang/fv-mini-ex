# E183 · Two-stage lookup with Option.bind: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** partial maps written as functions
`α → Option β`, and `Option.bind`, which chains two of them. No Mathlib.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (here always the **goal**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (for example `P : Option β → Prop`). The step changes only the part inside
  `P (…)`, wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{α β : Type}` are any types; in the exercise they are page numbers.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin 16` | the numbers 0 to 15; here, the guest-virtual pages |
| `Option Nat` | either `some n` for a number `n`, or `none` |
| `gpt : Fin 16 → Option Nat` | a partial map (the guest table): `gpt va = some g` is a hit, `gpt va = none` a page fault |
| `x.bind f` | `Option.bind x f`: if `x` is `some a`, the result is `f a`; if `x` is `none`, the result is `none` |
| `none.bind hpt` | `Option.bind none hpt`: the second lookup after the first one faulted |
| `∃ g, A g ∧ B g` | some `g` satisfies both `A g` and `B g` |

---

## Part 1 · `walk2_eq_some`

Statement: `walk2 gpt hpt va = some pa ↔ ∃ g, gpt va = some g ∧ hpt g = some pa`. In words: the two-stage walk
returns page `pa` exactly when the guest table gives some page `g` and the host table sends `g` to `pa`.

**R1 · `unfold D`** changes the **goal**: a defined name `D`, together with its arguments, is replaced by the
body of its definition. Placeholders: `(n : Nat)`, and `D` is the guide's `quarter`, defined by
`quarter n := (half n).bind half`.

| Before | After |
|---|---|
| `⊢ P (quarter n)` | `⊢ P ((half n).bind half)` |

**R2 · `rw [Option.bind_eq_some_iff]`** changes the **goal**. The lemma is
`x.bind f = some b ↔ ∃ a, x = some a ∧ f a = some b`: a chain returns `some b` exactly when the first step
returns some `a` and the second step sends that `a` to `b`. It is an `↔`, and `rw` replaces the left statement
by the right one. Placeholders: `{α β : Type} (x : Option α) (f : α → Option β) (b : β)`, with `P : Prop → Prop`.

| Before | After |
|---|---|
| `⊢ P (x.bind f = some b)` | `⊢ P (∃ a, x = some a ∧ f a = some b)` |

---

## Part 2 · `walk2_guest_fault`

Statement: if `h : gpt va = none`, then `walk2 gpt hpt va = none`. In words: when the guest table has no entry for
`va`, the whole walk faults, whatever the host table holds. Start with R1 as in Part 1.

**R3 · `rw [h]`** changes the **goal**: a lookup is replaced by its known result. Placeholders:
`{α β : Type} (t : α → Option β) (a : α) (r : Option β) (h : t a = r)`. In the exercise `r` is `none`.

| Before | After |
|---|---|
| `⊢ P (t a)` | `⊢ P r` |

**R4 · `rw [Option.bind_none]`** changes the **goal**. The lemma is `none.bind f = none`: when the first step
fails, `f` is never called. Placeholders: `{α β : Type} (f : α → Option β)`.

| Before | After |
|---|---|
| `⊢ P (none.bind f)` | `⊢ P none` |

### Worked combination (W1, on an object that is not the exercise's)

**W1: the first step succeeds.** Given `h : half n = some m`, use R1, R3, then the companion of R4,
`Option.bind_some : (some a).bind f = f a`. After the last `rw` both sides are the same, and `rw` closes such a
goal by itself:

```lean-goal
⊢ quarter n = half m
⊢ (half n).bind half = half m
⊢ (some m).bind half = half m
```

---

## Traps

- **Any `rw` before R1** fails with "Did not find an occurrence of the pattern". `rw` does not look inside the
  definition of `walk2`, so neither `gpt va` nor a `bind` is visible yet.
- **R4 before R3** fails with the same message: the first argument of the `bind` is still `gpt va`, not `none`.
- **`rfl` after the last `rw`** gives "No goals to be solved". When a rewrite makes both sides of an `=` or `↔` the
  same, `rw` closes the goal by itself.
- **`gpt va = none` is not an error state.** `gpt` is a total Lean function; "no entry" is the ordinary value `none`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| see the `bind` inside a definition | `unfold walk2` | R1 |
| `x.bind f = some b` → `∃ a, x = some a ∧ f a = some b` | `rw [Option.bind_eq_some_iff]` | R2 |
| put in a known lookup result | `rw [h]` | R3 |
| `none.bind f → none` | `rw [Option.bind_none]` | R4 |
| `(some a).bind f → f a` | `rw [Option.bind_some]` | W1 |
| see the state | infoview | |
