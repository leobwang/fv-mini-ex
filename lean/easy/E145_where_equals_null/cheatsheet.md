# E145 · WHERE x = NULL returns nothing: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `cases` on an `Option` (E016), your own inductive types
(E018) and `∀ x ∈ l` (E025). **New here:** `List.filter_eq_nil_iff`, and the way the SQL problems of the
databases topic model NULL:

- A **value** is `Val = Option ℤ`. `none` is NULL, `some a` is the integer `a`.
- A **truth value** is `TV = tt | ff | unk`: true, false, unknown. `ofBool` turns a `Bool` into `tt` or `ff`.
- A **comparison** with NULL on either side is `unk`, even NULL = NULL. Here the comparison is `eq3`.
- A **table** is a `List`, and **WHERE** keeps a row iff its condition is `tt`. It drops `ff` and `unk` alike.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` and `Q` are any statements about a value (`P : Option α → Prop`, `Q : α → Prop`).
- `{α γ : Type}` are any types. `[DecidableEq γ]` says Lean can compute whether two values of `γ` are equal;
  `ℕ`, `ℤ` and every type with `deriving DecidableEq` qualify.
- The guide's `Lamp = on | off | broken` and `relay` play the role of the exercise's `TV` and `eq3`.
- "no goals" means the tactic closed the goal.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Val` | `Option ℤ`: an integer or NULL |
| `none`, `some a` | NULL, the integer `a` |
| `.tt`, `TV.tt` | the same truth value; the infoview prints the long form |
| `eq3 x none` | the truth value of SQL's `x = NULL` |
| `a == b` | the `Bool` comparison of two integers |
| `R.filter p`, `List.filter p R` | the rows of `R` for which `p` returns `true`, in order |
| `decide (eq3 x none = TV.tt)` | the `Bool` saying whether the condition is `tt`; Lean adds `decide` because a filter's test returns a `Bool` |
| `¬decide (q) = true` | `decide q` is not `true`, that is, `q` does not hold |
| `val✝ : ℤ` | the integer inside `some`, with a name you cannot type (R1) |

---

## Part 1 · `eq3_null`

Statement: `eq3 x none = .unk` for every value `x`. In SQL, `x = NULL` is unknown whatever `x` is; with
`x = none` this says that NULL = NULL is unknown, not true. `eq3` is defined by cases on its first argument, so
split `x` (R1); then each case computes (R2).

**R1 · `cases o`** changes the **goal list and the context**: a `none` goal and a `some` goal. In the `some` goal
the context gains the value inside, printed `val✝`. Placeholders:
`{α : Type} (P : Option α → Prop) (o : Option α)`.

| Before | After |
|---|---|
| `o : Option α ⊢ P o` | `⊢ P none`, `val✝ : α ⊢ P (some val✝)` |

**R2 · `rfl`** **closes** an equation whose two sides compute to the same thing. A function defined by cases
computes once the argument it splits on starts with a constructor (`none` or `some _`). The other arguments
may stay variables. Placeholders: `(n : ℕ) (l : Lamp)`, with the guide's `relay (some _) l = l`.

| Before | After |
|---|---|
| `⊢ relay (some n) l = l` | no goals |

**W1 · a relay never changes the lamp** (guide W1): R1 gives these two goals, and R2 closes each.
`cases o <;> rfl` does both in one line.

```lean-goal
⊢ relay none l = l
⊢ relay (some val✝) l = l
```

---

## Part 2 · `where_eq_null`

Statement: `R.filter (fun x => eq3 x none = .tt) = []` for every table `R`: the query `WHERE x = NULL` returns
no rows, not even the rows where `x` is NULL. An empty filter means that no row passes the test (R3). Take one
row (R4). Its condition is `unk` by Part 1 (R5), and `unk` is not `tt` (R6). In SQL the test that finds the
NULL rows is `x IS NULL`.

**R3 · `rw [List.filter_eq_nil_iff]`** changes the **goal**. The lemma is
`List.filter p l = [] ↔ ∀ a ∈ l, ¬p a = true`. Placeholders: `{α : Type} (l : List α) (p : α → Bool)`.

| Before | After |
|---|---|
| `⊢ List.filter p l = []` | `⊢ ∀ a ∈ l, ¬p a = true` |

**R4 · `intro x hx`** changes the **goal and the context**. `∀ a ∈ l, Q a` is short for `∀ a, a ∈ l → Q a`, so it
takes two names: the element and the fact that it is in the list. Placeholders:
`{α : Type} (l : List α) (Q : α → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ a ∈ l, Q a` | `x : α, hx : x ∈ l ⊢ Q x` |

**R5 · `rw [hf]`** with `hf : ∀ y, f y = c` changes the **goal**: `f x` becomes `c`, here inside a `decide (…)`.
`hf` may be a theorem proved earlier, such as Part 1's, and `rw` finds the argument `x` by itself.
Placeholders: `{α γ : Type} [DecidableEq γ] (f : α → γ) (c d : γ) (x : α)`.

| Before | After |
|---|---|
| `⊢ ¬decide (f x = d) = true` | `⊢ ¬decide (c = d) = true` |

**R6 · `decide`** **closes** a goal that Lean can evaluate, provided the goal contains no variables. Two different
constructors of a type with `deriving DecidableEq` compare as unequal.

| Before | After |
|---|---|
| `⊢ ¬decide (Lamp.broken = Lamp.on) = true` | no goals |

**W2 · no number `n` has `n * 0 = 1`** (guide W2): R3, R4, R5 with the library's `Nat.mul_zero : n * 0 = 0`,
then R6 on the last line.

```lean-goal
⊢ List.filter (fun n => decide (n * 0 = 1)) l = []
⊢ ∀ a ∈ l, ¬decide (a * 0 = 1) = true
⊢ ¬decide (n * 0 = 1) = true
⊢ ¬decide (0 = 1) = true
```

---

## Traps

- `rfl` on `eq3 x none = TV.unk` before `cases x` fails ("not definitionally equal"): with `x` a variable, `eq3`
  cannot tell which of its lines applies.
- `rw [eq3_null]` before `intro` fails ("Did not find an occurrence of the pattern"): in `fun x => …` and
  `∀ a ∈ R, …` the row is a bound variable, and `rw` does not rewrite under a binder. Take a row first (R4).
- `decide` before `rw [eq3_null]` fails ("Expected type must not contain free variables"): the row `x` is still in
  the goal.
- `simp` alone stops at `∀ a ∈ R, ¬eq3 a none = TV.tt`: it knows R3 but not Part 1. `simp` does rewrite under
  binders, so `simp [eq3_null]` proves Part 2 in one step. `simp [eq3]` does not: it gets stuck on the `match`,
  as `rfl` does.
- `unk` is not `ff`. WHERE drops both, so the difference does not show here, but NOT turns `ff` into `tt` and leaves
  `unk` as `unk`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| split a value into NULL and an integer | `cases x` | R1 |
| a function by cases, applied to a constructor | `rfl` | R2 |
| the same tactic on both cases | `cases x <;> rfl` | W1 |
| `l.filter p = []` → no element passes | `rw [List.filter_eq_nil_iff]` | R3 |
| `∀ a ∈ l, …` → one element | `intro x hx` | R4 |
| use a proved equation `∀ y, f y = c` | `rw [eq3_null]` | R5 |
| a goal with no variables | `decide` | R6 |
| the filter goal in one step | `simp [eq3_null]` | Traps |
| see the state | infoview | |
