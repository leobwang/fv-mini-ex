# M243 · Three-valued logic collapses to Boolean logic without NULLs: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `cases` on an `Option` (E016), your own inductive
types (E018) and `∀ x ∈ l` (E025). E145 (`WHERE x = NULL` returns nothing) is a good warm-up: it uses the same
model of NULL.
**New here:** WHERE conditions as a datatype (*syntax*) with two evaluators (*meanings*), a proof by induction on
that syntax, and helper lemmas saying that a function carries one operation to another: here `ofBool` carries
`&&`, `||`, `!` to SQL's AND, OR, NOT. (In algebra such a function is called a *homomorphism*.)

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α β ι : Type}` are any types.
- "no goals" means that the tactic closed the goal.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

Some entries use toy objects, defined at the top of the guide:

| Toy object | It is | Its role in the exercise |
|---|---|---|
| `Src` = `base A`, `drop p e`, `both e₁ e₂` | expressions for sets of integers | `Cond n` |
| `den e`, `size e` | the set `e` stands for; its number of nodes, not counting `both` | the evaluators `eval3`, `eval2` |
| `mirror e` | `e` with the two sides of every `both` exchanged | none (W2 only) |
| `Lamp` = `on`, `off`, `broken` | the three states of a lamp | `TV` |
| `relay o l`, `wire l m` | functions given by cases | `eq3`, `TV.and`, `TV.or` |

## Reading the goals

| You see | It means |
|---|---|
| `Val` | `Option ℤ`: `none` is NULL, `some a` is the integer `a` |
| `r : Row n`, `r i` | a row with `n` columns, and its value in column `i`; `Fin n` is `{0, …, n - 1}` |
| `Option.getD (r i) 0`, `(some a).getD 0` | the integer in the value, or 0 if it is NULL. Both are the function `Option.getD` |
| `Option.isNone (r i)`, `none.isNone` | the `Bool` saying whether the value is NULL |
| `p.and q`, `p.not` with `p q : Cond n` | the *condition* `p AND q`, `NOT p`: syntax, still to be evaluated |
| `(eval3 p r).and (eval3 q r)` | `TV.and` of two *truth values*: SQL's AND table |
| `a && b`, `a \|\| b`, `!a` | and, or, not on `Bool` |
| `a == k` | the `Bool` comparison of two integers |
| `eval2 c fun i => Option.getD (r i) 0` | the `Bool` answer on the row of integers read from `r` |
| `decide (eval3 c r = TV.tt)` | the `Bool` saying whether the condition is `tt`; Lean adds `decide` because a filter's test returns a `Bool` |
| `.tt`, `TV.tt` | the same truth value; the infoview prints the long form |

---

## Part 1 · `eval3_collapse`

Statement: if no column of the row `r` is NULL, then SQL's answer `eval3 c r` is the `Bool` answer of `eval2`,
written as a truth value by `ofBool`. In particular it is never `unk`. The proof is an induction on the
condition `c` (R1). In the two leaves the row matters, and there the hypothesis `h` rules out NULL (R2–R5). In
the other three cases only the induction hypotheses and one helper lemma each are needed (R7, R8). The helpers
are finite tables (R6, R5).

### Induction on syntax

**R1 · `induction e with | base A => … | drop p e ih => … | both e₁ e₂ ih₁ ih₂ => …`** changes the **goal list
and the context**: one goal per constructor, and one induction hypothesis for each argument that is itself a
`Src`. The names after a constructor are its arguments, then the hypotheses. Placeholders:
`(P : Src → Prop) (e : Src)`.

| Before | After |
|---|---|
| `e : Src ⊢ P e` | `A : Set ℤ ⊢ P (Src.base A)`, `p : ℤ → Bool, e : Src, ih : P e ⊢ P (Src.drop p e)`, `e₁ e₂ : Src, ih₁ : P e₁, ih₂ : P e₂ ⊢ P (e₁.both e₂)` |

**R2 · `simp only [f]`** changes the **goal**: `f` applied to a constructor becomes the right side of that arm.
Applied to a variable, `f` stays as it is. List several functions to unfold them all. Placeholders:
`(e₁ e₂ : Src) (P : Set ℤ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (den (e₁.both e₂))` | `⊢ P (den e₁ ∩ den e₂)` by `simp only [den]` |

### The leaves: a value that may be NULL

**R3 · `cases hx : f i with | none => … | some a => …`** changes the **goal list and the context**: in the goal,
`f i` becomes `none` or `some a`, and `hx` records which case you are in. Placeholders:
`{ι α : Type} (f : ι → Option α) (i : ι) (P : Option α → Prop)`.

| Before | After |
|---|---|
| `⊢ P (f i)` | `hx : f i = none ⊢ P none`, `a : α, hx : f i = some a ⊢ P (some a)` |

**R4 · `exact absurd hx (h i)`** **closes** any goal, when one hypothesis is the negation of the other:
`absurd : A → ¬A → G`. Here `f i ≠ none` is `¬(f i = none)`. Placeholders:
`{ι α : Type} (f : ι → Option α) (i : ι) (G : Prop)`.

| Before | After |
|---|---|
| `h : ∀ (i : ι), f i ≠ none, hx : f i = none ⊢ G` | no goals |

**R5 · `rfl`** **closes** an equation whose two sides compute to the same term. A function defined by cases
computes once the argument it looks at starts with a constructor; the other arguments may stay variables.
`o.getD d` is such a function: `(some n).getD d` computes to `n`. Placeholders: `(n d : ℕ) (l : Lamp)`.

| Before | After |
|---|---|
| `⊢ relay (some n) l = relay (some ((some n).getD d)) l` | no goals |

### The helpers: a finite table

**R6 · `cases f x`** (without a name) changes the **goal list**: one goal per value, and **every** copy of `f x`
in the goal is replaced. `f x` may be a variable or a long term, as long as its type has finitely many
constructors: `Bool`, `TV`. Placeholders: `{α : Type} (f : α → Bool) (x : α) (P : Bool → Bool → Prop)`.

| Before | After |
|---|---|
| `⊢ P (f x) (f x)` | `⊢ P false false`, `⊢ P true true` |

### The other conditions: hypotheses, then a helper

**R7 · `rw [ih₁, ih₂]`** changes the **goal**: the left side of each hypothesis becomes its right side.
Placeholders: `{α β : Type} (f g : α → β) (op : β → β → β) (s t : α)`, `(ih₁ : f s = g s) (ih₂ : f t = g t)`.

| Before | After |
|---|---|
| `⊢ P (op (f s) (f t))` | `⊢ P (op (g s) (g t))` |

**R8 · `rw [L]`** with your own lemma `L : ∀ a b, op (j a) (j b) = j (m a b)` changes the **goal**: `j` moves to
the outside. `rw` finds `a` and `b` by itself, and they may be long terms. That is why `L` must be stated for all
`a` and `b`. When the two sides become the same, `rw` also closes the goal. Placeholders:
`{α β : Type} (j : α → β) (m : α → α → α) (op : β → β → β) (s t : α)`.

| Before | After |
|---|---|
| `⊢ P (op (j s) (j t))` | `⊢ P (j (m s t))` |

### Worked combinations (W1–W3, on objects that are not the exercise's)

**W1: a law about a finite table.** `wire l m = wire m l`: `cases l` (R6) gives three goals, `cases m` in each of
them gives nine, and `rfl` (R5) closes them all. In one line: `cases l <;> cases m <;> rfl`. The states after
`cases l`:

```lean-goal
⊢ wire Lamp.on m = wire m Lamp.on
⊢ wire Lamp.off m = wire m Lamp.off
⊢ wire Lamp.broken m = wire m Lamp.broken
```

**W2: induction on syntax.** `size (mirror e) = size e`. The case `both` needs a fact about `+` that the
induction hypotheses do not give; here the library has it, `Nat.add_comm : n + m = m + n`. `simp only` (R2),
`rw` with the hypotheses (R7), `rw` with the lemma (R8).

**W3: a value that is never `none`.** `some ((f i).getD 7) = f i` for `h : ∀ i, f i ≠ none`. After R3 the first
goal is false, but its hypotheses contradict each other (R4). The second holds by computation (R5):

```lean-goal
⊢ some (none.getD 7) = none
⊢ some ((some a).getD 7) = some a
```

---

## Part 2 · `where_collapse`

Statement: if no row of the table `R` has a NULL, then `WHERE c` returns the same rows, in the same order, with
either evaluator. So a database may use plain Boolean evaluation on columns declared `NOT NULL`. Compare the two
filters row by row (R9, R10), use Part 1 for that row (R11), and finish with R6 and R5.

**R9 · `apply List.filter_congr`** changes the **goal**. The lemma is
`(∀ x ∈ l, p x = q x) → List.filter p l = List.filter q l`: two tests that agree on the elements of `l` keep the
same elements. Placeholders: `{α : Type} (l : List α) (p q : α → Bool)`.

| Before | After |
|---|---|
| `⊢ List.filter p l = List.filter q l` | `⊢ ∀ x ∈ l, p x = q x` |

**R10 · `intro x hx`** changes the **goal and the context**. `∀ x ∈ l, Q x` is short for `∀ x, x ∈ l → Q x`, so it
takes two names. Placeholders: `{α : Type} (l : List α) (Q : α → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ x ∈ l, Q x` | `x : α, hx : x ∈ l ⊢ Q x` |

**R11 · `rw [L x (h x hx)]`** changes the **goal**: it rewrites with an equation that holds only under a
hypothesis, `L : ∀ x, A x → f x = g x`. `h : ∀ x ∈ l, A x` applied to `x` and `hx : x ∈ l` is a proof of `A x`.
Placeholders: `{α β : Type} (l : List α) (A : α → Prop) (f g : α → β) (P : β → Prop)`.

| Before | After |
|---|---|
| `h : ∀ x ∈ l, A x, x : α, hx : x ∈ l ⊢ P (f x)` | `⊢ P (g x)` |

**W4: two filters that agree on this list only** (guide W4). `n - 1 + 1 = n` is false for `n = 0` in `ℕ`, but the
list has no 0. R9, R10, then R11 with the library's `Nat.sub_one_add_one : n ≠ 0 → n - 1 + 1 = n`:

```lean-goal
⊢ List.filter (fun n => decide (n - 1 + 1 = 5)) l = List.filter (fun n => decide (n = 5)) l
⊢ ∀ x ∈ l, decide (x - 1 + 1 = 5) = decide (x = 5)
⊢ decide (n - 1 + 1 = 5) = decide (n = 5)
```

---

## Part 3 · `excluded_middle_fails`

Statement: there are a condition `c` and a row `r` on which `c OR NOT c` is not `tt`. `WHERE c OR NOT c` drops
this row. By Part 1 the row must contain a NULL. You choose the witnesses (R12), and Lean computes the rest (R13).

**R12 · `refine ⟨a, b, ?_⟩`** changes the **goal**: an `∃` with two variables becomes the statement about your two
witnesses. A witness may be a function, such as `fun _ => …`. Placeholders:
`{α β : Type} (Q : α → β → Prop) (a : α) (b : β)`.

| Before | After |
|---|---|
| `⊢ ∃ x y, Q x y` | `⊢ Q a b` |

**R13 · `decide`** **closes** a goal that Lean can evaluate, provided the goal contains no variables.

| Before | After |
|---|---|
| `⊢ wire Lamp.on Lamp.broken ≠ Lamp.on` | no goals |

**W5: a function as a witness** (guide W5). `∃ (f : ℕ → Lamp) (n : ℕ), wire (f n) (f (n + 1)) ≠ f n`: take the
function that is `on` at 0 and `off` elsewhere, and `n = 0`. Then `decide`.

---

## Part 4 · `de_morgan`

Statement: `NOT (p AND q)` and `(NOT p) OR (NOT q)` have the same truth value on every row. Part 1 does not help:
the row may contain NULLs, and then the values may be `unk`. But the law is a fact about the tables of `TV` alone.
Unfold `eval3` (R2) until only `eval3 p r` and `eval3 q r` are left, then try all 3 × 3 values as in W1
(R6, R5). No induction is needed.

---

## Traps

- `aesop`, `grind` and `try?` are banned here, because the induction, the helpers and the case splits are the point of
  the exercise. `induction c <;> aesop (add norm simp [eval3, eval2, eq3, ofBool, TV.and, TV.or, TV.not])` proves
  Part 1 in one line, and `grind [eval3, TV.and.eq_def, TV.or.eq_def, TV.not.eq_def]` proves Part 4. (`TV.and.eq_def`
  is the equation that unfolds `TV.and` to its whole `match`.)
- Compute before you split (R2 before R3). While the goal says `eval3 (Cond.isNull i) r`, the value `r i` is hidden
  inside it. `cases hr : r i` then changes only the context, and `rfl` fails ("not definitionally equal").
- `cases r i` without `hr :` leaves the NULL goal `ofBool none.isNone = ofBool false`, which is false, and nothing
  in the context says that this case is impossible (R3).
- `rw [ihp]` before `simp only [eval3, eval2]` fails with "Did not find an occurrence of the pattern": the goal
  contains `eval3 (p.and q) r`, not yet `eval3 p r`.
- Without the helpers, `simp only [eval3, eval2, ihp, ihq]` stops at `(ofBool (…)).and (ofBool (…)) = ofBool (… && …)`.
  `rfl` fails there, because neither `Bool` is a literal `true` or `false`, so nothing computes.
- `rw [eval3_collapse]` before `apply List.filter_congr` fails with "Did not find an occurrence of the pattern": the row
  is bound by `fun r => …`, and `rw` does not rewrite under a binder.
- In `where_collapse`, `eval3_collapse c r h` is an "Application type mismatch": `h` is about all rows of the table. The
  proof for this row is `h r hr` (R11).
- In Part 3, `decide` before `refine` fails with "failed to synthesize Decidable": Lean cannot search through all
  conditions and rows. `IS NULL` is a bad choice of condition: it is never unknown, so `decide` reports that the
  statement "is false".
- SQL: the 0 in `getD 0` is never used on a row without NULLs. On a row with a NULL, `eval2` would read it as 0, and
  `x = 0` would be true instead of unknown.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a condition | `induction c with \| eqC i k => … \| and p q ihp ihq => …` | R1 |
| evaluate a constructor | `simp only [eval3, eval2]` | R2 |
| NULL or integer, and remember which | `cases hr : r i with \| none => … \| some a => …` | R3 |
| contradictory hypotheses | `exact absurd hr (h i)` | R4 |
| both sides compute to the same term | `rfl` | R5 |
| try every value of a term | `cases f x` | R6 |
| a law about a finite table | `cases a <;> cases b <;> rfl` | R6, R5 |
| use the induction hypotheses | `rw [ihp, ihq]` | R7 |
| move `ofBool` to the outside | `rw [helper]` | R8 |
| two filters of one list | `apply List.filter_congr`, `intro r hr` | R9, R10 |
| rewrite with a theorem that has a hypothesis | `rw [L r (h r hr)]` | R11 |
| `∃ x y, …` | `refine ⟨a, b, ?_⟩` | R12 |
| a goal with no variables | `decide` | R13 |
| see the state | infoview | |
