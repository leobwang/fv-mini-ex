# M242 · NOT IN with a NULL in the subquery returns no rows: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `cases` on an `Option` (E016), your own inductive
types (E018) and `∀ x ∈ l` (E025). E145 (`WHERE x = NULL` returns nothing) is a good warm-up: it uses the same
model of NULL.
**New here:** SQL's OR and NOT on three truth values, `NOT IN` as a recursive function on the subquery's rows,
and a proof by induction on those rows.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. `[Decidable p]` says that Lean can
  compute whether `p` holds; equations in `ℕ`, `ℤ` or a type with `deriving DecidableEq` qualify.
- "no goals" means that the tactic closed the goal.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

Some entries use toy objects, defined at the top of the guide:

| Toy object | It is | Its role in the exercise |
|---|---|---|
| `Lamp` = `on`, `off`, `broken` | the three states of a lamp | `TV` |
| `repair l`, `wire l l'` | functions on lamps, given by a table | `TV.not`, `TV.or` |
| `light b` | the lamp driven by a `Bool` | `ofBool` |
| `power o` | a lamp fed by an `Option ℕ`; never `on` | `TV.not (eq3 x none)` |
| `total l` | the sum of a list | the recursive function `in3 x` |

## Reading the goals

| You see | It means |
|---|---|
| `Val` | `Option ℤ`: `none` is NULL, `some a` is the integer `a` |
| `.tt`, `TV.tt` | the same truth value; the infoview prints the long form |
| `eq3 x s` | the truth value of SQL's `x = s` |
| `(eq3 x s).not` | `TV.not (eq3 x s)`: the truth value of `NOT (x = s)`, that is, of `x <> s` |
| `(eq3 x s).or (in3 x S)` | `TV.or (eq3 x s) (in3 x S)`: `x = s OR x IN (S)` |
| `s :: S` | the list with first row `s` and remaining rows `S` |
| `S.map some`, `List.map some S` | the integers of `S` as SQL values, none of them NULL |
| `a ∉ S`, `a ≠ b` | `¬(a ∈ S)`, `¬(a = b)`; both are also functions into `False` |
| `a == b` | the `Bool` comparison of two integers |
| `decide (q)` | the `Bool` that is `true` exactly when `q` holds |
| `val✝` | a variable that `cases` introduced and you did not name |

---

## Part 1 · `not_in_null`

Statement: if `none ∈ S`, then `R.filter (fun x => notIn3 x S = .tt) = []` for every table `R`. With one NULL
`s` in `S`, `x = s` is unknown, so the OR over `S` is true or unknown, never false. Its NOT is then false or
unknown, never true, and WHERE drops the row. The proof has three layers: one row of `S` (`notIn3_cons`,
R1–R3), all rows of `S` (`notIn3_ne_tt`, R4–R9), the filter (R10–R12).

### The helper `notIn3_cons`: a table of truth values

**R1 · `simp only [f]`** changes the **goal**: it replaces `f` by its definition. A recursive function unfolds
where its argument is a constructor such as `n :: l`; it stays where the argument is a variable.
Placeholders: `(n : ℕ) (l : List ℕ) (P : ℕ → Prop)`.

| Before | After `simp only [total]` |
|---|---|
| `⊢ P (total (n :: l))` | `⊢ P (n + total l)` |

**R2 · `cases f x`** changes the **goal list**: one goal per constructor of the type of `f x`, which need not be
a variable. Every copy of `f x` in the goal is replaced. Use it when the proof depends only on the value of `f x`,
not on `f` or `x`. Placeholders: `{α : Type} (f : α → Lamp) (x : α) (P : Lamp → Prop)`.

| Before | After |
|---|---|
| `⊢ P (f x)` | `⊢ P Lamp.on`, `⊢ P Lamp.off`, `⊢ P Lamp.broken` |

**R3 · `decide`** **closes** a goal that Lean can evaluate, provided the goal contains no variables. `↔`, `∧`, `¬`
and equations in a type with `deriving DecidableEq` are fine.

| Before | After |
|---|---|
| `⊢ repair (wire Lamp.off Lamp.broken) = Lamp.on ↔ Lamp.off = Lamp.on ∧ Lamp.broken = Lamp.on` | no goals |

### The helper `notIn3_ne_tt`: induction with a membership fact

**R4 · `induction l with | nil => … | cons b l ih => …`** changes the **goal list and the context**. A hypothesis
`h : a ∈ l` mentions `l`, so Lean carries it along. Each goal has its own version of `h`, and `ih` is an
implication: to use it, you must first show `a ∈ l`. In the guide the arms are `?_` so that both goals stay open.
Placeholders: `{α : Type} (a : α) (P : List α → Prop) (l : List α) (h : a ∈ l)`.

| Before | After |
|---|---|
| `l : List α, h : a ∈ l ⊢ P l` | `h : a ∈ [] ⊢ P []`, `b : α, l : List α, ih : a ∈ l → P l, h : a ∈ b :: l ⊢ P (b :: l)` |

**R5 · `cases h`** with `h : a ∈ []` **closes** the goal, whatever it is: the empty list has no members.
Placeholders: `{α : Type} (a : α) (G : Prop)`.

| Before | After |
|---|---|
| `h : a ∈ [] ⊢ G` | no goals |

**R6 · `intro h`** on `a ≠ b` changes the **goal and the context**: `a ≠ b` is short for `a = b → False`.
Placeholders: `{α : Type} (a b : α)`.

| Before | After |
|---|---|
| `⊢ a ≠ b` | `h : a = b ⊢ False` |

**R7 · `rw [e] at h`, then `obtain ⟨h1, h2⟩ := h`** changes the **context**. `e` may be a lemma you proved, and `rw`
accepts `↔` as it accepts `=`. Placeholders: `(A B C G : Prop) (e : A ↔ B ∧ C)`.

| Before | After `rw [e] at h` | After `obtain ⟨h1, h2⟩ := h` |
|---|---|---|
| `h : A ⊢ G` | `h : B ∧ C ⊢ G` | `h1 : B, h2 : C ⊢ G` |

**R8 · `rcases List.mem_cons.mp h with rfl | h'`** changes the **goal list and the context**. The lemma is
`a ∈ b :: l ↔ a = b ∨ a ∈ l`, and `.mp` is its left-to-right direction. The pattern `rfl` uses the equation
`a = b` at once: below, `a` takes the place of `b` everywhere. Placeholders:
`{α : Type} (a b : α) (l : List α) (P : α → Prop)`.

| Before | After |
|---|---|
| `h : a ∈ b :: l ⊢ P b` | `h : a ∈ a :: l ⊢ P a`, `h : a ∈ b :: l, h' : a ∈ l ⊢ P b` |

**R9 · `cases h`** with `h` an equation between two different constructors **closes** the goal. Lean computes both
sides first, which works only if every `match` sees a constructor. So split the variable first (`cases o`), then
use `cases h` in each goal, here `Lamp.broken = Lamp.on` and `Lamp.off = Lamp.on` once computed. Placeholders:
`(o : Option ℕ)`.

| Before | After `cases o` | After `cases h` in each |
|---|---|---|
| `o : Option ℕ, h : power o = Lamp.on ⊢ False` | `h : power none = Lamp.on ⊢ False`, `val✝ : ℕ, h : power (some val✝) = Lamp.on ⊢ False` | no goals |

### The theorem: an empty filter

**R10 · `rw [List.filter_eq_nil_iff]`** changes the **goal**. The lemma is
`List.filter p l = [] ↔ ∀ a ∈ l, ¬p a = true`. Placeholders: `{α : Type} (l : List α) (p : α → Bool)`.

| Before | After |
|---|---|
| `⊢ List.filter p l = []` | `⊢ ∀ a ∈ l, ¬p a = true` |

**R11 · `intro x hx`** changes the **goal and the context**. `∀ a ∈ l, Q a` is short for `∀ a, a ∈ l → Q a`, so it
takes two names. Placeholders: `{α : Type} (l : List α) (Q : α → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ a ∈ l, Q a` | `x : α, hx : x ∈ l ⊢ Q x` |

**R12 · `rw [decide_eq_true_eq]`** changes the **goal**. The lemma is `(decide p = true) = p`. A filter's test
returns a `Bool`, so Lean wraps a proposition in `decide (…)`; this lemma takes it out again. Placeholders:
`(p : Prop) [Decidable p] (P : Prop → Prop)`.

| Before | After |
|---|---|
| `⊢ P (decide p = true)` | `⊢ P p` |

### Worked combinations (W1, W2, W4, on objects that are not the exercise's)

**W1: a fact about a table.** `repair (wire (f n) (g n)) ≠ .broken` for any two rows of lamps `f`, `g`: R2 on
`f n`, R2 on `g n`, R3 on all nine goals.

**W2: induction with a membership fact.** `n ∈ l → n ≤ total l`: R4, then R5 for the empty list. For
`m :: l`, R1 and R8 give two goals, `n` being the head or in the tail; `ih h'` is the fact about the tail.

**W4: an empty filter.** No natural number is below 0. R10, R11, R12, then a library fact:

```lean-goal
⊢ List.filter (fun n => decide (n < 0)) l = []
⊢ ∀ a ∈ l, ¬decide (a < 0) = true
⊢ ¬decide (n < 0) = true
⊢ ¬n < 0
```

---

## Part 2 · `not_in_iff`

Statement: `notIn3 (some a) (S.map some) = .tt ↔ a ∉ S` for an integer `a` and a list `S` of integers. Without
NULLs, `NOT IN` means what it says. This also shows that Part 1 is about NULL: `notIn3` is not a function that
is never `tt`. The helper `not_eq3` handles one integer of `S` (R1, R13, R14); `notIn3_cons` from Part 1 and the
induction hypothesis do the rest (R4, R15, R16).

**R13 · `cases h : e`** changes the **goal list and the context**: like R2, and in each goal `h` records the value
that `e` had. Placeholders: `(m n : ℤ) (P : Bool → Prop)`.

| Before | After |
|---|---|
| `⊢ P (m == n)` | `h : (m == n) = false ⊢ P false`, `h : (m == n) = true ⊢ P true` |

**R14 · `simp at h`, then `simp [f, h]`** changes the **context**, then **closes** the goal. `simp at h` turns the
`Bool` fact into a statement about `m` and `n`; `simp [f, h]` computes `f` and uses `h`. **`simp_all [f]`** does
both: it simplifies all hypotheses and the goal, and uses each hypothesis in the others. With no hypothesis to
use, `simp [f]` is enough to compute a goal such as `total [] = 0`. Placeholders: `(m n : ℤ)`.

| Before | After `simp at h` | After `simp [light, h]` |
|---|---|---|
| `h : (m == n) = false ⊢ light false = Lamp.on ↔ m = n` | `h : ¬m = n ⊢ light false = Lamp.on ↔ m = n` | no goals |

**R15 · `rw [List.map_cons]`** changes the **goal**. The lemma is
`List.map f (a :: l) = f a :: List.map f l`. It brings `::` to the outside, where a lemma about `s :: S` can see
it. Placeholders: `{α β : Type} (f : α → β) (a : α) (l : List α) (P : List β → Prop)`.

| Before | After |
|---|---|
| `⊢ P (List.map f (a :: l))` | `⊢ P (f a :: List.map f l)` |

**R16 · `rw` with several `↔` facts** changes the **goal**, then **closes** it. `rw` tries `rfl` after its last step,
so a goal `A ↔ B` closes as soon as both sides are the same. `not_or` is `¬(p ∨ q) ↔ ¬p ∧ ¬q`. Placeholders:
`{α : Type} (a b : α) (l : List α) (A B : Prop) (e : A ↔ a ≠ b ∧ B) (ih : B ↔ a ∉ l)`.

| After | The goal is |
|---|---|
| (start) | `⊢ A ↔ a ∉ b :: l` |
| `rw [e]` | `⊢ a ≠ b ∧ B ↔ a ∉ b :: l` |
| `rw [ih]` | `⊢ a ≠ b ∧ a ∉ l ↔ a ∉ b :: l` |
| `rw [List.mem_cons]` | `⊢ a ≠ b ∧ a ∉ l ↔ ¬(a = b ∨ a ∈ l)` |
| `rw [not_or]` | closed |

### Worked combinations (W3, W5)

**W3: an equivalence by induction, closed by `rw` alone.** `total l = 0 ↔ ∀ n ∈ l, n = 0`. The empty list is
`simp [total]` (R14). For `m :: l`, one `rw` unfolds `total`, splits the sum, uses `ih`, and rewrites the right
side with `List.forall_mem_cons : (∀ x ∈ a :: l, p x) ↔ p a ∧ ∀ x ∈ l, p x` (R16).

**W5: a test on two integers.** `light (m == n) = .on ↔ m = n`: R13, then `simp_all [light]` in both goals (R14).

---

## Traps

- `grind` and `try?` are banned here, because the induction is the point of the exercise and `grind` closes its cases.
  `induction S <;> simp_all [notIn3, in3, eq3, TV.or, TV.not, ofBool] <;> grind` proves both theorems.
- Unfold before you split (R1 before R2). While the goal says `notIn3 x (s :: S)`, the terms `eq3 x s` and `in3 x S`
  are hidden inside it, so `cases` does not replace them, and `decide` then fails with "Expected type must not
  contain free variables".
- `cases h1` on `h1 : (eq3 x none).not = TV.tt` fails with "Dependent elimination failed" while `x` is a variable.
  `eq3` looks at its first argument first, so split `x` (R9).
- `rw [decide_eq_true_eq]` before `intro x hx` fails with "Did not find an occurrence of the pattern": `rw` does not
  rewrite under `∀`. Without that `rw`, `exact notIn3_ne_tt x S hS` fails with "Type mismatch", because the goal
  still has the `decide`. (`simp [notIn3_ne_tt, hS]` does the whole filter part in one step.)
- `rw [notIn3_cons]` before `rw [List.map_cons]`, or `rw [ih]` before `rw [notIn3_cons]`, fails with "Did not find an
  occurrence of the pattern": the goal must literally contain `notIn3 _ (_ :: _)`, or the left side of `ih`.
- After `cases a == b` without `h :`, `simp_all` stops at the goals `¬a = b` and `a = b`, with nothing to prove them
  from (R13).
- In the empty case of `not_in_iff`, `decide` fails: `a` is still a variable. Use `simp` (R14). Give it all
  three definitions: `simp [notIn3, in3]` leaves `TV.ff.not = TV.tt` unsolved, because `TV.not` is not unfolded.
- SQL: on an empty `S`, `NOT IN` is true for every `x`, even for NULL. If `S` has a row and `x` is NULL, it is
  unknown. So `not_in_iff` needs both `x` and `S` free of NULLs.
- SQL: the usual repair is `WHERE y IS NOT NULL` inside the subquery, or `NOT EXISTS` instead of `NOT IN`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a definition | `simp only [names]` | R1 |
| try every value of a term | `cases f x` | R2 |
| a goal with no variables | `decide` | R3 |
| a table with two unknown entries | `cases f x <;> cases g y <;> decide` | R2, R3 |
| induction on a list | `induction S with \| nil => … \| cons s S ih => …` | R4 |
| `a ∈ []` in the context | `cases h` | R5 |
| prove `a ≠ b` | `intro h` | R6 |
| use `A ↔ B ∧ C` on `h : A` | `rw [e] at h`, `obtain ⟨h1, h2⟩ := h` | R7 |
| `a ∈ b :: l` → head or tail | `rcases List.mem_cons.mp h with rfl \| h'` | R8 |
| an impossible equation | `cases o <;> cases h` | R9 |
| `l.filter p = []` → no element passes | `rw [List.filter_eq_nil_iff]`, `intro x hx` | R10, R11 |
| `decide p = true` → `p` | `rw [decide_eq_true_eq]` | R12 |
| split and remember the value | `cases h : a == b` | R13 |
| compute and use the hypotheses | `simp_all [names]` | R14 |
| `(a :: l).map f` → `f a :: l.map f` | `rw [List.map_cons]` | R15 |
| both sides of `↔` to the same statement | `rw [e, ih, List.mem_cons, not_or]` | R16 |
| see the state | infoview | |
