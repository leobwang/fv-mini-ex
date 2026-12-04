# H203 · Race freedom in a barrier interval implies schedule independence: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `rw`, `simp`, `exact`, `have`, `refine`, lists and
`::`. **New here:** the race-free ⇒ schedule-independent lemma behind GPUVerify's two-thread
reduction, for one barrier interval; shared memory as a
function `ℕ → ℤ` changed by `Function.update`; a structure with a proof field (`Op.dep`); induction on
a list generalizing the memory; induction on an inductive relation (`Interleave`); and a concrete
counterexample built from two derivations of that relation.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders: `(m : ℕ → ℤ)` is a memory, `(s : Finset ℕ)` a finite set of
  addresses, `(xs : List ℤ)` a list.
- The guide's stand-ins are not the exercise's objects: `bump` (increment one address), `Probe` (reads one
  address), `addAll` (a 1-D accumulator loop, a toy thread) and `Pick` (the sublist relation, a toy
  inductive relation with `nil`/`keep`/`drop`).
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `m : ℕ → ℤ` | shared memory: address ↦ value |
| `Function.update m a v` | the memory `m` with address `a` set to `v`; every other address unchanged |
| `Function.update m a v b` | that memory read at address `b` |
| `x.wr`, `x.rd`, `x.f m` | the address instruction `x` writes, the addresses it reads, the value it computes from `m` |
| `x.run m` | `m` after executing `x`: `Function.update m x.wr (x.f m)` |
| `runP p m` | `m` after running the instruction list `p` left to right |
| `a ∈ s`, `a ∉ s` | membership in a `Finset` (or a `List`); `a ∉ s` is `a ∈ s → False` |
| `∀ x ∈ p, G x` | for every element `x` of the list `p`, `G x` |
| `x :: p` | the list with head `x` and tail `p` |
| `x_1` | a bound variable Lean renamed because `x` is already in the context |
| `p✝`, `l✝` | a name Lean made inaccessible: after `induction`, the theorem's original lists, which the case's own lists replace |
| `case h`, `case left` | the name of a goal: a side goal of `rw`, or one constructor's case of `induction` |
| `Interleave p q z` | `z` is one schedule of thread 0's `p` and thread 1's `q` (each in program order) |
| `RaceFree p q` | for every `x ∈ p` and `y ∈ q`: `x.wr ≠ y.wr`, and neither writes an address the other reads (`x.wr ∉ y.rd`, `y.wr ∉ x.rd`) |

---

## Part 1 · `f_run_of_not_mem` (milestone 1)

Statement: if `x` writes no address that `y` reads (`x.wr ∉ y.rd`), then `y` computes the same value after
`x` ran as before: `y.f (x.run m) = y.f m`. The proof uses `y.dep` with the memories `x.run m` and `m`.

**R5 · `apply pr.only`** changes the **goal**. A proof field of a structure is a lemma about each value of
the structure: `pr.only : ∀ m m', m pr.src = m' pr.src → pr.val m = pr.val m'`. `apply` matches its
conclusion with the goal, reads `m`, `m'` off the goal, and leaves its hypothesis. Placeholders:
`(pr : Probe) (m m' : ℕ → ℤ)`. In the exercise `apply y.dep` leaves "`x.run m` and `m` agree on `y.rd`",
`∀ a ∈ y.rd, x.run m a = m a`.

| Before | After |
|---|---|
| `⊢ pr.val m = pr.val m'` | `⊢ m pr.src = m' pr.src` |

**R6 · `intro a ha`** changes the **goal and the context**: `∀ a ∈ s, G a` is `∀ a, a ∈ s → G a`, so it
introduces two names. Placeholders: `(s : Finset ℕ) (m m' : ℕ → ℤ)`.

| Before | After |
|---|---|
| `⊢ ∀ a ∈ s, m a = m' a` | `a : ℕ, ha : a ∈ s ⊢ m a = m' a` |

**R1 · `unfold d at h ⊢`** changes the **goal and the context**: every `d …` in `h` and in the goal is replaced
by `d`'s body. Without `at`, only the goal changes. Placeholders: `bump m a := Function.update m a (m a + 1)`,
`(m : ℕ → ℤ) (a : ℕ)`. In Part 1, `unfold Op.run` turns the goal into
`Function.update m x.wr (x.f m) a = m a`.

| Before | After |
|---|---|
| `hq : Q (bump m a) ⊢ P (bump m a)` | `hq : Q (Function.update m a (m a + 1)) ⊢ P (Function.update m a (m a + 1))` |

**R2 · `rw [Function.update_of_ne]`** changes the **goal list**. The lemma is
`Function.update_of_ne : b ≠ a → Function.update m a v b = m b`: reading the update at another address gives the
old value. The main goal is rewritten, and the side goal `b ≠ a` comes after it. Placeholders:
`(m : ℕ → ℤ) (a b : ℕ) (v : ℤ)`. In Part 1 the main goal becomes `m a = m a`, which `rw` closes by itself, so
only the side goal `a ≠ x.wr` is left.

| Before | After |
|---|---|
| `⊢ P (Function.update m a v b)` | `⊢ P (m b)`, `⊢ b ≠ a` |

**R7 · `rintro rfl`** changes the **goal and the context**. `a ≠ b` means `a = b → False`; `rintro rfl`
introduces the equation and substitutes it at once, so one of the two names disappears and the goal is
`False`. Placeholders: `(s : Finset ℕ) (a b : ℕ)`. In Part 1 the equation is `a = x.wr`; `x.wr` is not a
variable, so `a` is the one replaced, and `ha` becomes `x.wr ∈ y.rd`.

| Before | After |
|---|---|
| `ha : a ∈ s, hb : b ∉ s ⊢ a ≠ b` | `ha : a ∈ s, hb : a ∉ s ⊢ False` |

**R8 · `exact hb hin`** **closes** `False`: `hb : b ∉ s` is a function from `b ∈ s` to `False`, so applying it to
`hin : b ∈ s` proves `False`. Placeholders: `(s : Finset ℕ) (b : ℕ)`.

| Before | After |
|---|---|
| `hb : b ∉ s, hin : b ∈ s ⊢ False` | closed |

---

## Part 2 · `op_comm` (milestone 2)

Statement: two instructions with disjoint footprints (`x.wr ≠ y.wr`, `x.wr ∉ y.rd`, `y.wr ∉ x.rd`) commute:
`y.run (x.run m) = x.run (y.run m)`. Get `e1 : y.f (x.run m) = y.f m` and `e2 : x.f (y.run m) = x.f m` from
milestone 1, unfold `Op.run` in `e1`, `e2` and the goal **together** (R1), rewrite with `e1`, `e2`, and swap the
two updates (R4).

**R4 · `rw [Function.update_comm hab]`** changes the **goal**. The lemma is
`Function.update_comm : a ≠ b → update (update m a v) b w = update (update m b w) a v`: two updates at different
addresses can be done in either order. Giving `hab : a ≠ b` fixes which address is inner. Placeholders:
`(m : ℕ → ℤ) (a b : ℕ) (v w : ℤ) (hab : a ≠ b)`. In Part 2, after `rw [e1, e2]` both sides are two updates;
`Function.update_comm h1` (with `h1 : x.wr ≠ y.wr`) matches only the left side (inner update at `x.wr`, outer at
`y.wr`), turns it into the right side, and the rewrite closes the goal.

| Before | After |
|---|---|
| `⊢ P (Function.update (Function.update m a v) b w)` | `⊢ P (Function.update (Function.update m b w) a v)` |

---

## Part 3 · `op_past` (milestone 3)

Statement: if `y` has disjoint footprints with every instruction of `p`, then running `y` before `p` or after
`p` gives the same memory: `runP p (y.run m) = y.run (runP p m)`. Induction on `p`, generalizing `m`.

**R11 · `induction xs generalizing a with | nil => ?_ | cons x xs ih => ?_`** changes the **goal list**: one goal
for `[]` and one for `x :: xs`, where `ih` is the statement for `xs`. `generalizing a` makes `ih` hold for
**every** `a`, which the `cons` goal needs because the tail runs from a different accumulator (in the exercise:
from a different memory). Placeholders: `(P : List ℤ → ℤ → Prop) (xs : List ℤ) (a : ℤ)`. In Part 3 `ih` has
one more premise than the table shows: `h` mentions `p`, so `induction` takes it along (as in R14), and `ih` is
`(∀ x ∈ p, x.wr ≠ y.wr ∧ x.wr ∉ y.rd ∧ y.wr ∉ x.rd) → ∀ (m : ℕ → ℤ), runP p (y.run m) = y.run (runP p m)`:
feed it `h` restricted to the tail (R13) before using it.

| Before | After |
|---|---|
| `xs : List ℤ, a : ℤ ⊢ P xs a` | `a : ℤ ⊢ P [] a`, `ih : ∀ (a : ℤ), P xs a, a : ℤ ⊢ P (x :: xs) a` |

**R12 · `obtain ⟨h1, h2⟩ := h x List.mem_cons_self`** changes the **context**: it uses a fact about every element
of `x :: xs` at the head and splits the `∧`. `List.mem_cons_self : x ∈ x :: xs` (both arguments implicit).
Placeholders: `(P Q : ℤ → Prop) (x : ℤ) (xs : List ℤ)`. In Part 3, `h x List.mem_cons_self` gives x's three
conditions `h1 h2 h3`, the hypotheses of milestone 2.

| Before | After |
|---|---|
| `h : ∀ y ∈ x :: xs, P y ∧ Q y ⊢ G` | `h1 : P x, h2 : Q x ⊢ G` |

**R10 · `simp only [addAll]`** changes the **goal**: for a definition by pattern matching on a list, it runs one
step on each call whose list is `[]` or `_ :: _`. A call on a list variable matches neither pattern and stays.
Placeholders: `addAll` (the toy thread), `(x : ℤ) (xs : List ℤ) (a : ℤ)`. In the exercise `simp only [runP]`
turns `runP (x :: p) m` into `runP p (x.run m)` and leaves `runP p m` alone.

| Before | After |
|---|---|
| `⊢ P (addAll (x :: xs) a) (addAll xs a)` | `⊢ P (addAll xs (a + x)) (addAll xs a)` |

**R13 · `fun y hy => h y (List.mem_cons_of_mem _ hy)`** changes the **context** (with `have`): the same fact,
restricted to the tail. `List.mem_cons_of_mem x : y ∈ xs → y ∈ x :: xs`. This is what `ih` asks for.
Placeholders: `(P : ℤ → Prop) (x : ℤ) (xs : List ℤ)`.

| Before | After |
|---|---|
| `h : ∀ y ∈ x :: xs, P y ⊢ G` | `ht : ∀ y ∈ xs, P y ⊢ G` |

In Part 3, after R10 the goal is `runP p (x.run (y.run m)) = y.run (runP p (x.run m))`. `rw [← op_comm x y h1
h2 h3]` rewrites right to left, so its pattern is `x.run (y.run ?m)`, which occurs once (on the left), and it
becomes `y.run (x.run m)`: in execution order, y now runs after x (y moved one step past x); then
`rw [ih …]` has the pattern `runP p (y.run ?m)`, again once, on the left, and the rewrite closes the goal.

**W1: moving one step past a whole loop.** `addAll xs (a + y) = addAll xs a + y`, by R11 (the `nil` case is
`rfl`), then R10, then `rw [add_right_comm]` (one match, `a + y + x`, on the left), then `rw [ih]` closes it:

```lean-goal
⊢ addAll xs (a + y) = addAll xs a + y
⊢ addAll xs (a + y + x) = addAll xs (a + x) + y
⊢ addAll xs (a + x + y) = addAll xs (a + x) + y
```

---

## Part 4 · `schedule_independent`

Statement: if `RaceFree p q` and `z` is any interleaving of `p` and `q`, then `runP z m = runP q (runP p m)`.
Induction on the derivation `hi : Interleave p q z`, generalizing `m`.

**R14 · `induction hp generalizing a with | nil => ?_ | @keep x l s hp ih => ?_ | @drop x l s hp ih => ?_`**
changes the **goal list**: one goal per constructor of the relation, with the relation's lists replaced by
that constructor's. `@keep x l s` names the constructor's implicit arguments (without `@` they print as `x✝`).
A hypothesis that mentions the lists (`hq : Q l`; in the exercise `h : RaceFree p q`) is taken along by
itself: in each case it is about the bigger lists, and `ih` takes it for the smaller ones as a premise.
Placeholders: `Pick` (the sublist relation), `(Q : List ℤ → Prop) (R : List ℤ → ℤ → Prop)`.

| Before | After |
|---|---|
| `hq : Q l, hp : Pick l s ⊢ R s a` | `hq : Q [] ⊢ R [] a`, `ih : Q l → ∀ (a : ℤ), R s a, hq : Q (x :: l) ⊢ R (x :: s) a`, `ih : Q l → ∀ (a : ℤ), R s a, hq : Q (x :: l) ⊢ R s a` |

In the exercise: in case `left`, R10 on both sides gives `runP z (x.run m) = runP q (runP p (x.run m))`, which is
`ih` at `x.run m` (feed it `h` restricted to p's tail, R13 with two more binders). In case `right`, R10 gives
`runP z (y.run m) = runP q (y.run (runP p m))`; `rw [ih …]` (pattern `runP z ?m`, once, on the left) and then
`rw [op_past p y …]` (pattern `runP p (y.run ?m)`, once) close it. `op_past` needs y's conditions against every
`x ∈ p`: `fun x hx => h x hx y List.mem_cons_self` (R12's lemma). `h : RaceFree …` is a definition, but it can be
applied directly, `h x hx y hy`: Lean unfolds it when you apply it.

**W2: induction on a relation with a hypothesis that comes along.** `h : ∀ x ∈ l, 0 ≤ x` and `Pick l s` give
`addAll s a ≤ addAll l a`. The `keep` case is R10 then `ih` at `a + x` with R13. The `drop` case: R10, then
`rw [addAll_shift]` (W1), then `h1` from R12 and `h2` from `ih` with R13, and `linarith`:

```lean-goal
⊢ addAll s a ≤ addAll (x :: l) a
⊢ addAll s a ≤ addAll l (a + x)
⊢ addAll s a ≤ addAll l a + x
```

---

## Part 5 · `write_write_race`

Statement: two stores of different constants `c ≠ d` to one address `a` are not race-free, and they have two
schedules whose memories differ at `a`. Give both schedules and their `Interleave` derivations with `refine`
(R15). `simp [RaceFree, store]` proves the `¬ RaceFree` part by itself. For the other part,
`simp [runP, Op.run, store]` runs both schedules (R10) and reads the updates at `a` (R3), leaving `¬d = c` (R9).

**R15 · `refine ⟨w, .drop (.keep .nil), ?_⟩`** changes the **goal**: it gives the witness and builds the
derivation from the constructors. `.drop` means `Pick.drop`: Lean reads the relation's name off the expected
type. The derivation is read from the outside in, one constructor per element of the result: in the exercise,
`.left (.right .nil)` is "thread 0's store first, then thread 1's", for the schedule
`[store a c, store a d]`. Placeholders: `Pick`.

| Before | After |
|---|---|
| `⊢ ∃ s, Pick [1, 2] s ∧ s.length = 1` | `⊢ [2].length = 1` |

**R3 · `Function.update_self`** changes the **goal**: reading the update at the address just written gives the
new value. The lemma is `Function.update m a v a = v`; `simp` applies it by itself. Placeholders:
`(m : ℕ → ℤ) (a : ℕ) (v : ℤ)`.

| Before | After |
|---|---|
| `⊢ P (Function.update m a v a)` | `⊢ P v` |

**R9 · `exact hcd.symm`** **closes** the goal `¬d = c` from `hcd : c ≠ d`: `Ne.symm` flips a `≠`, and `d ≠ c` is
`¬d = c`. Placeholders: `(c d : ℤ)`.

| Before | After |
|---|---|
| `hcd : c ≠ d ⊢ ¬d = c` | closed |

**W3: two derivations with different results.** R15 with two witnesses and two derivations, then `simp [addAll]`
evaluates both sides and closes the goal:

```lean-goal
⊢ ∃ s s', Pick [1, 2] s ∧ Pick [1, 2] s' ∧ addAll s 0 ≠ addAll s' 0
⊢ addAll [1] 0 ≠ addAll [2] 0
```

---

## Traps

- In `op_comm`, `unfold Op.run` in the goal alone leaves `e1 : y.f (x.run m) = y.f m` with `x.run m`, while the
  goal now shows `Function.update m x.wr (x.f m)`: `rw [e1]` finds nothing. Unfold in `e1`, `e2` and the goal
  together: `unfold Op.run at e1 e2 ⊢`.
- `rw [Op.run]` is not `unfold Op.run`: it rewrites only the copies of its **first** match (in `op_comm`, the
  outer `y.run (x.run m)`), so the inner and outer runs end up in different shapes.
- Without `generalizing m`, `ih` is fixed at the starting memory `m`, but every `cons` / `left` / `right` case
  needs it at `x.run m` or `y.run m`.
- `List.mem_cons_self` takes no explicit arguments at this Lean version: write `h x List.mem_cons_self`, not
  `List.mem_cons_self x p`.
- Without `@` in `| @left x p q z hi ih`, the constructor's implicit arguments are inaccessible (`x✝`), and you
  cannot write `x.run m`.
- `simp only [runP]` does nothing to `runP p m` when `p` is a variable: it only runs a step on `[]` or `_ :: _`.
- After `simp [runP, Op.run, store]` the goal is `¬d = c`, flipped from `hcd : c ≠ d`: use `hcd.symm`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a def → its body, in hypotheses and goal | `unfold Op.run at e1 e2`, then ⊢ for the goal | R1 |
| read an update at another address | `rw [Function.update_of_ne]`, side goal `b ≠ a` | R2 |
| read an update at the same address | `Function.update_self` (`simp` does it) | R3 |
| swap two updates at different addresses | `rw [Function.update_comm hab]` | R4 |
| use a structure's proof field | `apply y.dep` | R5 |
| `∀ a ∈ s, …` → name `a`, `ha` | `intro a ha` | R6 |
| prove `a ≠ b` by substituting | `rintro rfl` | R7 |
| `hb : b ∉ s` and `hin : b ∈ s` | `exact hb hin` | R8 |
| flip `c ≠ d` | `hcd.symm` | R9 |
| one step of a recursive def on `x :: p` | `simp only [runP]` | R10 |
| list induction, ih for every memory | `induction p generalizing m with \| nil => … \| cons x p ih => …` | R11 |
| a `∀ x ∈ y :: p` fact at the head | `h y List.mem_cons_self` | R12 |
| the same fact on the tail | `fun x hx => h x (List.mem_cons_of_mem _ hx)` | R13 |
| induction on an inductive relation | `induction hi generalizing m with \| nil => … \| @left x p q z hi ih => …` | R14 |
| build a derivation | `.left (.right .nil)` | R15 |
| see the state | infoview | |
