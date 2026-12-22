# M361 · Disjoint page tables isolate processes: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), including lists and recursive functions. **New here:** Mathlib's
`Function.update`, `induction … generalizing`, and *isolation by page tables*. Physical memory is split into
numbered blocks, the *frames*. A process never names a frame. It names a *page*, and its *page table* says which
frame holds that page. So a process can write only to the frames in its own table. The exercise proves this for whole
programs: `run` executes a list of instructions, and `view` is what a process reads in its pages.

## How to read an entry

Each entry is one tactic or one lemma used with `rw` or `simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℤ → Prop`, for example). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- Placeholders are written as Lean binders: `(f : ℕ → ℤ) (a b : ℕ)`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The guide has its own objects. `Key` is a calculator key, `Key.set n` or `Key.add a b`. `mute f r` sets the volume of
room `r` to 0 in the table of volumes `f`. `addTwice ns acc` adds twice each number of the list `ns` to `acc`.

## Reading the goals

| You see | It means |
|---|---|
| `Fin 4` | the type of the numbers 0, 1, 2, 3; here, the page numbers of a process |
| `v : Fin 4` | `v` is one of these four pages |
| `phys p` | the content of frame `p` |
| `ptA v` | the frame that holds page `v` of process A |
| `phys (ptA v)` | what A reads in its page `v` |
| `Function.update f a x` | the function `f`, except that it returns `x` at `a` |
| `Function.update f a x b` | the same function, read at `b` |
| `run ptB prog phys (ptA v)` | the content of frame `ptA v` after B's program `prog`, started from `phys` |
| `Instr.store v x`, `.store v x` | the same instruction; the short form works where Lean expects an `Instr` |
| `i :: prog` | the program with first instruction `i` and rest `prog` |
| `p ≠ q` | `p = q → False` |

---

## Part 1 · `exec_other_frame`

Statement: if `p` is not a frame of the table `pt`, then `exec pt phys i p = phys p`. One instruction leaves the
content of `p` as it was. This milestone is a helper for Part 2.

**R1 · `cases i with`** changes the **goal list**: one goal for each constructor of the type of `i`. The names after
`| set` are yours. In the guide `?_` leaves a case open; in your proof, write the tactics of the case after `=>`.
Placeholders: `(P : Key → Prop) (i : Key)`.

| Before | After |
|---|---|
| `i : Key ⊢ P i` | `n : ℕ ⊢ P (Key.set n)`, `a b : ℕ ⊢ P (Key.add a b)` |

**R2 · `simp only [D]`** changes the **goal**: a defined name with its arguments becomes its body. A function defined
by cases is unfolded once per constructor that it can see, here `n :: ns`. Several names go in one list,
`simp only [D, E]`. Placeholders: `(f : ℕ → ℤ) (r n acc : ℕ) (ns : List ℕ)`.

| Before | After |
|---|---|
| `⊢ P (mute f r)` | `⊢ P (Function.update f r 0)` |
| `⊢ P (addTwice (n :: ns) acc)` | `⊢ P (addTwice ns (acc + 2 * n))` |

**R3 · `rw [Function.update_of_ne h]`** changes the **goal**: a read at `b` skips an update at `a`. `h : b ≠ a` names
the input being read first. If `h` starts with `∀ i`, write `(h i)` with the `i` you need.
Placeholders: `(f : ℕ → ℤ) (a b : ℕ) (x : ℤ)`.

| Before | After |
|---|---|
| `h : b ≠ a ⊢ P (Function.update f a x b)` | `⊢ P (f b)` |

**W1: a read that misses the update.** The claim is `mute f (loud 2) r = f r`, where `loud : Fin 3 → ℕ` lists three
rooms and `h : ∀ i, r ≠ loud i`. R2 gives

```lean-goal
⊢ Function.update f (loud 2) 0 r = f r
```

and `rw [Function.update_of_ne (h 2)]` closes it. `rw` tries `rfl` after rewriting, so no further step is needed.

---

## Part 2 · `view_run_of_disjoint`

Statement: if no frame is in both tables, then `view ptA (run ptB prog phys) = view ptA phys` for every program and
every memory. Whatever B runs, A reads the same values as before.

**R4 · `funext v`** changes the **goal and the context**: two functions are equal when they agree at every `v`.
Placeholders: `(f g : Fin 3 → ℤ)`.

| Before | After |
|---|---|
| `⊢ f = g` | `v : Fin 3 ⊢ f v = g v` |

**R5 · `induction ns with`** changes the **goal list and the context**: one goal for the empty list, and one for
`n :: ns` with the induction hypothesis `ih`. The variable `a` is fixed, so `ih` speaks about the same `a` as the
goal. Placeholders: `(Q : List ℕ → ℕ → Prop) (ns : List ℕ) (a : ℕ)`.

| Before | After, `nil` | After, `cons` |
|---|---|---|
| `⊢ Q ns a` | `⊢ Q [] a` | `ih : Q ns a ⊢ Q (n :: ns) a` |

**R6 · `induction ns generalizing a with`** changes the **goal list and the context** as R5 does, but `ih` holds
for every `a`. Use it when the recursive call receives another value than the goal has. Placeholders as in R5.

| Before | After, `nil` | After, `cons` |
|---|---|---|
| `⊢ Q ns a` | `⊢ Q [] a` | `ih : ∀ (a : ℕ), Q ns a ⊢ Q (n :: ns) a` |

**R7 · `rw [ih]`** for a `∀` equation changes the **goal**. Lean looks for the left side in the goal and finds the
value of `a` by itself, here `acc + n`. Placeholders: `(F G : ℕ → ℕ) (n acc : ℕ)`.

| Before | After |
|---|---|
| `ih : ∀ (a : ℕ), F a = G a ⊢ P (F (acc + n))` | `⊢ P (G (acc + n))` |

**W2: something that no step changes.** The claim is `addTwice ns acc % 2 = acc % 2`: adding even numbers keeps the
parity. With R6, the `cons` goal after R2, and then after R7, is

```lean-goal
⊢ addTwice ns (acc + 2 * n) % 2 = acc % 2
⊢ (acc + 2 * n) % 2 = acc % 2
```

The second goal is about a single step, and R10 closes it. The first goal shows why R6 is needed: the total there
is `acc + 2 * n`, and an `ih` about `acc` alone does not fit.

---

## Part 3 · `exists_run_changes_view`

Statement: if `ptA v = ptB w`, then for every memory `phys` there is a program of B after which A reads another value
in its page `v`. One shared frame is enough.

**R8 · `refine ⟨t, ?_⟩`** changes the **goal**: you give the witness `t`, and what is left is the claim about `t`. The
witness may mention any variable in the context. Placeholders: `(Q : List Key → Prop) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ ∃ l, Q l` | `⊢ Q [Key.set n]` |

**R9 · `rw [Function.update_self]`** changes the **goal**: a read at the updated input gives the new value. Both inputs
must be the same expression. Placeholders: `(f : ℕ → ℤ) (a : ℕ) (x : ℤ)`.

| Before | After |
|---|---|
| `⊢ P (Function.update f a x a)` | `⊢ P x` |

**R10 · `omega`** **closes** facts about `ℕ` and `ℤ` built from `+`, `-`, `<`, `=`, `≠`, and `*`, `/`, `%` by numerals. A
term such as `f a` counts as an unknown number. Placeholders: `(f : ℕ → ℤ) (a b : ℕ)`; the example closes this goal:

| Before |
|---|
| `h : f a = f b + 3 ⊢ f b < f a` |

**W3: a witness computed from the data.** The claim is `∃ x, Function.update f b x a = 2 * f a`, given `h : a = b`. The
witness is `2 * f b`. The goal then names one input in two ways, `a` and `b`, and `rw [h]` makes them agree:

```lean-goal
⊢ Function.update f b (2 * f b) a = 2 * f a
⊢ Function.update f b (2 * f b) b = 2 * f b
```

R9 finishes it.

---

## Traps

- Without `generalizing phys`, the hypothesis is `ih : run ptB prog phys (ptA v) = phys (ptA v)`, but the goal
  contains `run ptB prog (exec ptB phys i) (ptA v)`. `rw [ih]` then reports "Did not find an occurrence of the
  pattern" (R6).
- `rw [Function.update_of_ne …]` before `exec` is unfolded gives the same message: the goal has no `update` yet (R2).
- `rw [Function.update_self]` also gives it while the goal still reads at `ptA v`. Rewrite with `h` first.
- The memory in `exists_run_changes_view` is given, not chosen. A program that stores a fixed number such as `1`
  changes nothing if the frame already holds `1`, and `omega` then fails.
- The first theorem says that B cannot *change* what A reads. It does not say that B cannot *read* the data of A. In
  this model B cannot do that either, but that is another theorem, about the view of B.
- The model matters. If `copy` took a frame number instead of the page `dst`, B could write anywhere, and the first
  theorem would be false. A real kernel must also keep B from changing `ptB`; here the tables never change.
- Two pages of one process may share a frame. The hypothesis `h` compares A's table with B's, never a table with itself.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one goal per constructor | `cases i with` | R1 |
| replace a name by its body | `simp only [D]` | R2 |
| read past an update | `rw [Function.update_of_ne h]` with `h : read ≠ written` | R3 |
| equal functions | `funext v` | R4 |
| induction on a list | `induction ns with` | R5 |
| … when the recursive call changes `a` | `induction ns generalizing a with` | R6 |
| use an induction hypothesis with `∀` | `rw [ih]` | R7 |
| give a witness | `refine ⟨t, ?_⟩` | R8 |
| read what was just written | `rw [Function.update_self]` | R9 |
| linear arithmetic, `f a` as unknown | `omega` | R10 |
