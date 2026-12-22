# E182 · A store changes only its own process's memory: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `rw` and functions of two arguments. **New here:**
Mathlib's `Function.update`, and the memory model that the operating-systems topic uses:

- **A process** is a running program. `Proc` has exactly two, `Proc.A` and `Proc.B`.
- **Memory** is a total function: every process and every cell has a value. `Mem = Proc → Fin 4 → ℤ`, so
  `m p` is the whole memory of process `p` (4 cells, numbered 0 to 3) and `m p a` is the integer in cell `a`.
- **`store m p a v`** is the memory after process `p` writes `v` into its own cell `a`. Nothing is changed in
  place: `store` returns a new memory, and `m` is still the old one.
- **A frame law** says what an operation leaves alone. Here: the memory of every other process. It is the
  simplest form of process isolation.

## How to read an entry

Each entry is one lemma or definition used with `rw`. It says what changes (always the **goal** here), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that the step uses.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- `[DecidableEq α]` says that Lean can compute whether two elements of `α` are equal, which `Function.update`
  needs. `Fin 4` and `Nat` qualify, and so does `Proc`, because of its `deriving DecidableEq`.
- The guide's `mute f r` is a defined name for `Function.update f r 0`. It plays the role of a definition
  whose body is an update, such as `store`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `m p` | the whole memory of process `p`, a function `Fin 4 → ℤ` |
| `m p a` | the value in cell `a` of process `p` |
| `store m p a v q` | `(store m p a v) q`: first `p` stores, then look at the memory of `q` |
| `Function.update f a v` | the function that returns `v` at input `a`, and `f x` at every other input `x` |
| `Function.update f a v b` | that function applied to `b` |
| `Function.update m p (…) p a` | the updated memory, read at process `p` and then at cell `a` |
| `q ≠ p` | `q` and `p` are different processes |

---

## Part 1 · `store_other_process`

Statement: if `q ≠ p`, then `store m p a v q = m q`. This is an equation between two functions `Fin 4 → ℤ`:
all 4 cells of `q` at once. You do not need to look at single cells.

**R1 · `rw [D]`, with `D` a definition** changes the **goal**: the defined name, applied to its arguments,
becomes its body. Placeholders: `(f : Nat → Nat) (r : Nat)`, with `D` the guide's `mute`.

| Before | After `rw [mute]` |
|---|---|
| `⊢ P (mute f r)` | `⊢ P (Function.update f r 0)` |

**R2 · `rw [Function.update_of_ne h]`** changes the **goal**: the updated function, read at another input,
becomes the old value. The lemma is `b ≠ a → Function.update f a v b = f b`. The inequality `h` is its first
explicit argument; in it, the input being **read** comes first and the **updated** input second. Placeholders:
`{α β : Type} [DecidableEq α] (f : α → β) (a b : α) (v : β)`.

| Before | After |
|---|---|
| `h : b ≠ a ⊢ P (Function.update f a v b)` | `h : b ≠ a ⊢ P (f b)` |

The new value `v` disappears, however large it is. In the exercise `v` is itself an update. After its last
rewrite, `rw` tries `rfl`, so a goal that has become `x = x` closes at once.

**W1 · two concrete inputs** (guide W1): `mute f 3 5 = f 5`. No hypothesis says `5 ≠ 3`, so prove it on the
spot with `(by decide)`. The same works for `Proc.A ≠ Proc.B`.

| Before | After R1 | After R2 |
|---|---|---|
| `⊢ mute f 3 5 = f 5` | `⊢ Function.update f 3 0 5 = f 5` | no goals |

---

## Part 2 · `store_same_cell`

Statement: `store m p a v p a = v`. Reading the cell just written returns the new value. Start with R1. The
goal then has one update inside another, and each needs its own step.

**R3 · `rw [Function.update_self]`** changes the **goal**: the updated function, read at the updated input,
becomes the new value. The lemma is `Function.update f a v a = v`. Placeholders:
`{α β : Type} [DecidableEq α] (f : α → β) (a : α) (v : β)`.

| Before | After |
|---|---|
| `⊢ P (Function.update f a v a)` | `⊢ P v` |

**R4 · `rw [Function.update_self]` with one more argument** changes the **goal**. When the values of a
function are functions themselves (a table `t`, whose row `t i` is a function of the column), the new value is
a whole row `r`. The read `Function.update t i r i j` becomes `r j`: the column `j` stays. Placeholders:
`{ι κ β : Type} [DecidableEq ι] (t : ι → κ → β) (i : ι) (r : κ → β) (j : κ)`.

| Before | After |
|---|---|
| `⊢ P (Function.update t i r i j)` | `⊢ P (r j)` |

**W2 · an update inside an update** (guide W2): change column `j` of row `i`, then read the same row at another
column `k`. R4 reads the outer update, and R2 then closes the goal.

| Before | After R4 |
|---|---|
| `h : k ≠ j ⊢ Function.update t i (Function.update (t i) j v) i k = t i k` | `h : k ≠ j ⊢ Function.update (t i) j v k = t i k` |

---

## Traps

- `rw [Function.update_of_ne h]` before `rw [store]` fails with "Did not find an occurrence of the pattern":
  `rw` does not look inside a definition. Do R1 first.
- The same error appears when the inequality is the wrong way round. If you have `h : p ≠ q` and read at `q`,
  use `h.symm`, which is `q ≠ p`.
- `rw [Function.update_of_ne]` without `h` rewrites, but leaves the inequality as an extra goal, `case h`.
- `rfl` fails on both theorems: `p` and `q` are variables, so Lean cannot compute which branch of the update
  applies.
- In Part 2, one `rw [Function.update_self]` is not enough. It rewrites the outer update only, and the inner
  one is a different read.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| replace a definition by its body | `rw [store]` | R1 |
| read an update at another input, `h : b ≠ a` | `rw [Function.update_of_ne h]` | R2 |
| the inequality is the wrong way round | `rw [Function.update_of_ne h.symm]` | R2 |
| two different concrete inputs | `rw [Function.update_of_ne (by decide)]` | W1 |
| read an update at the updated input | `rw [Function.update_self]` | R3 |
| the same, with a further argument | `rw [Function.update_self]` | R4 |
| see the state | infoview | |
