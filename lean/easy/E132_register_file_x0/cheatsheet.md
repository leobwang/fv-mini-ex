# E132 · Register file with hardwired x0: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `rw`, `if … then … else …` and `by_cases` (E013).
**New here:** Mathlib's `Function.update`, and the register-file model that the computer architecture topic
uses:

- **A register** is a named storage cell inside the CPU. `Reg = Fin 8` names eight of them, `0` to `7`.
- **A word** is the value a register holds. `Word = BitVec 8` is the type of 8-bit words.
- **The register file** is all the registers together, as a function `rf : Reg → Word`. Reading register `r`
  is applying the function: `rf r`.
- **`x0`** is register `0`. In the RISC-V instruction set it always reads as zero, and an instruction may name
  it as its destination to throw a result away. The model gets this by ignoring writes to register `0`: a
  register file that starts with `rf 0 = 0` keeps it.
- **`wr rf rd v`** is the register file after writing `v` to the destination register `rd`. Nothing is changed
  in place: `wr` returns a new function, and `rf` is still the old register file.

## How to read an entry

Each entry is one tactic, or one lemma used with `rw`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change, or that
  the step uses.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal. `G` alone is any goal (`G : Prop`).
- `[Decidable c]` says that Lean can compute whether `c` is true, which `if c` needs. `[DecidableEq α]` says the
  same for every equation `a = b` in `α`. `Fin 8` and `Nat` qualify.
- The guide's `larger a b` is a defined name for `if a ≤ b then b else a`. It plays the role of a definition
  whose body is an `if`, such as `wr`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `rf r` | the value register `r` holds in the register file `rf` |
| `wr rf rd v r` | `(wr rf rd v) r`: first write `v` to `rd`, then read register `r` |
| `if c then x else y` | `x` when `c` is true, `y` when `c` is false |
| `(if rd = 0 then rf else …) r` | the `if` chooses a register file, which is then read at `r` |
| `Function.update f a v` | the function that returns `v` at input `a`, and `f x` at every other input `x` |
| `Function.update f a v b` | that function applied to `b` |
| `rd ≠ 0`, `¬rd = 0` | the same statement, written in two ways |

---

## Part 1 · `wr_x0`

Statement: `wr rf 0 v = rf`. Writing to `x0` leaves the whole register file as it was.

**R1 · `rw [D]`, with `D` a definition** changes the **goal**: the defined name, applied to its arguments,
becomes its body. Placeholders: `(a b : Nat)`, with `D` the guide's `larger`.

| Before | After `rw [larger]` |
|---|---|
| `⊢ P (larger a b)` | `⊢ P (if a ≤ b then b else a)` |

**R2 · `rw [if_pos h]`** changes the **goal**: the `if` becomes its `then` branch. The lemma is
`if_pos : c → (if c then x else y) = x`, and `h` is the proof of `c`. When `c` is an equation `a = a`, use `rfl`
for `h`. Placeholders: `{α : Type} (c : Prop) [Decidable c] (x y : α)`.

| Before | After |
|---|---|
| `h : c ⊢ P (if c then x else y)` | `h : c ⊢ P x` |

After its last rewrite, `rw` tries `rfl`, so a goal that has become `a = a` closes at once.

---

## Part 2 · `wr_same`

Statement: if `rd ≠ 0`, then `wr rf rd v rd = v`. Reading the register just written returns the new value.
Start with R1.

**R3 · `rw [if_neg h]`** changes the **goal**: the `if` becomes its `else` branch. The lemma is
`if_neg : ¬c → (if c then x else y) = y`. `a ≠ b` is notation for `¬(a = b)`, so `h : a ≠ b` fits a condition
`a = b`. Placeholders: `{α : Type} (c : Prop) [Decidable c] (x y : α)`.

| Before | After |
|---|---|
| `h : ¬c ⊢ P (if c then x else y)` | `h : ¬c ⊢ P y` |

**R4 · `rw [Function.update_self]`** changes the **goal**: the updated function, read at the updated input,
becomes the new value. The lemma is `Function.update f a v a = v`. Placeholders:
`{α β : Type} [DecidableEq α] (f : α → β) (a : α) (v : β)`.

| Before | After |
|---|---|
| `⊢ P (Function.update f a v a)` | `⊢ P v` |

---

## Part 3 · `wr_other`

Statement: if `r ≠ rd`, then `wr rf rd v r = rf r`. A write does not touch the other registers. There is no
hypothesis about `rd = 0`, so after R1 the proof has two cases, one for each branch.

**R5 · `by_cases h : c`** changes the **goal list and the context**: the same goal appears twice, first with
`h : c`, then with `h : ¬c`. Placeholders: `(c G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : c ⊢ G`, `h : ¬c ⊢ G` |

Use R2 in the first case and R3 in the second.

**R6 · `rw [Function.update_of_ne h]`** changes the **goal**: the updated function, read at another input,
becomes the old value. The lemma is `b ≠ a → Function.update f a v b = f b`. In `h`, the input being **read**
comes first and the **updated** input second. Placeholders:
`{α β : Type} [DecidableEq α] (f : α → β) (a b : α) (v : β)`.

| Before | After |
|---|---|
| `h : b ≠ a ⊢ P (Function.update f a v b)` | `h : b ≠ a ⊢ P (f b)` |

### Worked combinations (W1, W2, on objects that are not the exercise's)

**W1 · an `if` whose condition is unknown** (guide W1): `larger a b ≤ a + b`. R1, then R5, then R2 in the
first case and R3 in the second.

| Before | After R1 | After R5 |
|---|---|---|
| `⊢ larger a b ≤ a + b` | `⊢ (if a ≤ b then b else a) ≤ a + b` | `h : a ≤ b ⊢ (if a ≤ b then b else a) ≤ a + b`, `h : ¬a ≤ b ⊢ (if a ≤ b then b else a) ≤ a + b` |

R2 turns the first goal into `b ≤ a + b`, and R3 turns the second into `a ≤ a + b`.

**W2 · two updates in a row** (guide W2): `a` is updated first, then `b`, and `a` is read. R6 skips the outer
update, because `a ≠ b`. R4 then closes the goal.

| Before | After R6 |
|---|---|
| `h : a ≠ b ⊢ Function.update (Function.update f a v) b w a = v` | `h : a ≠ b ⊢ Function.update f a v a = v` |

---

## Traps

- `rw [Function.update_of_ne h]` right after `rw [wr]` fails with "Did not find an occurrence of the pattern":
  the update is still inside the `if`. Choose the branch first (R2, R3).
- The order in `h` matters for R6. With `h : r ≠ rd` the goal must read at `r`. If your fact is the other way
  round, `h.symm` turns it around; using `h.symm` when `h` already fits fails with the same message.
- In `wr_other`, `h : r ≠ rd` says nothing about `rd = 0`, so `rw [if_neg h]` fails: it looks for an `if` with
  the condition `r = rd`.
- A bare `rw [if_neg]`, with no proof given, still rewrites, and adds the goal `¬rd = 0`. In `wr_other` that
  goal is not provable, because `rd` may be `0`. Split into cases first (R5).
- In the case `rd = 0`, `rw [if_pos h0]` already closes the goal `rf r = rf r`. A `rfl` after it fails with
  "No goals to be solved".

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| replace a defined name by its body | `rw [wr]` | R1 |
| `if c then x else y`, and `c` is true | `rw [if_pos h]`; `rw [if_pos rfl]` for `a = a` | R2 |
| `if c then x else y`, and `c` is false | `rw [if_neg h]` | R3 |
| `if c …`, and `c` is unknown | `by_cases h : c`, then R2 and R3 | R5 |
| read an update at the updated input | `rw [Function.update_self]` | R4 |
| read an update at another input | `rw [Function.update_of_ne h]`, `h : read ≠ updated` | R6 |
| see the state | infoview | |
