# M213 · Message passing: forbidden under TSO, allowed under PSO: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `structure`, `{ s with … }`, `inductive`, `induction`
and `cases`. E134 builds one run of a two-thread program and is a good warm-up. **New here:** a store buffer
as a list, and an invariant that says what the buffer holds.

**The model.** A *litmus test* is a tiny fixed program that shows which outcomes a memory model allows. In
*message passing* (MP), T0 writes a message to `x` and then sets the flag `y`; T1 reads the flag, then the
message. A *store buffer* holds stores that memory does not have yet. An entry is a pair (cell, value), where
the cell `false` is `x` and the cell `true` is `y`, and the oldest entry comes first.

In a state `s`, the *program counter* `s.pc0` is the number of instructions that T0 has run, and `s.pc1` the same
for T1. `s.x` and `s.y` are the memory cells, `s.r0` and `s.r1` are T1's registers, and `s.b0` is T0's buffer.
`TStep s s'` (TSO) and `PStep s s'` (PSO) say that one step leads from `s` to `s'`.
`Relation.ReflTransGen TStep tinit s` says that zero or more steps lead from the start `tinit` to `s`. T1 never
stores, so its buffer would stay empty: the state leaves it out, and T1's loads read memory. The steps are:

| Step | What happens | Guard | What changes |
|---|---|---|---|
| `stx` | T0: `x := 1` | `s.pc0 = 0` | `(false, 1)` joins the end of `b0`, `pc0 := 1` |
| `sty` | T0: `y := 1` | `s.pc0 = 1` | `(true, 1)` joins the end of `b0`, `pc0 := 2` |
| `ldy` | T1: `r0 := y` | `s.pc1 = 0` | `r0 := s.y`, `pc1 := 1` |
| `ldx` | T1: `r1 := x` | `s.pc1 = 1` | `r1 := s.x`, `pc1 := 2` |
| `drain0`, TSO | `(l, v)` goes to memory | `s.b0 = (l, v) :: rest` | cell `l` becomes `v`, `b0 := rest` |
| `drain0`, PSO | `(l, v)` goes to memory | `s.b0 = pre ++ (l, v) :: post`, and `pre` has no entry for `l` | cell `l` becomes `v`, `b0 := pre ++ post` |

*Total store order* (TSO) lets only the oldest entry leave. *Partial store order* (PSO) lets the oldest entry
of either cell leave, so stores to different cells can swap. The last row is the only difference.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` and `R` are "the rest of your goal". The step changes only the part inside `P (…)`.
- Two rows under *After* are two goals. "closes" means the tactic leaves no goal.
- The entries use the guide's own toys, not the exercise's threads. In the *tea room*, a guest orders 2 cups,
  the order waits in a queue, and the cook serves the oldest order. `Take` removes one card from a hand.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

| In the toys | In the exercise |
|---|---|
| `Room`: `asked`, `line`, `cups`, `saw` | `TSO`: `pc0`, `b0`, `x` and `y`, `r0` and `r1` |
| `opened`, `pour n c` | `tinit`, `write l v s` |
| `Move`: `order`, `cook`, `look` | `TStep`: `stx` and `sty`, `drain0`, `ldy` and `ldx` |
| `Take`: `take a pre post` | `PStep`: `drain0 l v pre post` |

## Reading the goals

| You see | It means |
|---|---|
| `b✝`, `c✝` | the state before and after the last step of a run. The `✝` marks a name that you cannot type |
| `Relation.ReflTransGen TStep tinit s` | zero or more steps lead from `tinit` to `s` |
| `(l, v) :: rest` | a list with first entry `(l, v)`, followed by the list `rest` |
| `b✝.b0 ++ [(false, 1)]` | the buffer with one new entry at the end |
| `let __src := write l v b✝; { …, b0 := rest }` | how Lean prints `{ write l v b✝ with b0 := rest }`. `dsimp only` makes it short (R11) |
| `e.1` | the first part of the pair `e`: the cell |

---

## Part 1 · `mp_tso`

Statement: in every state that a TSO run from `tinit` reaches, if T1 is finished (`pc1 = 2`) and has seen the
flag (`r0 = 1`), then it has read the message (`r1 = 1`). The statement speaks only about the end of the run,
so it is too weak for an induction. Prove a stronger fact `hinv` about every reachable state first.

**R1 · `induction hr with | refl => ?_ | tail _ hs ih => ?_`** changes the **goal list**: one goal per rule of
`Relation.ReflTransGen r a b`. `refl` is the run of zero steps, so its goal is about the start `a`. `tail` is a
run to some `b✝` followed by one step `hs : r b✝ c✝`; its goal is about `c✝`, and `ih` is the same goal for
`b✝`. The `_` skips the run to `b✝`, which you do not need. You can also write each case's proof in place of
its `?_`. Placeholders: `{α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α)`.

| Before | After |
|---|---|
| `hr : Relation.ReflTransGen r a b ⊢ P b` | `⊢ P a` |
| | `hs : r b✝ c✝, ih : P b✝ ⊢ P c✝` |

**R2 · `simp [d₀]`** **closes** the invariant at the start: it unfolds the start state `d₀` and evaluates. Of a
disjunction of rows, it finds the row that holds.

| Before | After |
|---|---|
| `⊢ (opened.asked = 0 ∧ opened.line = [] ∨ opened.asked = 1 ∧ opened.line = [2]) ∧ opened.saw ≤ 2` | closed |

**R3 · `cases hs with …`** changes the **goal list**: one goal per constructor of the step relation. The next
state is replaced by the state that the step builds, and the guard enters the context. Plain `cases hs` does the
same without names, which is enough before `<;>`. Placeholders: `(c c' : Room) (P : Room → Prop)`.

| Before | After |
|---|---|
| `hs : Move c c' ⊢ P c'` | `h : c.asked = 0 ⊢ P { asked := 1, line := c.line ++ [2], cups := c.cups, saw := c.saw }` |
| | `h : c.line = n :: rest ⊢ P (let __src := pour n c; { asked := __src.asked, line := rest, cups := __src.cups, saw := __src.saw })` |
| | `⊢ P { asked := c.asked, line := c.line, cups := c.cups, saw := c.cups }` |

**R4 · `rcases ih with ⟨h | h | h, h1⟩`** changes the **goal list**: one goal per alternative of a disjunction.
In the pattern, `⟨…, …⟩` takes an `∧` apart and `… | …` takes an `∨` apart. Write one `h` per row of your
table, and one more name for each part after the rows. Placeholders: `(A B C D G : Prop)`.

| Before | After |
|---|---|
| `ih : (A ∨ B ∨ C) ∧ D ⊢ G` | `h1 : D, h : A ⊢ G` |
| | `h1 : D, h : B ⊢ G` |
| | `h1 : D, h : C ⊢ G` |

**R5 · `grind [f]`** **closes** a goal that follows from the hypotheses and the definition `f`. It compares
lists entry by entry, knows that `[]` is not `n :: rest`, evaluates `++` on lists that are written out, and
picks the alternative of an `∨` goal that holds. It splits only a limited number of cases, so split into steps
and rows yourself (R3, R4). Name each function of yours that the goal uses. Placeholders:
`(c : Room) (n : Nat) (rest : List Nat)`.

| Before | After |
|---|---|
| `h : c.line = n :: rest, hrow : c.asked = 1 ∧ c.line = [2] ∧ c.cups = 0 ⊢ (pour n c).asked = 1 ∧ rest = [] ∧ (pour n c).cups = 2` | closed |

**R6 · `rw [hb] at h`, then `simp at h`** changes the **context**: `h` now says which entry left the queue and
what stays. If the queue was empty, `simp at h` finds the contradiction and closes the goal. Placeholders:
`{α : Type} (line rest : List α) (a b n : α) (Q : Prop)`.

| Before | After `rw [hb] at h` | After `simp at h` |
|---|---|---|
| `hb : line = [a, b], h : line = n :: rest ⊢ Q` | `h : [a, b] = n :: rest ⊢ Q` | `h : a = n ∧ [b] = rest ⊢ Q` |
| `hb : line = [], h : line = n :: rest ⊢ Q` | `h : [] = n :: rest ⊢ Q` | closed |

### Worked combinations (W1, W2, in the tea room)

**W1** proves that the clerk never sees more than 2 cups. `saw ≤ 2` alone is not inductive: `look` copies
`cups`, and nothing bounds `cups`. What the cook puts on the counter comes from the queue, so the invariant has
to say what is in the queue. On paper, follow the steps from the start and write down every combination of
`asked`, `line` and `cups`:

| `asked` | `line` | `cups` | Next row |
|---|---|---|---|
| 0 | `[]` | 0 | `order` leads to the second row |
| 1 | `[2]` | 0 | `cook` leads to the third row |
| 1 | `[]` | 2 | none: `asked` is not 0, and the queue is empty |

The invariant is "one of these three rows, and `saw ≤ 2`". Its proof is R1, R2, then R3, R4 and R5 chained
with `<;>`. After the `have`, the goal is the last part of `hinv`:

```lean-goal
⊢ c.saw ≤ 2
```

**W2** does one of these goals by hand: `cook` in the second row. Do the same in the exercise when `grind`
fails and you want to know why. The goals before and after `dsimp only [pour]` (R11):

```lean-goal
⊢ (let __src := pour n c; { asked := __src.asked, line := rest, cups := __src.cups, saw := __src.saw }).asked = 1 ∧ (let __src := pour n c; { asked := __src.asked, line := rest, cups := __src.cups, saw := __src.saw }).line = [] ∧ (let __src := pour n c; { asked := __src.asked, line := rest, cups := __src.cups, saw := __src.saw }).cups = 2
⊢ c.asked = 1 ∧ rest = [] ∧ n = 2
```

Then R6 turns the guard into `2 = n ∧ rest = []`, which is what the goal needs.

---

## Part 2 · `mp_pso`

Statement: some state `s` can be reached from `tinit` by PSO steps; both threads are finished and the buffer is
empty in it, and it has `r0 = 1` and `r1 = 0`. Decide on the run before you write any Lean: list the six steps
in the order they run, then the values of the seven fields at the end.

**R7 · `refine ⟨w, ?_, rfl, rfl⟩`** changes the **goal**: `w` is the witness for the `∃`, each `rfl` proves one
equation about `w` by computation, and `?_` leaves the remaining part as the goal. The exercise has five
equations, so it needs five `rfl`s. Placeholders: `(R : Room → Prop)`.

| Before | After |
|---|---|
| `⊢ ∃ c, R c ∧ c.cups = 2 ∧ c.saw = 0` | `⊢ R { asked := 1, line := [], cups := 2, saw := 0 }` |

**R8 · `refine .head h ?_`** changes the **goal**: it takes the first step of the run, and the goal becomes the
rest of the run. The lemma is
`Relation.ReflTransGen.head : r a b → Relation.ReflTransGen r b c → Relation.ReflTransGen r a c`. Lean knows
from the goal that `.head` is short for the full name. Placeholders:
`{α : Type} (r : α → α → Prop) (a b c : α)`.

| Before | After |
|---|---|
| `h : r a b ⊢ Relation.ReflTransGen r a c` | `⊢ Relation.ReflTransGen r b c` |

**R9 · `refine .order ?_`** changes the **goal**: a step is proved by the constructor you choose, and its guard
is left. The guard holds by computation, so `rfl` closes it. In one go the step is `.order rfl`, which goes in
place of `h` in R8: `refine .head (.order rfl) ?_`. Placeholders: `(n : Nat)`.

| Before | After |
|---|---|
| `⊢ Move { asked := 0, line := [], cups := n, saw := 0 } { asked := 1, line := [2], cups := n, saw := 0 }` | `⊢ { asked := 0, line := [], cups := n, saw := 0 }.asked = 0` |

**R10 · `refine .take a pre post ?_ ?_`** changes the **goal list**: this constructor also needs data, namely the
entry that leaves, the list before it and the list after it. Two guards are left. The first is closed by `rfl`,
the second by `simp`, which checks the entries of `pre` one by one. In one go:
`.take 8 [3] [5] rfl (by simp)`. In the exercise an entry is a pair, so `drain0` takes the cell and the value as
two arguments: `.drain0 l v pre post rfl (by simp)`.

| Before | After |
|---|---|
| `⊢ Take [3, 8, 5] [3, 5]` | `⊢ [3, 8, 5] = [3] ++ [8, 5]` |
| | `⊢ ∀ (e : Nat), e ∈ [3] → e ≠ 8` |

**R11 · `dsimp [d]`** changes the **goal**: it unfolds the definition `d` and evaluates the fields of each state
and each `++` that is written out. After R8 the new state is written in terms of the old one; this makes it
readable. Use `dsimp [tinit]` after the first step, `dsimp [write]` after a drain, and plain `dsimp` after the
others. `dsimp only [d]` does the same, but leaves `++` alone. Placeholders: `(R : Room → Prop)`.

| Before | After |
|---|---|
| `⊢ R (let __src := opened; { asked := 1, line := opened.line ++ [2], cups := __src.cups, saw := __src.saw })` | `⊢ R { asked := 1, line := [2], cups := 0, saw := 0 }` (with `[opened]`) |
| `⊢ R (let __src := pour 2 { asked := 1, line := [2], cups := 0, saw := 0 }; { asked := __src.asked, line := [], cups := __src.cups, saw := __src.saw })` | `⊢ R { asked := 1, line := [], cups := 2, saw := 0 }` (with `[pour]`) |

**R12 · `exact .refl`** **closes** a run from a state to itself: zero steps. Placeholders:
`{α : Type} (r : α → α → Prop) (a : α)`.

| Before | After |
|---|---|
| `⊢ Relation.ReflTransGen r a a` | closed |

### Worked combination (W3, on the cards)

**W3** takes the 8 out of the middle of the hand `[3, 8, 5]`, then the 3. It uses R7, then R8 with R10 and R11
for each card, then R12. Its goals after R7, after the first card, after `dsimp`, and at the end:

```lean-goal
⊢ Relation.ReflTransGen Take [3, 8, 5] [5]
⊢ Relation.ReflTransGen Take ([3] ++ [5]) [5]
⊢ Relation.ReflTransGen Take [3, 5] [5]
⊢ Relation.ReflTransGen Take [5] [5]
```

## Traps

- **`intro` before `have hinv`.** The hypotheses `s.pc1 = 2` and `s.r0 = 1` then enter the induction, and `ih`
  becomes `b✝.pc1 = 2 → b✝.r0 = 1 → …`. It says nothing about the states before the last load, and R4 fails on
  it with "is not an inductive datatype". State and prove `hinv` first.
- **No row split.** `cases hs <;> grind [write]` can fail with a correct table (six rows, for `ldy`, `ldx` and
  `drain0`): `grind` stops splitting too early. Use R4 between the two.
- **A row is missing.** `grind` fails, and `h` near the top of its message is the row before the step. Compute
  the row after the step, and add it to the table.
- **A column is missing.** Without `pc0`, the steps `stx` and `sty` fail, because their guards no longer select
  rows. Without `x` or without `y`, `ldy` fails.
- **The statement alone as `hinv`** fails for `ldx` and `drain0`. The rows without a fact about `r0` fail for
  `ldx`: when T1 loads `x`, nothing connects `r0` to memory.
- **`grind` without `[write]`** fails for `drain0`, because it does not unfold your definitions.
- **Too many names in R4** gives "Dependent elimination failed: Failed to solve equation". Count the rows.
- **The wrong `pre` in a drain** is reported at `rfl`: "Application type mismatch", with your list in the
  expected type. `pre` holds the entries that are older than the one that leaves.
- **A drain that PSO forbids** (an older entry for the same cell is in `pre`) leaves `⊢ False` at `by simp`.
- **A wrong `x` or `y` in the witness** passes R7 and fails only at the last line: `exact .refl` reports "Type
  mismatch" and prints the two different states.
- **Plain `dsimp` right after the first step** fails with "`dsimp` made no progress". Name the start state:
  `dsimp [tinit]`.
- `decide` cannot find the run: "failed to synthesize Decidable (∃ s, …)".

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| state the invariant | `have hinv : (row₁ ∨ row₂ ∨ …) ∧ … ∧ … := by` | W1 |
| induct over the run | `induction hr with \| refl => ?_ \| tail _ hs ih => ?_` | R1 |
| the invariant at the start | `simp [tinit]` | R2 |
| one goal per step | `cases hs` | R3 |
| one goal per row | `rcases ih with ⟨h \| h \| …, h1, h2⟩` | R4 |
| close a goal from the row and the guard | `grind [write]` | R5 |
| the same tactic on every goal | `t <;> u` | TACTIC_STATES |
| see what a drain takes out | `rw [hb] at h`, then `simp at h` | R6 |
| use the last part of `hinv` | `exact hinv.2.2` | W1 |
| give the final state | `refine ⟨{ pc0 := 2, pc1 := 2, x := …, … }, ?_, rfl, rfl, rfl, rfl, rfl⟩` | R7 |
| run one instruction | `refine .head (.stx rfl) ?_` | R8, R9 |
| drain one entry | `refine .head (.drain0 l v pre post rfl (by simp)) ?_` | R8, R10 |
| read the new state | `dsimp [tinit]`, `dsimp`, `dsimp [write]` | R11 |
| end the run | `exact .refl` | R12 |
| see the state | infoview | |
