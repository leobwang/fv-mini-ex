# E134 · An SC interleaving witness: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `structure`, `{ s with … }`, `inductive` and `∃`.
**New here:** a memory model as a state machine (a state, a step relation, a run), and building a run by
hand with `Relation.ReflTransGen`. The other memory-model problems of this topic use the same pattern.

**The model.** A *litmus test* is a tiny fixed program that shows which outcomes a memory model allows. This
one is *store buffering* (SB): each thread stores to one cell, then loads the other cell.

| Step | Thread | Instruction | Guard | New state |
|---|---|---|---|---|
| `st0` | T0 | `x := 1` | `s.pc0 = 0` | `{ s with x := 1, pc0 := 1 }` |
| `ld0` | T0 | `r0 := y` | `s.pc0 = 1` | `{ s with r0 := s.y, pc0 := 2 }` |
| `st1` | T1 | `y := 1` | `s.pc1 = 0` | `{ s with y := 1, pc1 := 1 }` |
| `ld1` | T1 | `r1 := x` | `s.pc1 = 1` | `{ s with r1 := s.x, pc1 := 2 }` |

The guards keep each thread's instructions in program order. Nothing orders the two threads against each
other, so a run is any *interleaving* of the two programs. A store changes memory at once and a load reads
memory directly: that is *sequential consistency* (SC).

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `R` is "the rest of your goal". The step changes only the part inside `R (…)`.
- "closes" means the tactic leaves no goal.
- Entries that need a machine use the guide's toy, a lift with one button: `Lift` has a `floor : ℕ` and a
  `call : ℕ` (0 when nobody has called it); a `Move` step is `press` (guard `l.call = 0`, sets `call` to 4)
  or `ride` (guard `l.call = 4`, copies `call` into `floor` and resets `call`); `idle` is the start state,
  floor 1 and not called.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `{ pc0 := 2, pc1 := 2, x := 1, … }` | the state with these field values |
| `init.y` | field `y` of the start state, not evaluated yet |
| `SCStep s s'` | one instruction leads from `s` to `s'` |
| `Relation.ReflTransGen SCStep s s'` | zero or more instructions lead from `s` to `s'` |
| `?m.55 = ?m.55` (in an error) | the type of `rfl` before Lean knows the two sides |

---

## Part 1 · `sb_01_allowed`

Statement: some state `s` can be reached from `init`, both threads are finished in it (`pc0 = 2`,
`pc1 = 2`), and it has `r0 = 0` and `r1 = 1`. Decide on the run before you write any Lean: list the four
instructions in the order they run, then the values of the six fields at the end.

### The witness

**R1 · `refine ⟨w, ?_, rfl, rfl⟩`** changes the **goal**: `w` is the witness for the `∃`, each `rfl` proves
one equation about `w` by computation, and `?_` leaves the remaining part as the goal. The exercise has four
equations, so it needs four `rfl`s. Placeholders: `(R : Lift → Prop)`, with
`w = { floor := 2, call := 3 }`.

| Before | After |
|---|---|
| `⊢ ∃ l, R l ∧ l.floor = 2 ∧ l.call = 3` | `⊢ R { floor := 2, call := 3 }` |

### Building the run

**R2 · `refine .head h ?_`** changes the **goal**: it takes the first step of the run, and the goal becomes
the rest of the run. The lemma is
`Relation.ReflTransGen.head : r a b → Relation.ReflTransGen r b c → Relation.ReflTransGen r a c`. Lean knows
from the goal that `.head` is short for the full name. Placeholders:
`{α : Type} (r : α → α → Prop) (a b c : α)`.

| Before | After |
|---|---|
| `h : r a b ⊢ Relation.ReflTransGen r a c` | `⊢ Relation.ReflTransGen r b c` |

**R3 · `refine .press ?_`** changes the **goal**: a step is proved by the constructor you choose, and its
guard is left. The guard holds by computation, so `rfl` closes it. In one go the step is `.press rfl`, which
is what goes in place of `h` in R2: `refine .head (.press rfl) ?_`. In the exercise the constructors are
`.st0`, `.ld0`, `.st1` and `.ld1`. Placeholders: `(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ Move { floor := n, call := 0 } { floor := n, call := 4 }` | `⊢ { floor := n, call := 0 }.call = 0` |

**R4 · `dsimp only [d]`** changes the **goal**: it unfolds the definition `d` and evaluates each field of a
state that is written out. After R2 the new state is written in terms of the old one; this makes it readable.
Use `dsimp only [init]` after the first step and plain `dsimp only` after the others. Placeholders:
`(R : Lift → Prop) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ R { floor := idle.floor, call := 7 }` | `⊢ R { floor := 1, call := 7 }` (with `[idle]`) |
| `⊢ R { floor := { floor := n, call := 0 }.floor, call := 7 }` | `⊢ R { floor := n, call := 7 }` (plain) |

**R5 · `exact .refl`** **closes** a run from a state to itself: zero steps. Placeholders:
`{α : Type} (r : α → α → Prop) (a : α)`.

| Before | After |
|---|---|
| `⊢ Relation.ReflTransGen r a a` | closed |

### Worked combination (W1, on the lift)

**W1** proves that some run takes the lift to floor 4: R1, then R2 with R3 and R4 for each of the two steps,
then R5. Its goals after R1, after `press` and R4, and after `ride` and R4:

```lean-goal
⊢ Relation.ReflTransGen Move idle { floor := 4, call := 0 }
⊢ Relation.ReflTransGen Move { floor := 1, call := 4 } { floor := 4, call := 0 }
⊢ Relation.ReflTransGen Move { floor := 4, call := 0 } { floor := 4, call := 0 }
```

## Traps

- The witness has six fields and the statement fixes only four. A wrong `x` or `y` passes R1 and fails only at
  the last line: `exact .refl` reports "Type mismatch" and prints the two different states.
- A run in the wrong order fails at the same place. The first state in that message is where your run really
  ends; compare its `r0` and `r1` with the witness.
- An instruction taken too early fails at its guard: starting with `.ld0 rfl` reports that `rfl` "is expected
  to have type `init.pc0 = 1`".
- Plain `dsimp only` right after the first step fails with "`dsimp` made no progress", because it does not
  unfold `init`. Name it: `dsimp only [init]`.
- R4 is only there for you to read the goal. The proof also passes without it, but each state is then printed
  inside the next one.
- Keep the dot: `.st0 rfl`. Plain `st0 rfl` is an "Unknown identifier"; the full name is `SCStep.st0`.
- `decide` cannot find the run: the `∃` ranges over infinitely many states, and Lean has no `Decidable`
  instance for the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| give the final state | `refine ⟨{ pc0 := 2, pc1 := 2, x := …, … }, ?_, rfl, rfl, rfl, rfl⟩` | R1 |
| run one instruction | `refine .head (.st0 rfl) ?_` | R2, R3 |
| read the state after the first step | `dsimp only [init]` | R4 |
| read the state after a later step | `dsimp only` | R4 |
| end the run | `exact .refl` | R5 |
| see the state | infoview | |
