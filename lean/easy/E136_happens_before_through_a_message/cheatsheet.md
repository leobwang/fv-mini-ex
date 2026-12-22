# E136 · Happens-before through a message: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `structure`, `inductive`, `apply`, `exact` and
`simp`. **New here:** Mathlib's `Relation.TransGen` (chains of steps), and the event model that the
later clock and cut problems of the distributed-systems topic reuse:

- **An event** is a pair `(p, k) : Ev n`, the `k`-th event of process `p`, counted from 0. `n` is the
  number of processes. Every process has infinitely many events.
- **An execution** `X : Exec n` says which events are receives: `X.src f = some e` means that `f`
  receives the message sent at `e`, and `X.src f = none` means that `f` receives nothing.
- **The time stamp** `X.time e : ℕ` grows along each process and along each message, so
  happens-before has no cycles. You do not need it in this exercise.
- **One step** `Step X e f` has two constructors. `Step.loc p k` goes from `(p, k)` to `(p, k + 1)`.
  `Step.msg e f h` goes from a send `e` to its receive `f`, where `h : X.src f = some e`.
- **Happens-before** `HB X e f` means that one or more steps lead from `e` to `f`: information at `e`
  can have reached `f`.

## How to read an entry

Each entry is one tactic or one lemma used with `apply`/`exact`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `r : α → α → Prop` is any relation on any type `α`; read `r a b` as "one step leads from `a` to `b`".
- The guide's road network plays the role of the exercise's execution. `Pos` is a position
  `(street, block)`, `R : Roads` lists ferries (`R.ferry q = some p`: a ferry runs from `p` to `q`),
  `Move R` is one move (`Move.drive` one block, or `Move.sail` by ferry), `Reach R` is a chain of
  moves, and `R₀` is the network whose only ferry runs from `(2, 4)` to `(0, 1)`.
- "no goals" means the tactic closed the goal.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `HB X₁ e f` | event `e` happens before event `f` in the execution `X₁` |
| `Relation.TransGen r a c` | a chain of **one or more** `r`-steps leads from `a` to `c` (the transitive closure of `r`) |
| `Step X₁ e f` | one step leads from `e` to `f`: the next event on the same process, or a message |
| `(1, 2)` | event 2 of process 1: process first, index second |
| `X₁.src f = some e` | in `X₁`, event `f` receives the message sent at `e` |
| `case hab`, `case hbc` | the two goals after R3: the first step, the rest of the chain |

---

## Part 1 · `happens_before_through_a_message`

Statement: `HB X₁ (0, 0) (1, 2)`. Process 0 sends at `(0, 0)`, process 1 receives at `(1, 1)`, and
`(1, 2)` is the next event on process 1. No single step joins the two events, so you build a chain.

### Chains of steps

**R1 · `unfold D`** changes the **goal**: the defined name `D` is replaced by its body. Placeholders:
`(R : Roads) (p q : Pos)`, with the guide's `Reach R = Relation.TransGen (Move R)`.

| Before | After |
|---|---|
| `⊢ Reach R p q` | `⊢ Relation.TransGen (Move R) p q` |

**R3 · `apply Relation.TransGen.head (b := m)`** changes the **goal list**: a chain from `a` to `c`
becomes its first step `a → m` and the rest of the chain `m → c`. The lemma is
`Relation.TransGen.head : r a b → Relation.TransGen r b c → Relation.TransGen r a c`. The middle point
is not in the goal, so you choose it: `(b := m)` sets the lemma's argument `b`. Placeholders:
`{α : Type} (r : α → α → Prop) (a m c : α)`.

| Before | After |
|---|---|
| `⊢ Relation.TransGen r a c` | `⊢ r a m`, `⊢ Relation.TransGen r m c` |

**R2 · `apply Relation.TransGen.single`** changes the **goal**: a chain from `a` to `b` becomes a single
step. Use it for the last step of a chain. The lemma is
`Relation.TransGen.single : r a b → Relation.TransGen r a b`. Placeholders:
`{α : Type} (r : α → α → Prop) (a b : α)`.

| Before | After |
|---|---|
| `⊢ Relation.TransGen r a b` | `⊢ r a b` |

### One step: the constructors of an inductive relation

**R5 · `apply Move.sail`** changes the **goal**: it becomes the constructor's premise
`hf : R.ferry q = some p`. `apply` reads `p` and `q` off the goal. Placeholders:
`(R : Roads) (p q : Pos)`. The exercise's constructor with a premise is `Step.msg`.

| Before | After |
|---|---|
| `⊢ Move R p q` | `⊢ R.ferry q = some p` |

**R6 · `simp [R₀]`** **closes** a premise about a concrete network. It replaces `R₀` by its fields,
compares the two positions in the `if`, and takes the true branch. Give it the name of your own concrete
object. `rfl` closes such a goal too.

| Before | After |
|---|---|
| `⊢ R₀.ferry (0, 1) = some (2, 4)` | no goals |

**R4 · `exact Move.drive s b`** **closes** `Move R (s, b) (s, b + 1)`. The arguments are the **starting**
point. With numbers, Lean computes `4 + 1 = 5`, so `Move.drive 2 4` proves the goal below. The exercise's
constructor without a premise is `Step.loc`. Placeholders: `(R : Roads)`.

| Before | After |
|---|---|
| `⊢ Move R (2, 4) (2, 5)` | no goals |

### Worked combinations (W1–W2, on the road network)

**W1: drive, ferry, drive.** `Reach R₀ (2, 3) (0, 2)` goes through `(2, 4)` and `(0, 1)`. R1 and R3 split
off the first drive; R3 again splits off the ferry:

```lean-goal
⊢ Relation.TransGen (Move R₀) (2, 3) (0, 2)
⊢ Move R₀ (2, 3) (2, 4)
⊢ Relation.TransGen (Move R₀) (2, 4) (0, 2)
⊢ Move R₀ (2, 4) (0, 1)
⊢ Relation.TransGen (Move R₀) (0, 1) (0, 2)
```

R4 closes the first drive, R5 → R6 the ferry, and R2 → R4 the last drive.

**W2: the same chain as one term.** `.head step rest` puts a step in front of a chain, and `.single step`
ends it. Each step fixes the next point, so no `(b := …)` is needed.

---

## Part 2 · `happens_before_along_a_process`

Statement: `HB X₁ (0, 0) (0, 2)`. Both events are on process 0, two local steps apart, so the message is
not used. Use R1, R3, R4 and R2 as in Part 1. `Step.loc` moves by exactly one event, so the chain needs
the event in between.

## Traps

- A wrong start in `exact Step.loc p k`, or `Step.loc` on a message step, does not say "type mismatch".
  The error is "typeclass instance problem is stuck: OfNat (Fin ?m) …". Check the process and the index
  against the goal's **first** event.
- `apply Relation.TransGen.single` works on any chain, even when no single step joins the two ends. It
  then leaves a false goal such as `Step X₁ (0, 0) (1, 2)`. `constructor` does the same, because `single`
  is the first constructor of `TransGen`. Use R3 until one step is left.
- `apply Relation.TransGen.head` without `(b := …)` leaves the middle point as `?b` in both goals and adds
  a third goal for it.
- Write the full name `Relation.TransGen.head`: `TransGen.head` alone is an unknown identifier.
- Plain `simp` makes no progress on the premise of a message step. It needs the execution's name (R6).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| replace a defined relation by its body | `unfold D` | R1 |
| split a chain at a point `m` you choose | `apply Relation.TransGen.head (b := m)` | R3 |
| a chain that is one step | `apply Relation.TransGen.single` | R2 |
| a step whose constructor has a premise | `apply` the constructor, then prove the premise | R5 |
| a premise about a concrete object `D` | `simp [D]` | R6 |
| a step whose constructor has no premise | `exact` the constructor at the starting point | R4 |
| work on one goal of two | `· tac` | TACTIC_STATES |
| the whole chain as a term | `.head step rest`, `.single step` | W2 |
| see the state | infoview | |
