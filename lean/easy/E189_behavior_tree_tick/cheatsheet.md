# E189 · Ticking a behavior tree: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `inductive`, `structure` and `match`.
**New here:** an inductive type whose constructors hold a `List` of the type itself (*nested*), functions
that call each other (`mutual … end`), and the behavior-tree model `BT` with its `tick`.

**The model.** `W` is the type of worlds (what the robot senses). One tick of a node in a world `w : W`
reports one `Status`:

| Node | Reports |
|---|---|
| `cond p` | `success` if `p w` is true, else `failure`; never `running` |
| `act f` | `f w`, any of the three |
| `seq l` | the first child status that is not `success`; `success` if all succeed or `l = []` |
| `fb l` | the first child status that is not `failure`; `failure` if all fail or `l = []` |
| `inv t` | the status of `t` with `success` and `failure` swapped; `running` stays |

A child after the stopping point is not ticked. `tick` takes only the tree and the world, so nothing is
remembered: every tick starts again at the first child. That makes the tree *reactive*: the battery is
checked again on every tick. An action here only reports a status; its effect on the world is not modeled.

**Why three functions.** `seq` and `fb` hold a list of trees, so `tick` needs a recursion over that list:
`tickSeq` and `tickFb`. They call `tick` on each child and `tick` calls them, hence `mutual`. Every call is
on a smaller piece of the tree, so Lean accepts the definitions without a termination proof.

## How to read an entry

Each entry is one tactic step. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : Bool → Prop`). The step changes only the part inside `P (…)`.
- The entries use the guide's alarm rules, not the exercise's trees. `holds a r` says whether rule `a`
  holds for the readings `r : Nat → Bool`. A rule is `sensor i` (is `r i` true?), `all rs` or `any rs`, and
  `holdsAll`, `holdsAny` go through the list `rs`. In the readings `night`, only sensor 2 is on.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `{ atShelf := true, battery := 50 }` | the world written `⟨true, 50⟩` in the statement |
| `tick task w` | the status `task` reports when ticked once in the world `w` |
| `Status.success` | the status written `.success`; Lean prints the full name |
| `BT.seq [a, b]`, `BT.fb [a, b]` | a sequence and a fallback with children `a`, `b` |
| `lowBattery.inv` | `BT.inv lowBattery` |
| `match x with \| … => …` | a case split on `x` that is not decided yet |

---

## Part 1 · `task_charged`

Statement: `tick task ⟨true, 50⟩ = .success`. At the shelf with battery 50, one tick of `task` reports
success. Predict the status of each node first, then use R1 or R2. R3 and R4 are for following the
evaluation by hand; the proof does not need them.

### Running a function on concrete values

**R1 · `decide`** **closes** the goal. It evaluates a decidable statement and succeeds if the result is
true. The statement must have no variables. An equation between two `Bool`s is decidable, and so is one
between two `Status`es, because `Status` is declared with `deriving DecidableEq`.

| Before | After |
|---|---|
| `⊢ holds (Rule.any [Rule.sensor 0, Rule.sensor 2]) night = true` | no goals |

**R2 · `rfl`** **closes** the goal `a = b` when both sides compute to the same value. It needs no decidable
equality, but it only proves equations.

| Before | After |
|---|---|
| `⊢ holds (Rule.all [Rule.sensor 2, Rule.sensor 0]) night = false` | no goals |

### One step at a time

**R3 · `rw [holds]`** changes the **goal**: a call of the evaluator becomes the right side of the defining
equation that matches it. Placeholders: `(rs : List Rule) (r : Nat → Bool)`. In the exercise, `rw [tick]`
does this once the tree is visible (`unfold task` first).

| Before | After |
|---|---|
| `⊢ P (holds (Rule.all rs) r)` | `⊢ P (holdsAll rs r)` |

**R4 · `simp only [holdsAll, ha]`** changes the **goal**: it unfolds the list function at `a :: rs`, puts in
the value of the first element from `ha`, and so decides the `match`. If the rest is a written-out list, it goes
on through that list too, so give it one fact per element (W1). Placeholders:
`(a : Rule) (rs : List Rule) (r : Nat → Bool) (ha : holds a r = true)`.

| Before | After |
|---|---|
| `⊢ P (holdsAll (a :: rs) r)` | `⊢ P (holdsAll rs r)` |

### Worked combinations (W1–W2, on objects that are not the exercise's)

**W1.** An evaluation by hand. R3 opens the `all`. Then prove one fact per element, each by R1:
`ha : holds (.sensor 2) night = true` and `hb : holds (.any [.sensor 0, .sensor 1]) night = false`. With both,
`simp only [holdsAll, ha, hb]` (R4) closes the goal:

```lean-goal
⊢ holds (Rule.all [Rule.sensor 2, Rule.any [Rule.sensor 0, Rule.sensor 1]]) night = false
⊢ holdsAll [Rule.sensor 2, Rule.any [Rule.sensor 0, Rule.sensor 1]] night = false
```

**W2.** To check a prediction about one part, state it as an `example` of its own and use R1. In the
exercise, write `example : tick lowBattery ⟨true, 50⟩ = … := by decide` above the theorem, with your
prediction in place of `…`:

```lean-goal
⊢ holds (Rule.any [Rule.sensor 0, Rule.sensor 1]) night = false
```

---

## Part 2 · `task_low_battery`

Statement: `tick task ⟨true, 10⟩ = .running`. The robot is at the shelf, but with battery 10 one tick of
`task` reports running. Use R1 or R2 as in Part 1. The part to think about is the prediction: which node
reports `running`, and why the fallback stops there.

---

## Traps

- `running` is neither `success` nor `failure`, so it stops a `seq` **and** a `fb`.
- A wrong prediction gives no goal to work on. `decide` fails with *proved that the proposition … is false*:
  the statement is wrong, not the tactic.
- `decide` needs concrete values. For a variable world `w` it fails with *Expected type must not contain free
  variables*. Then unfold the functions step by step (R3, R4).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| run a function on concrete values | `decide` | R1 |
| both sides compute to the same value | `rfl` | R2 |
| unfold one call | `rw [f]` | R3 |
| unfold a list function whose first element is known | `simp only [f, h]` | R4 |
| check a prediction about a subtree | `example : tick t w = s := by decide` | W2 |
| see the state | infoview | |
