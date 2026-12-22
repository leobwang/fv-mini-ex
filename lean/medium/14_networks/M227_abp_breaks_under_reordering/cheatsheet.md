# M227 · The alternating-bit protocol fails over a reordering channel: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `structure`, `{ s with … }`, `inductive`, `List`, `Bool`.
**New here:** a protocol as an inductive step relation, a channel that reorders packets, a run built with
`Relation.ReflTransGen`, and refuting a safety property by exhibiting a run. If you did E139 (a run through
a lossy channel), R3–R6 are familiar.

**The model.** The *alternating-bit protocol* repeats one packet until it is acknowledged, like M226, but its
sequence number has only one bit. The bit flips from each element to the next, so element 0 carries `false`,
element 1 `true`, element 2 `false` again.

| Step | Action | Guard | What changes |
|---|---|---|---|
| `send m` | the sender (re)transmits element `i` | `input[s.i]? = some m` | `(s.sb, m)` is added at the front of `dch` |
| `recv b m` | the receiver takes packet `(b, m)` | `(b, m) ∈ s.dch` | the packet leaves `dch`, `b` goes to the front of `ach`. If `b = s.rb`: `m` is appended to `out`, `rb` flips |
| `ack b` | the sender takes ack `b` | `b ∈ s.ach` | the ack leaves `ach`. If `b = s.sb`: `i` goes up by 1, `sb` flips |
| `loseD p`, `loseA b` | the channel drops an element | it is in the channel | it leaves `dch` or `ach` |

The channel is a *bag channel*: a receive may take any element, not only the oldest one. A channel that
keeps the order cannot let an old copy arrive after a newer packet.

*Safety* means that every reachable state is good. To refute it you need only one run that reaches a bad
state. Nothing is proved about all runs here, so there is no invariant and no induction.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- "no goals" means the tactic closed the goal.
- `{α : Type}` is any type and `r : α → α → Prop` any step relation on it.
- Entries that need a machine use the guide's toy, a lift. Its state is `Lift`, with fields `floor : ℕ` and
  `log : List ℕ`, and `ground` is floor 0 with an empty log. `Move` has two actions: `stop k` (guard:
  `k` is the current floor; it is added to the log) and `climb k` (guard: `k` is in the log; it is taken out,
  and the lift goes up one floor if `k` is the current floor). In the exercise, `send` works like `stop`, and
  `recv` and `ack` work like `climb`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `⟨1, true, false, [0], [(true, 1)], []⟩` | the state with `i = 1`, `sb = true`, `rb = false`, `out = [0]`, `dch = [(true, 1)]`, `ach = []` |
| `{ i := 1, sb := true, … }` | the same kind of literal, as Lean prints it |
| `{ i := …, … }.out` | a field of such a literal; `decide` and `simp` evaluate it |
| `Relation.ReflTransGen (Step [0, 1, 2]) s t` | a run: zero or more actions lead from `s` to `t` |
| `l₁ <+: l₂` | `l₁` is a prefix of `l₂`: `l₂` is `l₁` followed by some list |
| `¬x <+: y` | `x` is not a prefix of `y` |
| `l[n]?` | `some a` if `a` is the element of `l` at position `n` (from 0), and `none` past the end |
| `l.erase x` | `l` without the first copy of `x` |
| `!b` | the other bit |
| `?m.29` (in an error) | a value Lean has not worked out yet |

---

## Part 1 · `wrong_output`

Statement: some run leads from `init` to a state whose output is not a prefix of `[0, 1, 2]`. Find the run on
paper first; Lean only checks it.

### The witness and the claims about it

**R1 · `refine ⟨a, ?_, ?_⟩`** changes the **goal list**: you give the witness `a`, and one goal per claim about
it is left. Here `a` is the final state of your run. Placeholders: `{α : Type} (Q R : α → Prop) (a : α)`.

| Before | After |
|---|---|
| `⊢ ∃ x, Q x ∧ R x` | `⊢ Q a`, `⊢ R a` |

**R2 · `decide`** **closes** a statement that Lean can evaluate, because it has only concrete values. It works
for `<+:`, `¬`, `<`, `=` and `∈` on lists of numbers and bits, and it reads the field of a state literal by
itself. If the statement is false, the error says so. No placeholders.

| Before | After |
|---|---|
| `⊢ ¬{ floor := 3, log := [2, 0] }.log <+: [2, 1, 0]` | no goals |
| `⊢ 0 ∈ { floor := 3, log := [2, 0] }.log` | no goals |

### Building a run from its start

**R3 · `refine .head h ?_`** changes the **goal**: it takes the first step of the run, and the goal becomes
the rest of the run. The lemma is
`Relation.ReflTransGen.head : r a b → Relation.ReflTransGen r b c → Relation.ReflTransGen r a c`. Lean knows
from the goal that `.head` is short for the full name, and it reads the middle state `b` off the step.
Placeholders: `{α : Type} (r : α → α → Prop) (a b c : α)`.

| Before | After |
|---|---|
| `h : r a b ⊢ Relation.ReflTransGen r a c` | `⊢ Relation.ReflTransGen r b c` |

**R4 · `refine .climb 1 ?_`** changes the **goal**: the step is proved by the constructor you choose, and its
guard is left. The arguments before the guard are the data of the step: one number here, a bit and an element
for `.recv`. In one go: `.climb 1 (by decide)`, which you can write in place of `h` in R3. No placeholders.

| Before | After |
|---|---|
| `⊢ Move { floor := 1, log := [1, 0] } { floor := 2, log := [0] }` | `⊢ 1 ∈ { floor := 1, log := [1, 0] }.log` |

**R5 · `rfl`** **closes** an equation whose two sides evaluate to the same value. Use it for the guard of
`send`, which is a list lookup. No placeholders.

| Before | After |
|---|---|
| `⊢ [5, 7][{ floor := 1, log := [] }.floor]? = some 7` | no goals |

**R6 · `refine .single ?_`** changes the **goal**: a run of exactly one step becomes that step. Use it for the
last action. The lemma is `Relation.ReflTransGen.single : r a b → Relation.ReflTransGen r a b`.
If you took the last action with R3 instead, the run left goes from a state to itself: `exact .refl` closes it.
`Relation.ReflTransGen.refl : Relation.ReflTransGen r a a` is the run with zero steps. Placeholders:
`{α : Type} (r : α → α → Prop) (a b : α)`.

| Before | Tactic | After |
|---|---|---|
| `⊢ Relation.ReflTransGen r a b` | `refine .single ?_` | `⊢ r a b` |
| `⊢ Relation.ReflTransGen r a a` | `exact .refl` | no goals |

### Reading the state you are in

**R7 · `simp [D]`** changes the **goal**: it evaluates the state literals in it. An `if` with concrete values
picks its branch, `erase` removes the first copy, and the definition `D` is unfolded. After the first action of
the exercise write `simp [init]`, and later plain `simp`. This step is for you, not for Lean: the proof also
passes without it. If the state is already a plain literal (after R8), leave it out: `simp` fails when it has
nothing to do. Placeholders: `(c : Lift)`, `(P : Lift → Prop)`.

| Before | After |
|---|---|
| `⊢ Relation.ReflTransGen Move { floor := ground.floor, log := 0 :: ground.log } c` | `⊢ Relation.ReflTransGen Move { floor := 0, log := [0] } c` |
| `⊢ P { floor := if 2 = 2 then 2 + 1 else 2, log := [2, 1, 2].erase 2 }` | `⊢ P { floor := 3, log := [1, 2] }` |

**R8 · `refine .head (b := …) h ?_`** changes the **goal** as R3 does, but you write the state after the step
yourself. `(b := …)` sets the argument of the lemma that is called `b`. Lean checks your state against the
constructor, and the goal shows it exactly as you wrote it. The proof then reads like the table you made on
paper. Placeholders: `(c : Lift)`.

| Before | After `refine .head (b := ⟨0, [0]⟩) (.stop 0 rfl) ?_` |
|---|---|
| `⊢ Relation.ReflTransGen Move ground c` | `⊢ Relation.ReflTransGen Move { floor := 0, log := [0] } c` |

### Worked combinations (on the lift)

**W1** is a run of three actions: stop at floor 0, climb, stop at floor 1. Each action is R3 with R4, then R7;
the last one is R6. Its goals at the start and after each `simp`:

```lean-goal
⊢ Relation.ReflTransGen Move ground { floor := 1, log := [1] }
⊢ Relation.ReflTransGen Move { floor := 0, log := [0] } { floor := 1, log := [1] }
⊢ Relation.ReflTransGen Move { floor := 1, log := [] } { floor := 1, log := [1] }
```

**W2** proves "some run reaches a state whose log is shorter than its floor number", the same shape as the
exercise: R1, a run with R8 and R6, then R2.

**W3** is W1 without `simp`. After two actions the first state in the goal is already hard to read, and it
grows with every further action. Here is the goal after one:

```lean-goal
⊢ Relation.ReflTransGen Move { floor := ground.floor, log := 0 :: ground.log } { floor := 1, log := [1] }
```

---

## Part 2 · `sender_ahead`

Statement: some run leads from `init` to a state with `s.out.length < s.i`. `s.i` is the number of elements the
sender believes to be delivered, so it has moved past an element that the receiver never got. In M226, whose
numbers do not repeat, `s.i ≤ s.out.length` holds in every reachable state.

There are no new entries. Use R1–R8 as in Part 1, with another run. Part 1 needs one packet that arrives too
late; this part needs one ack that arrives too late. The second claim is again a computation (R2). For the
lift in W2 it is

```lean-goal
⊢ { floor := 1, log := [] }.log.length < { floor := 1, log := [] }.floor
```

---

## Traps

- `refine ⟨_, ?_, ?_⟩` fails: "don't know how to synthesize placeholder for argument `w`". Lean cannot guess
  the final state before it has seen the run. Write it out (R1).
- The order inside the final state counts. A new packet or ack goes to the **front** of its list, so an ack
  `false` received after an ack `true` gives `[false, true]`. The state with `[true, false]` is another state.
- If a step ends in the wrong state, the message depends on the guard. With `(by decide)` you get "Expected
  type must not contain metavariables", which says nothing about the state. Take the step with R3 and R7 instead
  (without `(b := …)`): the goal then shows the state you really reached. If this happens at the last action,
  compare that state with your final state next to it, and correct the one that is wrong.
- After R3 and R7 at the last action the goal is still open, even when the two states agree: `simp` does not
  close a run from a state to itself. Write `exact .refl` (R6). If it fails with "Type mismatch", the two states
  still differ.
- "`simp` made no progress" after `refine .head (b := …) h ?_`: the state is already a literal, so there is
  nothing to evaluate. Leave `simp` out after R8.
- "Tactic `decide` proved that the proposition `(true, 1) ∈ …` is false" means that this packet is not in the
  channel at this point of the run. It was never sent, or an earlier action took it out.
- `rfl` does not prove `(b, m) ∈ s.dch`: membership is not an equation. Use `by decide`.
- `.send 0 rfl` works only while the sender is at element 0. At `i = 1` the sender can no longer send
  element 0, so a second copy must be sent before its ack arrives.
- `decide` cannot find the run: "failed to synthesize Decidable". Lean has no procedure that searches
  for runs, and neither `grind` nor `aesop` finds this one.
- Six fields: `⟨…⟩` with one missing gives "Insufficient number of fields".

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| give the final state | `refine ⟨⟨i, sb, rb, out, dch, ach⟩, ?_, ?_⟩` with your values | R1 |
| take the first action of a run | `refine .head h ?_` with a constructor for `h` | R3, R4 |
| prove a `send` | `.send m rfl` | R4, R5 |
| prove a `recv` or an `ack` | `.recv b m (by decide)`, `.ack b (by decide)` | R4, R2 |
| see the state you are in | `simp [init]`, later `simp` | R7 |
| write the state you are in | `refine .head (b := ⟨…⟩) h ?_` | R8 |
| finish with the last action | `exact .single h` | R6 |
| close a run from a state to itself | `exact .refl` | R6 |
| a claim about a concrete state | `decide` | R2 |
| see the goal | infoview | |
