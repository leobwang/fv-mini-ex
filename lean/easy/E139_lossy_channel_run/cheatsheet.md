# E139 · A run through a lossy channel: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `structure`, `{ s with … }`, `inductive` and `Option`.
**New here:** a network protocol as a state machine (a state, a step relation, a run), a channel that may
lose packets, and building runs with `Relation.ReflTransGen`, from the start or at the end. The other
protocol problems of this topic use the same pattern.

**The model.** The channel holds at most one packet, and the sender only ever sends `m`.

| Step | Action | Guard | New state |
|---|---|---|---|
| `send` | the sender puts a copy of `m` in the channel | none | `{ s with ch := some m }` |
| `lose` | the channel drops what it holds | none | `{ s with ch := none }` |
| `recv x h` | the receiver takes packet `x` and outputs it | `h : s.ch = some x` | `{ ch := none, out := s.out ++ [x] }` |

Any action whose guard holds may happen next, so a run may lose packets or not. "Some run delivers `m`" says
that delivery is possible, not that it must happen. The receiver does not notice copies: sending again after a
delivery makes it output `m` twice. Real protocols add sequence numbers to prevent that.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- "closes" means the tactic leaves no goal.
- `{α : Type}` is any type and `r : α → α → Prop` any step relation on it.
- Entries that need a machine use the guide's toy, a coin jar with a lid: `Jar` has `coins : ℕ` and
  `shut : Bool`. An `Act` step is `unlock` (no guard, sets `shut` to `false`) or `add k h` (adds `k` coins;
  guard `h : j.shut = false`). `new` is the start state, empty and shut.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `{ ch := some m, out := [] }` | the state with packet `m` in transit and nothing output yet |
| `init.out` | field `out` of the start state, not evaluated yet; it is `[]` |
| `Step m s s'` | one action leads from `s` to `s'` |
| `Relation.ReflTransGen (Step m) s s'` | zero or more actions lead from `s` to `s'` |
| `s.out ++ [m]` | the output list of `s` with `m` added at the end |
| `?m.13 = ?m.13` (in an error) | the type of `rfl` before Lean knows the two sides |

---

## Part 1 · `receiver_gets`

Statement: a run leads from `init` to the state where the channel is empty and the receiver has output exactly
`[m]`. Both ends of the run are known, so write it from its start, one action at a time.

### Building a run from its start

**R1 · `refine .head h ?_`** changes the **goal**: it takes the first step of the run, and the goal becomes
the rest of the run. The lemma is
`Relation.ReflTransGen.head : r a b → Relation.ReflTransGen r b c → Relation.ReflTransGen r a c`. Lean knows
from the goal that `.head` is short for the full name, and it reads the middle state `b` off the step.
Placeholders: `{α : Type} (r : α → α → Prop) (a b c : α)`.

| Before | After |
|---|---|
| `h : r a b ⊢ Relation.ReflTransGen r a c` | `⊢ Relation.ReflTransGen r b c` |

**R2 · `refine .single ?_`** changes the **goal**: a run of exactly one step becomes that step. The lemma is
`Relation.ReflTransGen.single : r a b → Relation.ReflTransGen r a b`. Placeholders:
`{α : Type} (r : α → α → Prop) (a b : α)`.

| Before | After |
|---|---|
| `⊢ Relation.ReflTransGen r a b` | `⊢ r a b` |

### Proving one step

**R3 · `exact .unlock`** **closes** a step whose constructor has no arguments. In the exercise these are `.send`
and `.lose`. You can also write the constructor in place of `h` in R1: `refine .head .unlock ?_`.
Placeholders: `(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ Act { coins := n, shut := true } { coins := n, shut := false }` | closed |

**R4 · `refine .add 3 ?_`** changes the **goal**: the step is proved by the constructor you choose, and its
guard is left. The first argument is the data of the step (here 3 coins; for `.recv`, the packet). The guard
holds by computation, so `rfl` closes it, and `exact .add 3 rfl` does both at once. Placeholders: `(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ Act { coins := n, shut := false } { coins := n + 3, shut := false }` | `⊢ { coins := n, shut := false }.shut = false` |

### Worked combination (W1, on the jar)

**W1** unlocks the jar, adds 5 coins, then 2: R1 with R3, R1 with R4, then R2 and R4. Its goals at the
start and after the first action (`new.coins` is `0`, not evaluated yet):

```lean-goal
⊢ Relation.ReflTransGen Act new { coins := 7, shut := false }
⊢ Relation.ReflTransGen Act { coins := new.coins, shut := false } { coins := 7, shut := false }
```

---

## Part 2 · `resend_delivers`

Statement: from every state `s`, some run leads to the state with an empty channel and output `s.out ++ [m]`. In
particular this holds for a state that a run from `init` has reached, whatever that run lost. `s.ch` is unknown, so the
run must start with a send. Prove the send as a run of its own, then add the receive at its **end**.

**R5 · `have h' := h.tail hs`** changes the **context**: it adds a run that is one step longer than `h`. The
lemma is `Relation.ReflTransGen.tail : Relation.ReflTransGen r a b → r b c → Relation.ReflTransGen r a c`, and
`h.tail hs` is short for `Relation.ReflTransGen.tail h hs`. The step `hs` may be a constructor as in R3 and R4:
`h.tail (.add 5 rfl)`. If the longer run is the goal itself, write `exact h.tail hs`. Placeholders:
`{α : Type} (r : α → α → Prop) (a b c : α)`.

| Before | After |
|---|---|
| `h : Relation.ReflTransGen r a b, hs : r b c ⊢ Relation.ReflTransGen r a c` | `h' : Relation.ReflTransGen r a c ⊢ Relation.ReflTransGen r a c` |

**W2** extends a given run of the jar by two steps: R5 with R4, twice.

---

## Traps

- `refine .head (.recv m rfl) ?_` from an arbitrary `s` fails: `rfl` would have to prove `s.ch = some m`, and
  nothing says that a packet is in transit in `s`. Send first.
- In Part 2, `refine .single ?_` leaves one single step from `s` to the final state. No action does that unless
  `m` happens to be in transit in `s`. Two steps are needed.
- `have h1 := .single .send` without a type fails: Lean cannot tell which states you mean. Write
  `have h1 : Relation.ReflTransGen (Step m) s { ch := some m, out := s.out } := .single .send`.
- In Part 1, `exact .refl` (the run with zero steps) fails with "Type mismatch" as long as the two states in
  the goal differ.
- Put parentheses around a constructor with arguments: `.single (.recv m rfl)`. Without them Lean reports
  "Function expected".
- Keep the dot: `.send`. Plain `send` is an "Unknown identifier"; the full name is `Step.send`.
- `decide` cannot find the run: "Expected type must not contain free variables". `m` is arbitrary, and Lean has
  no procedure that searches for runs.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| take the first action of a run | `refine .head .send ?_` | R1, R3 |
| the run is one action | `refine .single ?_` | R2 |
| prove a step without a guard | `.send`, `.lose` | R3 |
| prove a step with data and a guard | `.recv x rfl` | R4 |
| a run of one action, by name | `have h1 : Relation.ReflTransGen (Step m) s s' := .single hs` | R2 |
| add an action at the end of a run `h` | `have h' := h.tail hs` | R5 |
| finish with the last action | `exact h.tail hs` | R5 |
| see the state | infoview | |
