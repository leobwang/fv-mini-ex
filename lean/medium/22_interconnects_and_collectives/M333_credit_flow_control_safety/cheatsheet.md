# M333 · Credit-based flow control never overflows the receiver buffer: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `structure`, `inductive`, `def`, `have`, `rfl`, `decide`,
`simp`. **New here:** a protocol as an inductive step relation, reachability as
`Relation.ReflTransGen`, induction over a run, an inductive invariant, and credit-based flow control
itself:

Credit-based flow control (InfiniBand, PCIe, NVLink links) keeps a receiver buffer of `B` slots from
overflowing without ever checking it on arrival. A *flit* (flow-control unit) is the piece of a packet that
one buffer slot holds. The sender starts with `B` credits, one per slot. It may
send a flit only while it holds a credit, and sending spends one. When the receiver drains a flit from its
buffer, the freed slot's credit travels back to the sender. Flits and credits may wait on their wires for
any time, so the four moves interleave in any order. The safety claim is that the buffer never holds more
than `B` flits. Here `arrive` does not check the capacity, so an overflow would show up in the model: the
theorem is not vacuous.

`buf ≤ B` alone is not an *inductive* invariant: a state with `buf = B` and a flit on the wire satisfies
it, and one `arrive` breaks it (Part 1). Such a state is unreachable, but a proof by induction over runs
only knows what the invariant says. The frozen `Inv B s` says more: every credit is in exactly one of four
places, `credits + wire + buf + ret = B`. That *is* preserved by every move (Part 2), and it implies the
bound (Part 3) and that some move is enabled (Part 4).

## How to read an entry

Each entry is one tactic or one proof term. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type, `r : α → α → Prop` is any relation.
- Entries that need a concrete relation use the guide's toy: `Jar` (units of water in jars `a` and `b`)
  and `Pour j j'` (pour one unit from a non-empty jar into the other).
- "no goals" means the tactic closed the goal.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `St`, `s.credits`, `s.buf` | a link state and its fields: four natural numbers |
| `⟨0, 1, 1, 0⟩` | the state literal with `credits = 0, wire = 1, buf = 1, ret = 0`, fields in declaration order |
| `{ s with wire := s.wire - 1, buf := s.buf + 1 }` | the state `s` with two fields replaced (structure update) |
| `{ credits := b✝.credits, wire := b✝.wire - 1, … }` | how Lean prints that update: every field written out |
| `{ credits := …, … }.buf` | a field of a literal. `simp only` evaluates it (R2); `omega` cannot see inside it |
| `Step s s'` | one move takes `s` to `s'`; the four constructors are the four moves |
| `Relation.ReflTransGen Step (init B) s` | `s` is reached from `init B` by zero or more moves |
| `b✝`, `c✝` | names Lean made up: after R6, the state before and after the last move |
| `a✝ : Relation.ReflTransGen Step (init B) b✝` | the run up to the last move (not needed) |
| `h✝ : 0 < b✝.credits` | the move's precondition, unnamed, after `cases` (R8) |
| `¬0 < s.ret` | `s.ret` is not positive, so it is `0` |
| `case tail.send` | the goal for a run whose last move is `send` |

---

## Part 1 · `buf_bound_not_inductive`

Statement: `¬ ∀ (B : ℕ) (s s' : St), s.buf ≤ B → Step s s' → s'.buf ≤ B`. It is not true that every move
from a state within the bound stays within it. Give one counterexample: a capacity, a state, and a move.

**R1 · `intro h`** on a negation changes the **goal and the context**. `¬ P` means `P → False`, so `intro`
assumes `P` and the goal becomes `False`. Placeholders: `(P : Prop)`.

| Before | After |
|---|---|
| `⊢ ¬P` | `h : P ⊢ False` |

**R2 · `simp only`** with no lemmas changes the **goal**: a field of a structure literal is evaluated,
`{ a := x, b := y }.a` becomes `x`. The update `{ j with a := j.a - 1 }` is such a literal: it copies the
fields it does not replace from `j`. Placeholders: `(j : Jar) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P { a := j.a - 1, b := j.b }.a` | `⊢ P (j.a - 1)` |

**R3 · `exact Pour.ab _ (by decide)`** **closes** a goal `Pour j j'`. A constructor of an inductive relation
is a proof: `Pour.ab j h : Pour j { j with a := j.a - 1, b := j.b + 1 }`. Lean accepts it for any `j'` that
computes to that state, here `⟨1, 1⟩`. The `_` is read off the goal, and `(by decide)` proves `0 < j.a` for
a literal `j`. Placeholders: the literal jars `⟨2, 0⟩` and `⟨1, 1⟩`.

| Before | After |
|---|---|
| `⊢ Pour { a := 2, b := 0 } { a := 1, b := 1 }` | no goals |

**R4 · `have h1 := h a _ hq hs`** changes the **context**: it adds the instance of a `∀` hypothesis. The
arguments go in the order of the `∀`s and `→`s. A `_` is filled in from the types of later arguments: here
`b` from `hs : S a b`. In the exercise the `_` is the next state, which the move fixes. Placeholders:
`{α : Type} (Q R : α → Prop) (S : α → α → Prop) (a b : α)`.

| Before | After |
|---|---|
| `h : ∀ (x y : α), Q x → S x y → R y, hq : Q a, hs : S a b ⊢ R b` | `h1 : R b ⊢ R b` |

**R5 · `simp at h1`** **closes** the goal when `h1` simplifies to `False`: it evaluates the fields of the
literals (R2) and then the numeral comparison, here `2 ≤ 1`. Placeholders: `(P : Prop)`.

| Before | After |
|---|---|
| `h1 : { a := 2, b := 0 }.a ≤ 1 ⊢ P` | no goals |

### Worked combination W1 (on the jars)

"Jar `a` holds at most 1" is not preserved: from `⟨1, 1⟩`, pouring b → a gives `⟨2, 0⟩`. R1, then R4 with
R3 for the move and `(by decide)` for `1 ≤ 1`, then R5:

```lean-goal
⊢ ¬∀ (j j' : Jar), j.a ≤ 1 → Pour j j' → j'.a ≤ 1
⊢ False
```

The new hypothesis is `h1 : { a := { a := 1, b := 1 }.a + 1, b := { a := 1, b := 1 }.b - 1 }.a ≤ 1`, and
`simp at h1` closes the goal.

---

## Part 2 · `inv_reachable`

Statement: `Relation.ReflTransGen Step (init B) s → Inv B s`. Every reachable state satisfies the
conservation law. Induct on the run `h`: the law holds at `init B`, and every move keeps it.

**R6 · `induction h with | refl => ?_ | tail _ hstep ih => ?_`** changes the **goal list**: one goal per rule
of `Relation.ReflTransGen r a b`. `refl` is the run of zero steps, so its goal is about `a`. `tail` is a run
to some `b✝` followed by one step `hstep : r b✝ c✝`. Its goal is about `c✝`, and `ih` is the same goal for
`b✝`. The `_` names the run to `b✝`, which you do not need. The start `a` must be fixed (in the exercise it
is `init B`); only the end varies. Placeholders: `{α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α)`.

| Before | After |
|---|---|
| `h : Relation.ReflTransGen r a b ⊢ P b` | `⊢ P a` (case `refl`) |
| | `b✝ c✝ : α, a✝ : Relation.ReflTransGen r a b✝, hstep : r b✝ c✝, ih : P b✝ ⊢ P c✝` (case `tail`) |

In the exercise the `refl` goal is `Inv B (init B)`, which is `B + 0 + 0 + 0 = B` once both names are
unfolded: `rfl` closes it (TACTIC_STATES, "Closing").

**R7 · `unfold D at h ⊢`** changes the **goal and the context**: the defined name `D` is replaced by its body
in `h` and in the goal (`⊢`). Use it on `Inv` before `omega`, which does not unfold definitions.
Placeholders: `def Full (j : Jar) : Prop := j.a + j.b = 3`, `(j j' : Jar)`.

| Before | After |
|---|---|
| `h : Full j ⊢ Full j'` | `h : j.a + j.b = 3 ⊢ j'.a + j'.b = 3` |

**R8 · `cases hstep`** changes the **goal list and the context**: one goal per constructor of the relation.
In each, the next state is replaced by the state that constructor builds, and its precondition enters the
context, as `h✝` or under the name you give in `cases hstep with | ab h => ?_ | ba h => ?_`.
Placeholders: `(j j' : Jar) (P : Jar → Prop)`.

| Before | After |
|---|---|
| `hstep : Pour j j' ⊢ P j'` | `h : 0 < j.a ⊢ P { a := j.a - 1, b := j.b + 1 }` (case `ab`) |
| | `h : 0 < j.b ⊢ P { a := j.a + 1, b := j.b - 1 }` (case `ba`) |

**R9 · `omega`** **closes** a goal of linear arithmetic over ℕ (or ℤ) from the hypotheses. It knows that
ℕ subtraction is truncated (`0 - 1 = 0`), and a hypothesis `0 < x` lets it treat `x - 1` as exact. It sees
any other term, a field of a literal or a defined name such as `Inv`, as an unknown number. So run R2 and
R7 first. Placeholders: `(x y : ℕ)`.

| Before | After |
|---|---|
| `h : 0 < x ⊢ x - 1 + (y + 1) = x + y` | no goals |

### Worked combination W2 (on the jars)

Pouring keeps the total: `Relation.ReflTransGen Pour ⟨3, 0⟩ j → Full j`. R6; `rfl` on `refl`; in `tail`,
R7 on `ih` and the goal, R8, R2 on both goals, R9 on both. The `tail` goal, then the goal of case `ab` after
R8, then after R2:

```lean-goal
⊢ Full c✝
⊢ c✝.a + c✝.b = 3
⊢ { a := b✝.a - 1, b := b✝.b + 1 }.a + { a := b✝.a - 1, b := b✝.b + 1 }.b = 3
⊢ b✝.a - 1 + (b✝.b + 1) = 3
```

---

## Part 3 · `buf_le_of_reachable`

Statement: `Relation.ReflTransGen Step (init B) s → s.buf ≤ B`, the safety property. Take the invariant at
`s` from Part 2 with `have hi := inv_reachable B s h` (TACTIC_STATES, "Adding facts"), unfold it (R7), and
the bound is arithmetic (R9): `buf` is one of four natural numbers that sum to `B`.

---

## Part 4 · `no_deadlock`

Statement: `0 < B → Relation.ReflTransGen Step (init B) s → ∃ s', Step s s'`. Some move is enabled in every
reachable state. Each counter's move needs only that counter to be positive, and the four counters sum to
`B > 0`, so one of them is.

**R10 · `by_cases hp : p`** changes the **goal list**: two copies of the goal, one with `hp : p` and one with
`hp : ¬p`. Placeholders: `(p G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `hp : p ⊢ G` (case `pos`), `hp : ¬p ⊢ G` (case `neg`) |

After `by_cases`, close the `pos` goal with a bullet `· …`; the next line then works on `neg`. Four
`by_cases` in a row leave one goal with all four negations.

**R11 · `exact ⟨_, proof⟩`** **closes** a goal `∃ x, Q x`. The anonymous constructor `⟨witness, proof⟩` builds
the `∃`, and with `_` as the witness Lean reads it off the proof's type: for a move, the constructor fixes
the next state. Placeholders: `(j : Jar) (h : 0 < j.a)`.

| Before | After |
|---|---|
| `h : 0 < j.a ⊢ ∃ j', Pour j j'` | no goals |

**R12 · `omega` on a goal that is not arithmetic** **closes** it when the arithmetic hypotheses contradict
each other: `omega` then proves `False`, and `False` proves anything. Placeholders: `(G : Prop) (x : ℕ)`.

| Before | After |
|---|---|
| `h1 : x = 2, h2 : ¬0 < x ⊢ G` | no goals |

### Worked combination W3 (on the jars)

A reachable pair of jars can always pour. Take W2's invariant with `have`, unfold it (R7), R10 on `0 < j.a`
with R11 in the `pos` case, the same for `j.b`, then R12. The goal before R12:

```lean-goal
⊢ ∃ j', Pour j j'
```

with `hf : j.a + j.b = 3`, `ha : ¬0 < j.a` and `hb : ¬0 < j.b` in the context.

---

## Traps

- A spec theorem ends in `:=`, and the hole is the `sorry` after `-- END SPEC`. Replace it with `by` and
  indented tactics. Without `by`, `intro h` gives "Unknown identifier `intro`".
- Induct on `h`, the proof that `s` is reachable, not on `s`: `s` is a structure, and induction on it gives
  no hypothesis about the previous state.
- `buf ≤ B` alone cannot be the induction hypothesis: Part 1 is the state where its `tail` step fails.
  That is why the frozen `Inv` counts all four places.
- `omega` sees `{ credits := …, … }.buf` as an unknown, so `cases hstep <;> omega` fails on all four moves.
  Put `simp only` (R2) in between.
- `omega` does not unfold `Inv`: in Parts 3 and 4 it fails until you `unfold Inv at hi` (R7). In Part 1,
  `omega` on `h1` fails too; use `simp at h1` (R5).
- After R6 the context still shows the statement's `s`, but the `tail` goal is about `c✝`. `s` is a leftover
  name, not the state you are proving things about.
- `t1 ; t2` runs `t2` on the first goal only. After `cases`, use `<;>` or `all_goals`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `¬ P` | `intro h`, then derive `False` | R1 |
| evaluate fields of a literal / update | `simp only` | R2 |
| a move as a proof | `Step.arrive _ (by decide)` | R3 |
| instantiate a `∀` hypothesis | `have h1 := h B ⟨…⟩ _ hb hstep` | R4 |
| a false numeral fact in `h1` | `simp at h1` | R5 |
| induct over a run | `induction h with \| refl => ?_ \| tail _ hstep ih => ?_` | R6 |
| the base case `Inv B (init B)` | `rfl` | TACTIC_STATES |
| unfold `Inv` in `ih` and in the goal | `unfold Inv at ih`, with ⊢ added for the goal | R7 |
| one goal per move | `cases hstep` | R8 |
| ℕ arithmetic with `- 1` | `omega` (after R2, R7) | R9 |
| a fact from the theorem above | `have hi := inv_reachable B s h` | TACTIC_STATES |
| is this counter positive? | `by_cases hc : 0 < s.credits` | R10 |
| this move is enabled | `exact ⟨_, Step.send s hc⟩` | R11 |
| contradictory counters, any goal | `omega` | R12 |
| see the state | infoview | |
