# E173 · A unidirectional 4-ring has a cyclic channel dependency graph: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `intro`, `apply`/`exact` and `inductive`
definitions. **New here:** core Lean's transitive closure `Relation.TransGen` and its two constructors,
`refine` with a named implicit argument, `rfl` on `Fin` arithmetic, and the channel-dependency-graph
vocabulary (`dep`, `Acyclic`) that the interconnect topic (22) reuses in its deadlock problems.

**The model.** The ring has 4 nodes, the elements `0, 1, 2, 3` of `Fin 4`, whose `+` wraps around
(`3 + 1 = 0`). Channel `c` is the directed link from node `c` to node `c + 1`, so channels are also
`Fin 4`. Packets only move forward, so a packet that arrives at node `c + 1` on channel `c` and is not
yet at its destination asks for channel `c + 1` next. The channel dependency graph (CDG) records these
"holding `c`, may wait for `c'`" pairs:

| Name | Definition | Meaning |
|---|---|---|
| `dep c c'` | `c' = c + 1` | a packet holding channel `c` may request channel `c'` next |
| `Relation.TransGen dep c c'` | built from `single` and `tail` | a chain of one or more dependencies from `c` to `c'` |
| `Acyclic dep` | `∀ c, ¬ Relation.TransGen dep c c` | no channel depends on itself through a chain |

Dally and Seitz showed that routing is deadlock-free when the CDG is acyclic. A cycle is what a deadlock
needs: here four packets, each holding one ring channel and waiting for the next, block each other
forever. The exercise proves the ring's CDG has that cycle.

## How to read an entry

Each entry is one tactic step. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- The entries use the guide's own objects, not the exercise's. `NoLoops r` is `∀ c, ¬ r c c` hidden
  behind a definition, as `Acyclic` is. `hop2 c c'` is `c' = c + 2` on `Fin 6`: a 6-node ring where
  every hop skips a node, used exactly like `dep`.
- Placeholders are written as Lean binders: `{C : Type}` is any type, `(r : C → C → Prop)` any relation
  on it, and a hypothesis such as `(hmc : r m c)` a fact the example uses.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin 4` | the numbers `0, 1, 2, 3`: here both the nodes and the channels |
| `3 + 1` in `Fin 4` | `0`: `Fin 4` arithmetic is modulo 4, which is what closes the ring |
| `¬Acyclic dep` | `Acyclic dep → False` |
| `Relation.TransGen dep 0 3` | a chain of one or more `dep` steps leads from channel 0 to channel 3 |
| `dep 3 0` | one hop: a packet holding channel 3 requests channel 0; it unfolds to `0 = 3 + 1` |
| `?b` | a hole Lean has not filled yet: the channel before the last hop, when you did not name it (R5) |
| `case a` | the goal for an unnamed premise of a constructor |
| `case b` with goal `C` (or `Fin 4`) | "give a value for `b`": left over when `b` was not named (R5) |

---

## Part 1 · `ring_cdg_not_acyclic`

Statement: `¬ Acyclic dep`. Some channel of the ring depends on itself through a chain; channel 0 does,
through 0 → 1 → 2 → 3 → 0. `Relation.TransGen` has two constructors, and a chain is built from them:

| Constructor | Type | Reads as |
|---|---|---|
| `Relation.TransGen.single` | `r a b → Relation.TransGen r a b` | one step is a chain |
| `Relation.TransGen.tail` | `Relation.TransGen r a b → r b c → Relation.TransGen r a c` | a chain to `b`, then one more step `b → c` |

### Using a "no cycle" assumption

**R1 · `intro h`** changes the **goal and the context**. `¬ Q` means `Q → False`, so `intro` assumes `Q`
and leaves `False`, also when `Q` is a defined name such as `NoLoops r` (in the exercise: `Acyclic dep`).
Placeholders: `{C : Type} (r : C → C → Prop)`.

| Before | After |
|---|---|
| `⊢ ¬NoLoops r` | `h : NoLoops r ⊢ False` |

**R2 · `apply h c`** changes the **goal**. `h : NoLoops r` unfolds to `∀ c, ¬ r c c`, so `h c` is
`r c c → False`, and `apply` turns the goal `False` into `r c c`. Lean unfolds the definition by itself.
In the exercise: `apply h 0` leaves `Relation.TransGen dep 0 0`. Placeholders: `(c : C)`.

| Before | After |
|---|---|
| `h : NoLoops r ⊢ False` | `⊢ r c c` |

### Building a chain

**R3 · `apply Relation.TransGen.single`** changes the **goal**: a chain of one step becomes that step.
Placeholders: `(a b : C)`.

| Before | After |
|---|---|
| `⊢ Relation.TransGen r a b` | `⊢ r a b` |

**R4 · `refine Relation.TransGen.tail (b := m) ?_ hmc`** changes the **goal**: it peels the last step
`m → c` off the chain, proved by `hmc`, and leaves the chain up to `m`. The node `m` before the last step
does not appear in the goal, so you name it with `(b := m)`, as E167 named its victim. `?_` marks the
argument that stays a goal. In the exercise the step is proved inline: `(by rfl)` (R6).
Placeholders: `(a m c : C) (hmc : r m c)`.

| Before | After |
|---|---|
| `⊢ Relation.TransGen r a c` | `⊢ Relation.TransGen r a m` |

**R5 · `apply Relation.TransGen.tail` without `(b := …)`** changes the **goal list**: the node before the
last step is the hole `?b`, and a third goal `case b ⊢ C` asks for its value. A hypothesis can fill it
(`exact ham` does here), but a hop proved by `rfl` cannot: `rfl` would have to guess `b`.

| Before | After |
|---|---|
| `⊢ Relation.TransGen r a c` | `⊢ Relation.TransGen r a ?b`, `⊢ r ?b c`, `⊢ C` |

### Proving one hop

**R6 · `rfl`** **closes** a hop. It unfolds the definition (`hop2 4 0` is `0 = 4 + 2`) and computes in
`Fin 6`, where `4 + 2 = 0`. As an argument, write `(by rfl)`. In the exercise the hops are `dep 0 1`,
`dep 1 2`, `dep 2 3` and `dep 3 0`; the last one is true only because `Fin 4` wraps.

| Before | After |
|---|---|
| `⊢ hop2 4 0` | no goals |

**R7 · `unfold hop2`** changes the **goal**: the name becomes its body, an equation in `Fin 6`. The proof
does not need it; it shows what a hop says, and `decide` works only after it.

| Before | After |
|---|---|
| `⊢ hop2 4 0` | `⊢ 0 = 4 + 2` |

### Worked combinations (W1–W3, on objects that are not the exercise's)

**W1.** The cycle 0 → 2 → 4 → 0 of `hop2`, peeled from its end: R4 with `b := 4`, R4 with `b := 2`, then
R3, every hop proved by `(by rfl)` (R6). The goals shrink one hop at a time:

```lean-goal
⊢ Relation.TransGen hop2 0 0
⊢ Relation.TransGen hop2 0 4
⊢ Relation.TransGen hop2 0 2
```

**W2.** The same chain as one term, `exact .tail (.tail (.single rfl) rfl) rfl`. Lean reads it from the
innermost `single` outward, and each `rfl` fixes the next node, so no `(b := …)` is needed. It is shorter
but you see no intermediate goals.

**W3.** A hop kept as a `have` needs its type written. `have h02 := Relation.TransGen.single (show hop2 0
2 from rfl)` adds a chain of `hop2`, not of `Eq`: `h02 : Relation.TransGen hop2 0 2 ⊢ Relation.TransGen hop2 0 2`.

---

## Traps

- `decide` cannot prove a hop: on `dep 3 0` it fails with *failed to synthesize Decidable (dep 3 0)*,
  because `dep` is a definition and Lean does not look inside it for a `Decidable` instance. Use `rfl`
  (R6), or `unfold dep` first (R7).
- Without `(b := 3)`, `refine Relation.TransGen.tail ?_ (by rfl)` leaves `rfl` the hop `dep ?b 0`. It
  guesses `?b := 0` and fails on the false hop `dep 0 0` with *No `[refl]` lemma registered for relation
  dep*. The message is about `rfl`, but the cause is the missing name.
- A bare `rfl` as an argument, `refine Relation.TransGen.tail (b := 3) ?_ rfl`, fails with *Application
  type mismatch … rfl has type ?m = ?m but is expected to have type dep 3 0*: the term is checked
  before the numeral `3` has its type. Write `(by rfl)`, which runs afterwards, or
  `(show dep 3 0 from rfl)`.
- With no expected type, `rfl` proves an equation, so `Relation.TransGen.single rfl` in a `have` builds a
  chain of `Eq` (for example `Relation.TransGen Eq 1 1`), not of `dep`, or fails with *failed to infer
  `have` declaration type*. Name the relation: `(show dep 0 1 from rfl)` (W3).
- `tail` adds a step at the **end**, so peel the cycle from its end: `b := 3`, then `2`, then `1`.
  Starting with `b := 1` asks for the hop `dep 1 0`, which is false.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `¬ Acyclic dep` → assume it | `intro h` | R1 |
| use the assumption at channel 0 | `apply h 0` | R2 |
| a chain of one hop | `exact Relation.TransGen.single (by rfl)` | R3, R6 |
| peel the last hop `m → c` | `refine Relation.TransGen.tail (b := m) ?_ (by rfl)` | R4, R6 |
| a stray `?b` and a goal `Fin 4` | name the channel (R4) | R5 |
| prove one hop such as `dep 3 0` | `rfl` (not `decide`) | R6 |
| see what a hop says | `unfold dep` | R7 |
| the whole chain as one term | `.tail (.tail (.single rfl) rfl) rfl` | W2 |
| see the state | infoview | |
