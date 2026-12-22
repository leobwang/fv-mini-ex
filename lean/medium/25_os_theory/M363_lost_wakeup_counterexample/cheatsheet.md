# M363 · Check-then-sleep without the lock loses the wakeup: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** a system written as a *step relation*, and Mathlib's
`Relation.ReflTransGen`, which chains steps into a run. A *thread* is one sequence of actions; two threads interleave,
so any action of one may fall between two actions of the other. A *lost wakeup* is a wakeup sent at a moment when
nobody is asleep yet: it does nothing, and the thread that goes to sleep a moment later waits for a signal that has
already been sent.

## How to read an entry

Each entry is one tactic. It says what changes (**goal**, **context**, or **goal list**), lists the placeholders with
their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- Placeholders are written as Lean binders. `{α : Type} (r : α → α → Prop)` is any relation; read `r a b` as "one step
  takes `a` to `b`". In the exercise `α` is `St` and `r` is `Step`.
- `Kettle` is the guide's own state: `water : Fin 3` (cups) and `on : Bool`. `Act a b` is one action on a kettle:
  `fill` (needs `on = false`; `water` becomes 2), `switch` (needs `on = false`; turns it on, but does nothing if it is
  empty), `pour` (needs `water = 2`; `water` becomes 0).
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Step s t` | one action takes state `s` to state `t` |
| `Relation.ReflTransGen Step s t` | zero or more steps take `s` to `t` |
| `{ w := 1, s := 0, flag := false }` | the state with the waiter at 1, the signaler at 0, and the flag false |
| `{ s with w := 2 }` | the state `s`, except that `w` is 2. Lean prints all fields: `{ w := 2, s := s.s, flag := s.flag }` |
| `s.s` | the field `s` (the signaler) of the state `s` |
| `if s.flag = true then 3 else 1` | 3 if the flag is true, else 1; the spec writes `if s.flag then 3 else 1` |
| `case inl`, `case inr` | the first and the second goal after a split of `A ∨ B` |
| `h✝` | a name Lean made up. You cannot write it, but `simp_all` uses it |

---

## Part 1 · `lost_wakeup`

Statement: `∃ t, Relation.ReflTransGen Step init t ∧ t.w = 2 ∧ t.s = 2 ∧ t.flag = true`. Some run from `init` ends with
the waiter asleep, the signaler finished and the flag true. The proof is the run itself, so find it on paper first.

**R1 · `refine ⟨a, ?_, rfl⟩`** changes the **goal**: `a` is the witness for `∃ x`, `?_` stays as the goal, and `rfl`
proves an equation that holds by computing. Write one `rfl` per equation. Placeholders: `(P : Kettle → Prop)`; here `a`
is `{ water := 1, on := true }`.

| Before | After |
|---|---|
| `⊢ ∃ x, P x ∧ x.on = true` | `⊢ P { water := 1, on := true }` |

**R2 · `refine .head hab ?_`** changes the **goal**: it takes the first step `hab` and leaves the rest of the run. The
lemma is `Relation.ReflTransGen.head : r a b → ReflTransGen r b c → ReflTransGen r a c`; Lean finds the long name from
the goal, so `.head` is enough. Placeholders: `{α : Type} (r : α → α → Prop) (a b c : α) (hab : r a b)`.

| Before | After |
|---|---|
| `⊢ Relation.ReflTransGen r a c` | `⊢ Relation.ReflTransGen r b c` |

**R3 · `.fill rfl`** **closes** a goal that says "one action takes this state to that one". `.fill` names the action, and
`rfl` proves its condition `h`. The state after the action is computed too, `if` included. The guide closes these two
goals, the first by `exact .fill rfl`, the second by `exact .switch rfl` (the switch of an empty kettle):

| Before |
|---|
| `⊢ Act { water := 0, on := false } { water := 2, on := false }` |
| `⊢ Act { water := 0, on := false } { water := 0, on := false }` |

**R4 · `.head (b := …)`** changes the **goal** as R2 does, but the next state is printed as you wrote it. Without
`(b := …)`, Lean keeps the formula of the action, and it grows with every step. Placeholders: `(c : Kettle)`.

After `refine .head (.switch rfl) ?_`:

```lean-goal
⊢ Relation.ReflTransGen Act { water := { water := 1, on := false }.water, on := if { water := 1, on := false }.water = 0 then false else true } c
```

After `refine .head (b := { water := 1, on := true }) (.switch rfl) ?_`:

| Before | After |
|---|---|
| `⊢ Relation.ReflTransGen Act { water := 1, on := false } c` | `⊢ Relation.ReflTransGen Act { water := 1, on := true } c` |

**R5 · `exact .refl`** **closes** a run from a state to itself: zero steps. Placeholders:
`{α : Type} (r : α → α → Prop) (a : α)`.

| Before |
|---|
| `⊢ Relation.ReflTransGen r a a` |

**W1: a run of three actions.** An empty kettle ends up full and on: R1 for the final state, then one R2 line per
action (with R3 and R4), then R5. The order `switch`, `fill`, `switch` is allowed because the first `switch` does
nothing. The goals, one after each line:

```lean-goal
⊢ Relation.ReflTransGen Act { water := 0, on := false } { water := 2, on := true }
⊢ Relation.ReflTransGen Act { water := 0, on := false } { water := 2, on := true }
⊢ Relation.ReflTransGen Act { water := 2, on := false } { water := 2, on := true }
⊢ Relation.ReflTransGen Act { water := 2, on := true } { water := 2, on := true }
```

---

## Part 2 · `lost_wakeup_stuck`

Statement: for `t` with `t.w = 2` and `t.s = 2`, `∀ u, Relation.ReflTransGen Step t u → u = t`. Every run that starts
with the waiter asleep and the signaler finished stays where it is. The flag does not matter.

**R6 · `rcases h.cases_head with rfl | ⟨b, hb, hr⟩`** changes the **goal list and the context**. The lemma is
`Relation.ReflTransGen.cases_head : ReflTransGen r a c → a = c ∨ ∃ b, r a b ∧ ReflTransGen r b c`: a run has no step,
or it has a first step `hb` and a rest `hr`. In the first goal, `rfl` uses `a = c` to replace `c` by `a`. Write `_` for
a part you do not need. Placeholders:
`{α : Type} (r : α → α → Prop) (a c : α) (Q : α → Prop) (h : Relation.ReflTransGen r a c)`.

| Before | After, no step | After, a first step |
|---|---|---|
| `h : Relation.ReflTransGen r a c ⊢ Q c` | `⊢ Q a` | `b : α, hb : r a b, hr : Relation.ReflTransGen r b c ⊢ Q c` |

**R7 · `cases hb`** changes the **goal list and the context**: one goal per action that `hb : Act a b` may be. Each goal
gains that action's condition as `h✝`, and `b` is replaced by the state that the action produces. To name the condition yourself, write
`cases hb with | fill h => … | switch h => … | pour h => …`. Placeholders: `(a b : Kettle) (Q : Kettle → Prop)`.

| Before | After, `fill` | After, `switch` | After, `pour` |
|---|---|---|---|
| `hb : Act a b ⊢ Q b` | `h✝ : a.on = false ⊢ Q { water := 2, on := a.on }` | `h✝ : a.on = false ⊢ Q { water := a.water, on := if a.water = 0 then false else true }` | `h✝ : a.water = 2 ⊢ Q { water := 0, on := a.on }` |

**R8 · `simp_all`** **closes** a goal whose hypotheses contradict each other. It rewrites them with one another: below,
`h` becomes `1 = 2`, which is false for two different numerals. `cases hb <;> simp_all` runs it on every goal that
`cases` makes. Placeholders: `(a : Kettle) (G : Prop)`; the example closes this goal:

| Before |
|---|
| `hw : a.water = 1, h : a.water = 2 ⊢ G` |

**W2: no action is possible.** For a kettle that is on and holds one cup, the claim is `¬Act a b`. `intro hb` moves the
action into the context:

| Before | After |
|---|---|
| `⊢ ¬Act a b` | `hon : a.on = true, hw : a.water = 1, hb : Act a b ⊢ False` |

`cases hb <;> simp_all` closes it: `fill` and `switch` contradict `hon`, `pour` contradicts `hw`.

---

## Traps

- An action whose condition is false in the current state fails at its `rfl`: "Application type mismatch: The argument
  `rfl` has type `?m = ?m` but is expected to have type `{ … }.on = false`".
- A wrong `(b := …)` fails at the action instead: "The argument `Act.fill ?m` has type `Act ?m { water := 2, … }` but is
  expected to have type `Act { … } { … }`". Compute the state again; remember the `if` in `check` and in `wake`.
- `exact .refl` fails with "Type mismatch" if the run has not arrived at the witness of R1.
- `grind` is banned: given `Step`, it closes `lost_wakeup_stuck` alone and hides why no action is possible.
- The theorems do not say that every run loses the wakeup. If the waiter falls asleep before `wake`, or if `setFlag` comes
  before `check`, the waiter ends at 3.
- "Forever" is about this model. A real system may have spurious wakeups, timeouts, or a second signal, and then the
  waiter could get out.
- If `check` and `sleep` were one atomic action, `lost_wakeup` would be false: `wake` could not fall between them. Real
  code gets the same effect with a lock that is held during the check and released together with falling asleep.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `∃ t, run ∧ equations` | `refine ⟨{ … }, ?_, rfl, rfl⟩` | R1 |
| do one action of a run | `refine .head (.action rfl) ?_` | R2, R3 |
| the same, with a readable next state | `refine .head (b := { … }) (.action rfl) ?_` | R4 |
| the run has arrived | `exact .refl` | R5 |
| no step, or a first step? | `rcases h.cases_head with rfl \| ⟨b, hb, hr⟩` | R6 |
| which action was it? | `cases hb` | R7 |
| hypotheses contradict each other, in every goal | `<;> simp_all` | R8 |
