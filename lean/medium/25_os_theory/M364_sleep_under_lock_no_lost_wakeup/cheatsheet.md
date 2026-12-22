# M364 · Sleeping under the lock never loses the wakeup: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** Mathlib's `Relation.ReflTransGen` (a run of zero or
more steps), a system of two threads as a function `next`, and *strengthening an invariant*.

A *lock* is held by at most one thread at a time; a thread that wants it while another one holds it is *blocked*.
A *condition variable* lets a thread sleep until another one *signals*. A signal wakes a thread that is asleep at that
moment and is not remembered. So a thread that decides to sleep, and is overtaken by the signal before it does, sleeps on:
the wakeup is *lost*. The cure is the rule modelled here: hold the lock from the check until you sleep, and let "release
the lock and sleep" be one atomic action, one that no other thread can interrupt.

A property is *inductive* if every step from a state that has it, reachable or not, leads to a state that has it. Only
such a property can be proved by induction over the run. The claim of the exercise is true but not inductive, so you
prove a stronger property, `Inv`, that is.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : Shop → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type.
- "no goals" means that the tactic closed the goal.
- Entries that need a system with steps use the guide's toy, a shop. Its state is `t : Shop` with the fields `buyer` and
  `clerk` (how far each person is), `coin` and `parcel` (is it on the counter?). `act x t` is one action of `x : Who`:
  the buyer pays, then leaves with the parcel once it is there; the clerk brings the parcel once the coin is there.
  `Turn t u` means `∃ x, u = act x t`, and `opening` is the start. `Paid t` says that a buyer who has left (`buyer = 2`)
  has paid. `Books t` adds that a parcel on the counter has been paid for.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `s.w`, `s.s` | program counters: the number of the next action of the waiter and of the signaler, in state `s` |
| `Th.W`, `Th.S` | the two threads. You may write `.W`, `.S` where Lean expects a `Th` |
| `s.lock = some Th.W` | `W` holds the lock; `none` means that it is free |
| `{ s with w := 1 }` | the state `s` with one field replaced |
| `{ w := 3, s := s.s, … }` | the same, as Lean prints it: every field written out |
| `{ … }.w` | a field of such a state; it computes to the value written there |
| `Relation.ReflTransGen Step init s` | zero or more steps lead from `init` to `s`: `s` is reachable |
| `heq✝ : s.w = 2` | a hypothesis that Lean named itself: this goal is about the action at program counter 2 |
| `x✝ : s.w = 0 → False` | `s.w` is not 0 (seen in the last branch of a `match`) |
| `b✝`, `c✝` | the states before and after the last step of a run |

---

## Part 1 · `Inv` and `inv_next`

Statement: `Inv s → Inv (next th s)`. One action of either thread keeps the invariant. You choose `Inv`; its first
clause is the claim of the exercise. This is the main part of the work.

### One action, case by case

**R1 · `cases x`** changes the **goal list**: one goal per constructor of `x`. Placeholders:
`(x : Who) (t : Shop) (P : Shop → Prop)`.

| Before | After |
|---|---|
| `x : Who ⊢ P (act x t)` | `⊢ P (act Who.buyer t)`, `⊢ P (act Who.clerk t)` |

**R2 · `simp only [f]`** changes the **goal**: a function applied to a known constructor becomes that branch of its
body. Placeholders: `(t : Shop) (P : Shop → Prop)`.

| Before | After |
|---|---|
| `⊢ P (act Who.clerk t)` | `⊢ P (match t.clerk with \| 0 => if t.coin = true then { buyer := t.buyer, clerk := 1, coin := t.coin, parcel := true } else t \| x => t)` |

**R3 · `split`** changes the **goal list and the context**: a `match` in the goal becomes one goal per branch, and a new
hypothesis says which branch it is. An `if` is split in the same way. Placeholders:
`(t : Shop) (a b : Nat) (P : Nat → Prop)`.

| Before | After, first branch | After, last branch |
|---|---|---|
| `⊢ P (match t.clerk with \| 0 => a \| x => b)` | `heq✝ : t.clerk = 0 ⊢ P a` | `x✝ : t.clerk = 0 → False ⊢ P b` |

**R4 · `grind [D]`** **closes** a goal or fails. It unfolds the definition `D`, splits `if`, `∧` and `∨`, evaluates
fields, and uses the hypotheses, simple arithmetic included. Placeholders: `(t : Shop)`; the example closes this goal:

| Before |
|---|
| `h : Books t ⊢ Books (if t.parcel = true then { buyer := 2, clerk := t.clerk, coin := t.coin, parcel := t.parcel } else t)` |

### When some cases fail

**R5 · `s <;> try u`** changes the **goal list**. `s <;> u` runs `u` on every goal that `s` makes. `try u` does nothing
where `u` fails, instead of stopping with an error. So the goals that `u` cannot close stay, and you can read them.
Placeholders: `(n : Nat) (Q : Nat → Prop)`; the tactic is `constructor <;> try rfl`.

| Before | After |
|---|---|
| `⊢ n + 0 = n ∧ Q n` | `⊢ Q n` |

**W1: reading what is left.** Take `Paid` alone as the invariant of the shop. R1, R2 and R3 make five goals, and
`try grind [Paid]` closes four. The one that stays has `heq✝ : t.buyer = 1`, the action "leave with the parcel":

```lean-goal
⊢ Paid (if t.parcel = true then { buyer := 2, clerk := t.clerk, coin := t.coin, parcel := t.parcel } else t)
```

After the action `buyer` is 2, so `Paid` now asks for a coin. `h : Paid t` said nothing about the coin, because
`buyer` was 1.

**W2: the state behind it.** `⟨1, 0, false, true⟩` has a parcel and no coin. `Paid` holds in it, and fails one action
later. `simp` checks both by computing:

```lean-goal
⊢ Paid { buyer := 1, clerk := 0, coin := false, parcel := true }
⊢ ¬Paid (act Who.buyer { buyer := 1, clerk := 0, coin := false, parcel := true })
```

**W3: the repair.** No run reaches that state, since a parcel is brought only for a coin. Say so in a second clause,
`t.parcel = true → t.coin = true`. The result is `Books`, and `grind [Books]` closes all five goals of

```lean-goal
⊢ Books (act x t)
```

---

## Part 2 · `no_lost_wakeup`

Statement: in every reachable state, `s.w = 3 ∧ s.sleeping = true → s.s ≤ 2`. If the waiter is asleep, the signaler has
not sent its signal yet.

**R6 · `induction h with | refl => … | tail _ hs ih => …`** changes the **goal list and the context**: one goal for the
empty run, one for a run with a last step `hs`, where `ih` is the claim before that step. Placeholders:
`{α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α)`.

| Before | After, `refl` | After, `tail` |
|---|---|---|
| `h : Relation.ReflTransGen r a b ⊢ P b` | `⊢ P a` | `hs : r b✝ c✝, ih : P b✝ ⊢ P c✝` |

**R7 · `obtain ⟨x, rfl⟩ := hs`** changes the **context and the goal**. `hs` says `∃ x, u = act x t`; you get `x`, and
`rfl` replaces `u` by `act x t` everywhere. It looks through the name `Turn`. Placeholders: `(t u : Shop)`.

| Before | After |
|---|---|
| `hs : Turn t u ⊢ P u` | `x : Who ⊢ P (act x t)` |

**R8 · `simp [D, a]`** **closes** a goal about one concrete state: it unfolds the names, reads the fields, and computes.
The example closes this goal:

| Before |
|---|
| `⊢ Books opening` |

**R9 · `h.1`** is the first part of `h : A ∧ B`, whatever `B` is. It also works when `h` is stated with a definition
that unfolds to an `∧`, such as `Books t`. In a chain `A ∧ B ∧ C` the parts are `h.1`, `h.2.1`, `h.2.2`. Placeholders:
`(A B : Prop)`; the tactic is `have ha := h.1`.

| Before | After |
|---|---|
| `h : A ∧ B ⊢ A` | `ha : A ⊢ A` |

**W4: from one action to every run.** The claim is that `Paid` holds in every state that the shop can reach. First prove
`hb : Books t` by R6, with R8 for `refl`, and R7 and W3 for `tail`. Then only this is left, and `hb.1` closes it:

| After `have hb : Books t := by …` |
|---|
| `hb : Books t ⊢ t.buyer = 2 → t.coin = true` |

---

## Part 3 · `sleep_reachable`

Statement: some reachable state has `s.w = 3`, `s.sleeping = true` and `s.s = 2`. So Part 2 speaks about something that
happens, and its bound 2 cannot be made smaller.

**R10 · `refine ⟨a, ?_, rfl, rfl⟩`** changes the **goal**: `a` is the witness for `∃`, `?_` becomes the next goal, and
each `rfl` proves an equation that holds by computation. Here `a` is a state literal `⟨1, 0, true, false⟩`, its fields
in the order of the `structure`. Placeholders: `(P : Shop → Prop)`.

| Before | After |
|---|---|
| `⊢ ∃ t, P t ∧ t.buyer = 1 ∧ t.coin = true` | `⊢ P { buyer := 1, clerk := 0, coin := true, parcel := false }` |

**R11 · `refine .head hs ?_`** changes the **goal**: a run from `a` becomes a run from `b`, after a first step
`hs : r a b`. `.head` is short for `Relation.ReflTransGen.head`. Placeholders:
`{α : Type} (r : α → α → Prop) (a b c : α)`.

| Before | After |
|---|---|
| `hs : r a b ⊢ Relation.ReflTransGen r a c` | `⊢ Relation.ReflTransGen r b c` |

If a step is an `∃ x, u = act x t`, its proof is `⟨x, rfl⟩`: you say who acts, and the new state is whatever comes out.
With `refine .head ⟨.clerk, rfl⟩ ?_`:

| Before | After |
|---|---|
| `⊢ Relation.ReflTransGen Turn t u` | `⊢ Relation.ReflTransGen Turn (act Who.clerk t) u` |

**R12 · `exact .refl`** **closes** a run from a state to itself. Lean computes both states, so they need not look the
same. The example closes this goal:

| Before |
|---|
| `⊢ Relation.ReflTransGen Turn (act Who.buyer opening) { buyer := 1, clerk := 0, coin := true, parcel := false }` |

**W5: a run of two steps.** The buyer pays, then the clerk brings the parcel. R10, then R11 twice, give

```lean-goal
⊢ Relation.ReflTransGen Turn opening { buyer := 1, clerk := 1, coin := true, parcel := true }
⊢ Relation.ReflTransGen Turn (act Who.buyer opening) { buyer := 1, clerk := 1, coin := true, parcel := true }
⊢ Relation.ReflTransGen Turn (act Who.clerk (act Who.buyer opening)) { buyer := 1, clerk := 1, coin := true, parcel := true }
```

and `exact .refl` closes the last one.

---

## Traps

- Put parentheses around every clause of `Inv` that has an `→`. `(p → q) ∧ (r → u)` is two clauses;
  `p → q ∧ r → u` is one implication. Often `grind [Inv]` then fails for a reason that is hard to see. But it can also
  succeed, for example when only the last clause lacks its parentheses. Then `inv_next` is proved, `Inv` still says the
  wrong thing, and the first error comes at the end of `no_lost_wakeup`, where `hi.1` (R9) fails with "Invalid
  projection: Projections cannot be used on functions". That error means: check the parentheses in `Inv`.
- `grind [Inv]` without `try` stops with "`grind` failed" and a long report. While you search for `Inv`, use
  `try grind [Inv]` and read the goals that are left (R5).
- `split` right after `cases th` fails with "Could not split an `if` or `match` expression in the goal": the `match` is
  still hidden inside `next`. Unfold it first (R2).
- Do not start `no_lost_wakeup` with `intro` and an induction on the claim. You get stuck at
  `(next th b✝).s ≤ 2`, because the claim about `b✝` says nothing while `b✝.w` is 2. Prove `Inv s` with `have` first.
- If `exact .refl` ends in "Type mismatch", the schedule and the final state you wrote disagree. A step in which the
  thread is blocked is accepted, but it changes nothing.
- "Atomic" matters. If `W` released the lock in one action and fell asleep in a later one, `S` could run completely in
  between. `W` would then sleep after the signal, and `no_lost_wakeup` would be false.
- The theorem does not say that the waiter wakes up. If the scheduler never runs `S`, the waiter sleeps for ever. That it
  wakes under a fair scheduler is a different theorem.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one goal per thread | `cases th` | R1 |
| replace a function by its branch | `simp only [f]` | R2 |
| one goal per branch of a `match` | `split` | R3 |
| finish a case | `grind [D]` | R4 |
| keep only the cases that fail | `… <;> try grind [D]` | R5, W1 |
| find the missing clause | read the goal that is left; what must hold before the action? | W1–W3 |
| a fact about every reachable state | `induction h with \| refl => … \| tail _ hs ih => …` | R6 |
| name the thread that moved | `obtain ⟨th, rfl⟩ := hs` | R7 |
| check the initial state | `simp [D, init]` | R8 |
| first clause of an invariant | `h.1` | R9 |
| a witness and its computed properties | `refine ⟨a, ?_, rfl, rfl⟩` | R10 |
| one step of a run | `refine .head ⟨th, rfl⟩ ?_` | R11 |
| end of a run | `exact .refl` | R12 |
