# M216 · Lamport clocks: the clock condition and its failed converse: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `structure`, `inductive`, `induction` and
`cases`. E136 (happens-before through a message) is the warm-up for the event model, but its definitions are
repeated here. **New here:** induction over a chain of steps (`Relation.TransGen`), Lamport's clock rule, and
refuting a chain with a property that every chain keeps.

**The model.**

- **An event** is a pair `(p, k) : Ev n`, the `k`-th event of process `p`, counted from 0. `n` is the number
  of processes.
- **An execution** `X : Exec n` says which events are receives: `X.src f = some e` means that `f` receives the
  message sent at `e`, and `X.src f = none` means that `f` receives nothing. Its field `time` is a time stamp
  that grows along each process and each message, so happens-before has no cycles. The proofs do not use
  `time`, but you must supply it when you build an execution.
- **One step** `Step X e f` has two constructors. `Step.loc p k` goes from `(p, k)` to `(p, k + 1)`.
  `Step.msg e f h` goes from a send `e` to its receive `f`, where `h : X.src f = some e`.
- **Happens-before** `HB X e f` means that one or more steps lead from `e` to `f`. Two events are *concurrent*
  when neither happens before the other.
- **A clock** is any function `L : Ev n → ℕ` that obeys the rule `IsLamport X L`. You get the rule as a
  hypothesis; nothing is computed by recursion.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (or of your hypothesis). The step changes only the part inside `P (…)`.
  `G : Prop` is a goal that the entry leaves alone.
- "no goals" means the tactic closed the goal.
- The guide's road network plays the role of the exercise's execution. `Pos` is a position `(street, block)`,
  `R : Roads` lists ferries (`R.ferry q = some p`: a ferry runs from `p` to `q`), `Move R` is one move,
  `Reach R` is a chain of moves, and `R₀` is the network whose only ferry runs from `(2, 4)` to `(0, 3)`.
  `Move.drive s b` matches the exercise's `Step.loc p k`, and `Move.sail p q hf` matches `Step.msg e f h`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `HB X e f` | event `e` happens before event `f`; a name for `Relation.TransGen (Step X) e f` |
| `Relation.TransGen r a b` | a chain of **one or more** `r`-steps leads from `a` to `b` |
| `b✝`, `c✝` | names Lean made up for points of a chain (R7): in case `tail`, `c✝` is the last point and `b✝` the one before it |
| `prevL L e` | the clock value of the event before `e` on its process, 0 if `e` is the first |
| `(X.src f).elim 0 L` | `L e` if `f` receives the message sent at `e`, and 0 if `f` receives nothing (R5) |
| `max a b` | the larger of the two numbers |
| `e.1`, `e.2` | the process of event `e`, its index on that process |
| `IsLamport X₀ fun e => e.2 + 1` | the function "index plus 1" obeys the clock rule in `X₀` |
| `¬HB X₀ (0, 0) (1, 1)` | no chain leads from event 0 of process 0 to event 1 of process 1 |

---

## Part 1 · `clock_condition`

Statement: if `L` obeys Lamport's rule in `X` and `e` happens before `f`, then `L e < L f`. First prove it for
one step, as a separate lemma. Then a chain is an induction with that lemma.

### One step

**R1 · `cases hm with | drive s b => ?_ | sail _ _ hf => ?_`** changes the **goal list**: one goal per
constructor. In the first case the two ends of the step are replaced by the pairs the constructor builds. In
the second they stay, and the premise enters the context. The two `_` stand for the constructor's arguments
`p` and `q`, which are already in the context. You can also write each case's proof in place of its `?_`.
Placeholders: `(R : Roads) (p q : Pos) (P : Pos → Pos → Prop)`.

| Before | After |
|---|---|
| `hm : Move R p q ⊢ P p q` | `s : Fin 3, b : ℕ ⊢ P (s, b) (s, b + 1)` (case `drive`) |
| | `hf : R.ferry q = some p ⊢ P p q` (case `sail`) |

**R2 · `have hq := hc (s, b + 1)`** changes the **context**: it adds a rule `∀ q, …` at the one point you name.
It looks through a definition, so no `unfold` is needed. Placeholders:
`(c : Pos → ℕ) (s : Fin 3) (b : ℕ) (G : Prop)`; `Capped c` is defined as `∀ q, c q ≤ q.2 + 3`.

| Before | After |
|---|---|
| `hc : Capped c ⊢ G` | `hq : c (s, b + 1) ≤ (s, b + 1).2 + 3 ⊢ G` |

**R3 · `simp only [climb] at h`** changes the **context**: a function defined by cases is replaced by its value,
once its argument shows which case applies. Placeholders: `(s : Fin 3) (b m : ℕ) (G : Prop)`; `climb` is
defined by the two cases `(_, 0) => 7` and `(_, b + 1) => 2 * b`.

| Before | After |
|---|---|
| `h : m = climb (s, b + 1) + 5 ⊢ G` | `h : m = 2 * b + 5 ⊢ G` |

**R4 · `rw [h₁] at h₂`** changes the **context**: inside `h₂`, the left side of `h₁` is replaced by its right
side. Placeholders: `{α : Type} (x a : α) (P : α → Prop) (G : Prop)`.

| Before | After |
|---|---|
| `h₁ : x = a, h₂ : P x ⊢ G` | `h₂ : P a ⊢ G` |

**R5 · `rw [Option.elim_some] at h`** changes the **context**. `o.elim d u` reads an optional value `o`: it is
`u a` when `o = some a`, and the default `d` when `o = none`. The lemma is `(some a).elim d u = u a`, so `o`
must already be a visible `some …` (use R4 first). Placeholders:
`{α β : Type} (a : α) (d : β) (u : α → β) (P : β → Prop) (G : Prop)`.

| Before | After |
|---|---|
| `h : P ((some a).elim d u) ⊢ G` | `h : P (u a) ⊢ G` |

**R6 · `omega` with `max`** **closes** a linear equation or inequality over `ℕ` or `ℤ` that follows from the
context. It reads `max` and `min`. Anything else, such as `c p`, is an unknown number. Placeholders:
`(a b m : ℕ)`.

| Before | After |
|---|---|
| `h : m = max a b + 4 ⊢ b + 2 < m` | no goals |

**W1: a rule that reads the ferry's start.** The price of `q` is twice the price at the start of the ferry to
`q`. R2 adds the rule at `q`, R4 and R5 evaluate it, and R6 finishes. The states after R2, R4 and R5:

| After R2 | After R4 | After R5 |
|---|---|---|
| `hq : c q = 2 * (R.ferry q).elim 1 c ⊢ c p < c q` | `hq : c q = 2 * (some p).elim 1 c ⊢ c p < c q` | `hq : c q = 2 * c p ⊢ c p < c q` |

### A chain of steps

**R7 · `induction h with | single hm => ?_ | tail _ hm ih => ?_`** changes the **goal list**: one goal per rule
of `Relation.TransGen r a b`. `single` is a chain of one step, from `a` to some `b✝`. `tail` is a chain from `a`
to some `b✝`, followed by one step `hm : r b✝ c✝`; `ih` is the goal for `b✝`. The start `a` never changes. The
`_` skips the shorter chain, which you do not need. It works on `h : HB X e f` directly, without `unfold`.
Placeholders: `{α : Type} (r P : α → α → Prop) (a b : α)`.

| Before | After |
|---|---|
| `h : Relation.TransGen r a b ⊢ P a b` | `hm : r a b✝ ⊢ P a b✝` (case `single`) |
| | `hm : r b✝ c✝, ih : P a b✝ ⊢ P a c✝` (case `tail`) |

**R8 · `exact lt_trans h₁ h₂`** **closes** `a < c`: it joins two inequalities that share the middle term.
Either argument can itself be a lemma applied to its arguments. Placeholders: `(a b c : ℕ)`.

| Before | After |
|---|---|
| `h₁ : a < b, h₂ : b < c ⊢ a < c` | no goals |

---

## Part 2 · `clock_condition_converse_fails`

Statement: there are an execution with two processes, a clock that obeys the rule, and two events `e` and `f`,
such that `L e < L f` but neither event happens before the other. You build all four. The work is in the last
two parts: to show that a chain does **not** exist, find a property that every chain in your execution keeps,
prove it by R7, and check that `e` and `f` do not have it. R1 and R7 from Part 1 are used again.

### Building the execution

**R9 · `def … where` with proof fields.** Give one line per field: a value for a data field, and a proof
`by …` for a field that is a statement. The guide's structure `Lift` has the fields `floor : ℕ → ℕ` and
`up : ∀ t, floor t < floor (t + 1)`:

```lean
def fastLift : Lift where
  floor t := 3 * t + 2
  up := by simp
```

Lean puts your data into the statement of the proof field, and `simp` proves what results:

| Before | After |
|---|---|
| `⊢ ∀ (t : ℕ), 3 * t + 2 < 3 * (t + 1) + 2` | no goals |

### A step that cannot exist

**R10 · `simp [R₀] at hf`** **closes** the goal when `hf` is false for the concrete `R₀`. Here
`R₀.ferry (1, 0)` evaluates to `none`, and `none = some p` is impossible. Give `simp` the name of your own
concrete object. Placeholders: `(p : Pos) (G : Prop)`.

| Before | After |
|---|---|
| `hf : R₀.ferry (1, 0) = some p ⊢ G` | no goals |

### Giving the example and checking the clock rule

**R11 · `refine ⟨a, b, ?_, ?_⟩`** changes the **goal list**: you give the witnesses, and one goal is left for
each part of the `∧`. The exercise has four witnesses and four parts. Placeholders:
`{α β : Type} (a : α) (b : β) (P : α → Prop) (T : α → β → Prop)`.

| Before | After |
|---|---|
| `⊢ ∃ x y, P x ∧ ¬T x y` | `⊢ P a`, `⊢ ¬T a b` |

**R12 · `obtain ⟨s, b⟩ := q`** changes the **goal and the context**: a pair is replaced by its two parts
everywhere. Placeholders: `(P : Pos → Prop) (q : Pos)`.

| Before | After |
|---|---|
| `q : Pos ⊢ P q` | `s : Fin 3, b : ℕ ⊢ P (s, b)` |

**R13 · `cases b with | zero => ?_ | succ k => ?_`** changes the **goal list**: a natural number is `0` or
`k + 1`. After it, a function defined by those two cases can be evaluated (R3, or `simp` with its name).
Placeholders: `(P : Pos → Prop) (s : Fin 3) (b : ℕ)`.

| Before | After |
|---|---|
| `b : ℕ ⊢ P (s, b)` | `⊢ P (s, 0)`, `k : ℕ ⊢ P (s, k + 1)` |

### A chain that cannot exist

**R14 · `intro h`** on `¬ A` changes the **goal and the context**: `¬ A` means `A → False`, so you assume `A` and
look for a contradiction. Placeholders: `(A : Prop)`.

| Before | After |
|---|---|
| `⊢ ¬A` | `h : A ⊢ False` |

**R15 · `simp at h`** **closes** the goal when `h` is false by computation. Here `h` compares the streets of two
concrete positions, 2 and 1. Placeholders: `(G : Prop)`.

| Before | After |
|---|---|
| `h : (2, 0).1 = (1, 5).1 ⊢ G` | no goals |

### Worked combinations (W2–W4): from block 2 or higher you cannot reach block 0 in `R₀`

`R₀` keeps a property of the **block**. Your execution has no messages, so look for the property that its
chains keep, not for this one.

**W2: one move.** The property is "block 2 or higher". R1 gives two cases. Driving raises the block, so `hp`
and `omega` close that case. For the ferry, `simp [R₀] at hf` does not close the goal, because `R₀` has one
ferry; it says where that ferry arrives and starts:

| After R1, case `sail` | After `simp [R₀] at hf` | After `rw [hf.1]` |
|---|---|---|
| `hf : R₀.ferry q = some p ⊢ 2 ≤ q.2` | `hf : q = (0, 3) ∧ (2, 4) = p ⊢ 2 ≤ q.2` | `⊢ 2 ≤ (0, 3).2` |

**W3: every chain.** R7, with W2 in both cases. `hp : 2 ≤ p.2` is about the start `p`, which stays fixed:

| Before | After |
|---|---|
| `h : Reach R₀ p q, hp : 2 ≤ p.2 ⊢ 2 ≤ q.2` | `hm : Move R₀ p b✝ ⊢ 2 ≤ b✝.2` (case `single`) |
| | `hm : Move R₀ b✝ c✝, ih : 2 ≤ b✝.2 ⊢ 2 ≤ c✝.2` (case `tail`) |

**W4: no chain from `(1, 5)` to `(2, 0)`.** Assume one (R14), apply W3 to it, and refute the result (R15):

```lean-goal
⊢ ¬Reach R₀ (1, 5) (2, 0)
⊢ False
```

---

## Traps

- Do not run `induction` on a chain between concrete events such as `h : HB X₀ (0, 0) (1, 1)`. It fails with
  "Invalid target: Index in target's type is not a variable". Prove a lemma for all `e f`, then apply it.
- Write `| msg _ _ h` with both `_`. `| msg h` leaves the premise without a usable name (it shows as
  `h✝`), and `rw [h] at hf` fails with "Unknown identifier `h`".
- Use the clock rule at the **later** event of the step. In case `loc` that event is `(p, k + 1)`; the name `f`
  is gone there, and `hL f` fails with "Unknown identifier `f`".
- `omega` cannot evaluate `prevL` or `elim`. If it reports a counterexample that lists
  `↑(prevL L (p, k + 1))` as an unknown in case `loc`, or `↑((X.src f).elim 0 L)` in case `msg`, do R3 or
  R4 → R5 first.
- `rw [Option.elim_some] at hf` before `rw [h] at hf` fails with "Did not find an occurrence of the pattern
  `(some ?a).elim ?x ?f`": there is no `some` in `hf` yet.
- `cases h` on a chain gives the last step but no `ih`. Use `induction h`.
- A constant `time` in your execution does not work: the goal of `time_local` becomes `False`, because the time
  stamp must grow along each process.
- `simp [prevL, X₀]` on the clock rule for an event `e` that is not split stops at a goal with
  `match e with …`. Split the pair and the index first (R12, R13).
- `simp at h` without the name of your execution fails with "`simp` made no progress". Write `simp [X₀] at h`.
- After `refine`, the clock is printed as `fun e => e.2 + 1` applied to an event,
  `(fun e => e.2 + 1) (0, 0)`. That is the number `0 + 1`, and `simp` evaluates it.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one goal per kind of step | `cases` with one pattern per constructor | R1 |
| a rule `∀ q, …` at one point | `have hq := hc q` | R2 |
| evaluate a function defined by cases | `simp only [f] at h` | R3 |
| replace `x` by `a` in a hypothesis | `rw [h₁] at h₂` | R4 |
| `(some a).elim d u → u a` | `rw [Option.elim_some] at h` | R5 |
| linear arithmetic with `max` | `omega` | R6 |
| a fact about every chain | `induction h with \| single hm => ?_ \| tail _ hm ih => ?_` | R7 |
| `a < b` and `b < c` give `a < c` | `exact lt_trans h₁ h₂` | R8 |
| build a structure with proof fields | `def D : S where`, one line per field | R9 |
| a hypothesis that is false for a concrete `D` | `simp [D] at h` | R10 |
| prove `∃ x y, A ∧ B` | `refine ⟨a, b, ?_, ?_⟩` | R11 |
| split a pair / split an index | `obtain ⟨s, b⟩ := q` / `cases b with …` | R12, R13 |
| prove that a chain does not exist | a property all chains keep, then `intro h` and apply it | W2–W4, R14 |
| a false equation between concrete values | `simp at h` | R15 |
| see the state | infoview | |
