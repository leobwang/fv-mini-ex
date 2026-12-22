# H215 · Under fair scheduling the waiter always wakes: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). M364 has the same locked protocol and proves that no wakeup is lost;
M363 has the protocol without a lock, as a relation between states instead of a function, and proves that a wakeup can
be lost. Both help, but you do not need them. **New here:** a run as a function from times to states, *fairness*, and a
proof that something does happen (*liveness*), by a *ranking function*. No Mathlib.

A *lock* is held by at most one thread at a time; a thread that wants it while another one holds it is *blocked*.
A *condition variable* lets a thread sleep until another one *signals*. A signal wakes a thread that is asleep at that
moment and is not remembered.

A *safety* property says that nothing bad happens; you prove it with an invariant, one step at a time. A *liveness*
property says that something good happens at some time. No single step proves it, and it can be false just because the
scheduler never runs a thread. So the theorem assumes a *fair* scheduler. The proof has three parts:

1. an invariant `Inv` says which states can occur at all;
2. a rank `V`, a natural number, goes down whenever an action changes the state;
3. until the waiter is done, some thread can move. By fairness it gets a turn, so `V` goes down again. A natural number
   cannot do that forever.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`, wherever it sits in a larger goal.
- Placeholders are written as Lean binders: `(n : Nat)`, `(P : Nat → Prop)`.
- Entries that need a system with steps use the guide's toy, a flower bed. Its state is `t : Bed` with the fields
  `stage` (0 nothing, 1 a seed, 2 a flower) and `can` (is the watering can full?). `act x t` is one action of `x : Who`:
  Ana sows, then waters the seed with the whole can if it is full; Ben fills the can. `turns k` is who acts at time `k`,
  and `go turns n` is the bed after `n` turns, starting from `bare`. `Small t` says `t.stage ≤ 2`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `s.w`, `s.s` | program counters: the number of the next action of the waiter and of the signaler, in state `s` |
| `Th.W`, `Th.S` | the two threads. You may write `.W`, `.S` where Lean expects a `Th` |
| `s.lock = some Th.W` | `W` holds the lock; `none` means that it is free |
| `trace sched n` | the state at time `n`; `sched n` is the thread that acts between the times `n` and `n + 1` |
| `next th s = s` | `th` is blocked or done in state `s`: its turn changes nothing |
| `{ s with w := 1 }` | the state `s` with one field replaced |
| `{ w := 3, s := s.s, … }` | the same, as Lean prints it: every field written out |
| `{ … }.w` | a field of such a state; it computes to the value written there |
| `heq✝ : s.w = 2` | a hypothesis that Lean named itself: this goal is about the action at program counter 2 |
| `x✝ : s.w = 0 → False` | `s.w` is not 0 (seen in the last branch of a `match`) |
| `∃ m ≥ n, Q m`, `∃ m, m ≥ n ∧ Q m` | the same thing: a number `m`, at least `n`, with `Q m` |
| `n.le j`, `j.succ` | `n ≤ j` and `j + 1`, as printed after R14 |

---

## Part 1 · `Inv` and `inv_trace`

Statement: `Inv (trace sched n)`. The invariant holds at every time, whatever the schedule does. You choose `Inv`.

### A fact about every time

**R1 · `induction n with | zero => … | succ n ih => …`** changes the **goal list and the context**: one goal for time 0,
one for time `n + 1`, where `ih` is the claim for time `n`. Placeholders: `(P : Nat → Prop) (n : Nat)`.

| Before | After, `zero` | After, `succ` |
|---|---|---|
| `n : Nat ⊢ P n` | `⊢ P 0` | `n : Nat, ih : P n ⊢ P (n + 1)` |

**R2 · `simp only [go]`** changes the **goal**: it unfolds a run by one turn. The state at time `n + 1` is one action on
the state at time `n`. Placeholders: `(turns : Nat → Who) (n : Nat) (P : Bed → Prop)`.

| Before | After |
|---|---|
| `⊢ P (go turns (n + 1))` | `⊢ P (act (turns n) (go turns n))` |

**R3 · `generalize e = t at *`** changes the **goal and the context**: every copy of the term `e` becomes a new variable
`t`. What you knew about `e` you now know about `t`, and nothing else. This turns a goal about a run into a goal about
one state. Placeholders: `(turns : Nat → Who) (n : Nat) (P : Bed → Prop)`; the tactic is
`generalize go turns n = t at *`.

| Before | After |
|---|---|
| `ih : P (go turns n) ⊢ P (act Who.ben (go turns n))` | `t : Bed, ih : P t ⊢ P (act Who.ben t)` |

### One action, case by case

**R4 · `cases e`** changes the **goal list**: one goal per constructor. `e` can be a variable or a term such as
`turns n`. Placeholders: `(turns : Nat → Who) (n : Nat) (t : Bed) (P : Bed → Prop)`.

| Before | After |
|---|---|
| `⊢ P (act (turns n) t)` | `⊢ P (act Who.ana t)`, `⊢ P (act Who.ben t)` |

**R5 · `simp only [act]`** changes the **goal**: a function applied to a known constructor becomes that branch of its
body. Placeholders: `(t : Bed) (P : Bed → Prop)`.

| Before | After |
|---|---|
| `⊢ P (act Who.ben t)` | `⊢ P { stage := t.stage, can := true }` |

**R6 · `split`** changes the **goal list and the context**: a `match` in the goal becomes one goal per branch, and a new
hypothesis says which branch it is. An `if` is split in the same way. Placeholders:
`(t : Bed) (a b : Nat) (P : Nat → Prop)`.

| Before | After, first branch | After, last branch |
|---|---|---|
| `⊢ P (match t.stage with \| 0 => a \| x => b)` | `heq✝ : t.stage = 0 ⊢ P a` | `x✝ : t.stage = 0 → False ⊢ P b` |

**R7 · `grind [D]`** **closes** a goal or fails. It unfolds the definition `D`, splits `if`, `∧` and `∨`, evaluates
fields, and uses the hypotheses, simple arithmetic included. Give several names as `grind [D, E]`. Placeholders:
`(t : Bed)`; the example closes this goal:

| Before |
|---|
| `h : Small t ⊢ Small (if t.can = true then { stage := 2, can := false } else t)` |

**R8 · `s <;> try u`** changes the **goal list**. `s <;> u` runs `u` on every goal that `s` makes. `try u` does nothing
where `u` fails, instead of stopping with an error. So the goals that `u` cannot close stay, and you can read them.
Placeholders: `(n : Nat) (Q : Nat → Prop)`; the tactic is `constructor <;> try rfl`.

| Before | After |
|---|---|
| `⊢ n + 0 = n ∧ Q n` | `⊢ Q n` |

**R9 · `simp [D, a]`** **closes** a goal about one concrete state: it unfolds the names, reads the fields, and computes.
Name the run too: `simp [Small, go, bare]`. The example closes this goal:

| Before |
|---|
| `⊢ Small (go turns 0)` |

**W1: an invariant along a run.** R1 and R9 for time 0, then R2 and R3, then one action with R4–R7. The whole proof is
in the guide, for

```lean-goal
⊢ Small (go turns n)
```

If a goal stays, its state after the action breaks the invariant. Ask what must be true before the action so that this
cannot happen, and add that as a clause. The new clause must be preserved too, so run the proof again.

---

## Part 2 · `V` and `V_next`

Statement: `Inv s → next th s = s ∨ V (next th s) < V s`. An action changes nothing, or it lowers the rank. You choose
`V`. The tactics are R4–R8 again; the difficulty is the definition.

**W2: a rank that is too weak.** Count the stages that are still to come: `todo₁ t = 2 - t.stage`. After R4, R5, R6 and
`try grind [todo₁]` one goal is left. It is Ben's action: he changes the state, but not the stage.

```lean-goal
⊢ { stage := t.stage, can := true } = t ∨ todo₁ { stage := t.stage, can := true } < todo₁ t
```

**W3: the repair.** Let the empty can count too. But when Ana waters, the can becomes empty again, and that must not
cost more than the watering gains. So a stage counts 2 and the empty can counts 1:
`todo t = 2 * (2 - t.stage) + if t.can = true then 0 else 1`. Now `grind [todo, Bed]` closes every case of

```lean-goal
⊢ act x t = t ∨ todo (act x t) < todo t
```

The lesson: look at the action that does not lower the number, and let the number depend on the field that this action
changes. `Bed` in the list lets `grind` compare two states field by field. The toy needs that because Ben may fill a can
that is already full. In the exercise every action that is not blocked moves a program counter, so `grind [Inv, V]` can do
without `St`.

---

## Part 3 · `progress`

Statement: `Inv s → s.w ≠ 5 → ∃ th, next th s ≠ s`. As long as the waiter is not done, some thread can move: there is no
deadlock.

**R10 · `obtain ⟨n, c⟩ := t`** changes the **context and the goal**: a state becomes its fields, one name per field, in
the order of the `structure`. A field such as `{ stage := n, can := c }.stage` computes to `n`. Placeholders:
`(t : Bed) (P : Nat → Bool → Prop)`.

| Before | After |
|---|---|
| `t : Bed ⊢ P t.stage t.can` | `n : Nat, c : Bool ⊢ P { stage := n, can := c }.stage { stage := n, can := c }.can` |

**R11 · `match o with | none => … | some .ana => … | some .ben => …`** changes the **goal list**: one goal per pattern,
with the pattern in place of `o`. The patterns can look two levels deep. Placeholders:
`(o : Option Who) (P : Option Who → Prop)`.

| Before | After |
|---|---|
| `⊢ P o` | `⊢ P none`, `⊢ P (some Who.ana)`, `⊢ P (some Who.ben)` |

**R12 · `by_cases h : A`** changes the **goal list and the context**: the goal twice, once with `h : A` and once with
`h : ¬A`. Placeholders: `(A G : Prop)`.

| Before | After, first goal | After, second goal |
|---|---|---|
| `⊢ G` | `h : A ⊢ G` | `h : ¬A ⊢ G` |

**W4: somebody can move.** In the flower bed the can decides who. After R10 and `by_cases hc : c = true`, the two goals are

| First goal | Second goal |
|---|---|
| `hc : c = true ⊢ ∃ x, act x { stage := n, can := c } ≠ { stage := n, can := c }` | `hc : ¬c = true ⊢ ∃ x, act x { stage := n, can := c } ≠ { stage := n, can := c }` |

Give the person with `refine ⟨.ana, ?_⟩` or `refine ⟨.ben, ?_⟩`, then R5 and R7. Ana's case needs `Small`: without it
the stage could be 7, where Ana can do nothing.

---

## Part 4 · `fair_waiter_done`

Statement: if `sched` is fair, then `(trace sched n).w = 5` for some `n`. Under a fair scheduler the waiter gets done.

**R13 · `induction v using Nat.strongRecOn with | _ v ih => …`** changes the **goal and the context**: there is one goal,
and `ih` holds for every number smaller than `v`, not only for the one before it. Use it when you know that a number
gets smaller, but not by how much. Placeholders: `(P : Nat → Prop) (v : Nat)`.

| Before | After |
|---|---|
| `v : Nat ⊢ P v` | `v : Nat, ih : ∀ (m : Nat), m < v → P m ⊢ P v` |

**R14 · `induction hj with | refl => … | @step j hj ih => …`** changes the **goal list and the context**. `hj : n ≤ j`
is the thing you do induction on, and it starts at `n` instead of 0: one goal for `n` itself, one for the step from `j`
to `j + 1` (printed `j.succ`). The `@` lets you name the number `j` as well. Placeholders:
`(P : Nat → Prop) (n j : Nat)`.

| Before | After, `refl` | After, `step` |
|---|---|---|
| `hj : n ≤ j ⊢ P j` | `⊢ P n` | `j : Nat, hj : n.le j, ih : P j ⊢ P j.succ` |

R2 works on a run at time `j.succ` too.

**R15 · `obtain ⟨m, hm, rfl⟩ := hf x n`** changes the **context and the goal**. `hf` is used like a function: at the
person `x` and the time `n` it gives a time `m`, `hm : m ≥ n`, and an equation `turns m = x`. `rfl` uses the equation to
replace `x` by `turns m` everywhere. It also works if `hf` is stated with a definition that unfolds to a `∀`.
Placeholders: `(turns : Nat → Who) (x : Who) (n : Nat) (P : Who → Prop)`.

| Before | After |
|---|---|
| `hf : ∀ (x : Who) (n : Nat), ∃ m, m ≥ n ∧ turns m = x, x : Who ⊢ P x` | `m : Nat, hm : m ≥ n ⊢ P (turns m)` |

**R16 · `rcases h with h1 | h2`** changes the **goal list and the context**: one goal for each side of an `∨`.
Placeholders: `(A B G : Prop)`.

| Before | After, first goal | After, second goal |
|---|---|---|
| `h : A ∨ B ⊢ G` | `h1 : A ⊢ G` | `h2 : B ⊢ G` |

**R17 · `have hd := H (turns n) _ hs`** changes the **context**: a theorem `H` of the form "for all `x` and `t`, if
`Small t`, then …" is used like a function, and what it says about your terms becomes the hypothesis `hd`. The `_` stands
for the bed `t`; Lean reads it off `hs`. The same `_` works in `obtain ⟨x, hx⟩ := H' _ hs`. Placeholders:
`(turns : Nat → Who) (n : Nat) (Q : Who → Bed → Prop) (G : Prop) (H : ∀ x t, Small t → Q x t)`.

| Before | After |
|---|---|
| `hs : Small (go turns n) ⊢ G` | `hs : Small (go turns n), hd : Q (turns n) (go turns n) ⊢ G` |

Do this before `grind` (R7): `grind` uses the hypotheses, but it does not look up your own theorems.

**W5: descent on plain numbers.** Suppose every value of `f` that is not 0 is followed by a smaller one:

| Before |
|---|
| `hf : ∀ (n : Nat), f n ≠ 0 → ∃ m, f m < f n ⊢ ∃ m, f m = 0` |

Induction on `n` does not help, since it is the value `f n` that goes down. Give the value a name `v`, and prove the claim
for every `n` with that value, by R13 on `v`:

| After `have h : ∀ v n, f n = v → … := by …` |
|---|
| `h : ∀ (v n : Nat), f n = v → ∃ m, f m = 0 ⊢ ∃ m, f m = 0` |

Inside, `by_cases h0 : f n = 0` (R12). If not, `hf` gives a smaller value `f m`, and `ih (f m) … m rfl` finishes. Close
the example with `h (f 0) 0 rfl`. In the exercise, the smaller value takes more work to find: it needs `V_next`,
`progress` and fairness.

---

## Part 5 · `unlocked_never_done`

Statement: some fair schedule never lets the waiter of the protocol without a lock get done.

**R18 · `refine ⟨3 * n + 1, by omega, ?_⟩`** changes the **goal**: you give the number, `omega` proves that it is at
least `n`, and the property is left. Placeholders: `(Q : Nat → Prop) (n : Nat)`.

| Before | After |
|---|---|
| `⊢ ∃ m, m ≥ n ∧ Q m` | `⊢ Q (3 * n + 1)` |

If the property is the value of an `if` whose condition uses `%`, `grind` with the name of your schedule closes it (R7).

**R19 · `rcases h with rfl | rfl`** changes the **goal list**: one goal per value, with `n` replaced by the number.
`omega` proves such an `h` from a bound like `¬2 ≤ n`. Placeholders: `(P : Nat → Prop) (n : Nat)`.

| Before | After |
|---|---|
| `h : n = 0 ∨ n = 1 ⊢ P n` | `⊢ P 0`, `⊢ P 1` |

**R20 · `decide`** **closes** a claim about concrete values by computing it. It can compute a run if the schedule and the
time are both given. The example closes this goal:

| Before |
|---|
| `⊢ (go (fun n => if n = 0 then Who.ana else Who.ben) 2).stage ≠ 2` |

**W6: a run that is stuck.** If only Ben acts, no flower ever grows. From time 1 on the bed is always the same; prove that
first, by R14 with R2. `rfl` computes the state at time 1, and `simp only [go, ih, act]` does the step.

| After `have h : ∀ n, 1 ≤ n → … := by …` |
|---|
| `h : ∀ (n : Nat), 1 ≤ n → go (fun x => Who.ben) n = { stage := 0, can := true } ⊢ (go (fun x => Who.ben) n).stage ≠ 2` |

Then `by_cases hn : 1 ≤ n` (R12): `simp [h n hn]` closes the first goal, and time 0 is a computation (R20).

---

## Traps

- Put parentheses around every clause of `Inv` that has an `→` or a `↔`. `(p → q) ∧ (r → u)` is two clauses;
  `p → q ∧ r → u` is one implication.
- `progress` needs both directions of the lock clauses. "`W` holds the lock at 1, 2 and 4" does not say that whoever holds
  the lock can move. The invariant of M364 has only this direction, so it is not enough here.
- `grind` without `try` stops with "`grind` failed" and a long report. While you search for `Inv` or `V`, use `try` and
  read the goals that are left (R8).
- If `./check lean H215` prints FAIL and you see no error message, only long lines such as `H215.unext.match_1 …`, the
  message was cut off. `./check -v lean H215` shows all of it.
- `split` before the function is unfolded fails with "Could not split an `if` or `match` expression in the goal". Do R5
  first.
- `simp only [go]` on `go turns n`, with a variable `n`, fails with "`simp` made no progress". It needs a time of the form
  `n + 1`: do the induction first (R1 or R14).
- `| step j hj ih` without the `@` fails: "Too many variable names provided at alternative `step`: 3 provided, but 2
  expected".
- Do strong induction on the rank `v` while the time `n` is still under a `∀` (W5). If you `intro n` first, `ih` speaks
  only about that one time.
- Fairness does not say when a thread gets its turn, and it does not say that the turn is useful. Between `n` and `m` the
  other thread may have changed the state. That is why step 3 of the last proof compares every later time with time `n`.
- The theorem gives no bound on the waiting time. No bound exists: a fair schedule may give `W` a million
  turns in a row, almost all of them wasted, before `S` gets its first one.
- Without `Fair sched` the theorem is false: if only `W` gets turns, it sleeps forever.
- Being fair to threads is not enough to save the protocol without a lock. In the bad run both threads get turns forever,
  but the sleeper is blocked and the signaler is done.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about every time | `induction n with \| zero => … \| succ n ih => …` | R1 |
| the state at time `n + 1` | `simp only [trace]` | R2 |
| a name for the state at time `n` | `generalize trace sched n = s at *` | R3 |
| one goal per thread | `cases sched n`, `cases th` | R4 |
| replace a function by its branch | `simp only [next]` | R5 |
| one goal per branch of a `match` | `split` | R6 |
| finish a case | `grind [D]` | R7 |
| keep only the cases that fail | `… <;> try grind [D]` | R8, W1, W2 |
| check time 0 | `simp [D, trace, init]` | R9 |
| a rank that does not drop | let it depend on the field that the action changes | W2, W3 |
| the fields of a state | `obtain ⟨w, p, flag, sleeping, lock⟩ := s` | R10 |
| who holds the lock? | `match lock with \| none => … \| some .W => … \| some .S => …` | R11 |
| is `A` true? | `by_cases h : A` | R12 |
| a number that gets smaller by an unknown amount | `induction v using Nat.strongRecOn with \| _ v ih => …` | R13, W5 |
| a fact about every time from `n` on | `induction hk with \| refl => … \| @step k hk ih => …` | R14, W6 |
| the turn that fairness promises | `obtain ⟨m, hm, rfl⟩ := hf th n` | R15 |
| each side of an `∨` | `rcases h with h1 \| h2` | R16 |
| what a theorem says about time `k` | `have hd := V_next (sched k) _ (inv_trace sched k)` | R17 |
| a late enough time | `refine ⟨3 * n + 1, by omega, ?_⟩` | R18 |
| the first few times, one by one | `rcases h with rfl \| rfl`, then `decide` | R19, R20 |
