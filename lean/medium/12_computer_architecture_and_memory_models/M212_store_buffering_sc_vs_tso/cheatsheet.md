# M212 · Store buffering: forbidden under SC, allowed under TSO: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `structure`, `{ s with … }`, `inductive`, `induction` and
`cases`. E134 (a run of the same SC machine) is the warm-up; what you need from it is repeated here.
**New here:** proving that *no* run of a machine reaches an outcome, by finding a stronger statement that an
induction can prove; and TSO, a memory model with store buffers.

**The two models.** Both run the same program: T0 stores to `x` and loads `y`, T1 stores to `y` and loads `x`.

| Step | Guard | Under SC | Under TSO |
|---|---|---|---|
| `st0` (T0: `x := 1`) | `s.pc0 = 0` | `x` becomes 1 | `(false, 1)` joins the back of `b0` |
| `ld0` (T0: `r0 := y`) | `s.pc0 = 1` | `r0` gets `s.y` | `r0` gets `load s.b0 true s.y` |
| `st1` (T1: `y := 1`) | `s.pc1 = 0` | `y` becomes 1 | `(true, 1)` joins the back of `b1` |
| `ld1` (T1: `r1 := x`) | `s.pc1 = 1` | `r1` gets `s.x` | `r1` gets `load s.b1 false s.x` |
| `drain0 l v rest` | `s.b0 = (l, v) :: rest` | no such step | `v` goes to cell `l`; `b0` becomes `rest` |
| `drain1 l v rest` | `s.b1 = (l, v) :: rest` | no such step | `v` goes to cell `l`; `b1` becomes `rest` |

In a buffer entry, the cell `false` is `x` and the cell `true` is `y`. A store and a load also move the
thread's program counter to the next number; a drain does not. A drain may happen whenever the
buffer it takes from is not empty, or never.

`load` looks in the thread's own buffer first (this is called *store-to-load forwarding*). In this program no load
finds anything there: T0 buffers only `x` and loads only `y`, and T1 buffers only `y` and loads only `x`. So every
load here reads memory. Forwarding is part of TSO, but it plays no role in your run; M214 is about it.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` and `R` stand for "the rest of your goal". The step changes only the part inside `P (…)` or `R (…)`.
- "no goals" means the tactic closes the goal.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

Entries that need a machine use one of the guide's two toys:

- **A parcel.** `Parcel` has a `stage`, a `weight` and a `price`, all 0 in the start state `empty`. A `Work` step
  is `fill` (guard `p.stage = 0`: the weight becomes 3, the stage 1) or `stamp` (guard `p.stage = 1`: the price
  becomes `2 * p.weight`, the stage 2).
- **A printer.** `Printer` has a `queue` of jobs (oldest first), the last `page` printed, and a number on its
  `display`. In the start state `off` the queue is empty and the rest is 0. An `Act` step is `submit` (guard
  `p.display = 0`: job 7 joins the queue), `refresh` (the display gets `newest p.queue p.page`, the newest job in
  the queue, or the last page if the queue is empty), or `print n rest` (guard `p.queue = n :: rest`).

| Toy | Exercise |
|---|---|
| `Work`, `empty` | `SCStep`, `init` |
| "a stamped parcel costs 6" | `sc_forbids` |
| "a parcel past stage 0 weighs 3" | the facts that you have to find |
| `Act`, `off` | `TStep`, `tinit` |
| `submit`, `refresh`, `print n rest` | a store, a load, a drain |
| `newest q d` | `load b l mem` |

## Reading the goals

| You see | It means |
|---|---|
| `Relation.ReflTransGen SCStep init s` | zero or more instructions lead from `init` to `s` |
| `b✝`, `c✝` | in the `tail` case: the states before and after the last step. `✝` marks a name you did not choose |
| `h✝ : b✝.pc0 = 1` | the guard of the instruction, after a plain `cases hs` |
| `case tail.ld0` | the goal in which the last step is `ld0` |
| `{ pc0 := 2, pc1 := b✝.pc1, … }.x` | field `x` of the state after the step, not evaluated yet (R5) |
| `¬(s.r0 = 0 ∧ s.r1 = 0)` | not both registers are 0. `simp` prints this as `s.r0 = 0 → ¬s.r1 = 0` |
| `(true, 1) :: rest` | a buffer whose oldest entry is "write 1 to `y`" |
| `[] ++ [(false, 1)]` | the empty buffer after a store to `x`: the same as `[(false, 1)]` |

---

## Part 1 · `sc_forbids`

Statement: in every state `s` that SC can reach, if both threads have finished (`pc0 = 2` and `pc1 = 2`), then
`r0` and `r1` are not both 0.

An *invariant* is a statement that holds in every reachable state. You prove one by induction on the run: it
holds at the start, and every step keeps it. When every step keeps it, it is called *inductive*. The statement
here is an invariant, but it is not inductive. It says nothing about a state in which a thread is still
running, so in the case of a last load, `ih` gives you nothing to work with. The remedy is to prove **more**:
a conjunction whose other parts describe the memory while the threads run. A stronger statement is easier
here, because `ih` gets stronger too.

### Induction over the run

**R1 · `induction hr with | refl => ?_ | tail _ hs ih => ?_`** changes the **goal list**: one goal for the
start state, and one for "a run to `b✝`, then one step `hs` to `c✝`". `ih` is the goal for `b✝`. Placeholders:
`{α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α)`.

| Before | After |
|---|---|
| `hr : Relation.ReflTransGen r a b ⊢ P b` | `⊢ P a` |
| | `hs : r b✝ c✝, ih : P b✝ ⊢ P c✝` |

**R2 · `simp [d₀]`** **closes** the invariant at the start. `d₀` is the name of the start state; without it
`simp` cannot see that the fields are 0.

| Before | After |
|---|---|
| `⊢ (empty.stage ≠ 0 → empty.weight = 3) ∧ (empty.stage = 2 → empty.price = 6)` | no goals |

**R3 · `cases hs`** changes the **goal list**: one goal per constructor of the step relation. The next state is
replaced by the state that the step builds, and the guard enters the context. To name the guards write
`cases hs with | fill h => … | stamp h => …`. Placeholders: `(p p' : Parcel) (P : Parcel → Prop)`.

| Before | After |
|---|---|
| `hs : Work p p' ⊢ P p'` | `h : p.stage = 0 ⊢ P { stage := 1, weight := 3, price := p.price }` |
| | `h : p.stage = 1 ⊢ P { stage := 2, weight := p.weight, price := 2 * p.weight }` |

**R4 · `simp_all`** **closes** a goal that follows by simplifying it with the hypotheses, and the hypotheses with
each other. It evaluates the fields of the new state, uses the guard to simplify `ih`, and then `ih` to simplify
the goal. If it cannot finish, it leaves the simplified goal, which tells you what is missing (W1). To run it on
the goals of all steps, write `cases hs <;> simp_all`. Placeholders: `(p : Parcel)`.

| Before | After |
|---|---|
| `h : p.stage = 1, ih : p.stage ≠ 0 → p.weight = 3 ⊢ { stage := 2, weight := p.weight, price := 2 * p.weight }.price = 6` | no goals |

### One case by hand (optional)

R5 and R6 are for looking at one case yourself. The proof does not need them if R4 closes the case.

**R5 · `dsimp only`** changes the **goal**: every field of a state that is written out is evaluated.
Placeholders: `(p : Parcel) (P : Nat → Prop)`.

| Before | After |
|---|---|
| `⊢ P { stage := 2, weight := p.weight, price := 0 }.weight` | `⊢ P p.weight` |

**R6 · `refine ⟨fun _ => ?_, ?_⟩`** changes the **goal list**: it splits a conjunction and takes the premise of
its first part. `fun _ =>` leaves the premise unnamed; write `fun h1 => ?_` if you need it. For three parts write
three entries in the bracket. Placeholders: `(A B C : Prop)`.

| Before | After |
|---|---|
| `⊢ (A → B) ∧ C` | `⊢ B` |
| | `⊢ C` |

### Back to the statement

**R7 · `exact h.2.2`** **closes** a goal that is the last of three parts. `∧` nests to the right, so `h.1` proves
`A`, `h.2.1` proves `B`, and `h.2.2` proves `C`. Placeholders: `(A B C : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ∧ C ⊢ C` | no goals |

### Worked combinations (W1–W3, on the parcel)

**W1: an induction that gets stuck.** "A stamped parcel costs 6" is true for every run, but in the case `stamp`
the parcel was at stage 1 before, and `ih` speaks only about stage 2. `cases hs <;> simp_all` closes `fill` and
leaves this for `stamp`:

```lean-goal
⊢ 2 * b✝.weight = 6
```

The only hypothesis left about the parcel is the guard `h✝ : b✝.stage = 1`. So the missing fact is: *once a parcel
is filled, it weighs 3*. That is what to add to the statement.

**W2: the case `stamp` with that fact added, by hand.** After R5, then after R6 on both parts:

```lean-goal
⊢ (2 ≠ 0 → p.weight = 3) ∧ (2 = 2 → 2 * p.weight = 6)
⊢ p.weight = 3
⊢ 2 * p.weight = 6
```

The first part of `ih` gives the weight, because the guard says that the old stage is 1 and so not 0.

**W3: the whole proof.** `have hinv : (the fact) ∧ (the statement) := by`, then R1, R2 and `cases hs <;> simp_all`
(R3, R4). At the end the statement is the last part of `hinv` (R7; here there are two parts, so `hinv.2`). W1 and W3
differ only in the statement, not in the tactics.

---

## Part 2 · `tso_allows`

Statement: under TSO some run ends with both threads finished, both buffers empty, `r0 = 0` and `r1 = 0`. Decide on
the run before you write any Lean: list the six steps in order, then the eight fields at the end.

**R8 · `refine ⟨w, ?_, rfl, rfl⟩`** changes the **goal**: `w` is the witness for the `∃`, each `rfl` proves one
equation about `w` by computation, and `?_` leaves the remaining part as the goal. The exercise has six equations,
so it needs six `rfl`s. Placeholders: `(R : Printer → Prop)`, with `w = { queue := [], page := 4, display := 5 }`.

| Before | After |
|---|---|
| `⊢ ∃ p, R p ∧ p.queue = [] ∧ p.page = 4` | `⊢ R { queue := [], page := 4, display := 5 }` |

**R9 · `refine .head h ?_`** changes the **goal**: it takes the first step `h` of the run, and the goal becomes the
rest of the run. The lemma is
`Relation.ReflTransGen.head : r a b → Relation.ReflTransGen r b c → Relation.ReflTransGen r a c`. Lean knows from
the goal that `.head` is short for the full name. Placeholders: `{α : Type} (r : α → α → Prop) (a b c : α)`.

| Before | After |
|---|---|
| `h : r a b ⊢ Relation.ReflTransGen r a c` | `⊢ Relation.ReflTransGen r b c` |

**R10 · `refine .print n rest ?_`** changes the **goal**: a step is proved by the constructor you choose, and its
guard is left. The arguments `n` and `rest` say what is at the head of the queue and what is behind it. The guard
holds by computation, so `rfl` closes it. In one go the step is `.print 5 [6] rfl`, and that goes in place of `h` in
R9: `refine .head (.print 5 [6] rfl) ?_`. In the exercise a drain has three arguments before the guard, the cell,
the value and the rest: `.drain0 l v rest rfl`. The instructions have only the guard: `.st0 rfl`.
Placeholders: `(d : Nat)`.

| Before | After |
|---|---|
| `⊢ Act { queue := [5, 6], page := 0, display := d } { queue := [6], page := 5, display := d }` | `⊢ { queue := [5, 6], page := 0, display := d }.queue = [5, 6]` |

**R11 · `simp [f]`** changes the **goal**: it evaluates the fields of a state, with the definition `f` unfolded.
After R9 the new state is written in terms of the old one; this makes it readable. Name the definition that the step
brought in: `tinit` after the first step, `load` after a load, `write` after a drain. After the second store plain
`simp` is enough. Placeholders: `(R : Printer → Prop)`.

| Before | After |
|---|---|
| `⊢ R { queue := [5] ++ [6], page := 0, display := newest [5, 6] 0 }` | `⊢ R { queue := [5, 6], page := 0, display := 6 }` |

**R12 · `exact .refl`** **closes** a run from a state to itself: zero steps. Placeholders:
`{α : Type} (r : α → α → Prop) (a : α)`.

| Before | After |
|---|---|
| `⊢ Relation.ReflTransGen r a a` | no goals |

**W4: a run through the queue.** Some run ends with an empty queue and 7 on the display: `submit`, `refresh`,
`print`. The display already shows 7 while the job still waits. Its goals after R8, and then after each step and R11:

```lean-goal
⊢ Relation.ReflTransGen Act off { queue := [], page := 7, display := 7 }
⊢ Relation.ReflTransGen Act { queue := [7], page := 0, display := 0 } { queue := [], page := 7, display := 7 }
⊢ Relation.ReflTransGen Act { queue := [7], page := 0, display := 7 } { queue := [], page := 7, display := 7 }
⊢ Relation.ReflTransGen Act { queue := [], page := 7, display := 7 } { queue := [], page := 7, display := 7 }
```

## Traps

- In Part 1, induction on the statement itself gets stuck in **both** loads: `cases hs <;> simp_all` leaves
  `⊢ b✝.pc1 = 2 → b✝.y = 0 → ¬b✝.r1 = 0` for `ld0` and `⊢ b✝.pc0 = 2 → b✝.r0 = 0 → ¬b✝.x = 0` for `ld1`. Only the
  guard is left in the context. No tactic can help; the statement must become stronger.
- The fact about a cell must survive the thread's load. With `s.pc0 = 1 → …` in place of `s.pc0 ≠ 0 → …`, the same
  two goals are left: at `ld1` the counter of T0 is already 2, and then `ih` says nothing about `x`.
- The facts about memory alone, without the statement as the last part of the conjunction, are inductive but too
  weak. You then know `s.x = 1` and `s.y = 1` at the end, and `⊢ s.r0 = 0 → ¬s.r1 = 0` is left: `x` and `y` at the
  end do not say what the registers read earlier.
- Do not write `intro h0 h1` before `have hinv`. `induction hr` then puts the two hypotheses into `ih`, as
  `ih : b✝.pc0 = 2 → b✝.pc1 = 2 → …`, and `ih` is useless again while a thread is running.
- `dsimp only` does not close the `refl` case: "`dsimp` made no progress". It does not unfold `init`. Use
  `simp [init]` (R2).
- In Part 2, the two loads must run before the drain of the *other* thread's store. If `drain0` comes before `ld1`,
  the run still goes through, but `r1` ends as 1 and only the last line fails: `exact .refl` reports "Type mismatch".
  The first state in that message is where your run really ends.
- Without R11 the same mistake gives a message of many screens, because every state is printed inside the next one.
  The proof itself also passes without R11.
- A step taken too early fails at its guard: starting with `.ld0 rfl` reports that `rfl` "is expected to have type
  `tinit.pc0 = 1`", and starting with `.drain0 false 1 [] rfl` "`tinit.b0 = [(false, 1)]`".
- Plain `simp` right after the first step fails with "`simp` made no progress": name the start state, `simp [tinit]`.
  After a load, plain `simp` leaves `load [(false, 1)] true 0` in the state: name `load`.
- `decide` cannot find the run ("failed to synthesize Decidable"): the `∃` ranges over infinitely many states.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove a stronger statement first | `have hinv : (…) ∧ (…) ∧ (statement) := by …` | W3, TACTIC_STATES |
| induct over the run | `induction hr with \| refl => ?_ \| tail _ hs ih => ?_` | R1 |
| the invariant at the start | `simp [init]` | R2 |
| one goal per instruction | `cases hs` | R3 |
| close a case from the guard and `ih` | `simp_all` | R4 |
| the same tactic on every goal | `t <;> u` | TACTIC_STATES |
| evaluate the new state | `dsimp only` | R5 |
| split `(A → B) ∧ C` | `refine ⟨fun _ => ?_, ?_⟩` | R6 |
| the last of three parts | `exact hinv.2.2` | R7 |
| give the final state | `refine ⟨{ pc0 := 2, pc1 := 2, x := …, … }, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩` | R8 |
| run one instruction | `refine .head (.st0 rfl) ?_` | R9, R10 |
| drain the entry `(l, v)` | `refine .head (.drain0 l v rest rfl) ?_` | R9, R10 |
| read the state after a step | `simp [tinit]`, `simp [load]`, `simp [write]` | R11 |
| end the run | `exact .refl` | R12 |
| see the state | infoview | |
