# M368 · Priority inheritance stops the medium thread: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). M363 and M364 use the same kind of model and help, but are not needed.
**New here:** a *scheduler* inside a step relation: which thread may act depends on priorities that are unknown numbers.
Also Mathlib's `Relation.ReflTransGen`, which chains steps into a run.

A *mutex* is a lock that one thread at a time can hold. A thread is *blocked* while it waits for a mutex that another
thread holds, and *runnable* if it could use the CPU now. A *priority* is a number; the scheduler gives the CPU to a
runnable thread with the highest one. *Priority inversion* means that a thread waits for a less urgent one that does not
even hold what it needs. It made the Mars Pathfinder lander reset itself in 1997. With *priority inheritance*, the thread
that holds a mutex counts with the priority of the threads blocked on it, if that is higher than its own.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`, wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type} (r : α → α → Prop)` is any relation; read `r a b` as "one step
  takes `a` to `b`". In the exercise `α` is `St` and `r` is `Step p pol`.
- The guide's toy is a café. Its state is `m : Menu` with `soups : Nat` (bowls left) and `cake : Bool`. `OnMenu m d` says
  that dish `d` can be ordered. `cost w sale d` is its price: `w d`, but at most 5 for a cake if `sale` is true.
  `Dearest w sale m d` says that `d` is on the menu and nothing on the menu costs more. `serve d m` is the menu after
  `d` was served.
  `Turn w sale m n` is one step: `bake` (needs `cake = false`), or `order d` (needs `Dearest w sale m d`).
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `p Th.L`, `p Th.M`, `p Th.H` | the base priorities. Only their order is known: `hLM`, `hMH` |
| `Runnable s t` | thread `t` could use the CPU in state `s` |
| `prio p pol s t` | the effective priority of `t` in `s`, under the policy `pol` |
| `Picks p pol s t` | the scheduler may give the CPU to `t`: runnable, and no runnable thread is higher |
| `act t s` | the state after one action of `t` |
| `Step p pol s u` | one arrival, or one action of the picked thread, takes `s` to `u` |
| `Relation.ReflTransGen (Step p pol) s u` | zero or more steps take `s` to `u` |
| `{ l := 1, m := false, h := 0, lock := some Th.L }` | `L` is at action 1 and holds the mutex; `M` and `H` have not arrived |
| `s.h = 2` | `H` is blocked |
| `Inv s` | the invariant: what `l` and `h` say about `lock` |
| `b✝`, `c✝` | the states before and after the last step of a run |

---

## Part 1 · `blocked_reachable`

Statement: for both policies, `∃ s, Relation.ReflTransGen (Step p pol) init s ∧ s.h = 2 ∧ s.m = true`. Some run leads to
a state in which `H` is blocked and `M` has arrived. The other two theorems speak about such states, so this one shows that
they are about something. The proof is the run itself: find it on paper first.

### The run

**R1 · `refine ⟨a, ?_, rfl⟩`** changes the **goal**: `a` is the witness for `∃ x`, `?_` stays as the goal, and `rfl`
proves an equation that holds by computing. Write one `rfl` per equation. Placeholders: `(P : Menu → Prop)`.

| Before | After |
|---|---|
| `⊢ ∃ x, P x ∧ x.cake = true` | `⊢ P { soups := 1, cake := true }` |

**R2 · `refine .head (b := …) hab ?_`** changes the **goal**: it takes the first step `hab` and leaves the rest of the
run. The lemma is `Relation.ReflTransGen.head : r a b → ReflTransGen r b c → ReflTransGen r a c`. You may leave out
`(b := …)`, but then the next state is printed as a formula that grows with every step. Placeholders:
`{α : Type} (r : α → α → Prop) (a b c : α) (hab : r a b)`.

| Before | After |
|---|---|
| `⊢ Relation.ReflTransGen r a c` | `⊢ Relation.ReflTransGen r b c` |

**R3 · `.bake rfl`, `.order d ?_`** is the step that R2 asks for. It names the action and gives its condition. `rfl` proves
a condition that holds by computing; `exact .bake rfl` closes this goal:

| Before |
|---|
| `⊢ Turn w sale { soups := 1, cake := false } { soups := 1, cake := true }` |

A condition that needs a proof stays as `?_`. That changes the **goal list**: the condition comes first, the rest of the
run second. With `refine .head (b := { soups := 1, cake := false }) (.order .soup ?_) ?_`:

| Before | After |
|---|---|
| `⊢ Relation.ReflTransGen (Turn w sale) { soups := 2, cake := false } c` | `⊢ Dearest w sale { soups := 2, cake := false } Dish.soup`, `⊢ Relation.ReflTransGen (Turn w sale) { soups := 1, cake := false } c` |

**R7 · `exact .refl`** **closes** a run from a state to itself: zero steps. Placeholders:
`{α : Type} (r : α → α → Prop) (a : α)`.

| Before |
|---|
| `⊢ Relation.ReflTransGen r a a` |

### Why this thread is picked

**R4 · `cases d`** changes the **goal list**: one goal per constructor of `d`. It works for every type with a fixed list
of values: a thread, a policy, a `Bool`. `cases a <;> cases b` gives all combinations. Placeholders: `(P : Dish → Prop)`.

| Before | After |
|---|---|
| `d : Dish ⊢ P d` | `⊢ P Dish.soup`, `⊢ P Dish.cake` |

**R5 · `grind [D₁, D₂]`** **closes** a goal or fails. It unfolds the definitions that you name, splits `if`, and uses
the hypotheses. It knows `<`, `≤`, `max` and `min` on numbers. If two hypotheses contradict each other, any goal is
closed. `s <;> grind [D]` runs it on every goal that `s` makes. Placeholders: `(w : Dish → Nat) (m : Menu)`; `grind [cost]`
closes the first goal, `grind [OnMenu]` the second, where `he` and `h0` contradict each other:

| Before |
|---|
| `h : w Dish.soup ≤ 5, hc : w Dish.soup ≤ w Dish.cake ⊢ cost w true Dish.soup ≤ cost w true Dish.cake` |
| `h0 : m.soups = 0, he : OnMenu m Dish.soup ⊢ cost w true Dish.soup ≤ cost w true Dish.cake` |

**R6 · `grind [D, cases T]`** **closes** a goal or fails. With `cases T`, `grind` may also try each constructor of the
type `T`. Use it for a claim about every `e : Dish`, such as `Dearest`; there you need not write `intro e` and `cases e`.
Name every definition that has to be opened. Placeholders: `(w : Dish → Nat) (n : Nat)`;
`grind [Dearest, OnMenu, cost, cases Dish]` closes this goal, and fails without `cases Dish`:

| Before |
|---|
| `hw : w Dish.soup < w Dish.cake ⊢ Dearest w false { soups := n, cake := true } Dish.cake` |

**W1: a run of two steps.** The café bakes a cake; then a guest orders it, because it is the dearest dish. R1, then R2
with R3 for each step. The goals, one after each line, except the choice:

```lean-goal
⊢ Relation.ReflTransGen (Turn w sale) { soups := 1, cake := false } { soups := 1, cake := false }
⊢ Relation.ReflTransGen (Turn w sale) { soups := 1, cake := true } { soups := 1, cake := false }
⊢ Dearest w sale { soups := 1, cake := true } Dish.cake
```

The last goal is the choice. The prices depend on `sale`, so R4 first, then R6:
`cases sale <;> grind [Dearest, OnMenu, cost, cases Dish]`.

---

## Part 2 · `base_stuck`

Statement: in a state with `s.h = 2` and `s.m = true`, under the policy `base`, the scheduler picks `t` exactly when `t` is
`M`, and `∀ u, Relation.ReflTransGen (Step p .base) s u → u = s`. The CPU works for `M` forever, `L` never releases the
mutex, and `H` never runs again.

### Only `M` is picked

**R8 · `constructor`** changes the **goal list**: `A ↔ B` becomes its two directions. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R9 · `rintro ⟨h1, h2⟩`** changes the **goal and the context**: it introduces an assumption and takes it apart. It looks
through a name such as `Dearest`. Placeholders: `(m : Menu) (d : Dish) (C : Prop)`.

| Before | After |
|---|---|
| `⊢ Dearest w sale m d → C` | `h1 : OnMenu m d, h2 : ∀ (e : Dish), OnMenu m e → cost w sale e ≤ cost w sale d ⊢ C` |

**`rintro rfl`** introduces an equation and uses it up at once. Placeholders: `{α : Type} (P : α → Prop) (a x : α)`.

| Before | After |
|---|---|
| `⊢ x = a → P x` | `⊢ P x` |

(Here Lean kept the name `x` for the common value. If `a` is a constructor, such as `Th.M`, the goal shows `Th.M`.)

**R10 · `have ha := hmax a h`** changes the **context**: a fact about all `x` is used on one `a`. You choose `a`; this is
the idea of the proof. `h : Q a` proves the condition, or prove it on the spot: `hmax a (by grind [D])`. Placeholders:
`{α : Type} (Q : α → Prop) (f : α → Nat) (n : Nat) (a : α)`.

| Before | After |
|---|---|
| `hmax : ∀ (x : α), Q x → f x ≤ n, h : Q a ⊢ G` | `ha : f a ≤ n ⊢ G` |

**W2: only the cake is the dearest.** For a soup that is cheaper than the cake, and a menu with a cake (`hc`), the claim is
`Dearest w false m d ↔ d = .cake`. R8 and R9, then `hmax` on the cake. `cases d` leaves two goals; in the first one `h`
contradicts `hw`, so `grind [cost]` closes it. For the way back, `rintro rfl` (R9) and then R6.

| After `have h := hmax .cake hc` and `cases d`, soup |
|---|
| `hw : w Dish.soup < w Dish.cake, h : cost w false Dish.cake ≤ cost w false Dish.soup ⊢ Dish.soup = Dish.cake` |

### The run goes nowhere

**R11 · `induction h with | refl => … | tail _ hs ih => …`** changes the **goal list and the context**: one goal for the
empty run, one for a run with a last step `hs`, where `ih` is the claim before that step. Placeholders:
`{α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α)`.

| Before | After, `refl` | After, `tail` |
|---|---|---|
| `h : Relation.ReflTransGen r a b ⊢ P b` | `⊢ P a` | `hs : r b✝ c✝, ih : P b✝ ⊢ P c✝` |

**R12 · `cases hs with | bake h => … | order d h => …`** changes the **goal list and the context**: one goal per action
that the step `hs` may be. Each goal gains the action's condition `h`, and the next state `n` is replaced by what the
action produces. Placeholders: `(m n : Menu) (P : Menu → Prop)`.

| Before | After, `bake` | After, `order` |
|---|---|---|
| `hs : Turn w sale m n ⊢ P n` | `h : m.cake = false ⊢ P { soups := m.soups, cake := true }` | `d : Dish, h : Dearest w sale m d ⊢ P (serve d m)` |

If one tactic closes all the goals, write `cases hs <;> tac`; the new hypotheses then have names with `✝`, which `grind`
can still use.

**W3: steps that lead back.** If every step from `a` leads to `a`, then a run from `a` ends at `a`. After R11, `rfl` closes
`refl`, and `grind` (R5, with no definition to unfold) closes `tail`: by `ih` the step `hs` starts at `a`, and `hr` does the rest.

| After R11, `tail` |
|---|
| `hr : ∀ (c : α), r a c → c = a, hs : r b✝ c✝, ih : b✝ = a ⊢ c✝ = a` |

---

## Part 3 · `inv_act`

Statement: `Inv s → Inv (act t s)`. One action of any thread keeps the invariant. This is a milestone: a helper that you
may change or delete. Use R4, R13 and R5, joined by `<;>`.

**R13 · `simp only [f]`** changes the **goal**: a function applied to a known constructor becomes that branch of its body.
Placeholders: `(m : Menu) (P : Menu → Prop)`.

| Before | After |
|---|---|
| `⊢ P (serve Dish.cake m)` | `⊢ P { soups := m.soups, cake := false }` |

---

## Part 4 · `inherit_picks_L`

Statement: in every state that is reachable under the policy `inherit`, if `s.h = 2`, then the scheduler picks `t` exactly
when `t` is `L`. The thread that `H` waits for has the CPU, and `M` cannot take it. That `L` holds the mutex when `H` is
blocked is not part of the assumption: it is true in *reachable* states, so prove `Inv s` first (R11, R12).

**R14 · `simp [D, a]`** **closes** a goal about one concrete state: it unfolds the names, reads the fields, and computes.
Here `Tidy m` is a toy invariant, `m.soups ≤ 3 ∧ (m.cake = true → m.soups ≠ 0)`. The example closes this goal:

| Before |
|---|
| `⊢ Tidy { soups := 2, cake := true }` |

**R15 · `h.1 ha`, `h.2.1.2 hq`** change the **context**: they use one clause of `h`. The parts of `A ∧ B ∧ C` are `h.1`,
`h.2.1` and `h.2.2`. On a part `p ↔ q`, `.1` is `p → q` and `.2` is `q → p`. It also works when `h` is stated with a
definition that unfolds to an `∧`. Placeholders: `(A B p q C : Prop)`; the tactics are `have hb := h.1 ha` and
`have hp := h.2.1.2 hq`.

| Before | After both |
|---|---|
| `h : (A → B) ∧ (p ↔ q) ∧ C, ha : A, hq : q ⊢ G` | `hb : B, hp : p ⊢ G` |

**W4: a fact about every reachable menu.** From two bowls and no cake, no run makes more bowls: `m.soups ≤ 2`. Induction on
the run (R11); `simp` closes `refl` (R14). In the `tail` case, R12 gives:

| `bake` | `order` |
|---|---|
| `ih : b✝.soups ≤ 2, h : b✝.cake = false ⊢ { soups := b✝.soups, cake := true }.soups ≤ 2` | `ih : b✝.soups ≤ 2, d : Dish, h : Dearest w sale b✝ d ⊢ (serve d b✝).soups ≤ 2` |

`grind` closes the first, `grind [serve, cases Dish]` the second (R6). In the exercise, put such a proof into
`have hi : Inv s := by …`, *before* any `intro`.

---

## Traps

- When `H` is picked in `blocked_reachable`, `grind` fails while the policy is a variable `pol`, because `prio` is a `match`
  on it. Use `cases pol` first.
- `grind [Picks, Runnable, prio]` without `cases Th` fails on a `Picks` goal: it is stuck at "some thread `w`".
- A wrong action or a wrong `(b := …)` in R2 fails with "Application type mismatch: The argument `Step.arriveH ?m` has
  type `Step ?m ?m ?m { l := St.l ?m, m := St.m ?m, h := 1, … }` but is expected to have type `Step p pol { … } { … }`".
  Compute the state after the action again.
- In `base_stuck`, `grind` right after `rintro ⟨hr, hmax⟩` and `cases t` fails, also with `cases Th`: nothing
  tells it which thread to put into `hmax`. Do R10 first.
- In `inherit_picks_L`, `intro hh` before the induction makes the induction hypothesis `b✝.h = 2 → Inv b✝`. That is too
  weak, since `H` was usually not blocked one step earlier.
- "Stuck" here does not mean that no step is possible, as in a deadlock. `M` makes a step every time; the step just
  changes nothing.
- If `M` could run from the start, `L` would never be picked, would never take the mutex, and `H` would never be
  blocked. That is why `M` has to arrive.
- Without `hMH : p .M < p .H`, `inherit_picks_L` would be false: inheriting a low priority does not help `L`.
  `p .L < p .M` is not assumed there, because it is not needed: the priority that `L` inherits is enough.
- `inherit_picks_L` does not say that `H` gets the mutex in the end, nor how long it waits. It says who runs now.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `∃ t, run ∧ equations` | `refine ⟨{ … }, ?_, rfl, rfl⟩` | R1 |
| an arrival as the next step | `refine .head (b := { … }) (.arriveM rfl) ?_` | R2, R3 |
| an action of thread `t` as the next step | `refine .head (b := { … }) (.run t ?_) ?_` | R2, R3 |
| one goal per thread, per policy | `cases t`, `cases pol` | R4 |
| compare priorities, or find a contradiction | `grind [Runnable, prio]` | R5 |
| prove a `Picks` goal | `grind [Picks, Runnable, prio, cases Th]` | R6 |
| the run has arrived | `exact .refl` | R7 |
| prove `A ↔ B` | `constructor` | R8 |
| open `Picks` in an assumption | `rintro ⟨hr, hmax⟩` | R9 |
| compare with one thread `a` | `have ha := hmax a h` | R10 |
| a fact about every run | `induction h with \| refl => … \| tail _ hs ih => …` | R11 |
| which step was it? | `cases hs with \| arriveM h => … \| arriveH h => … \| run t h => …` | R12 |
| replace `act` by its actions | `simp only [act]` | R13 |
| check the initial state | `simp [Inv, init]` | R14 |
| use one clause of `Inv` | `hi.1 hh`, `hi.2.1.2 hl` | R15 |
