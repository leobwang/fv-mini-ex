# M217 · Consistent cuts form a lattice: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033) and E136 (happens-before through a message), which
introduces the event model and `Relation.TransGen`. The parts you need are repeated here. **New here:**
induction on a chain of steps, pointwise maximum and minimum of functions, and these notions:

- **An event** is a pair `(p, k) : Ev n`, the `k`-th event of process `p`, counted from 0.
- **An execution** `X : Exec n` lists the messages: `X.src f = some e` means that event `f` receives the
  message sent at event `e`. Its time stamps are not needed in this exercise.
- **One step** `Step X e f` is `Step.loc p k`, from `(p, k)` to `(p, k + 1)`, or `Step.msg e f h`, from a
  send `e` to its receive `f`, where `h : X.src f = some e`. **Happens-before** `HB X e f` is a chain of
  one or more steps.
- **A cut** `c : Fin n → ℕ` records the first `c p` events of each process `p`. Event `(p, k)` is inside
  when `k < c p`.
- **A consistent cut** never contains a receive without its send. An inconsistent one shows a message
  that nobody has sent yet, so a system restarted from it would be in a state no run can reach.

## How to read an entry

Each entry is one tactic, or one lemma used with `rw`, `apply` or `exact`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before
and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change or matter.
- `P` is "the rest of your goal" (`P : ℕ → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- The guide's road network plays the role of the execution. `Pos` is a position `(street, block)`,
  `R : Roads` lists ferries (`R.ferry q = some p`: a ferry runs from `p` to `q`), and `Reach R` is a chain of
  moves `Move R`. The constructor `Move.drive` matches your `Step.loc`, and `Move.sail` matches `Step.msg`.
- `Past m p` (position `p` is past block `m`) is a defined property of a position, as `InCut c e` is of an
  event. `Climbs R` (no ferry goes to a lower block number) is a defined `∀` statement, as `Consistent X c` is.
- "no goals" means the tactic closed the goal.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `InCut c e` | event `e` is inside the cut `c`: `e.2 < c e.1` |
| `e.1`, `e.2` | the process of event `e`, and its index on that process |
| `c e.1` | how many events the cut records of the process of `e` |
| `Consistent X c` | whenever a receive is inside `c`, its send is inside `c` |
| `Relation.TransGen r a b` | a chain of **one or more** `r`-steps leads from `a` to `b` |
| `b✝`, `c✝`, `a✝` | names Lean invented; you cannot type them, so write `_` where one is needed |
| `c ⊔ d` | the function `p ↦ max (c p) (d p)`; type `⊔` as `\sup` |
| `c ⊓ d` | the function `p ↦ min (c p) (d p)`; type `⊓` as `\inf` |
| `case mp`, `case mpr` | the two directions of an `↔`: left to right, right to left |

---

## Part 1 · `consistent_iff_hb_closed`

Statement: a cut is consistent iff, together with an event, it contains every event that happens before it.
Consistency speaks about one message; the right side speaks about whole chains.

### Opening statements

**R1 · `constructor`** on `A ↔ B` changes the **goal list**: one goal per direction. Placeholders:
`(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R2 · `intro p q hf`** on a defined name changes the **goal and the context**: `intro` looks inside the
definition, finds `∀ … → …`, and moves the variables and premises into the context. No `unfold` is needed.
On a plain `A → B`, `intro h` moves only the premise. Each direction of an `↔` starts this way, and what you
have not introduced has no name you can use. Placeholders: `(A B : Prop) (R : Roads)`, with `Climbs R := ∀ p q, R.ferry q = some p → p.2 ≤ q.2`.

| Before | After |
|---|---|
| `⊢ A → B` | `h : A ⊢ B` |
| `⊢ Climbs R` | `p q : Pos, hf : R.ferry q = some p ⊢ p.2 ≤ q.2` |

**R3 · `cases h with | drive s b => … | sail _ _ hf => …`** changes the **goal list and the context**: a
step `h` becomes one goal per constructor. For `drive`, the ends `p` and `q` are replaced by `(s, b)` and
`(s, b + 1)` everywhere. For `sail`, they stay, and you get the premise `hf`; write `_` for its two points.
Placeholders: `(R : Roads) (Q : Pos → Pos → Prop) (p q : Pos)`.

| Before | After |
|---|---|
| `h : Move R p q ⊢ Q p q` | `s : Fin 3, b : ℕ ⊢ Q (s, b) (s, b + 1)`, `hf : R.ferry q = some p ⊢ Q p q` |

**R4 · `simp only [D] at h ⊢`** changes the **goal and the context**: it replaces the name `D` by its body
in `h` and in the goal (`⊢`), and computes the parts of a pair: `(s, b + 1).2` becomes `b + 1`.
Placeholders: `(m : ℕ) (s : Fin 3) (b : ℕ)`, with `Past m p := m < p.2`.

| Before | After |
|---|---|
| `h : Past m (s, b) ⊢ Past m (s, b + 1)` | `h : m < b ⊢ m < b + 1` |

**R5 · `omega`** **closes** a linear equation or inequality over `ℕ` or `ℤ` that follows from the context.
Anything it cannot read, such as `u s`, is an unknown number. Placeholders:
`(u : Fin 3 → ℕ) (s : Fin 3) (b : ℕ)`.

| Before | After |
|---|---|
| `h : b + 3 < u s ⊢ b < u s` | no goals |

**R6 · `h p q hf`** uses a hypothesis that is a `∀` statement, or a defined name for one, as a function: give
it the points, then a proof of the premise. `have hpq := h p q hf` changes the **context**;
`exact h p q hf` closes the goal. Write `_` for a point that Lean can read off the later arguments.
Placeholders: `(R : Roads) (G : Prop) (p q : Pos)`.

| Before | After |
|---|---|
| `h : Climbs R, hf : R.ferry q = some p ⊢ G` | `hpq : p.2 ≤ q.2 ⊢ G` |

### Chains of steps

**R7 · `induction h with | single hab => … | tail _ hbc ih => …`** changes the **goal list and the
context**, for a chain `h` from `a` to `b`. Case `single`: the chain is one step `hab`. Case `tail`: a
shorter chain (the `_`) followed by a last step `hbc`, with the induction hypothesis `ih` for the shorter
chain. The start `a` is fixed; the end changes. **A hypothesis about the end changes with it**: here
`hT : T b` is about the new end in each goal, and `ih` asks for the same fact about the end of the shorter
chain before it gives `G`. It also works when `h` is a defined name for the chain, such as `Reach R p q`.
Placeholders: `{α : Type} (r : α → α → Prop) (T : α → Prop) (G : Prop) (a b : α)`.

| Before | After, `single` | After, `tail` |
|---|---|---|
| `h : Relation.TransGen r a b, hT : T b ⊢ G` | `hab : r a b✝, hT : T b✝ ⊢ G` | `hbc : r b✝ c✝, ih : T b✝ → G, hT : T c✝ ⊢ G` |

**R8 · `apply ih`** changes the **goal**: with `ih : A → B`, the goal `B` becomes the premise `A`. If you
have the premise already, `exact ih h` closes the goal. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `ih : A → B ⊢ B` | `⊢ A` |

**R9 · `apply Relation.TransGen.single`** changes the **goal**: a chain becomes one step. The lemma is
`Relation.TransGen.single : r a b → Relation.TransGen r a b`, and it applies through the name `Reach` as
well. Then `exact Move.sail p q hf` closes the step: a constructor is a function from its premise. As one
term: `Relation.TransGen.single (Move.sail p q hf)`. Placeholders: `(R : Roads) (p q : Pos)`.

| Before | After |
|---|---|
| `hf : R.ferry q = some p ⊢ Reach R p q` | `hf : R.ferry q = some p ⊢ Move R p q` |

### Worked combination

**W1: from one step to a chain.** If no ferry goes to a lower block number (`hR : Climbs R`), no chain does.
First prove the fact about **one** move, by R3 with R4, R5 and R6. Note the indentation of the block:

```lean
have hmove : ∀ x y, Move R x y → x.2 ≤ y.2 := by
  intro x y hxy
  cases hxy with
  | drive s b =>
    simp only
    omega
  | sail _ _ hf => exact hR x y hf
```

Then R7 on the chain. The goals before the induction, in case `single` and in case `tail`:

```lean-goal
⊢ p.2 ≤ q.2
⊢ p.2 ≤ b✝.2
⊢ p.2 ≤ c✝.2
```

In case `tail`, `ih : p.2 ≤ b✝.2` has no premise, because the context holds no fact about the end `q`. In
the exercise it does (R7), so there `ih` is a function (R8).

---

## Part 2 · `consistent_sup_inf`

Statement: if `c` and `d` are consistent, so are `c ⊔ d` and `c ⊓ d`. There is no chain here. R2, R4 and R6
from Part 1 are used again. `constructor` splits the `∧` (TACTIC_STATES, "Structure").

### Evaluating `⊔` and `⊓`

**R10 · `rw [Pi.sup_apply]`, `rw [Pi.inf_apply]`** change the **goal**: `⊔` of two functions, applied to an
argument, is the maximum of the two values; `⊓` is the minimum. Add `at h ⊢` to rewrite `h` and the goal.
Placeholders: `{ι : Type} (u v : ι → ℕ) (i : ι)`.

| Rewrite | Before | After |
|---|---|---|
| `rw [Pi.sup_apply]` | `⊢ P ((u ⊔ v) i)` | `⊢ P (max (u i) (v i))` |
| `rw [Pi.inf_apply]` | `⊢ P ((u ⊓ v) i)` | `⊢ P (min (u i) (v i))` |

**R11 · `rw [lt_max_iff]`** changes the **goal**: below a maximum means below one of the two. Placeholders:
`(a b c : ℕ)`.

| Before | After |
|---|---|
| `⊢ a < max b c` | `⊢ a < b ∨ a < c` |

**R12 · `rw [lt_min_iff]`** changes the **goal**: below a minimum means below both. Placeholders:
`(a b c : ℕ)`.

| Before | After |
|---|---|
| `⊢ a < min b c` | `⊢ a < b ∧ a < c` |

### Working with `∨` and `∧`

**R13 · `rcases h with h | h`** changes the **goal list and the context**: a hypothesis `A ∨ B` gives one
goal with `h : A` and one with `h : B`. Placeholders: `(A B G : Prop)`.

| Before | After |
|---|---|
| `h : A ∨ B ⊢ G` | `h : A ⊢ G`, `h : B ⊢ G` |

**R14 · `left`, `right`** change the **goal**: you choose which side of an `∨` to prove. Placeholders:
`(A B : Prop)`.

| Before | After `left` | After `right` |
|---|---|---|
| `⊢ A ∨ B` | `⊢ A` | `⊢ B` |

**R15 · `exact ⟨ha, hb⟩`, `h.1`, `h.2`** **closes** a goal `A ∧ B` from proofs of its two parts. In the other
direction, `h.1` and `h.2` are the two parts of a hypothesis `h : A ∧ B`. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ⊢ B ∧ A` | no goals |

### Worked combination

**W2: a maximum in a hypothesis and in the goal.** On a street `s`, if the price `u` is above 5 then
`u'` is above 2, and the same for `v` and `v'`. Then the same holds for the pointwise maxima. The goals at the start and
after `rw [Pi.sup_apply, lt_max_iff] at h ⊢` (R10, R11); then R13, R14 and R6 finish:

```lean-goal
⊢ 2 < (u' ⊔ v') s
⊢ 2 < u' s ∨ 2 < v' s
```

---

## Traps

- **`exact ih hf` fails** with "Application type mismatch: The argument hf has type InCut c c✝ but is
  expected to have type InCut c b✝". `hf` is about the end of the whole chain, and `ih` wants the end of the
  shorter one. The last step takes you from one to the other.
- **`unfold InCut` instead of `simp only [InCut]`** leaves `(p, k + 1).2 < c (p, k + 1).1`. `omega` then sees
  `c (p, k + 1).1` and `c (p, k).1` as two different unknowns and reports "a possible counterexample".
- **`omega` with `InCut` still folded** says "No usable constraints found. You may need to unfold
  definitions …". Use R4 first.
- **`| msg h => …`** is accepted, but `h` then names nothing you can use: the two events come first, and
  using `h` gives "Unknown identifier `h`". Write `| msg _ _ h`.
- **`Step.msg hsrc`** fails with "Application type mismatch": the first two arguments are the events. Write
  `Step.msg e f hsrc`.
- **`apply hstep` on a goal `InCut c e`** in case `tail` leaves three goals, one of them
  `Step X e ?mp.tail.f`. The chain may have several steps, so no single step has to lead from `e` to a
  known event of the cut. Use `ih` first (R8).
- **`rw [Pi.sup_apply]` before opening `InCut`** fails with "Did not find an occurrence of the pattern
  (?f ⊔ ?g) ?i": the applied function is hidden in the definition. The same kind of error for `lt_max_iff`
  means that `Pi.sup_apply` has not run yet.
- **`rw [Pi.sup_apply, lt_max_iff]` without `at hf ⊢`** changes only the goal. `rcases hf with h | h` then
  takes the `<` apart and fails with "Dependent elimination failed".
- **`left` before `rcases`** chooses a cut before you know which one has the receive. Do R13 first.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| split an `↔` | `constructor` | R1 |
| name the premise of `A → B` / open a defined `∀` statement in the goal | `intro h` / `intro x y h` | R2 |
| prove a fact about every step first | `have h : ∀ x y, … := by …` | W1 |
| which kind of step is it | `cases h with \| … => …`, with `_` for the two points of a message | R3 |
| open a property of a pair and compute `.1`, `.2` | `simp only [D]` for the goal, `simp only [D] at h` for `h` | R4 |
| linear arithmetic over `ℕ` | `omega` | R5 |
| use a `∀` hypothesis | `h x y hxy` | R6 |
| induct on a chain | `induction h with \| single hab => … \| tail _ hbc ih => …` | R7 |
| an induction hypothesis with a premise | `apply ih`, or `exact ih h` | R8 |
| a chain that is one step | `Relation.TransGen.single h` | R9 |
| `(u ⊔ v) i → max …` / `(u ⊓ v) i → min …` | `rw [Pi.sup_apply]` / `rw [Pi.inf_apply]` | R10 |
| `a < max b c → a < b ∨ a < c` | `rw [lt_max_iff]` | R11 |
| `a < min b c → a < b ∧ a < c` | `rw [lt_min_iff]` | R12 |
| use an `∨` / prove an `∨` | `rcases h with h \| h` / `left`, `right` | R13, R14 |
| prove an `∧` / use an `∧` | `exact ⟨ha, hb⟩` / `h.1`, `h.2` | R15 |
| see the state | infoview | |
