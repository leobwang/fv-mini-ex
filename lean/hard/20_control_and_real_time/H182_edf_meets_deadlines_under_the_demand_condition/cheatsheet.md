# H182 · EDF meets every deadline under the processor-demand condition: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). E165 introduces schedules `ℕ → Option ι`; M311 shows that periodic
tasks pass the demand test. **New here:** sums over the elements of a finite type that satisfy a condition, a
scheduling policy written as a predicate, and the invariant argument for EDF:

- *Job `j`* is released at `r j`, needs `c j` slots and is due at `d j`. `J` is any finite type of jobs.
- *Earliest deadline first* (`IsEDF`) is a condition on a schedule, not a program: it does not say how ties are
  broken, so the theorem covers every way to break them.
- *Demand of `[a, b)`*: the work of the jobs that are released at or after `a` and due by `b`. All of it must be done
  inside `[a, b)`, which has `b - a` slots. `DemandOK` says that it fits, for every interval.
- An *invariant* is a statement about time `t` that holds at time 0 and that every slot keeps true. Finding it is the
  main step of this exercise.
- A job with `d j ≤ r j` needs no special care: `DemandOK` with `a = b = r j` forces `c j = 0`.

The model is a single processor. A job can be interrupted at every slot boundary, and switching jobs is free.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change or matter.
- `G (…)` is "the rest of your goal". The step changes only the part inside `G (…)`, wherever it sits in a larger
  goal.
- `Q : Prop` is a goal that the step leaves alone.
- Placeholders are written as Lean binders. Unless an entry says otherwise, `m n v x y z : ℕ`, `α : Type`,
  `s : Finset α` and `f g : α → ℕ`. `[Fintype α]` means that `α` has finitely many elements, `[DecidableEq α]`
  that equality on `α` can be decided, and `[DecidablePred p]` that `p x` can. The exercise's `J` has what it needs.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `sched t = some j`, `sched t = none` | slot `t` runs job `j`; slot `t` is idle |
| `rem c sched t j` | the work of job `j` that is left at time `t` |
| `∑ j with d j ≤ D, f j` | the sum of `f j` over the jobs `j` with `d j ≤ D` |
| `{k \| d k ≤ D}` | in this exercise a `Finset`, printed for `Finset.univ.filter (fun k => d k ≤ D)` |
| `s.erase j` | the finite set `s` without `j` |
| `x - y` in `ℕ` | truncated subtraction: 0 when `x ≤ y` |
| `if p then x else y` | `x` when `p` holds, otherwise `y` |
| `¬Pending r c sched t j` | job `j` is not released at `t`, or it has no work left |

---

## Part 1 · `rem_le` (milestone 1)

Statement: the work left on a job is never more than its total work, `rem c sched t j ≤ c j`. To start a milestone,
replace `sorry` with your tactics.

The examples use `tank v tap n`, the water in a tank after `n` steps. It starts at `v`, and a step adds 2 when the tap
is open. It is a recursion on time, as `rem` is.

**R1 · `induction n with`** changes the **goal list**: one goal for `0`, one for `n + 1`. The second has the
statement for `n` in its context. Placeholders: `(p : ℕ → Prop)`. Write the cases as `| zero => …` and
`| succ n ih => …`.

| Before | After |
|---|---|
| `⊢ p n` | `⊢ p 0`, `ih : p n ⊢ p (n + 1)` |

**R2 · `rw [tank]`** changes the **goal**: it unfolds one step of a recursive definition. The time must be a literal
`0` or have the form `… + 1`. If the goal is then `x = x` or `x ≤ x`, `rw` closes it.

| Before | After |
|---|---|
| `⊢ G (tank v tap (n + 1))` | `⊢ G (tank v tap n + if tap n = true then 2 else 0)` |

**R3 · `omega`** **closes** a goal that follows from the hypotheses by linear arithmetic in `ℕ` and `ℤ`. It knows
truncated subtraction. A term it does not understand, such as `rem c sched t j`, a sum or a whole `if` over `ℕ`,
counts as one unknown, so the same term must be written the same way everywhere. In the row below that is enough: `x` minus any
number is at most `x`. When the value of the `if` matters, use `split_ifs` (R14) first.

| Before | After |
|---|---|
| `h : x ≤ y ⊢ (x - if b = true then 1 else 0) ≤ y` | no goals |

---

## Part 2 · `work_drops` (milestone 2)

Statement: if slot `t` runs a job `j` that has work left and is due by `D`, then
`work d c sched (t + 1) D + 1 = work d c sched t D`.

**R4 · `unfold cost at h ⊢`** changes the **goal and the context**: a name is replaced by its body, in the places you
list. `unfold cost` alone works on the goal. Placeholders: `def cost (x y : ℕ) : ℕ := 3 * x + y`.

| Before | After |
|---|---|
| `h : cost x y = 5 ⊢ G (cost x y)` | `h : 3 * x + y = 5 ⊢ G (3 * x + y)` |

**R5 · `rw [Finset.mem_filter_univ]`** changes the **goal**: `x` is in the filtered set when it satisfies the
condition. Placeholders: `[Fintype α] (p : α → Prop) [DecidablePred p] (x : α)`.

| Before | After |
|---|---|
| `⊢ x ∈ {y \| p y}` | `⊢ p x` |

**R6 · `rw [← Finset.add_sum_erase s f hx]`** changes the **goal**: the term of `x` is taken out of the sum.
Placeholders: `[DecidableEq α] (hx : x ∈ s)`. In the result, Lean calls the variable of the sum `x` too: in
`∑ x ∈ s.erase x, f x` only the `x` after `erase` is yours. With `_ _` for `s f`, `rw` takes the first sum over `s` that it finds.
A second `rw` with the same term takes the next one.

| Before | After |
|---|---|
| `⊢ G (∑ y ∈ s, f y)` | `⊢ G (f x + ∑ x ∈ s.erase x, f x)` |

**R7 · `apply Finset.sum_congr rfl`, then `intro x hx`** change the **goal and the context**: two sums over the same
set are equal when their terms are.

| Before | After `apply` | After `intro` |
|---|---|---|
| `⊢ ∑ x ∈ s, f x = ∑ x ∈ s, g x` | `⊢ ∀ x ∈ s, f x = g x` | `hx : x ∈ s ⊢ f x = g x` |

**R8 · `Finset.ne_of_mem_erase h`** is a fact, so with `have` it changes the **context**. Placeholders:
`[DecidableEq α] (x y : α) (h : x ∈ s.erase y)`.

| Before | After |
|---|---|
| `h : x ∈ s.erase y ⊢ Q` | `h' : x ≠ y ⊢ Q` |

**R9 · `Option.some.inj h`** is a fact, so with `have` it changes the **context**: equal options have equal contents.
Placeholders: `(x y : α)`. To prove `f ≠ some k`, start with `intro h`; the goal becomes `False`. For `h : x = y` the
other direction is `h.symm : y = x`.

| Before | After |
|---|---|
| `h : some x = some y ⊢ Q` | `h' : x = y ⊢ Q` |

**R10 · `rw [if_pos h]`, `rw [if_neg h]`** change the **goal**: an `if` becomes one of its branches. Placeholders:
`(p : Prop) [Decidable p]`. For `if_neg` you need `h : ¬p`; `h : u ≠ w` is the same as `h : ¬u = w`.

| Before | After |
|---|---|
| `h : p ⊢ G (if p then x else y)` | `⊢ G x` |
| `h : ¬p ⊢ G (if p then x else y)` | `⊢ G y` |

**W1: one term of a sum changes.** `after x` is the number of coins in jar `x` when 5 coins were put into jar `z`.
Take the term of `z` out of both sums (R6 twice), show that the others agree (R7, R8, R10), and compute the term of
`z` (R10):

```lean-goal
⊢ ∑ x ∈ s, after x = ∑ x ∈ s, before x + 5
⊢ after z + ∑ x ∈ s.erase z, after x = before z + ∑ x ∈ s.erase z, before x + 5
⊢ before z + 5 + ∑ x ∈ s.erase z, before x = before z + ∑ x ∈ s.erase z, before x + 5
```

`omega` closes the last one: the remaining sum is one unknown.

---

## Part 3 · `work_fresh` (milestone 3)

Statement: if the demand condition holds, `t + 1 ≤ D`, and every job that is pending at `t` is due after `D`, then
`work d c sched (t + 1) D ≤ D - (t + 1)`.

**R11 · `refine le_trans ?_ h`** changes the **goal**: it is enough to be below something that is itself below the
bound. Placeholders: `(h : y ≤ z)`. Here `h` can be a `∀` hypothesis applied to values, as in R19.

| Before | After |
|---|---|
| `h : y ≤ z ⊢ x ≤ z` | `⊢ x ≤ y` |

**R12 · `rw [Finset.sum_filter]`** changes the **goal**: the condition moves from the set into the terms. Each `rw`
changes one sum. Placeholders: `[Fintype α] (p : α → Prop) [DecidablePred p]`.

| Before | After |
|---|---|
| `⊢ G (∑ x with p x, f x)` | `⊢ G (∑ a, if p a then f a else 0)` |

**R13 · `apply Finset.sum_le_sum`, then `intro x hx`** change the **goal and the context**: to compare two sums over
the same set, compare their terms. Write `intro x _` when you do not need `hx`.

| Before | After `apply` | After `intro` |
|---|---|---|
| `⊢ ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x` | `⊢ ∀ i ∈ s, f i ≤ g i` | `hx : x ∈ s ⊢ f x ≤ g x` |

**R14 · `split_ifs with h`** changes the **goal list**: one goal for each branch, with the condition or its negation in
the context. Without `with`, the new hypotheses have no usable names, but `omega` still sees them. Placeholders:
`(p : Prop) [Decidable p]`.

| Before | After |
|---|---|
| `⊢ G (if p then x else y)` | `h : p ⊢ G x`, `h : ¬p ⊢ G y` |

**W2: sums over two different sets.** The goods that cost at most 9 in the sale are compared with the goods on a list
`p`. R12 puts both sums over all goods, and R13 leaves one good `x`:

```lean-goal
⊢ ∑ x with sale x ≤ 9, sale x ≤ ∑ x with p x, list x
⊢ (∑ a, if sale a ≤ 9 then sale a else 0) ≤ ∑ a, if p a then list a else 0
⊢ (if sale x ≤ 9 then sale x else 0) ≤ if p x then list x else 0
```

The case that needs a thought is "in the left set, not in the right one": then `sale x` must be 0.

---

## Part 4 · `Inv` (milestone 4)

This is a definition, so there is no goal to prove. Replace `sorry` with a formula of type `Prop`. Test it on paper
before you use it:

1. At time 0 it must follow from `DemandOK` with `a = 0`.
2. At time `d j` it must force the work of `j` to be 0.
3. One slot of EDF must keep it. Try the slot that runs a job due after the deadline you look at.

If `inv_step` or the theorem gets stuck on a goal that is false, change `Inv` and start again.

---

## Part 5 · `inv_step` (milestone 5)

Statement: if the schedule is EDF, the demand condition holds, and `Inv` holds at `t`, then `Inv` holds at `t + 1`.

**R15 · `obtain ⟨h1, h2⟩ := h n`** changes the **context**: a `∀` hypothesis is used at one value, and its `∧` is
split. It sees through a definition such as `IsEDF`, so no `unfold` is needed. Placeholders: `(p q : ℕ → Prop)`.

| Before | After |
|---|---|
| `h : ∀ (n : ℕ), p n ∧ q n ⊢ Q` | `h1 : p n, h2 : q n ⊢ Q` |

**R16 · `rcases e : f n with _ | x`** changes the **goal list**: an option is `none` or `some x`. The name `e` keeps
the equation; without it you lose the link to `f n`. Placeholders: `(f : ℕ → Option α)`.

| Before | After |
|---|---|
| `⊢ Q` | `e : f n = none ⊢ Q`, `e : f n = some x ⊢ Q` |

**R17 · `exact absurd h hn`** **closes** any goal from two facts that contradict each other. As a term, `absurd h hn`
also proves the body of a `fun`. Placeholders: `(p : Prop)`.

| Before | After |
|---|---|
| `h : p, hn : ¬p ⊢ Q` | no goals |

**R18 · `by_cases h : x ≤ y`** changes the **goal list**: the goal twice, once with `h` and once with its negation.
`not_le.mp h` turns `h : ¬x ≤ y` into `y < x`; `omega` reads both forms.

| Before | After |
|---|---|
| `⊢ Q` | `h : x ≤ y ⊢ Q`, `h : ¬x ≤ y ⊢ Q` |

**R19 · `have h' := h m n hmn`** changes the **context**: a `∀` statement is used at values you choose. Proofs of
simple conditions can be written as terms: `Nat.zero_le n : 0 ≤ n`, `le_rfl : n ≤ n`, `by omega`. Placeholders:
`(f : ℕ → ℕ → ℕ)`. The step is `have h' := h 0 n (Nat.zero_le n)`.

| Before | After |
|---|---|
| `h : ∀ (x y : ℕ), x ≤ y → f x y ≤ 7 ⊢ Q` | `h' : f 0 n ≤ 7 ⊢ Q` |

---

## Part 6 · `edf_meets_deadlines`

Statement: if the schedule is EDF and the demand condition holds, then `rem c sched (d j) j = 0` for every job `j`.
Replace `sorry` with `by` and indented tactics.

**R20 · `simpa [cost] using h`** **closes** the goal when the goal and `h` become the same statement after `simp` with
the listed definitions. `simp` removes conditions such as `0 ≤ x` and turns `z - 0` into `z`.

| Before | After |
|---|---|
| `h : cost x 0 ≤ z - 0 ⊢ 3 * x ≤ z` | no goals |

**R21 · `rw [Finset.sum_eq_zero_iff] at h`** changes the **context**: a sum of natural numbers is 0 only when every
term is 0.

| Before | After |
|---|---|
| `h : ∑ x ∈ s, f x = 0 ⊢ Q` | `h : ∀ i ∈ s, f i = 0 ⊢ Q` |

**R22 · `refine h x ?_`** changes the **goal**: `h` is used at `x`, and its condition is left to prove. Placeholders:
`(x : α)`.

| Before | After |
|---|---|
| `h : ∀ x ∈ s, f x = 0 ⊢ f x = 0` | `⊢ x ∈ s` |

**W3: a fact about one moment, from a stronger fact about every moment.** `tank v tap v ≤ 3 * v` speaks only about
step `v`, so induction does not apply to it directly. Prove a statement for every step `n`, then use it at `n = v`:

| Before | After the `have` |
|---|---|
| `⊢ tank v tap v ≤ 3 * v` | `hinv : ∀ (n : ℕ), tank v tap n ≤ v + 2 * n ⊢ tank v tap v ≤ 3 * v` |

The induction itself is R1, R2, R14 and R3.

---

## Traps

- **An invariant about one job fails.** EDF may leave job `j` waiting for many slots because other jobs are due
  earlier. Only the total work due by a deadline is under control.
- **The interval in milestone 3 starts at `t + 1`.** Starting at `t` gives a bound that is 1 too weak.
- In `ℕ`, `0 - 1 = 0`. Milestone 2 is false for a job without work, and `hpos` rules that out.
- `work … + t ≤ D` is false for every `D < t`. An `Inv` that claims it for all `D` cannot be proved.
- `rw [rem]` rewrites the first `rem` it can unfold, and then every copy of that same term. It fails on `rem c sched t j`
  when `t` is a variable.
- `omega` does not split an `if` over `ℕ`: it cannot even prove `(if b = true then 1 else 0) ≤ 1` there. Use `split_ifs`
  first (R14); then `omega` sees the condition of each branch.
- After `unfold work`, `omega` counts each sum as one unknown. It cannot relate two different sums: do that first
  (R6, R7 or R12, R13).
- `rcases sched t with _ | j` without `hs :` loses the equation, and `hrun` and `hidle` cannot be used any more.
- In the milestones `sorry` stands after `by`, so replace it by tactics. In the theorem there is no `by` yet.
- If you change the statement of a milestone, the text of the spec region must stay as it is.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on time | `induction t with` `\| zero => …` `\| succ t ih => …` | R1 |
| one step of a recursion | `rw [rem]` | R2 |
| linear arithmetic in `ℕ` (an `if` is one unknown) | `omega` | R3 |
| open a definition | `unfold work`, `unfold Pending at h` | R4 |
| `x ∈ {y \| p y}` → `p x` | `rw [Finset.mem_filter_univ]` | R5 |
| take one term out of a sum | `rw [← Finset.add_sum_erase _ _ hx]` | R6 |
| two sums are equal, term by term | `apply Finset.sum_congr rfl` | R7 |
| `x ∈ s.erase y` → `x ≠ y` | `Finset.ne_of_mem_erase h` | R8 |
| `some x = some y` → `x = y` | `Option.some.inj h` | R9 |
| choose a branch of an `if` | `rw [if_pos h]`, `rw [if_neg h]` | R10 |
| go through an upper bound | `refine le_trans ?_ h` | R11 |
| condition of a sum → `if` | `rw [Finset.sum_filter]` | R12 |
| `≤` between sums, term by term | `apply Finset.sum_le_sum` | R13 |
| every branch of every `if` | `split_ifs <;> omega` | R14, R3 |
| use a policy at one slot | `obtain ⟨h1, h2⟩ := h t` | R15 |
| idle or running? | `rcases hs : sched t with _ \| j` | R16 |
| contradiction | `absurd h hn` | R17 |
| due by `D` or later? | `by_cases h : d j ≤ D` | R18 |
| use a `∀` at chosen values | `have h' := h m n hmn` | R19 |
| same statement after simplifying | `simpa [defs] using h` | R20 |
| sum is 0 → terms are 0 | `rw [Finset.sum_eq_zero_iff] at h` | R21, R22 |
