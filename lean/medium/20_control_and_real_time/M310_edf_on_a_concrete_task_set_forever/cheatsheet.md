# M310 · EDF on a full-utilization task set, forever, via the hyperperiod: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): recursive functions, `Option`, `if`, `∃`, induction on `ℕ`.
**New here:** a scheduler as a state machine that Lean can run; *periodicity*, the argument that turns a check of
one hyperperiod into a theorem about all time; rewriting inside a `fun`; strong induction.

What is assumed about the processor, and not proved: work comes in whole slots, switching tasks is free, and all
three first jobs arrive together at time 0. The result is about this one task set. That EDF works for *every* task
set with utilization at most 1 is a separate, harder theorem.

**The deadlines are needed.** A *fixed-priority* processor ranks the tasks once and always runs the highest-ranked one
with work left. On this task set each of the six possible rankings misses a deadline in the first 12 slots. With the
shortest period first (0, 1, 2), task 2 gets no slot before time 6, when its first job is due. EDF gives it slot 4:
its deadline 6 is then earlier than the deadline 8 of task 1.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp only`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ X` is a proof state: hypotheses `Γ`, goal `X`. A cell shows only the hypotheses that change.
- `G` is "the rest of your goal" (`G : ℕ → Prop`, or `G : Prop → Prop` when the changing part is a statement). The
  step changes only the part inside `G (…)`, wherever it sits in a larger goal.
- `A B` are statements that the step does not look into. `Q` is any property of a number or of an index.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin 3 → ℕ` | one number for each task 0, 1, 2 |
| `![3, 4, 6]` | the function with values 3, 4, 6 at the indices 0, 1, 2 |
| `(fun i => i) ⟨0, ⋯⟩` | the index `0`, printed this way after `fin_cases` |
| `t / T i`, `(t + 1) % T i` | quotient (rounded down) and remainder in `ℕ` |
| `dl t i` | the time at which the job that task `i` has in slot `t` is due |
| `pick r t` | the task that EDF runs in slot `t` when `r` is the work left: `some i`, or `none` (idle) |
| `List.foldl f none (List.finRange 3)` | start with `none`, then update with `f` for the tasks 0, 1, 2 in turn |
| `stateAt t` | the work left at the start of slot `t`, for all tasks. `stateAt t i` is the number for task `i` |
| `¬miss (stateAt t) t` | no deadline is missed at the end of slot `t` |
| `∀ m < t, …` | for every `m` with `m < t` |

---

## Part 1 · `schedule_repeats`

Statement: `stateAt (t + 12) = stateAt t`, for every `t`. Twelve slots later, every task has the same work left.

The run follows `stateAt (t + 1) = step (stateAt t) t`. The clock `t` appears in it as an argument of `step`, so an
equal state alone is not enough: you also need `step r (t + 12) = step r t`. That comes from smaller shift facts, one
for each definition that mentions the clock.

### One goal per index, then numbers

**R1 · `fin_cases i`** changes the **goal list and the context**: `i` leaves the context, and there is one goal for
each value 0, 1, 2. Placeholders: `(Q : Fin 3 → Prop) (i : Fin 3)`.

| Before | After |
|---|---|
| `i : Fin 3 ⊢ Q i` | `⊢ Q ((fun i => i) ⟨0, ⋯⟩)`, `⊢ Q ((fun i => i) ⟨1, ⋯⟩)`, `⊢ Q ((fun i => i) ⟨2, ⋯⟩)` |

**R2 · `simp [K]`** changes the **goal**: an entry of the vector `K` becomes its number. Placeholders: `(n : ℕ)`,
and `K` defined by `def K : Fin 3 → ℕ := ![4, 5, 10]`. If a definition hides the entry, put its name in the same
list: `simp [rounds, K]`, for `rounds` defined by `def rounds (n : ℕ) (i : Fin 3) : ℕ := n / K i + 1`.

| Tactic | Before | After |
|---|---|---|
| `simp [K]` | `⊢ G (n / K 1)` | `⊢ G (n / 5)` |
| `simp [rounds, K]` | `⊢ G (rounds n 1)` | `⊢ G (n / 5 + 1)` |

**R3 · `omega`** **closes** a goal that follows from linear equations and inequalities over `ℕ`. It also knows `/` and
`%`, but only when the divisor is a literal number such as 4. Placeholders: `(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ (n + 20) / 4 = n / 4 + 5` | no goal is left |
| `⊢ (n + 20 + 3) % 5 = (n + 3) % 5` | no goal is left |

### Rewriting inside a definition

**R4 · `simp only [D]`, `simp only [e]`** change the **goal**. With a defined name `D`, its body appears. With a fact
`e : ∀ i, f i = g i`, every `f x` becomes `g x`, also where `x` belongs to a sum or a `fun`. `rw [e]` fails there. You
can write both in one list: `simp only [D, e]`. If the two sides become the same, the goal is closed. It works on
an `↔` goal too. Placeholders: `(f g : ℕ → ℕ)`, and `total` defined by
`def total (f : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range 5, 2 * f i`.

| Before | After `simp only [total]` | After `simp only [e]` |
|---|---|---|
| `⊢ G (total f)` | `⊢ G (∑ i ∈ Finset.range 5, 2 * f i)` | `⊢ G (∑ x ∈ Finset.range 5, 2 * g x)` |

**R5 · `simp only [add_lt_add_iff_right]`** changes the **goal**. The lemma is `a + c < b + c ↔ a < b`.
Placeholders: `(a b c : ℕ)`.

| Before | After |
|---|---|
| `⊢ G (a + c < b + c)` | `⊢ G (a < b)` |

**R6 · `funext i`** changes the **goal and the context**: two functions are equal when they agree at every `i`.
Placeholders: `(f g : Fin 3 → ℕ)`.

| Before | After |
|---|---|
| `⊢ f = g` | `i : Fin 3 ⊢ f i = g i` |

### Induction along a run

**R7 · `induction n with | zero => … | succ n ih => …`** changes the **goal list and the context**: one goal for `0`,
and one for `n + 1` with the induction hypothesis `ih`. Placeholders: `(Q : ℕ → Prop) (n : ℕ)`.

| Before | After: `zero` | After: `succ` |
|---|---|---|
| `⊢ Q n` | `⊢ Q 0` | `ih : Q n ⊢ Q (n + 1)` |

**R8 · `rw [Nat.add_right_comm]`** changes the **goal**. The lemma is `n + m + k = n + k + m`. Use it to move the
`+ 1` to the end, where the equation of a recursive function expects it. Placeholders: `(n : ℕ) (Q : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ Q (n + 1 + 4)` | `⊢ Q (n + 4 + 1)` |

**R9 · `rw [f]`** for a recursive function `f` changes the **goal**: `f (k + 1)` becomes the right side of the
equation for `k + 1`, one step only. Placeholders: `(n : ℕ)`. Here `tank n` is the water in a tank after `n` hours:
`tank 0 = 9` and `tank (n + 1) = pour (tank n) n`, where `pour v n = if (n + 1) % 4 = 0 then 9 else v - 2`. The tank
loses 2 litres an hour and is filled up to 9 at the end of every fourth hour.

| Before | After |
|---|---|
| `⊢ G (tank (n + 1))` | `⊢ G (pour (tank n) n)` |

**R10 · `decide`** **closes** a statement without free variables that Lean can compute. That includes `∀ n < 4, …`,
which is four checks. For a predicate that you define yourself, Lean needs an instance that says how to compute
it; the exercise gives you that one (`missDecidable`).

| Before | After |
|---|---|
| `⊢ tank 4 = tank 0` | no goal is left |
| `⊢ ∀ n < 4, 3 ≤ tank n` | no goal is left |

### Worked combinations (on objects that are not the exercise's)

**W1: a shift lemma for a vector of numbers.** 20 is a multiple of 4, 5 and 10, so 20 steps more do not change a
remainder: `(n + 20 + 3) % K i = (n + 3) % K i`. `omega` cannot start, because `K i` is not a literal. R1 and R2 make
it one, and then R3 closes each of these goals:

```lean-goal
⊢ (n + 20 + 3) % 4 = (n + 3) % 4
⊢ (n + 20 + 3) % 5 = (n + 3) % 5
⊢ (n + 20 + 3) % 10 = (n + 3) % 10
```

**W2: a choice that only compares does not see a common shift.** `cheapest d` goes through the shops 0, 1, 2 with a
fold and keeps the cheapest one on day `d`. All prices are 7 higher a week later:
`price_shift : price (d + 7) i = price d i + 7`. The cheapest shop is the same (R4, R5):

| Step | State |
|---|---|
| start | `⊢ cheapest (d + 7) = cheapest d` |
| after `simp only [cheapest]`, then `simp only [price_shift]` | `⊢ List.foldl (fun b i => if price d i + 7 < price d b + 7 then i else b) 0 (List.range 3) = List.foldl (fun b i => if price d i < price d b then i else b) 0 (List.range 3)` |
| after `simp only [add_lt_add_iff_right]` | no goal is left |

**W3: a run whose steps repeat, repeats.** First the step: `pour_shift : pour v (n + 4) = pour v n`. Then
`tank (n + 4) = tank n` by induction. `decide` closes the case `0`. In the case `n + 1`:

| Tactic | State after it |
|---|---|
| start | `ih : tank (n + 4) = tank n ⊢ tank (n + 1 + 4) = tank (n + 1)` |
| `rw [Nat.add_right_comm]` (R8) | `⊢ tank (n + 4 + 1) = tank (n + 1)` |
| `rw [tank]` (R9) | `⊢ pour (tank (n + 4)) (n + 4) = tank (n + 1)` |
| `rw [ih]` (R14) | `⊢ pour (tank n) (n + 4) = tank (n + 1)` |
| `rw [pour_shift]` (R14) | `⊢ pour (tank n) n = tank (n + 1)` |
| `rw [tank]` (R9) | no goal is left: both sides are the same, and `rw` tries `rfl` |

---

## Part 2 · `no_deadline_missed`

Statement: `¬ miss (stateAt t) t`, for every `t`. No task has work left at the end of a slot where its deadline falls.
`decide` can check any fixed number of slots, but not all of them. Part 1 brings every later slot back to the first
twelve.

**R11 · `induction n using Nat.strong_induction_on with | _ n ih => …`** changes the **context**: `ih` holds for every
`m < n`, not only for `n - 1`. There is one goal and no separate case for 0. Placeholders:
`(Q : ℕ → Prop) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ Q n` | `ih : ∀ m < n, Q m ⊢ Q n` |

**R12 · `by_cases hn : n < 4`** changes the **goal list and the context**: the same goal twice, once with `n < 4` and
once with its negation. Placeholders: `(n : ℕ) (A : Prop)`.

| Before | After: `pos` | After: `neg` |
|---|---|---|
| `⊢ A` | `hn : n < 4 ⊢ A` | `hn : ¬n < 4 ⊢ A` |

**R13 · `obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩`** changes the **goal and the context**: it proves that
`n` has the form `m + 4`, then writes `m + 4` for `n` everywhere, in `ih` too. `omega` needs `¬n < 4` in the context,
because `n - 4` stops at 0 in `ℕ`. Placeholders: `(n : ℕ) (Q : ℕ → Prop)`.

| Before | After |
|---|---|
| `n : ℕ, hn : ¬n < 4 ⊢ Q n` | `m : ℕ, hn : ¬m + 4 < 4 ⊢ Q (m + 4)` |

**R14 · `rw [e]`** with a proved `=` or `↔` changes the **goal**: the left side is replaced by the right side, also
inside `¬`. A theorem stated above, proved or not, can be used as `e`. Placeholders:
`(A B : ℕ → Prop) (e : ∀ m, A (m + 4) ↔ B m) (m : ℕ)`.

| Before | After |
|---|---|
| `⊢ ¬A (m + 4)` | `⊢ ¬B m` |

**W4: from one period to all time.** The tank never holds less than 3 litres. `hstart : ∀ m < 4, 3 ≤ tank m` is a
`decide` (R10). Then R11 and R12. When `n < 4`, use `hstart`. Otherwise:

| Tactic | State after it |
|---|---|
| start of the case | `ih : ∀ m < n, 3 ≤ tank m, hn : ¬n < 4 ⊢ 3 ≤ tank n` |
| `obtain ⟨m, rfl⟩ : …` (R13) | `ih : ∀ m_1 < m + 4, 3 ≤ tank m_1 ⊢ 3 ≤ tank (m + 4)` |
| `rw [tank_repeats]` (R14, the theorem of W3) | `⊢ 3 ≤ tank m` |
| `exact ih m (by omega)` | no goal is left |

---

## Traps

- `rw [dl_shift]` inside the opened `pick` fails with "Did not find an occurrence of the pattern", although you can see
  `dl (t + 12) i`. That `i` belongs to the `fun`. Use `simp only` (R4).
- `omega` right after `fin_cases i` fails: it sees `T ((fun i => i) ⟨0, ⋯⟩)`, not a number. `simp` with the name of the
  vector comes first (R2). In `dl_shift`, `simp [T]` is not enough: `dl` hides `T`, and `omega` sees `dl t 0` as an
  unknown number. Put `dl` in the list too.
- `simp only [step, …]` on `step r (t + 12) = step r t` fails with "`simp` made no progress". `step` opens only when it
  has an index, so `funext i` comes first (R6).
- `simp only [stateAt, ih]` opens the run too far: `t + 12 + 1` is thirteen steps, and `simp` opens all of them, so `ih` no
  longer matches anything. `rw [stateAt]` opens one step (R9). Use `ih` right after it: a second `rw [stateAt]` before
  `ih` would open `stateAt (t + 12)`.
- R8 only makes the state easier to read: `rw [stateAt]` also accepts `stateAt (t + 1 + 12)` and shows
  `step (stateAt (t + 12)) (t + 12)`. But `rw [ih]` as the first step fails, because `stateAt (t + 12)` is not there yet.
- `decide` with a free `t` fails with "Expected type must not contain free variables". Prove `∀ t < 12, …` on its own
  (R10), before the induction. Inside it, `decide +revert` also takes `ih` along, and that is not decidable.
- `rfl` does not prove `stateAt 12 = stateAt 0`; `decide` does.
- Ordinary induction is stuck in Part 2: `¬miss (stateAt t) t` says too little about `stateAt (t + 1)`. You need slot
  `t - 12`, and only strong induction offers it (R11).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one goal per task | `fin_cases i` | R1 |
| the number in a vector | `simp [K]` | R2 |
| the same, inside a definition `f` | `simp [f, K]` | R2 |
| `/`, `%`, `+`, `<` with literal divisors | `omega` | R3 |
| a shift fact over all tasks | `fin_cases i <;> simp [f, K] <;> omega` | R1–R3 |
| open a definition and rewrite inside it | `simp only [D, e]` | R4 |
| `a + c < b + c` → `a < b` | `simp only [add_lt_add_iff_right]` | R5 |
| two functions are equal | `funext i` | R6 |
| induction along the run | `induction n with …` | R7 |
| `n + 1 + 4` → `n + 4 + 1` | `rw [Nat.add_right_comm]` | R8 |
| one step of a recursive function | `rw [f]` | R9 |
| a statement about fixed numbers | `decide` | R10 |
| an `ih` for every smaller number | `induction n using Nat.strong_induction_on with \| _ n ih => …` | R11 |
| two cases on `n < 4` | `by_cases hn : n < 4` | R12 |
| write `n` as `m + 4` | `obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩` | R13 |
| rewrite with a proved `=` or `↔` | `rw [e]` | R14 |
| see the state | infoview | |
