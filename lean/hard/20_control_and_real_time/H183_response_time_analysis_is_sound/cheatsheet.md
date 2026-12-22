# H183 · Response-time analysis is sound for fixed-priority scheduling: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): induction on `ℕ`, `∧`, `∃`, `Option`, and `omega` for linear
arithmetic. E165 (service under a schedule) and M312 (the iteration that finds `R`) help but are not needed.
**New here:** a scheduling policy as a predicate on schedules, counting slots with `Finset.filter` and `card`, sums over
a chosen set of tasks, and a proof that counts the same slots in two ways.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ X` is a proof state: hypotheses `Γ`, goal `X`. A cell shows only the hypotheses that change.
- `G` is "the rest of your goal" (`G : ℕ → Prop`, or over sets or statements). The step changes only the part inside
  `G (…)`, wherever it sits in a larger goal.
- `A B : Prop` are statements that the step does not look into. `Q` and `S` in R10 are any properties of a task and a slot.
- `{α : Type}` is any type, such as `Fin n`. A bracket such as `[DecidableEq α]` is a requirement on it: here, that Lean
  can test `a = b`. `[DecidablePred p]` says the same about the test `p`. `Fin n` and all tests in this exercise qualify.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `sched s = some i`, `sched s = none` | task `i` runs in slot `s`; slot `s` is idle |
| `{s ∈ Finset.range t \| sched s = some i}.card` | the number of slots `s < t` that went to `i`: the body of `service sched i t` |
| `ceilDiv t (T j)` | `⌈t / T j⌉`: how many jobs of `j` are released in the slots `[0, t)` |
| `ceilDiv t (T j) * C j` | the work of these jobs |
| `s / T i + 1` | how many jobs of `i` are released in the slots `0, …, s` (slot `s` included) |
| `¬pending C T sched j s` | at slot `s`, everything released by `j` so far is done |
| `∑ j with j < k, f j` | how Lean prints `∑ j ∈ Finset.univ.filter (· < k), f j`: the sum over the tasks above `k` |
| `{x \| x < k}` | the set `Finset.univ.filter (· < k)` of tasks above `k` |
| `insert k S` | the set `S` with `k` added |
| `if A then 1 else 0` | 1 if `A` holds, else 0 |
| `∃ i ≤ k, …`, `∃ i ∈ S, …` | some `i` with `i ≤ k` (or `i ∈ S`) and `…` |
| `case pos`, `case neg` | the two goals of `split_ifs`: the condition holds, or it does not |

An example: three tasks with `C = 1, 2, 2` and `T = 4, 6, 12`. For `k = 2`, `R = 6` passes the test:
`2 + ⌈6/4⌉ * 1 + ⌈6/6⌉ * 2 = 6`. The schedule starts `0, 1, 1, 2, 0, 2`, and task 2 is done exactly at time 6.

The model: slot `s` is the time `[s, s + 1)`. All tasks release their first job together, at slot 0, and only the first
job of task `k` is covered. That this is the worst case (the *critical instant*) is a known theorem; it is assumed here,
not proved.

---

## Part 1 · `service_succ` (milestone 1)

Statement: `service sched i (t + 1)` is `service sched i t`, plus 1 if `i` runs in slot `t`.

**R1 · `unfold D`** changes the **goal**: the defined name `D` and its arguments become its body. `unfold D at h` works in
the hypothesis `h`. Placeholders: `(n : ℕ)`, and `threesBelow n`, the number of multiples of 3 below `n`.

| Before | After |
|---|---|
| `⊢ G (threesBelow n)` | `⊢ G {s ∈ Finset.range n \| s % 3 = 0}.card` |

**R2 · `rw [Finset.range_add_one]`** changes the **goal**: `range (n + 1) = {0, …, n}` is `range n` with `n` added.
Placeholders: `(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ G (Finset.range (n + 1))` | `⊢ G (insert n (Finset.range n))` |

**R3 · `rw [Finset.filter_insert]`** changes the **goal**: whether the new element `a` stays depends on the test `p`.
Placeholders: `(a : ℕ) (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p]`.

| Before | After |
|---|---|
| `⊢ G (Finset.filter p (insert a s))` | `⊢ G (if p a then insert a (Finset.filter p s) else Finset.filter p s)` |

**R4 · `split_ifs with h`** changes the **goal list and the context**: one goal where the condition holds and one where it
does not. If the same condition stands in several `if`s, all of them are decided. Placeholders: `(A : Prop) (x y : ℕ)`.

| Before | After: `pos` | After: `neg` |
|---|---|---|
| `⊢ G (if A then x else y)` | `h : A ⊢ G x` | `h : ¬A ⊢ G y` |

**R5 · `rw [Finset.card_insert_of_notMem]`** changes the **goal list**: adding a new element adds 1 to the size, and you
must show that the element is new. Placeholders: `(a : ℕ) (s : Finset ℕ)`.

| Before | After |
|---|---|
| `⊢ G (insert a s).card` | `⊢ G (s.card + 1)`, `⊢ a ∉ s` |

If the first of the two goals is `X = X`, `rw` closes it at once and only `a ∉ s` is left.

**R6 · `simp`** **closes** small facts about membership, and `1 ≤ … + 1`. If a hypothesis is needed, pass it: `simp [h]`.
Placeholders: `(n : ℕ) (p : ℕ → Prop)`, `(a b : Fin n)`, `(x y : ℕ)`.

| Before | After |
|---|---|
| `⊢ n ∉ Finset.filter p (Finset.range n)` | no goals |
| `h : a < b ⊢ a ∈ insert b {x \| x < b}` | no goals, with `simp [h]` |
| `⊢ 1 ≤ x / y + 1` | no goals |

**W1: a count, one step further.** `threesBelow (n + 1)` against `threesBelow n`: R1 → R2 → R3 → R4 → R5 → R6. The state
after R3 has the same `if` on both sides, so R4 decides both:

```lean-goal
⊢ (if n % 3 = 0 then insert n ({s ∈ Finset.range n | s % 3 = 0}) else {s ∈ Finset.range n | s % 3 = 0}).card = if n % 3 = 0 then {s ∈ Finset.range n | s % 3 = 0}.card + 1 else {s ∈ Finset.range n | s % 3 = 0}.card
⊢ (insert n ({s ∈ Finset.range n | s % 3 = 0})).card = {s ∈ Finset.range n | s % 3 = 0}.card + 1
```

---

## Part 2 · `service_le_released` (milestone 2)

Statement: `service sched j t ≤ ceilDiv t (T j) * C j`. No task is served more than it has released. This bounds how much
each higher-priority task can disturb task `k`.

**R7 · `induction t with | zero => … | succ t ih => …`** changes the **goal list and the context**: one goal for `0`, one
for `t + 1` with the induction hypothesis `ih` for `t`. The guide writes `=> ?_` to show both goals; in a proof, put the
tactics after each `=>`. Placeholders: `(Q : ℕ → Prop) (t : ℕ)`.

| Before | After: `zero` | After: `succ` |
|---|---|---|
| `⊢ Q t` | `⊢ Q 0` | `ih : Q t ⊢ Q (t + 1)` |

If a hypothesis `h` speaks about `t`, the induction carries it along, and `ih` becomes conditional: it asks for `h` at `t`,
while the context has `h` at `t + 1`. Meet the condition with a function: `have h1 := ih (fun s hs => h s (by omega))`,
where `hs : s < t` and `omega` proves `s < t + 1`. Placeholders: `(Q p : ℕ → Prop) (t : ℕ)`.

| Before | After: `succ` | After `have h1` |
|---|---|---|
| `h : ∀ s < t, p s ⊢ Q t` | `ih : (∀ s < t, p s) → Q t, h : ∀ s < t + 1, p s ⊢ Q (t + 1)` | `h1 : Q t ⊢ Q (t + 1)` |

**R8 · `rw [show a = b by omega]`** changes the **goal**: it replaces `a` by `b` and proves `a = b` on the spot. Use it
to bring an expression into the shape that the next lemma needs. Placeholders: `(x y : ℕ)`.

| Before | After `rw [show x + 2 + y - 2 = x + y by omega]` |
|---|---|
| `⊢ G ((x + 2 + y - 2) / y)` | `⊢ G ((x + y) / y)` |

**R9 · `rw [Nat.add_div_right x hy]`** changes the **goal**. The lemma is `0 < y → (x + y) / y = x / y + 1`.
Placeholders: `(x y : ℕ) (hy : 0 < y)`. As a term, `Nat.add_div_right x hy` is a proof of that equation.

| Before | After |
|---|---|
| `⊢ G ((x + y) / y)` | `⊢ G (x / y + 1)` |

**R10 · `have h1 := ((hF t).1 a h).1`** changes the **context**. A policy is a function: give it a slot and it returns what
holds there. `.1` and `.2` take the left and the right half of an `∧`. Here
`hF : ∀ s, (∀ i, f s = some i → Q i s ∧ S i s) ∧ (f s = none → ∀ i, ¬Q i s)`, with `(f : ℕ → Option α)`.

| Before | After |
|---|---|
| `h : f t = some a ⊢ A` | `h : f t = some a, h1 : Q a t ⊢ A` |

The other parts are reached the same way: `((hF t).1 a h).2 : S a t`, and `(hF t).2 h0 b : ¬Q b t` for `h0 : f t = none`.

**R11 · `gcongr`** (generalized congruence) changes the **goal**: it peels off everything the two sides of `≤` share. If
the context already has what is left, it uses it and closes the goal. It does not open definitions, so do R1 first.
Placeholders: `(a b c d : ℕ)`; in the second row `(p : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ a / d * c ≤ b / d * c` | `⊢ a ≤ b` |
| `h : a ≤ b ⊢ (Finset.filter p (Finset.range a)).card ≤ (Finset.filter p (Finset.range b)).card` | no goals |

If a goal is left, as in the first row, prove it yourself. Plain arithmetic such as `x ≤ x + 1` closes with `omega`.

**W2: a count held down by a rule.** A coffee card gives one free cup per started week, and `cups t` counts the free cups
before day `t`. The rule allows a cup on day `t` only while `cups t < t / 7 + 1`. Then `cups t ≤ (t + 6) / 7`: R7, rewrite
one step, R4. On a day with a cup, the rule gives the bound, not `ih`:

| State before the final `omega` |
|---|
| `h : takes t = true, h1 : cups t < t / 7 + 1 ⊢ cups t + 1 ≤ (t + 1 + 6) / 7` |

On a day without a cup, `ih` is enough, since the bound does not shrink.

**W3: `omega` and a product of two variables.** `omega` takes `x * c` as one unknown number. It does not know that a larger
`x` gives a larger product. State that as a fact with R11, then call `omega`:

| State before the final `omega` |
|---|
| `h1 : x * c ≤ y * c ⊢ x * c < n` |

---

## Part 3 · `busy_until` (milestone 3)

Statement: if `service sched k R < C k`, then in every slot `s < R` some task `i ≤ k` runs. While the first job of `k` is
unfinished, the processor is never idle and never runs a task below `k`.

**R12 · `cases hc : f s with | none => … | some i => …`** changes the **goal list and the context**: one goal for `none`,
one for `some i`. The name `hc :` keeps the equation, which the policy will ask for. Placeholders:
`{α : Type} (f : ℕ → Option α) (s : ℕ)`.

| Before | After: `none` | After: `some` |
|---|---|---|
| `⊢ G (f s)` | `hc : f s = none ⊢ G none` | `i : α, hc : f s = some i ⊢ G (some i)` |

**R13 · `exact absurd h hn`** **closes** any goal when the context contradicts itself. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `h : A, hn : ¬A ⊢ B` | no goals |

`¬A` is `A → False`, so if the goal is `False`, `exact hn h` does the same.

**R14 · `by_contra h`, then `rw [not_le] at h`** changes the **goal and the context**: assume the opposite and look for a
contradiction. `not_le` turns `¬a ≤ b` into `b < a`. It works in every linear order, such as `ℕ` and `Fin n`.
Placeholders: `(a b : ℕ)`.

| Before | After `by_contra h` | After `rw [not_le] at h` |
|---|---|---|
| `⊢ a ≤ b` | `h : ¬a ≤ b ⊢ False` | `h : b < a ⊢ False` |

**R15 · `obtain ⟨i, hi, h⟩ := hex`, then `refine ⟨i, ?_, h⟩`** changes the **context**, then the **goal**. A proof of
`∃ i ∈ S, Q i` is a triple: the element, a proof of `i ∈ S`, a proof of `Q i`. `obtain` takes it apart; `refine` builds
one and leaves `?_` as the goal. `∃ i ≤ k, Q i` works the same way. Placeholders: `{α : Type} (S : Finset α) (Q : α → Prop)`.

| Before | After `obtain` | After `refine` |
|---|---|---|
| `hex : ∃ i ∈ S, Q i ⊢ ∃ i ∈ S, Q i` | `i : α, hi : i ∈ S, h : Q i ⊢ ∃ i ∈ S, Q i` | `i : α, hi : i ∈ S, h : Q i ⊢ i ∈ S` |

After R12 the property is an equation between two `some`s. No hypothesis is needed for it, `rfl` proves it. Placeholders:
`{α : Type} (S : Finset α) (a : α)`.

| Before | After `refine ⟨a, ?_, rfl⟩` |
|---|---|
| `⊢ ∃ i ∈ S, some a = some i` | `⊢ a ∈ S` |

---

## Part 4 · `slots_le_sum_service` (milestone 4)

Statement: if in every slot `s < R` some task of `S` runs, then `R ≤ ∑ i ∈ S, service sched i R`. Each slot is counted by
the task that runs in it.

**R16 · `simp only [Finset.sum_add_distrib]`** changes the **goal**: the sum of `u i + v i` becomes two sums. Add
`service_succ` to the same call to rewrite each term first. Placeholders: `(S : Finset α) (u v : α → ℕ)`.

| Before | After |
|---|---|
| `⊢ G (∑ i ∈ S, (u i + v i))` | `⊢ G (∑ x ∈ S, u x + ∑ x ∈ S, v x)` |

**R17 · `simp only [Option.some.injEq]`** changes the **goal**: `some a` and `some b` are equal exactly when `a` and `b` are.
Placeholders: `{α : Type} (a b : α)`.

| Before | After |
|---|---|
| `⊢ G (some a = some b)` | `⊢ G (a = b)` |

**R18 · `rw [Finset.sum_ite_eq]`** changes the **goal**: only the term `i = a` can be 1, so the sum is 1 if `a` is in `S`,
else 0. The condition must read `a = i`, with the summation variable on the right; for `i = a` use `Finset.sum_ite_eq'`.
Placeholders: `[DecidableEq α] (S : Finset α) (a : α)`.

| Before | After |
|---|---|
| `⊢ G (∑ i ∈ S, if a = i then 1 else 0)` | `⊢ G (if a ∈ S then 1 else 0)` |

**R19 · `rw [if_pos h]`** changes the **goal**: with a proof `h` of the condition, only the first branch is left.
Placeholders: `(A : Prop) (x y : ℕ)`.

| Before | After |
|---|---|
| `h : A ⊢ G (if A then x else y)` | `h : A ⊢ G x` |

**W4: adding 1 to exactly one term adds 1 to the sum.** Person `a` gets one more coin: R16 → R17 → R18 → R19.

```lean-goal
⊢ ∑ i ∈ S, (coins i + if some a = some i then 1 else 0) = ∑ i ∈ S, coins i + 1
⊢ (∑ x ∈ S, coins x + ∑ x ∈ S, if some a = some x then 1 else 0) = ∑ x ∈ S, coins x + 1
⊢ (∑ x ∈ S, coins x + ∑ x ∈ S, if a = x then 1 else 0) = ∑ x ∈ S, coins x + 1
⊢ (∑ x ∈ S, coins x + if a ∈ S then 1 else 0) = ∑ x ∈ S, coins x + 1
```

---

## Part 5 · `first_job_done_by`

Statement: if `C k + ∑ j ∈ Finset.univ.filter (· < k), ceilDiv R (T j) * C j ≤ R`, then `C k ≤ service sched k R`, for
every schedule that obeys the policy. The proof uses R14, R15 and R6 again, plus three new entries.

**R20 · `rcases h.eq_or_lt with h | h`** changes the **goal list and the context**: `a ≤ b` splits into `a = b` and `a < b`.
Placeholders: `(a b : Fin n) (A : Prop)`; any partial order works.

| Before | After: `inl` | After: `inr` |
|---|---|---|
| `h : a ≤ b ⊢ A` | `h : a = b ⊢ A` | `h : a < b ⊢ A` |

**R21 · `rw [Finset.sum_insert ha]`** changes the **goal**: the term for the new element `a` is split off. It needs
`ha : a ∉ s`; for an explicit set, `(by simp)` proves it. `rw [Finset.sum_insert (by simp)] at h` works in `h`.
Placeholders: `[DecidableEq α] (s : Finset α) (a : α) (u : α → ℕ)`.

| Before | After |
|---|---|
| `⊢ G (∑ i ∈ insert a s, u i)` | `⊢ G (u a + ∑ x ∈ s, u x)` |

**R22 · `apply Finset.sum_le_sum`, then `intro j hj`** changes the **goal and the context**: to compare two sums over the
same set, compare them term by term. Placeholders: `(S : Finset α) (u v : α → ℕ)`.

| Before | After `apply` | After `intro j hj` |
|---|---|---|
| `⊢ ∑ j ∈ S, u j ≤ ∑ j ∈ S, v j` | `⊢ ∀ i ∈ S, u i ≤ v i` | `j : α, hj : j ∈ S ⊢ u j ≤ v j` |

**W5: what is left over for one person.** A bill of at least `B` is paid by Ann (`a`) and the friends in `s`, and friend `i`
pays at most `cap i`. Split off Ann (R21), bound the friends (R22), and let `omega` combine the two. It takes each sum as
one unknown:

| State before the final `omega` |
|---|
| `hB : B ≤ paid a + ∑ x ∈ s, paid x, h1 : ∑ i ∈ s, paid i ≤ ∑ i ∈ s, cap i ⊢ B ≤ paid a + ∑ i ∈ s, cap i` |

---

## Traps

- `omega` accepts `s / T k` with a variable divisor only as an unknown, and it does not even know that this unknown is at
  least 0. So it cannot prove `1 ≤ s / T k + 1`. `simp` can (R6).
- `omega` does not multiply inequalities. From `a ≤ b` it does not get `a * c ≤ b * c` (W3).
- `omega` does not open definitions. A hypothesis `h1 : pending C T sched j t` is invisible to it until you
  `unfold pending at h1`.
- `rw [service_succ]` does not work under a `∑`, because the task is a bound variable there. Use
  `simp only [service_succ, …]` (R16).
- `cases sched s with …` without `hc :` loses the equation `sched s = some i`, and the policy cannot be used.
- After `cases hc : sched s with …`, `sched s` is replaced in the goal but not in `hc`. The goal asks for
  `some i = some _`, which is `rfl`; `hc : sched s = some i` has a different left side and is rejected.
- In `slots_le_sum_service`, `h` mentions `R`, so `ih` starts with `(∀ s < R, …) →`. `ih h` fails, because `h` is now about
  `s < R + 1`. Give `ih` a function (R7, second table).
- The second half of `IsFP` in the running case speaks about tasks `j < i`, with `i` the task that runs. Use it at
  `j = k`, not at the running task.
- `R` is not a deadline here. The theorem holds for every `R` that passes the test. To conclude that the deadline is met,
  you also need `R ≤ T k`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| open a definition | `unfold D`, `unfold D at h` | R1 |
| take the last slot out of a count | `rw [Finset.range_add_one, Finset.filter_insert]` | R2, R3 |
| decide an `if` | `split_ifs with h`; with a proof `h`: `rw [if_pos h]` | R4, R19 |
| size after adding a new element | `rw [Finset.card_insert_of_notMem]` | R5 |
| membership, `1 ≤ … + 1` | `simp`, `simp [h]` | R6 |
| induction on time | `induction t with \| zero => … \| succ t ih => …` | R7 |
| use an `ih` that has a condition | `have h1 := ih (fun s hs => h s (by omega))` | R7 |
| reshape a term, then divide | `rw [show a = b by omega]`, `rw [Nat.add_div_right x hy]` | R8, R9 |
| ask the policy about slot `t` | `((hF t).1 a h).1`, `((hF t).1 a h).2`, `(hF t).2 h0 b` | R10 |
| `≤` between two expressions of the same shape | `gcongr` | R11 |
| who runs in slot `s`? | `cases hc : f s with \| none => … \| some i => …` | R12 |
| contradiction | `exact absurd h hn`; `by_contra h`, `rw [not_le] at h` | R13, R14 |
| use / prove `∃ i ∈ S, …` | `obtain ⟨i, hi, h⟩ := hex` / `refine ⟨i, ?_, h⟩`; for `some i = some _`: `refine ⟨i, ?_, rfl⟩` | R15 |
| rewrite and split a sum | `simp only [lemma, Finset.sum_add_distrib]` | R16 |
| a sum that counts one element | `simp only [Option.some.injEq]`, `rw [Finset.sum_ite_eq]` | R17, R18 |
| `a ≤ b` → `a = b` or `a < b` | `rcases h.eq_or_lt with h \| h` | R20 |
| split off one term | `rw [Finset.sum_insert (by simp)] at h` | R21 |
| compare two sums | `apply Finset.sum_le_sum; intro j hj` | R22 |
| see the state | infoview | |
