# H234 · Next-event time advance agrees with fixed-tick simulation: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), including recursive functions on lists. M416 (the event queue)
helps but is not needed. **New here:** the two ways to advance a simulation clock, a calendar of buckets,
`Function.update`, iteration `f^[k]`, and a relation that two simulators keep.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`.
- `G` alone is any goal: the step changes a hypothesis and leaves the goal as it is.
- A name with a dagger, such as `tail✝`, was chosen by Lean and cannot be typed. The `with` form of `induction`
  and `cases` lets you choose the names.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

Replace each `sorry` of a milestone by tactics, and the final `sorry` by `by` and your tactics. Your own lemmas go
above the theorem that uses them.

## Reading the goals

| You see | It means |
|---|---|
| `x : ℕ × Ev` | an event `x.2` with its time `x.1` |
| `f ∈ (handle e s).2` | a follow-up of `e`: `f.1` is its delay, `f.2` the event |
| `(handle e s).1` | the state after handling `e` in state `s` |
| `Sorted q` | the queue `q` is sorted by time |
| `ins x q` | `q` with `x` inserted behind the events with time `≤ x.1` |
| `sched t q fs` | `q` with all follow-ups `fs` of an event handled at `t` inserted, one after another |
| `bucketsOf q t` | the events of `q` with time `t`, in queue order |
| `post t B fs` | the calendar `B` with all follow-ups `fs` of an event handled at `t` appended to their buckets |
| `due t fs t'` | the part of `fs` that is due at time `t'` when created at `t` |
| `c.1`, `c.2` with `c : S × List (ℕ × Ev)` | state and queue of the next-event simulator |
| `d.1`, `d.2` with `d : S × (ℕ → List Ev)` | state and calendar of the fixed-tick simulator; `d.2 T` is bucket `T` |
| `desN handle k c`, `(desStep handle)^[k] c` | `c` after `k` next-event steps; the first is defined as the second |
| `tickN handle T d` | `d` after the ticks `0, …, T - 1` |

What the model says and does not say: a tick reads its bucket once, when it begins. A follow-up with delay 0 would
be appended to that bucket too late and would never run, while the queue would run it. So the theorem needs delays of at least 1.
The number `k` exists for each `T`; the theorem does not say how large it is. Nothing here is about speed.

---

## Part 1 · `bucketsOf_ins` (milestone 1)

Statement: inserting `x` into a sorted queue appends `x.2` to the bucket `x.1` and changes no other bucket.
Given for this: `mem_ins`, `ins_sorted`, `bucketsOf_cons`. This milestone also uses R11 (`++ []`) and R12 (equal by
computation) from Part 2, and R24 (the parts of an `∧`) from Part 5.

### Lists: induction, sorted lists, one step of a definition

**R1 · `induction xs with | nil => … | cons x xs ih => …`** changes the **goal list**: one goal for `[]`, one for
`x :: xs` with the induction hypothesis (IH). Placeholders: `{α : Type} (P : List α → Prop) (xs : List α)`.

| Before | After |
|---|---|
| `xs : List α ⊢ P xs` | `⊢ P []`, `tail_ih✝ : P tail✝ ⊢ P (head✝ :: tail✝)` |

**R2 · `unfold D at h`, then `rw [List.pairwise_cons] at h`** changes the **context**. `rw` does not look inside a
definition such as `Sorted`, so unfold first. The lemma is
`(a :: l).Pairwise R ↔ (∀ b ∈ l, R a b) ∧ l.Pairwise R`: the head is related to everything behind it, and the tail is
sorted. Placeholders: `(a : ℕ) (l : List ℕ)`, and `Up l := l.Pairwise fun a b => a < b`.

| Before | After `unfold Up at h` | After `rw [List.pairwise_cons] at h` |
|---|---|---|
| `h : Up (a :: l) ⊢ G` | `h : List.Pairwise (fun a b => a < b) (a :: l) ⊢ G` | `h : (∀ a' ∈ l, a < a') ∧ List.Pairwise (fun a b => a < b) l ⊢ G` |

**R3 · `obtain ⟨h1, h2⟩ := h`** changes the **context**: a conjunction, a pair or an `∃` becomes its parts. Four parts
take `⟨h1, h2, h3, h4⟩`, and `_` drops a part. The right side may also be a lemma or the IH applied to arguments.
Placeholders: `(A B G : Prop)`, `(p : α × β)`, `(Q : ℕ → Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ⊢ G` | `h1 : A, h2 : B ⊢ G` |
| `p : α × β ⊢ P p` | `a : α, b : β ⊢ P (a, b)` |
| `h : ∃ k, Q k ⊢ G` | `k : ℕ, hk : Q k ⊢ G` |

**R4 · `rw [f]`** changes the **goal**: a call of a function defined by cases becomes the right side of the equation
that matches. The argument must already have the shape of that equation. Placeholders: `(a : ℕ) (l : List ℕ)`, and
`evens` with the equations `evens [] = []` and `evens (a :: l) = if a % 2 = 0 then a :: evens l else evens l`.

| Before | After |
|---|---|
| `⊢ P (evens (a :: l))` | `⊢ P (if a % 2 = 0 then a :: evens l else evens l)` |

### `if … then … else …`

**R5 · `split`** changes the **goal list**: one goal per branch of an `if` in the goal. Every copy of
that `if` is decided at once. Placeholders:
`{α : Type} (c : Prop) [Decidable c] (a b : α)` (`Decidable` holds for tests such as `m ≤ n` and `m = n` in `ℕ`).

| Before | After |
|---|---|
| `⊢ P (if c then a else b)` | `h✝ : c ⊢ P a`, `h✝ : ¬c ⊢ P b` |

**R6 · `by_cases hc : c`** changes the **goal list**: the same goal twice, with `hc : c` and with `hc : ¬c`. Unlike
`split`, it gives the test a name and does not touch the goal; R7 then uses `hc`. Placeholders: `(c G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `hc : c ⊢ G`, `hc : ¬c ⊢ G` |

**R7 · `rw [if_pos hc]`, `rw [if_neg hc]`** change the **goal**, or with `at h` the **context**: an `if` whose test is
known becomes one of its branches. `rw [if_neg (by omega)]` proves the negated test on the spot. Placeholders as in R5.

| Before | After |
|---|---|
| `hc : c ⊢ P (if c then a else b)` | `⊢ P a` |
| `hc : ¬c ⊢ P (if c then a else b)` | `⊢ P b` |

### Facts about all members, and arithmetic

**R8 · `rw [List.forall_mem_cons]`** changes the **goal**, or with `at h` the **context**. The lemma is
`(∀ x ∈ a :: l, Q x) ↔ Q a ∧ ∀ x ∈ l, Q x`. Placeholders: `{α : Type} (Q : α → Prop) (a : α) (l : List α)`.

| Before | After |
|---|---|
| `h : ∀ x ∈ a :: l, Q x ⊢ G` | `h : Q a ∧ ∀ x ∈ l, Q x ⊢ G` |
| `⊢ ∀ x ∈ a :: l, Q x` | `⊢ Q a ∧ ∀ x ∈ l, Q x` |

**R9 · `omega`** **closes** linear `=`, `≠`, `≤`, `<` goals over `ℕ` and `ℤ` from the hypotheses in the context. It treats
`p.1` as an unknown number. It does not use a `∀`, so apply that to a member first: `have := hy z hz`.
Placeholders: `(p : ℕ × ℕ) (a b : ℕ)`.

| Before | After |
|---|---|
| `h1 : a < p.1, h2 : p.1 ≤ b ⊢ ¬b = a` | ∅ |

---

## Part 2 · `sched_facts` (milestone 2)

Statement: after scheduling the follow-ups `fs` of an event handled at `t`, the queue is still sorted and still has
no event before `t`, and each bucket `t'` got `due t fs t'` appended.

**R10 · `induction xs generalizing b with …`** changes the **goal list** as R1 does, but the IH holds for every `b`.
You need that when a recursive call changes `b`: here the queue, the calendar and the state change with each event.
Hypotheses about `b` move into the IH as premises. Several names may follow: `generalizing s q B`.
Placeholders: `{α : Type} (P : List α → ℕ → Prop) (xs : List α) (b : ℕ)`.

| Before | After |
|---|---|
| `xs : List α, b : ℕ ⊢ P xs b` | `⊢ P [] b`, `tail_ih✝ : ∀ (b : ℕ), P tail✝ b ⊢ P (head✝ :: tail✝) b` |

**R11 · `rw [List.append_nil]`, `rw [← List.append_assoc]`** change the **goal**. `xs ++ ys ++ zs` means
`(xs ++ ys) ++ zs`. `rw [List.append_nil]` must see the `[]`. When a definition hides it, as in `xs ++ evens []` with
`evens` from R4, `rw` fails. The term form, `exact (List.append_nil _).symm`, still **closes** the goal, because
`evens []` is `[]` by definition (R12). Placeholders: `{α : Type} (xs ys zs : List α)`; in the last row `xs : List ℕ`.

| Before | After |
|---|---|
| `⊢ P (xs ++ [])` | `⊢ P xs` |
| `⊢ P (xs ++ (ys ++ zs))` | `⊢ P (xs ++ ys ++ zs)` |
| `⊢ xs = xs ++ evens []` | ∅ |

**R12 · `rfl`, `exact h`, `change T`** use that two expressions are equal by unfolding definitions and computing.
`rfl` **closes** such an equation. `exact h` accepts an `h` that differs from the goal only in this way. `change T`
changes the **goal** to `T`, so you can see it; `change T at h` does it to a hypothesis. A `foldl` over `x :: xs` is the `foldl` over `xs` that starts one step
later, so `sched` and `post` unfold like this. Placeholders: `(a b c x : ℕ) (xs : List ℕ) (G : Prop)`, and
`addAll a xs := xs.foldl (fun s x => s + x) a`.

| Before | After |
|---|---|
| `⊢ P (addAll a (x :: xs))` | `⊢ P (addAll (a + x) xs)` |
| `h : (a, b).1 = c ⊢ G` | `h : a = c ⊢ G` |
| `⊢ x :: (xs ++ ys) = x :: xs ++ ys` | ∅ |

**R13 · `rcases h with rfl | h`** changes the **goal list**: one goal per side of `∨`. The pattern `rfl` uses the
equation at once, so the variable `s` disappears. Placeholders: `(s a : ℕ) (B : Prop) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `h : s = a + 1 ∨ B ⊢ P s` | `⊢ P (a + 1)`, `h : B ⊢ P s` |

**R14 · `have h := ih c hc`** changes the **context**: it adds the IH at a value `c`. A generalized IH holds for every
value, so **you** choose `c`, and `hc` proves its premise. With several premises, prove each as a `have` first.
Placeholders: `(A B : ℕ → Prop) (c : ℕ) (hc : A c)`.

| Before | After |
|---|---|
| `ih : ∀ (b : ℕ), A b → B b, hc : A c ⊢ G` | `h : B c ⊢ G` |

---

## Part 3 · `post_apply` (milestone 3)

Statement: posting `fs` appends `due t fs t'` to each bucket `t'`. This is the third claim of milestone 2, for the
calendar.

**R15 · `rw [Function.update_apply]`** changes the **goal**, or with `at h` the **context**. `Function.update f a v` is
the function `f` with its value at `a` replaced by `v`. The lemma is
`Function.update f a v b = if b = a then v else f b`. Mind the order `b = a`. Placeholders:
`{β : Type} (f : ℕ → β) (a b : ℕ) (v : β)`.

| Before | After |
|---|---|
| `⊢ P (Function.update f a v b)` | `⊢ P (if b = a then v else f b)` |

**R16 · `subst h`** changes the **context and the goal**: with `h : e = b` and a variable `b`, it replaces `b` by `e`
everywhere and removes `h`. After that, a test such as `e = e` is decided by `if_pos rfl`. If the equation is the wrong
way round for R7, use `hf.symm`, or `Ne.symm hf` for a negated one. Placeholders: `(a b : ℕ)`.

| Before | After |
|---|---|
| `a b : ℕ, h : a + 1 = b ⊢ P b` | `⊢ P (a + 1)` |

**W1: a fold that updates a function.** `tally c xs` adds one vote to the counts `c` for each entry of `xs`. To
prove `c n ≤ tally c xs n`, generalize `c` (R10), use the IH at the updated counts (R14), then R15. The context has

```lean-goal
⊢ c n ≤ tally (Function.update c x (c x + 1)) xs n
```

with `h : (if n = x then c x + 1 else c n) ≤ …`. Split on `n = x` with R6, then R7 at `h`.

---

## Part 4 · `Agree` and `tick_agrees` (milestone 4)

Statement: you define `Agree T c d`, "before tick `T` the two configurations agree". Then: if they agree before tick
`T`, and the next-event simulator makes as many steps as bucket `T` has events, they agree before tick `T + 1`.

### Contradictions

**R17 · `by_contra h`** changes the **goal** `A` to `False`, and adds `h : ¬A` to the **context**.
Placeholders: `(A : Prop)`.

| Before | After |
|---|---|
| `⊢ A` | `h : ¬A ⊢ False` |

**R18 · `List.mem_map_of_mem`, `List.mem_filter`** change the **goal**: membership in a mapped or filtered list.
`bucketsOf` is such a list. As one term: `List.mem_map_of_mem (List.mem_filter.2 ⟨hx, decide_eq_true ht⟩)`. The test of
`filter` is stored as `decide c = true`; `decide_eq_true` turns a proof of `c` into this form. Placeholders:
`{α β : Type} (f : α → β) (x : α) (l : List α)`, `(p : ℕ × ℕ) (l : List (ℕ × ℕ))`.

| Before | After |
|---|---|
| `⊢ f x ∈ List.map f l` | `⊢ x ∈ l` |
| `⊢ p ∈ List.filter (fun y => decide (y.2 = 7)) l` | `⊢ p ∈ l ∧ decide (p.2 = 7) = true` |

**R19 · `cases h`** **closes** the goal when no constructor fits `h`: nothing is a member of `[]`, and `[]` is not
`x :: xs`. It also works when a definition hides the `[]`, as in `evens []` (R4) or `bucketsOf [] T`: `cases` unfolds
it. Placeholders: `{α : Type} (x : α) (xs : List α)`; in the last row `x : ℕ` and `xs : List ℕ`.

| Before | After |
|---|---|
| `h : x ∈ [] ⊢ G` | ∅ |
| `h : [] = x :: xs ⊢ G` | ∅ |
| `h : evens [] = x :: xs ⊢ G` | ∅ |

**W3: an empty filter says something about every member.** From `l.filter (y = 3) = []` and `x ∈ l`, prove `x ≠ 3`.
R17, then R18 gives `hm`, and `rw [h] at hm` makes it impossible:

| Before `cases hm` | After |
|---|---|
| `hm : x ∈ [] ⊢ False` | ∅ |

### The first event of the bucket

**R20 · `cases l with | nil => … | cons x l => …`** changes the **goal list**: one goal per shape of the list, and no
IH. Hypotheses that mention `l` change with it. Placeholders: `{α : Type} (P : List α → Prop) (l : List α)`.

| Before | After |
|---|---|
| `l : List α ⊢ P l` | `⊢ P []`, `⊢ P (head✝ :: tail✝)` |

**R21 · `obtain ⟨h1, h2⟩ := List.cons.inj h`** changes the **context**: equal lists have equal heads and equal tails.
Placeholders: `{α : Type} (x y : α) (xs ys : List α)`.

| Before | After |
|---|---|
| `h : x :: xs = y :: ys ⊢ G` | `h1 : x = y, h2 : xs = ys ⊢ G` |

---

## Part 5 · `des_matches_ticks`

Statement: for a sorted queue and delays of at least 1, for every `T` there is a `k` such that after `k` next-event
steps the state is the fixed-tick state after `T` ticks, and no event before `T` is left in the queue.

**R22 · `rw [Function.iterate_add_apply]`** changes the **goal**. `f^[n] x` is `f` applied `n` times to `x`. The lemma is
`f^[m + n] x = f^[m] (f^[n] x)`: the second summand counts the steps that come first. Also
`f^[n + 1] x = f^[n] (f x)`, by definition (R12). Write `rw [desN]` first, or `rw` sees no `^[…]`.
Placeholders: `{α : Type} (f : α → α) (m n : ℕ) (x : α)`.

| Before | After |
|---|---|
| `⊢ P (f^[m + n] x)` | `⊢ P (f^[m] (f^[n] x))` |
| `⊢ f^[n + 1] x = f^[n] (f x)` | ∅ |

**R23 · `Nat.zero_le n`, `le_rfl`, `h.le`** are proof terms for `0 ≤ n`, for `n ≤ n`, and for `a ≤ b` from `h : a < b`.

| Before | After |
|---|---|
| `h : a < b ⊢ 0 ≤ n ∧ n ≤ n ∧ a ≤ b` | ∅ |

**R24 · `refine ⟨a, ?_⟩`** changes the **goal**: it gives some parts now and leaves a goal for each `?_`. For an `∃`,
the first part is the witness. For an `∧`, the parts are proofs, and `⟨_, _, _⟩` gives all three parts of `A ∧ B ∧ C`.
For a part `∀ x ∈ l, Q x`, write `fun x hx => ?_`: it names the member `x` and the fact `hx : x ∈ l`. When no `?_` is
left, write `exact ⟨…⟩`. Milestones 1, 2 and 4 use the `∧` form. Placeholders:
`(A : Prop) (Q : ℕ → Prop) (a : ℕ) (l : List ℕ)`; the second row is after `refine ⟨ha, fun x hx => ?_⟩`.

| Before | After |
|---|---|
| `⊢ ∃ k, Q k` | `⊢ Q a` |
| `ha : A ⊢ A ∧ ∀ x ∈ l, Q x` | `x : ℕ, hx : x ∈ l ⊢ Q x` |

**R25 · `have key : T := by …`** changes the **context**: it adds a statement that is stronger than the goal. Do the
induction inside its proof, so that the IH is the stronger statement too. Placeholders: `(A B : ℕ → Prop) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ A n` | `key : A n ∧ B n ⊢ A n` |

**W2: strengthen before an induction on time, and add up step counts.** `bump (a, b) = (a + b, b)`. The claim is
`∃ k, (bump^[k] (0, 1)).1 = 2 * T`. An IH about the first number alone does not say what `bump` will add. So `key`
speaks about both numbers. In the step, `2 + k` means: first `k` steps, then 2 more.

---

## Traps

- `bucketsOf q t = d.2 t` for every `t` is false after the first tick: `procBucket` leaves the handled events in their
  bucket. Compare only the buckets that are still to come.
- In the middle of tick `T`, even bucket `T` does not match. So the induction over one tick needs a statement of its
  own; an induction on `d.2 T` inside `tick_agrees` gets stuck.
- Without `generalizing`, the IH is about the old queue, and the simulator never runs on it again.
- `rw [List.pairwise_cons] at hq` fails with "Did not find an occurrence of the pattern" while `hq` still says
  `Sorted (y :: q)`. Use `unfold Sorted at hq` first (R2).
- `rw [List.append_nil]` fails on `bucketsOf q t' ++ due t [] t'` with "Did not find an occurrence of the pattern":
  the `[]` is inside `due`. Use the term form (R11).
- `rw [← bucketsOf_ins _ q hq]` fails with the same message: Lean would have to guess the pair `x` from `t + f.1` and
  `f.2`. Give the pair yourself: `← bucketsOf_ins (t + f.1, f.2) q hq`.
- The test from `Function.update_apply` is `t' = t + f.1`, the one in `due_cons` is `t + f.1 = t'`. They are the same
  fact but different text for `rw` (R16).
- `rw [if_pos h]` rewrites every copy of the same `if`. A second `if_pos h` then fails when no other `if` is left.
- `∃ k` for tick `T + 1` is not `k + 1`: a tick may handle no event or many.
- `m + n` steps: `m` is the outer, later part (R22). With the sum the other way round, `exact` fails.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a list | `induction xs with` | R1 |
| the same, for every `b` | `induction xs generalizing b with` | R10 |
| sorted `a :: l` → head and tail facts | `unfold Sorted at h; rw [List.pairwise_cons] at h` | R2 |
| parts of `∧`, a pair, `∃` | `obtain ⟨h1, h2⟩ := h` | R3 |
| one step of a function | `rw [f]` | R4 |
| cases of an `if` | `split`, or `by_cases hc : c` with `rw [if_pos hc]` / `rw [if_neg hc]` | R5, R6, R7 |
| a fact about all of `a :: l` | `rw [List.forall_mem_cons]` (`at h`) | R8 |
| arithmetic over `ℕ` | `omega` | R9 |
| `++ []`, brackets of `++` | `rw [List.append_nil]`, `rw [← List.append_assoc]` | R11 |
| `xs = xs ++ …` where `…` unfolds to `[]` | `exact (List.append_nil _).symm` | R11 |
| equal by definition | `rfl`, `exact h`, `change T` (`at h`) | R12 |
| cases of `∨` | `rcases h with rfl \| h` | R13 |
| the IH at a new value | `have h := ih c hc` | R14 |
| value of an updated function | `rw [Function.update_apply]` | R15 |
| replace a variable | `subst h` | R16 |
| proof by contradiction | `by_contra h` | R17 |
| member of a filtered, mapped list | `List.mem_map_of_mem (List.mem_filter.2 ⟨hx, decide_eq_true ht⟩)` | R18 |
| impossible hypothesis | `cases h` | R19 |
| empty or non-empty list | `cases l with` | R20 |
| `x :: xs = y :: ys` | `obtain ⟨h1, h2⟩ := List.cons.inj h` | R21 |
| `m + n` steps | `rw [Function.iterate_add_apply]` | R22 |
| `0 ≤ n`, `n ≤ n`, `<` to `≤` | `Nat.zero_le n`, `le_rfl`, `h.le` | R23 |
| witness for `∃` | `refine ⟨a, ?_⟩` | R24 |
| the parts of `A ∧ ∀ x ∈ l, Q x` | `refine ⟨ha, fun x hx => ?_⟩` | R24 |
| a stronger statement first | `have key : T := by …` | R25 |
