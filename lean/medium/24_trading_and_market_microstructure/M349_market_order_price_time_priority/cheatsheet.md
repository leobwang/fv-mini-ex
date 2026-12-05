# M349 · A market order consumes the book in price-time priority: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033: structures, `List`, `induction`, `cases`), plus `omega`.
M348 shows the same induction with a varying start state over an event list. **New here:** a frozen
recursive definition that matches on a number AND a list, with an `if` inside; induction that lets
the number vary, then a split of the number; `omega` on `min` and truncated ℕ subtraction; the
prefix relation `<+:` and `List.dropLast`; a case split with `by_cases`; `List.Pairwise`; using a
given lemma. The trading notions (prices in integer ticks, sizes in whole lots):

- **ask side** of a limit order book: the resting SELL orders, sorted best (lowest) price first, and
  within one price by arrival time. Here it is a `List Resting`, head = best.
- **resting order** `Resting`: limit price `px`, order id `id`, lots still open `qty`.
- **market order**: an order to trade `n` lots now at whatever prices the book offers. Here a BUY:
  the agent pays `px` per lot of each fill (cash `-qty * px`, position `+qty`).
- **fill** `Fill`: one trade against one resting order: its `id`, its `px`, the lots taken `qty`.
- **partial fill**: the market order runs out inside a resting order; that order keeps its place at
  the head with `qty - (lots taken)` lots. Only the LAST fill can be partial; every earlier fill
  takes its order's whole `qty`.
- **depth** `depth book`: lots resting in the book. **filled** `filled fills`: lots traded.
- **price-time priority**: better prices trade first, and at one price earlier orders trade first.
  On a correctly sorted list both mean "consume from the head". (2) says it about the ids and the
  lots (time), (3) about the prices (price).
- `sweep n book`: the frozen matching function, returning `(fills, remaining book)`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type: in the exercise `α` is
  `Resting` or `Fill`. `n : ℕ` plays the order size.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `(sweep n book).1`, `(sweep n book).2` | the fills, and the book left after the sweep |
| `{ px := r.px, id := r.id, qty := r.qty - (n + 1) }` | the record `{ r with qty := r.qty - (n + 1) }`: `r` with fewer lots |
| `{ id := r.id, px := r.px, qty := n + 1 }` | a `Fill` record (from `⟨r.id, r.px, n + 1⟩`) |
| `n + 1 - r.qty` | ℕ subtraction: `0` when `r.qty > n + 1` (truncated) |
| `min a b` | the smaller of `a` and `b` |
| `l₁ <+: l₂` | `l₁` is a prefix of `l₂`: `l₂` starts with `l₁` (`List.IsPrefix`) |
| `List.map Fill.id fs` | the list of the `id` fields of `fs`, in order |
| `l.dropLast` | `l` without its last element (`[]` stays `[]`) |
| `List.map (fun f => (f.id, f.qty)) fs` | the pairs (order id, lots) of `fs`, in order |
| `¬l = []` | `l ≠ []`: the list is not empty (`≠` is notation for `¬ … =`) |
| `List.Pairwise (fun a b => a.px ≤ b.px) book` | for every `a` before `b` in `book`, `a.px ≤ b.px`: prices ascend |
| `∀ x ∈ l, P x` | every element of `l` satisfies `P` |
| `r_1` | a bound variable Lean renamed because `r` is already taken |
| `case zero`, `case succ` | the goals for size `0` and size `n + 1` (R2) |
| `case pos`, `case neg` | the goals for the `if` condition true, false (R5), or for `by_cases` (R11) |
| `ih : ∀ (n : ℕ), …` | the induction hypothesis, for EVERY order size (R1) |

---

## Part 1 · `quantities`

Statement: `filled (sweep n book).1 = min n (depth book) ∧ depth (sweep n book).2 + filled (sweep n
book).1 = depth book`. In words: a market order for `n` lots fills `n` lots if the book has that many,
and the whole book otherwise; and lots are neither created nor lost: every lot of the book is either
still resting or was filled. One induction proves both halves: `omega` closes an `∧` of arithmetic
facts. In the partial-fill case the goal contains `r.qty - (n + 1)`, truncated ℕ subtraction, which
`omega` can only undo because `h : n + 1 < r.qty` (from R5) is in the context.

### Induction over the book, with a varying size, and splitting the size

**R1 · `induction l generalizing n with | nil => ?_ | cons x xs ih => ?_`** changes the **goal list and
the context**. `sweep (n + 1) (r :: rs)` continues with `sweep (n + 1 - r.qty) rs`: a different size.
So the induction hypothesis must hold for every size, and `generalizing n` gives exactly that.
Placeholders: `{α : Type} (P : ℕ → List α → Prop) (l : List α) (n : ℕ)`.

| Before | After |
|---|---|
| `l : List α, n : ℕ ⊢ P n l` | `n : ℕ ⊢ P n []`, `ih : ∀ (n : ℕ), P n xs, n : ℕ ⊢ P n (x :: xs)` |

**R2 · `cases n with | zero => ?_ | succ n => ?_`** changes the **goal list**: one goal for size `0`, one
for size `n + 1` (the new `n` is the old one minus 1). `sweep` matches on `0` / `n + 1` first, so it
computes only after this split. You need it in the `nil` case too: `cases n <;> simp [...]`.
Placeholders: `(P : ℕ → Prop) (n : ℕ)`.

| Before | After |
|---|---|
| `n : ℕ ⊢ P n` | `⊢ P 0`, `n : ℕ ⊢ P (n + 1)` |

**R3 · `simp [f]`** **closes** a goal once the arguments of the recursive `f` are constructors (`0`,
`n + 1`, `[]`, `x :: xs`): it computes `f` with its equations and finishes. In the exercise:
`simp [sweep, filled, depth]` for the `nil` cases and the size-`0` case. Placeholders: `(n : ℕ)
(cs : List ℕ)` with the guide's `spill`.

| Before | After |
|---|---|
| `⊢ spill 0 cs + spill (n + 1) [] = n + 1` | no goal |

**R4 · `simp only [f]`** changes the **goal**: it unfolds the equation of `f` that matches. On
`sweep (n + 1) (r :: rs)` that is the `if`. The recursive call `sweep (n + 1 - r.qty) rs` stays folded
(its size has no constructor shape). `simp only [filled, depth]` unfolds those sums one step the same
way, and reads fields off record literals (`{ id := r.id, px := r.px, qty := r.qty }.qty` is
`r.qty`). Placeholders: `(n c : ℕ) (cs : List ℕ)`.

| Before | After |
|---|---|
| `⊢ P (spill (n + 1) (c :: cs))` | `⊢ P (if n + 1 ≤ c then 0 else spill (n + 1 - c) cs)` |

**R5 · `split_ifs with h`** changes the **goal list and the context**: one goal per branch of the `if`,
with `h` the condition or its negation. In the exercise the first goal is the partial fill
(`h : n + 1 < r.qty`), the second the whole fill of the head order (`h : ¬n + 1 < r.qty`).
Placeholders: `{α : Type} (c : Prop) [Decidable c] (a b : α)`.

| Before | After |
|---|---|
| `⊢ P (if c then a else b)` | `h : c ⊢ P a`, `h : ¬c ⊢ P b` |

### Arithmetic

**R6 · `omega`** **closes** linear arithmetic over `ℕ` and `ℤ`, including `min`, `max` and truncated ℕ
subtraction, using the hypotheses in the context. Anything else (`f x`, `filled (…)`, `depth rs`) is an
unknown, matched as written. It proves a goal `A ∧ B` of such facts, and uses a hypothesis `h : A ∧ B`
as both halves, so `quantities` needs no `constructor`. Placeholders: `(f : ℕ → ℕ) (a k x : ℕ)`.

| Before | After |
|---|---|
| `h : k < a, h2 : f x = min a 3 ∧ x ≤ a ⊢ a - k + k + f x ≤ 2 * a + 3 ∧ x < a + 1` | no goal |

**R7 · `have h2 := ih m`** changes the **context**: the induction hypothesis at the size you choose. In
the exercise `m` is `n + 1 - r.qty`, the size `sweep` passes to the tail. Placeholders:
`(P : ℕ → Prop) (ih : ∀ n, P n) (m k : ℕ)`.

| Before | After |
|---|---|
| `ih : ∀ (n : ℕ), P n ⊢ P (m + 1 - k)` | `h2 : P (m + 1 - k) ⊢ P (m + 1 - k)` |

**W1: the whole pattern on `spill`** (litres left over after pouring `n` into cups, in order):
`spill n cs ≤ n`. After R1, R2 and R4 the size-`n + 1` goal is

```lean-goal
⊢ (if n + 1 ≤ c then 0 else spill (n + 1 - c) cs) ≤ n + 1
```

R5 splits it. The first branch is `omega` (R6). In the second, `have h2 := ih (n + 1 - c)` (R7) adds
`h2 : spill (n + 1 - c) cs ≤ n + 1 - c`, and `omega` closes

```lean-goal
⊢ spill (n + 1 - c) cs ≤ n + 1
```

---

## Part 2 · `time_priority`

Statement: `List.map Fill.id (sweep n book).1 <+: List.map Resting.id book ∧ List.map (fun f =>
(f.id, f.qty)) (sweep n book).1.dropLast <+: List.map (fun r => (r.id, r.qty)) book`. In words: the
orders that traded are the first orders of the queue, in queue order, and every fill except the last
took its order's WHOLE `qty`. So no order is skipped, and no later order trades while an earlier one
still has lots. (The ids alone do not say this: fills `(id 1, 1 lot), (id 2, 5 lots)` against two
5-lot orders have the right ids but leave order 1 resting while order 2 is filled.)

### Prefixes and `dropLast`

**R8 · `simp`** **closes** `[] <+: l` (lemma `List.nil_prefix`), `[a] <+: a :: l`, and `[b].dropLast <+:
l` (`[b].dropLast` is `[]`). These are the `nil`, size-`0` and partial-fill cases, and the whole-fill
case where the tail has no fills. Placeholders: `{α : Type} (a b : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ [] <+: l ∧ [a] <+: a :: l ∧ [b].dropLast <+: l` | no goal |

**R9 · `List.map_cons`, then `List.cons_prefix_cons` with `true_and`** change the **goal**: they peel a
common head off both sides of `<+:`. `List.map_cons : (a :: l).map f = f a :: l.map f`;
`List.cons_prefix_cons : a :: l₁ <+: b :: l₂ ↔ a = b ∧ l₁ <+: l₂`; `true_and : (True ∧ p) = p`. `simp only`
turns `f a = f a` into `True` by itself. Placeholders: `{α β : Type} (f : α → β) (a : α) (l₁ l₂ : List α)`.

| Before | After `simp only [List.map_cons]` | After `simp only [List.cons_prefix_cons, true_and]` |
|---|---|---|
| `⊢ List.map f (a :: l₁) <+: List.map f (a :: l₂)` | `⊢ f a :: List.map f l₁ <+: f a :: List.map f l₂` | `⊢ List.map f l₁ <+: List.map f l₂` |

In the exercise you give all three lemmas to one `simp only`; it peels the heads off both conjuncts at
once. The heads are `{ id := r.id, px := r.px, qty := r.qty }.id` (and `.qty`), which `simp only` reads
as `r.id` (and `r.qty`).

**R10 · `obtain ⟨ha, hb⟩ := h`** changes the **context**: `h : A ∧ B` is replaced by its two halves.
`obtain ⟨h1, h2⟩ := ih (n + 1 - r.qty)` does R7 and the split in one step. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ⊢ G` | `ha : A, hb : B ⊢ G` |

**R11 · `by_cases h : p`** changes the **goal list and the context**: two goals, the first with `h : p`,
the second with `h : ¬p`. In the exercise `p` is `(sweep (n + 1 - r.qty) rs).1 = []`: does the tail
produce any fills? Placeholders: `(p G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : p ⊢ G`, `h : ¬p ⊢ G` |

**R12 · `List.dropLast_cons_of_ne_nil`** changes the **goal** (with `rw`). The lemma is
`l ≠ [] → (x :: l).dropLast = x :: l.dropLast`. `(x :: l).dropLast` does not simplify while `l` is
unknown, because for `l = []` it is `[]` and otherwise it keeps `x`; this lemma is the second case.
Give it the `¬l = []` from R11: `rw [List.dropLast_cons_of_ne_nil h3]`. Placeholders: `{α : Type} (x : α)
(l : List α) (P : List α → Prop)`.

| Before | After |
|---|---|
| `h : ¬l = [] ⊢ P (x :: l).dropLast` | `⊢ P (x :: l.dropLast)` |

**R13 · `exact ⟨e₁, e₂, e₃⟩`** **closes** `A ∧ B ∧ C`, one proof per part. A part may be a lemma
applied to its arguments: `le_refl a : a ≤ a` proves `a ≤ a`, and a lemma `L : ∀ m, Q m → A` applied as
`L m hq` proves `A`. In this part: `exact ⟨h1, h2⟩`. In Part 3: `exact ⟨le_refl r.px, hr⟩` and
`exact ⟨rem_bound m rs r.px hr, ih m hrs⟩`. Placeholders: `(a : ℤ) (A B : Prop) (Q : ℕ → Prop)
(L : ∀ m, Q m → A)`.

| Before | After |
|---|---|
| `L : ∀ (m : ℕ), Q m → A, hq : Q (k + 1), hB : B ⊢ a ≤ a ∧ A ∧ B` | no goal |

**W2: a prefix on parking slots.** `fits b ss` parks in the slots in order while the budget `b` covers
each slot's size and returns the labels used. After R1, R4 and R5 the first branch is

```lean-goal
⊢ s.tag :: fits (b - s.cap) ss <+: List.map Slot.tag (s :: ss)
```

R9, then `exact ih (b - s.cap)` (R7). The second branch is `[] <+: …`, closed by `simp` (R8).

**W5: `dropLast` of a cons, both ways** (any lists `l`, `t` and function `f`). The goal

```lean-goal
⊢ List.map f (a :: l).dropLast <+: List.map f (a :: t)
```

is split by `by_cases h3 : l = []` (R11). With `h3 : l = []`: `rw [h3]`, then `simp` (R8). With
`h3 : ¬l = []`: R12, then R9 leave

```lean-goal
⊢ List.map f l.dropLast <+: List.map f t
```

---

## Part 3 · `price_priority`

Statement: if the book's prices ascend (`List.Pairwise (fun a b => a.px ≤ b.px) book`), then
`∀ f ∈ (sweep n book).1, ∀ r ∈ (sweep n book).2, f.px ≤ r.px`. In words: the buyer never pays more
than the price of any order that is still resting after the sweep.

The whole-fill case needs a fact that `ih` does not give: the head fill's price `r.px` against the book
left after sweeping the TAIL. The problem file GIVES it, proved, as `rem_bound` (just above
`price_priority`): a lower bound on every price in the book is a lower bound on every price left after
the sweep. Use it like any lemma (R13). W3 below proves the same shape on parking slots.

### "For every element" facts

**R14 · `List.pairwise_cons`** changes the **context** (with `rw … at hb`). The lemma is
`List.Pairwise R (a :: l) ↔ (∀ a' ∈ l, R a a') ∧ List.Pairwise R l`: the head is related to everything
after it, and the tail is still sorted. Then split `hb` with R10. Placeholders: `{α : Type}
(R : α → α → Prop) (a : α) (l : List α)`.

| Before | After |
|---|---|
| `h : List.Pairwise R (a :: l) ⊢ G` | `h : (∀ a' ∈ l, R a a') ∧ List.Pairwise R l ⊢ G` |

**R15 · `List.forall_mem_cons`** changes **a hypothesis or the goal**. The lemma is
`(∀ x ∈ a :: l, p x) ↔ p a ∧ ∀ x ∈ l, p x`. Use `rw [List.forall_mem_cons] at h` on a hypothesis and
`simp only [List.forall_mem_cons]` on the goal (it works under the outer `∀` of the goal too).
Placeholders: `{α : Type} (p : α → Prop) (a : α) (l : List α)`.

| Before | After `rw [List.forall_mem_cons] at h` | After `simp only [List.forall_mem_cons]` |
|---|---|---|
| `h : ∀ x ∈ a :: l, p x ⊢ ∀ x ∈ a :: l, p x` | `h : p a ∧ ∀ x ∈ l, p x ⊢ ∀ x ∈ a :: l, p x` | `h : p a ∧ ∀ x ∈ l, p x ⊢ p a ∧ ∀ x ∈ l, p x` |

**R16 · `List.forall_mem_singleton`** changes the **goal**: `(∀ x ∈ [a], p x) ↔ p a`. The partial fill
has exactly one fill, so the goal starts with `∀ f ∈ [⟨…⟩], …`. Give this lemma together with R15:
`simp only [List.forall_mem_singleton, List.forall_mem_cons]`. The goal is then
`r.px ≤ r.px ∧ ∀ x ∈ rs, r.px ≤ x.px`: R13 with `le_refl r.px` and `hr`. Placeholders: `{α : Type}
(p : α → Prop) (a : α)`.

| Before | After |
|---|---|
| `h : p a ⊢ ∀ x ∈ [a], p x` | `h : p a ⊢ p a` |

**W3: a bound carried through `leftover`** (the slots `fits` does not use), the shape of the given
`rem_bound`. In the `cons` case, R15 at `hc` and R10 give

| Before | After |
|---|---|
| `hc : ∀ s_1 ∈ s :: ss, c ≤ s_1.cap ⊢ ∀ t ∈ leftover b (s :: ss), c ≤ t.cap` | `hcs : c ≤ s.cap, hcss : ∀ x ∈ ss, c ≤ x.cap ⊢ ∀ t ∈ leftover b (s :: ss), c ≤ t.cap` |

Then R4, R5. One branch is `exact ih (b - s.cap) hcss` (R7: the hypothesis is `ih`'s second argument).
The other is

```lean-goal
⊢ ∀ t ∈ s :: ss, c ≤ t.cap
```

closed by R15 on the goal and `exact ⟨hcs, hcss⟩` (R13).

**W4: an ascending list plus a lemma.** R14 and R10 split the sortedness hypothesis; the head's
fact `hs` is exactly what W3's lemma needs.

| Before | After |
|---|---|
| `hp : List.Pairwise (fun x y => x.cap ≤ y.cap) (s :: ss) ⊢ ∀ t ∈ leftover b ss, s.cap ≤ t.cap` | `hs : ∀ a' ∈ ss, s.cap ≤ a'.cap, hss : List.Pairwise (fun x y => x.cap ≤ y.cap) ss ⊢ ∀ t ∈ leftover b ss, s.cap ≤ t.cap` |

Then `exact leftover_bound b ss s.cap hs`.

---

## Traps

- **The proof starts with `by`.** Each theorem ends in `:=` and the hole `sorry` is on the next line.
  Replace `sorry` with `by` followed by the tactics. Without `by`, Lean reads `induction` as a term:
  "Unknown identifier `induction`".
- **A FAIL with no Lean error in sight: run `./check -v lean M349`.** On a failure `./check lean M349`
  prints only the last 25 lines (the checker's own probe output: `#print axioms`, elaborated defs),
  and Lean's `file:line:col: error` lines come before them. `-v` shows everything.
- **`sweep n []` does not compute.** The first pattern of `sweep` is on the size, so with a variable
  `n` neither `simp [sweep]` nor `simp only [sweep]` can do anything ("`simp` made no progress"). Split
  `n` first (R2), in the `nil` case too.
- **The induction hypothesis is for the wrong size.** Without `generalizing n`, `ih` is about `sweep n
  rs`, but the tail is swept with `n + 1 - r.qty`. Generalize (R1) and instantiate (R7).
- **ℕ subtraction.** `r.qty - (n + 1)` and `n + 1 - r.qty` are truncated at `0`. `omega` handles
  them only with the `if` condition `h` in the context: keep the `with h` of `split_ifs` (R5), and do
  not clear it.
- **`(f :: l).dropLast` is stuck.** No `simp` lemma rewrites it while `l` is unknown: it is `[]` when
  `l = []` and `f :: l.dropLast` otherwise. Split on `l = []` first (R11), then R8 or R12. Split on the
  tail's FILL list `(sweep (n + 1 - r.qty) rs).1`, not on `rs`.
- **`ih` takes the size first.** In `price_priority`, `ih : ∀ (n : ℕ), (hypothesis about rs) → …`.
  Write `ih (n + 1 - r.qty) hrs`, not `ih hrs …`.
- **`[a]` is `a :: []`.** `simp only [List.forall_mem_cons]` alone turns `∀ f ∈ [a], …` into
  `… ∧ ∀ x ∈ [], …`, a leftover goal about the empty list. Add `List.forall_mem_singleton` (R16).
- **Split `hb` before `cases n`**, or you split it twice, once in each size case.
- **`grind` and `try?` are banned.** `try?` finds `(fun_induction sweep) <;> grind [...]` for
  `quantities` and `time_priority`, and `induction book generalizing n <;> cases n <;> grind [sweep,
  filled, depth]` closes `quantities`. The case split on the partial fill, the ℕ subtraction and the
  `dropLast` split are the exercise. Other one-line scripts were tried and close none of the three
  theorems at this pin: `fun_induction sweep n book <;> aesop`, `… <;> simp_all [filled, depth] <;>
  omega`, and `induction book generalizing n <;> cases n <;> simp_all [sweep, filled, depth] <;>
  split_ifs <;> simp_all [filled, depth] <;> omega`. They are not banned.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction over the book, any order size | `induction book generalizing n with \| nil => … \| cons r rs ih => …` | R1 |
| make `sweep n …` compute | `cases n with \| zero => … \| succ n => …` | R2 |
| close the `nil` and size-`0` cases | `cases n <;> simp [sweep, filled, depth]`, `simp [sweep, …]` | R3 |
| one step of `sweep`, `filled`, `depth` | `simp only [sweep]`, `simp only [filled, depth]` | R4 |
| partial fill vs whole fill | `split_ifs with h` | R5 |
| arithmetic with `min`, ℕ subtraction, `∧` | `omega` | R6 |
| `ih` at the tail's size | `have h2 := ih (n + 1 - r.qty)` | R7 |
| close `[] <+: l`, `[a] <+: a :: l`, `[b].dropLast <+: l` | `simp` | R8 |
| peel a common head off `<+:` | `simp only [List.map_cons, List.cons_prefix_cons, true_and]` | R9 |
| split `A ∧ B` in the context | `obtain ⟨ha, hb⟩ := h`, `obtain ⟨h1, h2⟩ := ih m` | R10 |
| does the tail have fills? | `by_cases h3 : (sweep (n + 1 - r.qty) rs).1 = []` | R11 |
| `(x :: l).dropLast` with `l ≠ []` | `rw [List.dropLast_cons_of_ne_nil h3]` | R12 |
| prove `A ∧ B` from proofs; `a ≤ a` | `exact ⟨e₁, e₂⟩`, `le_refl a` | R13 |
| head of a sorted list ≤ the rest | `rw [List.pairwise_cons] at hb` | R14 |
| split "every element of `x :: xs`" | `rw [List.forall_mem_cons] at h`, `simp only [List.forall_mem_cons]` | R15 |
| "every element of `[a]`" | `simp only [List.forall_mem_singleton, List.forall_mem_cons]` | R16 |
| a fact `ih` does not give | the given `rem_bound`, applied like any lemma | R13, W3 |
| start a tactic proof | replace `sorry` with `by` and the tactics | |
| see the state | infoview | |
