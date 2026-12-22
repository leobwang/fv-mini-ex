# H144 · Semi-naive Datalog evaluation equals naive evaluation: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `∃`, `∧`, `∨`, `induction`, `cases`. M244 proves that the least
fixed point of the same program is the set of paths; you do not need it, and the entries it shares with this
problem are repeated here. **New here:** iterating a function (`f^[k]`), unions over all stages (`⋃ k, …`), set
difference (`\`), and an induction whose claim is made stronger than the theorem.

**The two methods on an example.** `E` has the edges (1,2), (2,3), (3,4). Each row is the state after that round.
The last two columns show what the *next* round computes by joining.

| Round | Pairs so far, `T` | Delta, `Δ` | Naive joins `E` with `T` | Semi-naive joins `E` with `Δ` |
|---|---|---|---|---|
| 1 | (1,2) (2,3) (3,4) | (1,2) (2,3) (3,4) | (1,3) (2,4) | (1,3) (2,4) |
| 2 | … and (1,3) (2,4) | (1,3) (2,4) | (1,3) (2,4) (1,4) | (1,4) |
| 3 | … and (1,4) | (1,4) | (1,3) (2,4) (1,4) | nothing |
| 4 | the same | empty: stop | | |

The naive method finds (1,3) and (2,4) again in every round. The semi-naive method does not. Why is nothing
lost? The recursive rule uses *one* pair of `T`. If that pair was already there one round ago, then what the rule
derives from it was derived one round ago too. So only the pairs of `Δ` can give something new.

A *fixed point* of `f` is an `a` with `f a = a`. A set `T` with `f T ⊆ T` is *closed under the rules*: applying them
gives nothing new. The least fixed point is contained in every such `T`. Mathlib defines it for a monotone `f` on a
*complete lattice*, an order in which every collection of elements has a greatest lower bound. Sets ordered by `⊆`
are one, so you do not have to check anything.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal. `G : Prop` is a goal that the entry leaves alone.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[CompleteLattice α]`
  is a requirement on `α` (a *type class*). `Set X` meets every bracket used here, for every type `X`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

Some entries use toys on numbers, defined at the top of the guide:

| Toy object | It is | In the exercise |
|---|---|---|
| `Twice S` | the numbers `2 * m` with `m ∈ S` | `J E T` |
| `Dbl` | `S ↦ {1} ∪ Twice S`: one round of "1 is in" and "if `m` is in, `2 * m` is in" | `TP E` |
| `Stage k` | `Dbl^[k] {3}`: `k` rounds, starting from `{3}` | `naive E k` |
| `acc k` | a pair computed stage by stage: a running sum, and the next number to add | `semi E k` |

## Reading the goals

| You see | It means |
|---|---|
| `V × V`, `p.1`, `p.2` | the type of pairs of nodes; the first and second component of the pair `p` |
| `(semi E k).1`, `(semi E k).2` | the pairs found so far; the delta of round `k` |
| `(⇑(TP E))^[k] ∅` | `TP E` applied `k` times to the empty set. `⇑` marks a bundled function used as a plain function |
| `(TP E) T` | one round, applied to `T`; equal to `E ∪ J E T` by definition |
| `Set (V × V) →o Set (V × V)` | monotone functions from sets of pairs to sets of pairs |
| `A \ B` | the elements of `A` that are not in `B` |
| `A ∪ B \ C` | `A ∪ (B \ C)`: `\` binds tighter than `∪` |
| `A ∪ B ∪ C` | `(A ∪ B) ∪ C`: `∪` groups to the left |
| `⋃ k, naive E k` | the union over all `k : ℕ`: the pairs that are in at least one stage |
| `OrderHom.lfp f` | the least fixed point of the monotone function `f` |
| `a ≤ b`, `S ⊆ T` | for sets these are the same. The infoview prints `⊆` |
| `0 + 1`, `k + 1 + 1` | round 1 and round `k + 2`, as `induction` writes them |

---

## Part 1 · `naive_succ`

Statement: stage `k + 1` is `E` together with the join of `E` with stage `k`. This is the only place where you look
inside `naive`; everywhere else you rewrite with this fact.

**R1 · `rw [Stage]`** changes the **goal**: a defined name is replaced by its body, at the first place where it occurs
with matching arguments. Placeholders: `(k : ℕ) (P : Set ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (Stage (k + 1))` | `⊢ P ((⇑Dbl)^[k + 1] {3})` |

**R2 · `rw [Function.iterate_succ_apply']`** changes the **goal**. The lemma is `f^[n + 1] x = f (f^[n] x)`: the last
application of `f` comes out in front. Placeholders: `{α : Type} (f : α → α) (x : α) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (f^[n + 1] x)` | `⊢ P (f (f^[n] x))` |

**R3 · `rfl`** **closes** an equation whose two sides are the same after definitions are unfolded: here `Dbl` and
`Stage`. It also proves that stage 0 is the starting set. Placeholders: `(k : ℕ)`.

| Closes |
|---|
| `⊢ Dbl ((⇑Dbl)^[k] {3}) = {1} ∪ Twice (Stage k)` |

---

## Part 2 · `naive_mono`

Statement: `naive E k ⊆ naive E (k + 1)`. A round never loses a pair.

**R4 · `induction k with | zero => … | succ k ih => …`** changes the **goal list and the context**: prove the claim for
`0`, and for `k + 1` from the claim for `k`. Placeholders: `(P : ℕ → Prop) (k : ℕ)`.

| Before | After |
|---|---|
| `k : ℕ ⊢ P k` | `⊢ P 0`, `k : ℕ, ih : P k ⊢ P (k + 1)` |

**R5 · `exact Set.empty_subset _`** **closes** `∅ ⊆ S`. The left side may also be an expression that computes to `∅`,
such as `f^[0] ∅`. Placeholders: `(S : Set ℕ)`.

| Closes |
|---|
| `⊢ ∅ ⊆ S` |
| `⊢ (⇑Dbl)^[0] ∅ ⊆ S` |

**R6 · `exact f.monotone h`** **closes** `f a ≤ f b`, given `h : a ≤ b`. Here `f` is a bundled monotone function, `f : α →o β`,
and `f.monotone` is the proof it carries. For sets, `≤` is `⊆`. The goal may be written with the body of `f` instead
of `f`, as in the second row. Placeholders: `{α β : Type} [Preorder α] [Preorder β] (f : α →o β) (a b : α)`;
`(S T : Set ℕ)`.

| Closes |
|---|
| `h : a ≤ b ⊢ f a ≤ f b` |
| `h : S ⊆ T ⊢ {1} ∪ Twice S ⊆ Dbl T` |

---

## Part 3 · `J_union`

Statement: joining `E` with `A ∪ B` gives the join with `A` together with the join with `B`. A rule whose body uses
the recursive relation once is called *linear*, and this law is what makes the delta work.

**R7 · `ext n`** changes the **goal and the context**: two sets are equal when they have the same elements. `constructor`
then splits the `↔` into two implications. Placeholders: `(A B : Set ℕ)`.

| Before | After |
|---|---|
| `⊢ A = B` | `n : ℕ ⊢ n ∈ A ↔ n ∈ B` |

**R8 · `rintro ⟨m, hm | hm, hn⟩`** changes the **goal list and the context**. `rintro` is `intro` that takes the new
hypothesis apart at once. `⟨_, _, _⟩` opens `∃ m, A ∧ B`, also behind a name such as `Twice`. `_ | _` splits an "or", and
a union is an "or", so you get one goal per side. For a union outside the "exists", write `rintro (⟨m, hm, hn⟩ | ⟨m, hm, hn⟩)`.
On a goal `S ⊆ T`, name the element first: `rintro n (h | ⟨m, hm, hn⟩)`. Placeholders:
`(A B : Set ℕ) (n : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `⊢ n ∈ Twice (A ∪ B) → G` | `m : ℕ, hn : n = 2 * m, hm : m ∈ A ⊢ G`, `m : ℕ, hn : n = 2 * m, hm : m ∈ B ⊢ G` |

**R9 · `exact Or.inl ⟨_, h₁, h₂⟩`** (first row) and **`exact ⟨_, Or.inl h₁, h₂⟩`** (second row) **close** a membership.
`Or.inl` chooses the left side of a union and `Or.inr` the right side; put it where the union is, outside or inside
the "exists". Lean reads the witness `_` off `h₁`. Placeholders: `(A B : Set ℕ) (n m : ℕ)`.

| Closes |
|---|
| `h₁ : m ∈ A, h₂ : n = 2 * m ⊢ n ∈ Twice A ∪ B` |
| `h₁ : m ∈ A, h₂ : n = 2 * m ⊢ n ∈ Twice (A ∪ B)` |

---

## Part 4 · `semi_invariant`

Statement: after round `k + 1`, the first component of `semi` is stage `k + 1`, **and** the delta is what stage `k + 1`
has and stage `k` does not have.

### Prove a stronger claim than the theorem

**W1: the same problem on the toy.** `acc` starts at `(0, 1)`, and one stage maps `(s, d)` to `(s + d, d + 2)`. The claim is
that `(acc k).1` is `k ^ 2`. In the induction step, after R16 and `rw [ih]`, the goal is

```lean-goal
⊢ k ^ 2 + (acc k).2 = (k + 1) ^ 2
```

The goal contains `(acc k).2`, and `ih : (acc k).1 = k ^ 2` says nothing about it. The simplest remedy is to prove both
components at once: `(acc k).1 = k ^ 2 ∧ (acc k).2 = 2 * k + 1`. There is more to prove, but `ih` now has both
facts, and the step goes through (R4, R10, R16):

```lean-goal
⊢ k ^ 2 + (2 * k + 1) = (k + 1) ^ 2 ∧ 2 * k + 1 + 2 = 2 * (k + 1) + 1
```

Try the induction on `(semi E (k + 1)).1 = naive E (k + 1)` alone and you get stuck in the same way, on
`(semi E (k + 1)).2`. So say what the delta is.

**R10 · `obtain ⟨h₁, h₂⟩ := h`** changes the **context**: an "and" becomes two hypotheses. `h` may also be a milestone
applied to its arguments. Placeholders: `(A B G : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ⊢ G` | `h₁ : A, h₂ : B ⊢ G` |

### Case zero

**R11 · `rw [Set.union_eq_left]`** changes the **goal**. The lemma is `A ∪ B = A ↔ B ⊆ A`: adding `B` changes nothing when
`B` is already inside. Placeholders: `{α : Type} (A B : Set α) (P : Prop → Prop)`.

| Before | After |
|---|---|
| `⊢ P (A ∪ B = A)` | `⊢ P (B ⊆ A)` |

**R12 · `exact False.elim h`** **closes** any goal, given a member of the empty set: `n ∈ ∅` computes to `False`.
Placeholders: `(n : ℕ) (G : Prop)`.

| Closes |
|---|
| `h : n ∈ ∅ ⊢ G` |

**R13 · `rw [Set.sdiff_empty]`** changes the **goal**: removing nothing changes nothing. Placeholders:
`{α : Type} (A : Set α)`.

| Before | After |
|---|---|
| `⊢ P (A \ ∅)` | `⊢ P A` |

### Case succ: two facts about `naive`

**R14 · `rw [Set.union_sdiff_cancel hs]`** changes the **goal**. The lemma is `A ⊆ B → A ∪ B \ A = B`: a set is its part `A`
plus the rest. Give the inclusion as an argument. Placeholders: `{α : Type} (A B : Set α) (hs : A ⊆ B)`.

| Before | After |
|---|---|
| `hs : A ⊆ B ⊢ P (A ∪ B \ A)` | `⊢ P B` |

**R15 · `rw [← Set.union_assoc]`** changes the **goal**: it moves the parentheses to the left. The lemma is
`A ∪ B ∪ C = A ∪ (B ∪ C)`, used from right to left. You need it when the two sets that you want to combine, `A` and `B`, are in
different parentheses. Placeholders: `{α : Type} (A B C : Set α)`.

| Before | After |
|---|---|
| `⊢ P (A ∪ (B ∪ C))` | `⊢ P (A ∪ B ∪ C)` |

### Case succ: one round of `semi`

**R16 · `simp only [acc]`** changes the **goal**: a recursive function at a stage `k + 1` is replaced by its equation, and
the components of the resulting pair are computed. The equation of `semi` that you need is for `k + 1 + 1`.
Placeholders: `(k : ℕ) (P : ℕ → ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (acc (k + 1)).1 (acc (k + 1)).2` | `⊢ P ((acc k).1 + (acc k).2) ((acc k).2 + 2)` |

**R17 · `rw [Set.union_sdiff_self]`** changes the **goal**. The lemma is `A ∪ B \ A = A ∪ B`: removing `A` from `B` first does
not matter when you add `A` anyway. Placeholders: `{α : Type} (A B : Set α)`.

| Before | After |
|---|---|
| `⊢ P (A ∪ B \ A)` | `⊢ P (A ∪ B)` |

**R18 · `rw [Set.union_sdiff_left]`** changes the **goal**. The lemma is `(A ∪ B) \ A = B \ A`. Placeholders:
`{α : Type} (A B : Set α)`.

| Before | After |
|---|---|
| `⊢ P ((A ∪ B) \ A)` | `⊢ P (B \ A)` |

**W2: set algebra by rewriting.** With `hs : A ⊆ B`, the goal `C ∪ A ∪ B \ A = C ∪ B` needs its parentheses moved to
the right (R15 without `←`) before R14 finds its pattern:

```lean-goal
⊢ C ∪ (A ∪ B \ A) = C ∪ B
```

And `(A ∪ B \ A) \ A = B \ A` is R17, then R18:

```lean-goal
⊢ (A ∪ B) \ A = B \ A
```

---

## Part 5 · `semi_eq_naive`

Statement: after every round, both methods have the same pairs. This is the first half of `semi_invariant`; only the
round `0` is missing there.

**R19 · `cases k with | zero => … | succ k => …`** changes the **goal list**: `k` is `0` or a successor. It is R4 without
the induction hypothesis. Placeholders: `(P : ℕ → Prop) (k : ℕ)`.

| Before | After |
|---|---|
| `k : ℕ ⊢ P k` | `⊢ P 0`, `k : ℕ ⊢ P (k + 1)` |

---

## Part 6 · `naive_le_lfp`

Statement: every stage is contained in the least fixed point. Use the same induction as in Part 2: R4, R5, and R6 at the end.

**R20 · `rw [← OrderHom.map_lfp]`** changes the **goal**. The lemma is `f (OrderHom.lfp f) = OrderHom.lfp f`. Used
from right to left it unrolls one round of the least fixed point. Placeholders:
`{α : Type} [CompleteLattice α] (f : α →o α)`.

| Before | After |
|---|---|
| `⊢ P (OrderHom.lfp f)` | `⊢ P (f (OrderHom.lfp f))` |

---

## Part 7 · `naive_union_eq_lfp`

Statement: the union of all stages is the least fixed point. Every pair of the answer is found after finitely many
rounds, even if `V` is infinite and no single stage contains them all.

**R21 · `apply le_antisymm`** changes the **goal list**: an equation becomes two goals. The lemma is
`a ≤ b → b ≤ a → a = b`. Placeholders: `{α : Type} [PartialOrder α] (a b : α)`. On sets the two goals are printed
with `⊆`.

| Before | After |
|---|---|
| `⊢ a = b` | `⊢ a ≤ b`, `⊢ b ≤ a` |

**R22 · `apply Set.iUnion_subset`** changes the **goal**: a union is inside `T` when each of its parts is. Placeholders:
`{α : Type} (S : ℕ → Set α) (T : Set α)`.

| Before | After |
|---|---|
| `⊢ ⋃ k, S k ⊆ T` | `⊢ ∀ (i : ℕ), S i ⊆ T` |

**R23 · `apply OrderHom.lfp_le`** changes the **goal**. The lemma is `f a ≤ a → OrderHom.lfp f ≤ a`: to bound the least
fixed point by `a`, check that one application of `f` does not leave `a`. Placeholders:
`{α : Type} [CompleteLattice α] (f : α →o α) (a : α)`.

| Before | After |
|---|---|
| `⊢ OrderHom.lfp f ≤ a` | `⊢ f a ≤ a` |

**R24 · `rw [Set.mem_iUnion]`** changes the **goal**, or with `at h` the **context**. The lemma is
`x ∈ ⋃ k, S k ↔ ∃ i, x ∈ S i`. In the goal, name the stage with `refine ⟨n, ?_⟩`. In a hypothesis, get a stage with
`obtain ⟨i, hi⟩ := h`. Write `at hT ⊢` to do both. Placeholders: `{α : Type} (S : ℕ → Set α) (x : α) (G : Prop)`.

| Before | After `rw` | After `refine ⟨n, ?_⟩` / `obtain ⟨i, hi⟩ := h` |
|---|---|---|
| `⊢ x ∈ ⋃ k, S k` | `⊢ ∃ i, x ∈ S i` | `⊢ x ∈ S n` |
| `h : x ∈ ⋃ k, S k ⊢ G` | `h : ∃ i, x ∈ S i ⊢ G` | `i : ℕ, hi : x ∈ S i ⊢ G` |

**W3: a rule that does not leave a union of stages.** Stage `k` of the toy is `{n | n ≤ k}`. The number `m` is in stage `k`.
Then `n = 2 * m` is in stage `2 * k`. That stage is the witness (R8, R24):

```lean-goal
⊢ Twice (⋃ k, {n | n ≤ k}) ⊆ ⋃ k, {n | n ≤ k}
⊢ ∃ i, n ∈ {n | n ≤ i}
⊢ n ∈ {n | n ≤ 2 * k}
```

---

## Part 8 · `semi_stop`

Statement: if the delta of round `k + 1` is empty, the pairs found so far are the answer. This is the test with which an
engine ends its loop. It is about round `k + 1`, because the delta of round 0 is empty before anything is computed.

**R25 · `rw [Set.sdiff_eq_empty] at h`** changes the **context**. The lemma is `A \ B = ∅ ↔ A ⊆ B`. Placeholders:
`{α : Type} (A B : Set α) (G : Prop)`.

| Before | After |
|---|---|
| `h : A \ B = ∅ ⊢ G` | `h : A ⊆ B ⊢ G` |

**R26 · `refine Set.Subset.trans ?_ h`** changes the **goal**: with `h : B ⊆ C`, it is enough to be inside `B`. The lemma is
`A ⊆ B → B ⊆ C → A ⊆ C`. Placeholders: `{α : Type} (A B C : Set α)`.

| Before | After |
|---|---|
| `h : B ⊆ C ⊢ A ⊆ C` | `⊢ A ⊆ B` |

---

## Traps

- **The plain induction on theorem 1 gets stuck.** In the case `succ`, `simp only [semi]` fails with "`simp` made no
  progress": `semi` has equations for `0`, `1` and `k + 2`, and `semi E (k + 1)` matches none of them. If you start from
  `k + 1` instead, R16 works, and then nothing is known about `(semi E (k + 1)).2`. Prove the milestone with both
  components.
- **The prime in R2 matters.** `Function.iterate_succ_apply`, without `'`, puts the extra application inside:
  `(⇑(TP E))^[k] ((TP E) ∅)`. Then `rfl` fails with "is not definitionally equal to the right-hand side".
- `rfl` does not prove `naive_succ` directly: for a variable `k`, `naive E (k + 1)` does not compute to
  `E ∪ J E (naive E k)`. Do R1 and R2 first.
- `rw [← naive_succ]` looks for `E ∪ J E (naive E k)` as one piece. In `E ∪ (J E (naive E k) ∪ …)` it is not one, and `rw` reports
  "Did not find an occurrence of the pattern". Do R15 first.
- In `hJ`, use the milestone from right to left, `rw [← J_union]`. From left to right it looks for `J E (A ∪ B)`, and the goal
  has no such term yet.
- Choose the order in R25: first replace `(semi E (k + 1)).2` by a difference (second half of milestone 4), then
  `Set.sdiff_eq_empty`. The other way round, `rw` finds no `\` in `h`.
- **Do not start theorem 2 with `ext p`.** The goal is then about one pair, and `apply OrderHom.lfp_le` fails with
  "could not unify the conclusion". Use R21.
- If you skip R20 in `naive_le_lfp`, R6 does not fit: `(TP E).monotone ih` ends in `(TP E) (OrderHom.lfp (TP E))`, and the
  goal ends in `OrderHom.lfp (TP E)`. Lean does not see that they are equal without the rewrite.
- Older texts write `Set.union_diff_cancel`, `Set.diff_empty` and so on. In this Mathlib the names contain `sdiff`; the
  old ones still work, with a warning.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a defined name → its body | `rw [naive]` | R1 |
| `f^[n + 1] x` → `f (f^[n] x)` | `rw [Function.iterate_succ_apply']` | R2 |
| both sides are equal by definition | `rfl` | R3 |
| induction on the number of rounds | `induction k with \| zero => … \| succ k ih => …` | R4 |
| `∅ ⊆ S` | `exact Set.empty_subset _` | R5 |
| one round keeps an inclusion | `exact (TP E).monotone h` | R6 |
| `A = B` for sets, by elements | `ext p`, then `constructor` | R7 |
| take a union or an `∃` apart | `rintro ⟨y, hy, hA \| hB⟩` | R8 |
| build a member of a union or an `∃` | `exact Or.inl ⟨_, h₁, h₂⟩` / `exact ⟨_, h₁, Or.inl h₂⟩` | R9 |
| an "and" → two hypotheses | `obtain ⟨h₁, h₂⟩ := h` | R10 |
| `A ∪ B = A` → `B ⊆ A` | `rw [Set.union_eq_left]` | R11 |
| `h : n ∈ ∅` | `exact False.elim h` | R12 |
| `A \ ∅` → `A` | `rw [Set.sdiff_empty]` | R13 |
| `A ∪ B \ A` → `B`, with `hs : A ⊆ B` | `rw [Set.union_sdiff_cancel hs]` | R14 |
| `A ∪ (B ∪ C)` → `A ∪ B ∪ C` | `rw [← Set.union_assoc]` | R15 |
| one round of a recursive function | `simp only [semi]` | R16 |
| `A ∪ B \ A` → `A ∪ B` | `rw [Set.union_sdiff_self]` | R17 |
| `(A ∪ B) \ A` → `B \ A` | `rw [Set.union_sdiff_left]` | R18 |
| zero or successor, no induction | `cases k with \| zero => … \| succ k => …` | R19 |
| unroll the least fixed point once | `rw [← OrderHom.map_lfp]` | R20 |
| `S = T` → two inclusions | `apply le_antisymm` | R21 |
| `⋃ k, S k ⊆ T` → every `S i ⊆ T` | `apply Set.iUnion_subset` | R22 |
| `lfp f ⊆ T` → `f T ⊆ T` | `apply OrderHom.lfp_le` | R23 |
| `x ∈ ⋃ k, S k` ↔ in some stage | `rw [Set.mem_iUnion]` | R24 |
| `A \ B = ∅` → `A ⊆ B` | `rw [Set.sdiff_eq_empty] at h` | R25 |
| `A ⊆ C` through `B` | `refine Set.Subset.trans ?_ h` | R26 |
| see the state | infoview | |
