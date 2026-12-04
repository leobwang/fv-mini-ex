# H186 · LRU keeps every page of a phase: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033); E168 (a cache simulator such as `coldMisses`, and its
guide's W2, which defines the same `lruStep`/`lruMisses`); M316 (new pages cost misses: a `Finset`
inclusion proved element by element with `simp only … at hy ⊢` and `tauto`, then
`Finset.card_le_card`); M317 (serving requests with `simp [lruMisses, lruStep]`, choosing the
statement to induct on). **New here:** an invariant on the *shape* of LRU's list (a prefix `A` of
known pages, followed by an arbitrary tail `R`), induction on a statement that starts with `∀ A R`,
`List.take`/`List.erase` over `++`, permutations (`List.Perm`) and lists without repeats
(`List.Nodup`), and counting with `List.toFinset` and `Finset.card`.

**The model (topic 21's paging).** A page is any type `α` with decidable equality. A request list is
served head first; a miss costs 1 and a hit 0. The cache holds `k` pages.

| Object | What it is |
|---|---|
| `lruStep k c x` | LRU's recency list `c` (most recent first) after request `x`: `x` to the front, keep the first `k` |
| `lruMisses k c σ` | LRU's misses on `σ` from the list `c`; request `x` costs `if x ∈ c then 0 else 1` |
| `σ.toFinset` | the set of distinct pages of `σ` |
| a phase | a window `φ` with at most `k` distinct pages, counting the page `p` requested just before it |

**Why it matters.** Part (1) says LRU is a *marking algorithm*: inside a phase it never evicts a page
the phase has requested, so it misses at most once per new page. That is the step Sleator and Tarjan
use to show LRU is `k`-competitive. Part (2), from the empty list, says LRU has only compulsory
misses while the working set fits. With `k = 2`, the window `[2, 3, 2, 1]` after page `1` has two
pages besides `1` (three counting `1`, more than `k = 2`), and LRU misses 3 times there, more than
its 2 new pages: the card hypothesis is needed.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`, `have`, `apply` or `exact`. It says what
changes (**goal**, **context**, or **goal list**), lists the placeholders with their types, then
shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : List α → Prop`, `P : Finset α → Prop` or `P : ℕ → Prop`). The
  step changes only the part inside `P (…)`, wherever it sits in a larger goal. `G` is any goal the
  step does not touch.
- Placeholders are written as Lean binders. `{α : Type}` is any type; `[DecidableEq α]` asks that
  equality on `α` be decidable (true for `ℕ`, `Fin n`, and the pages of this problem).
- Two goals after one step are written `⊢ G₁` \| `⊢ G₂`, worked on in that order.
- The simulator entries (R22, W3) use E168's unbounded cache `coldMisses seen σ`, not LRU; `twice l`
  (R3) is `l ++ l`, a stand-in for any definition you unfold.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `List.take k l` | the first `k` elements of `l` (all of `l` if it is shorter) |
| `l.erase x` | `l` with its first `x` removed (`l` itself if `x ∉ l`) |
| `x :: A.erase x ++ R'` | `(x :: A.erase x) ++ R'`: `::` binds tighter than `++`, so Lean prints no brackets |
| `l.Perm l'` | `l'` is a rearrangement of `l` (same elements, same multiplicities) |
| `l.Nodup` | `l` has no repeated element |
| `l.toFinset` | the set of elements of `l`; `[].toFinset` is `∅` |
| `insert x s` | the set `s ∪ {x}` |
| `s \ t` | the elements of `s` not in `t` |
| `s.erase x` | the set `s` without `x` |
| `s.card` | the number of elements of the finite set `s` |
| `∀ (A R : List α), A.Nodup → …` | milestone 4's statement: for every prefix and tail |
| `case pos`, `case neg` | the two goals after `by_cases` or `split_ifs`: condition true, condition false |
| `h✝` | a hypothesis Lean named for you; you cannot refer to it by that name |

---

## Part 1 · `take_fit` (milestone)

Statement: `A.length ≤ k → (A ++ R).take k = A ++ R.take (k - A.length)`. A prefix that fits survives
`take k` whole; only the tail is cut.

**R1 · `List.take_append`** changes the **goal**. The lemma is
`take i (l₁ ++ l₂) = take i l₁ ++ take (i - l₁.length) l₂`. Placeholders: `{α : Type} (i : ℕ)
(l₁ l₂ : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.take i (l₁ ++ l₂))` | `⊢ P (List.take i l₁ ++ List.take (i - l₁.length) l₂)` |

**R2 · `List.take_of_length_le`** changes the **goal list**. The lemma is
`l.length ≤ i → take i l = l`. `rw [List.take_of_length_le]` rewrites and adds the premise as a
second goal; `rw [List.take_of_length_le h]` with `h : l.length ≤ i` adds none. Placeholders:
`{α : Type} (i : ℕ) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.take i l)` | `⊢ P l` \| `⊢ l.length ≤ i` |

A milestone used in `rw` behaves the same way: `rw [take_fit]` without its `h` leaves
`… .length ≤ k` as a goal (Parts 2 and 3).

**W1.** On `(A ++ R).take (A.length + 2) = A ++ R.take 2`: R1, R2 with `(by omega)`, then
`Nat.add_sub_cancel_left` turns `A.length + 2 - A.length` into `2`:

```lean-goal
⊢ List.take (A.length + 2) (A ++ R) = A ++ List.take 2 R
⊢ List.take (A.length + 2) A ++ List.take (A.length + 2 - A.length) R = A ++ List.take 2 R
⊢ A ++ List.take (A.length + 2 - A.length) R = A ++ List.take 2 R
```

---

## Part 2 · `step_hit` (milestone)

Statement: if `x ∈ A` and `A.length ≤ k`, then `lruStep k (A ++ R) x = (x :: A.erase x) ++ R'` for some
`R'`. A hit on the prefix moves `x` to the front of the prefix and only cuts the tail.

**R3 · `rw [twice]`** changes the **goal**: a defined name, applied to its arguments, becomes its body.
In the exercise: `rw [lruStep]`. Placeholders: `(l : List ℕ)`, `twice l = l ++ l`.

| Before | After |
|---|---|
| `⊢ P (twice l)` | `⊢ P (l ++ l)` |

**R4 · `List.erase_append_left`** changes the **goal**. The lemma is
`a ∈ l₁ → (l₁ ++ l₂).erase a = l₁.erase a ++ l₂`: write `rw [List.erase_append_left _ ha]`. Placeholders:
`{α : Type} [DecidableEq α] (a : α) (l₁ l₂ : List α) (ha : a ∈ l₁)`.

| Before | After |
|---|---|
| `⊢ P ((l₁ ++ l₂).erase a)` | `⊢ P (l₁.erase a ++ l₂)` |

**R5 · `rw [← List.cons_append]`** changes the **goal**. The lemma is `a :: l₁ ++ l₂ = a :: (l₁ ++ l₂)`
(left side: `(a :: l₁) ++ l₂`); right to left it regroups, so that the prefix `a :: l₁` is the left
argument of `++` and milestone 1 matches. Placeholders: `{α : Type} (a : α) (l₁ l₂ : List α)`.

| Before | After |
|---|---|
| `⊢ P (a :: (l₁ ++ l₂))` | `⊢ P (a :: l₁ ++ l₂)` |

**R6 · `have hp := List.perm_cons_erase ha`** changes the **context**. The lemma is
`a ∈ l → l.Perm (a :: l.erase a)`: moving `a` to the front only rearranges `l`. Placeholders:
`{α : Type} [DecidableEq α] (a : α) (l : List α) (ha : a ∈ l)`.

| Before | After |
|---|---|
| `⊢ G` | `hp : l.Perm (a :: l.erase a) ⊢ G` |

**R7 · `List.Perm.length_eq`** changes the **goal**. The lemma is `l₁.Perm l₂ → l₁.length = l₂.length`;
write `hp.length_eq`, and `rw [← hp.length_eq]` to replace `l₂.length` by `l₁.length`. Placeholders:
`{α : Type} (l₁ l₂ : List α) (hp : l₁.Perm l₂)`.

| Before | After |
|---|---|
| `⊢ P l₂.length` | `⊢ P l₁.length` |

---

## Part 3 · `step_miss` (milestone)

Statement: if `x ∉ A` and `(x :: A).length ≤ k`, then `lruStep k (A ++ R) x = (x :: A) ++ R'` for some
`R'`. Whether `x` is in the tail or nowhere, the erase acts on the tail only.

**R8 · `List.erase_append_right`** changes the **goal**. The lemma is
`a ∉ l₁ → (l₁ ++ l₂).erase a = l₁ ++ l₂.erase a`. Placeholders: as R4, with `(ha : a ∉ l₁)`.

| Before | After |
|---|---|
| `⊢ P ((l₁ ++ l₂).erase a)` | `⊢ P (l₁ ++ l₂.erase a)` |

**W2.** Erasing keeps the prefix shape on either side: with `a ∈ A`, `refine ⟨R, ?_⟩` then R4 proves
`∃ R', (A ++ R).erase a = A.erase a ++ R'`; with `a ∉ A`, `refine ⟨R.erase a, ?_⟩` then R8 proves
`∃ R', (A ++ R).erase a = A ++ R'`.

```lean-goal
⊢ ∃ R', (A ++ R).erase a = A.erase a ++ R'
⊢ (A ++ R).erase a = A.erase a ++ R
```

---

## Part 4 · `phase_gen` (milestone)

Statement: for every prefix `A` without repeats and every tail `R`, if
`(A.toFinset ∪ φ.toFinset).card ≤ k` then
`lruMisses k (A ++ R) φ + A.length ≤ (A.toFinset ∪ φ.toFinset).card`. The SKELETON's table shows the
invariant on `[2, 3, 2, 1]` from `[1, 8, 9]` with `k = 3`: the prefix grows by one page per miss,
moves a page to its front on a hit, and the tail shrinks; `take 3` never cuts into the prefix.

### Induction for every prefix

**R9 · `induction φ with | nil => ?_ | cons x φ ih => ?_`** changes the **goal list**: one goal for
`[]` and one for `x :: φ`, which has `ih`. Because the statement starts with `∀ A`, so does `ih`: it can
be used at the new prefix and tail after one request. Placeholders: `{α : Type}
(Q : List α → List α → Prop) (φ : List α)`.

| Before | After |
|---|---|
| `⊢ ∀ (A : List α), Q A φ` | `⊢ ∀ (A : List α), Q A []` \| `ih : ∀ (A : List α), Q A φ ⊢ ∀ (A : List α), Q A (x :: φ)` |

**R10 · `intro A hA`** changes the **context and the goal**: it names the variable of `∀ A` and the
premise of `→`. Placeholders: `{α : Type} (Q S : List α → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ (A : List α), Q A → S A` | `A : List α, hA : Q A ⊢ S A` |

**W3.** E168's unbounded cache misses at most once per request, from any `seen`. The statement starts
with `∀ seen`, and the `ih` is used at `x :: seen`, the state after the first request (R9, R10, then
`have := ih (x :: seen)`, R22 and `List.length_cons`, then R26 and R27):

```lean-goal
⊢ ∀ (seen : List ℕ), coldMisses seen (x :: σ) ≤ (x :: σ).length
⊢ coldMisses seen (x :: σ) ≤ (x :: σ).length
⊢ (if x ∈ seen then 0 else 1) + coldMisses (x :: seen) σ ≤ σ.length + 1
```

### Lengths and cards

**R11 · `List.toFinset_card_of_nodup`** changes the **goal**. The lemma is
`l.Nodup → l.toFinset.card = l.length`: without repeats, the length counts distinct elements. Right
to left, `rw [← List.toFinset_card_of_nodup hl]` turns a length into a card. Placeholders:
`{α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup)`.

| Before | After |
|---|---|
| `⊢ P l.length` | `⊢ P l.toFinset.card` |

**R12 · `refine le_trans ?_ h`** changes the **goal**: to prove `a ≤ c` from `h : b ≤ c`, prove `a ≤ b`.
`exact le_trans h₁ h₂` does it in one step when you have both. Placeholders: `(a b c : ℕ)`.

| Before | After |
|---|---|
| `h : b ≤ c ⊢ a ≤ c` | `⊢ a ≤ b` |

**R13 · `apply Finset.card_le_card`** changes the **goal**. The lemma is `s ⊆ t → s.card ≤ t.card`; as a
term, `Finset.card_le_card hst` is the inequality. Placeholders: `{α : Type} (s t : Finset α)`.

| Before | After |
|---|---|
| `⊢ s.card ≤ t.card` | `⊢ s ⊆ t` |

**R14 · `Finset.subset_union_left`** **closes** `s ⊆ s ∪ t`. Its sets are implicit: Lean finds them from
the goal. Placeholders: `{α : Type} [DecidableEq α] (s t : Finset α)`.

| Before | After |
|---|---|
| `⊢ s ⊆ s ∪ t` | no goals |

**R15 · `List.toFinset_cons`** changes the **goal**: `(a :: l).toFinset = insert a l.toFinset`.
Placeholders: `{α : Type} [DecidableEq α] (a : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (a :: l).toFinset` | `⊢ P (insert a l.toFinset)` |

**R16 · `rw [Finset.union_insert] at hk ⊢`** changes a **hypothesis and the goal**. The lemma is
`s ∪ insert a t = insert a (s ∪ t)`. `at hk ⊢` rewrites both at once. Placeholders:
`{α : Type} [DecidableEq α] (a : α) (s t : Finset α)`.

| Before | After |
|---|---|
| `hk : (s ∪ insert a t).card ≤ k ⊢ P (s ∪ insert a t)` | `hk : (insert a (s ∪ t)).card ≤ k ⊢ P (insert a (s ∪ t))` |

### Hit or miss

**R17 · `by_cases hx : a ∈ l`** changes the **goal list**: the same goal twice, first with `hx : a ∈ l`,
then with `hx : a ∉ l`. Placeholders: `{α : Type} (a : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ G` | `hx : a ∈ l ⊢ G` \| `hx : a ∉ l ⊢ G` |

**R18 · `obtain ⟨R', hR'⟩ := h`** changes the **context**: `h : ∃ R', Q R'` becomes a witness `R'` and
the fact `hR'` about it. In the exercise `h` is a milestone applied to its arguments:
`obtain ⟨R', hR'⟩ := step_hit k A R x hx hlen`. Placeholders: `{α : Type} (Q : List α → Prop)`.

| Before | After |
|---|---|
| `h : ∃ R', Q R' ⊢ G` | `R' : List α, hR' : Q R' ⊢ G` |

**R19 · `List.toFinset_eq_of_perm`** changes the **goal**. The lemma is
`l₁.Perm l₂ → l₁.toFinset = l₂.toFinset`; write `List.toFinset_eq_of_perm _ _ hp`, and `.symm` to turn
it around. Placeholders: `{α : Type} [DecidableEq α] (l₁ l₂ : List α) (hp : l₁.Perm l₂)`.

| Before | After |
|---|---|
| `⊢ P l₂.toFinset` | `⊢ P l₁.toFinset` |

**R20 · `Finset.insert_eq_of_mem`** changes the **goal**. The lemma is `a ∈ s → insert a s = s`. When
`s` is built from `l.toFinset` and you have `ha : a ∈ l`, prove the premise inline:
`rw [Finset.insert_eq_of_mem (by simp [ha])]`. Placeholders:
`{α : Type} [DecidableEq α] (a : α) (l : List α) (t : Finset α)`.

| Before | After |
|---|---|
| `ha : a ∈ l ⊢ P (insert a (l.toFinset ∪ t))` | `⊢ P (l.toFinset ∪ t)` |

**R21 · `List.Perm.nodup`** **closes** `l₂.Nodup` from `hp : l₁.Perm l₂` and `hl : l₁.Nodup`: write
`hp.nodup hl`. Placeholders: `{α : Type} (l₁ l₂ : List α)`.

| Before | After |
|---|---|
| `⊢ l₂.Nodup` | no goals |

**R22 · `rw [coldMisses]`** changes the **goal**: a simulator defined by pattern matching, applied to
`x :: σ`, serves one request. `rw` uses the equation whose pattern matches. In the exercise:
`rw [lruMisses]`. Placeholders: `(seen σ : List ℕ) (x : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (coldMisses seen (x :: σ))` | `⊢ P ((if x ∈ seen then 0 else 1) + coldMisses (x :: seen) σ)` |

**R23 · `rw [if_pos hc]`, `rw [if_neg hc]`** change the **goal**: an `if` whose condition is known
becomes its branch. `if_pos : c → (if c then a else b) = a`, `if_neg : ¬c → (if c then a else b) = b`.
The condition may be proved inline: `if_pos (by simp [hx])`. Placeholders: `(c : Prop) [Decidable c]
(a b : ℕ)`.

| Before | After |
|---|---|
| `hc : c ⊢ P (if c then a else b)` | `⊢ P a` |

**R24 · `Finset.insert_union`** changes the **goal**: `insert a s ∪ t = insert a (s ∪ t)`. It is the
mirror of R16: R16 moves an `insert` out of the right set, R24 out of the left one. Placeholders:
`{α : Type} [DecidableEq α] (a : α) (s t : Finset α)`.

| Before | After |
|---|---|
| `⊢ P (insert a s ∪ t)` | `⊢ P (insert a (s ∪ t))` |

**R25 · `List.Nodup.cons`** **closes** `(a :: l).Nodup` from `ha : a ∉ l` and `hl : l.Nodup`: write
`hl.cons ha`. Placeholders: `{α : Type} (a : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ (a :: l).Nodup` | no goals |

**R26 · `split_ifs`** changes the **goal list**: an `if c` in the goal becomes two goals, one with the
condition true, one with it false (the condition goes into the context as `h✝`). Use it when the
condition is not known, as for `x ∈ A ++ R` on a miss: `x` may still sit in the tail. Placeholders:
`(c : Prop) [Decidable c] (n m : ℕ)`.

| Before | After |
|---|---|
| `⊢ (if c then 0 else 1) + n ≤ m` | `⊢ 0 + n ≤ m` \| `⊢ 1 + n ≤ m` |

**R27 · `omega`** **closes** linear arithmetic over `ℕ` from the hypotheses. A term it does not
understand (`lruMisses …`, `s.card`) counts as one unknown, the same unknown wherever it is written
the same way.

| Before | After |
|---|---|
| `h1 : m + n ≤ s.card, h2 : s.card ≤ n + 1 ⊢ m ≤ 1` | no goals |

**W4.** What a permutation keeps, on `a :: l.erase a` (R6, then R7, R21, R19 on the three goals):

```lean-goal
⊢ (a :: l.erase a).length = l.length ∧ (a :: l.erase a).Nodup ∧ (a :: l.erase a).toFinset = l.toFinset
⊢ (a :: l.erase a).length = l.length
⊢ (a :: l.erase a).Nodup
⊢ (a :: l.erase a).toFinset = l.toFinset
```

---

## Part 5 · `new_pages` (milestone)

Statement: for every list `c`, `(σ.toFinset \ c.toFinset).card ≤ lruMisses k c σ`: a page of `σ` that is
not in the list costs at least one miss. This is M316's argument with LRU instead of `Run`. The new
fact is `hC`: LRU's list after a step holds only `x` and pages of `c`.

**R28 · `List.mem_toFinset`** changes a **hypothesis** (or the goal): `a ∈ l.toFinset ↔ a ∈ l`.
Placeholders: `{α : Type} [DecidableEq α] (a : α) (l : List α)`.

| Before | After |
|---|---|
| `hy : a ∈ l.toFinset ⊢ G` | `hy : a ∈ l ⊢ G` |

**R29 · `List.mem_of_mem_take`** **closes** `a ∈ l` from `hy : a ∈ List.take i l`: what `take` keeps was
in the list. Placeholders: `{α : Type} (a : α) (i : ℕ) (l : List α)`.

| Before | After |
|---|---|
| `hy : a ∈ List.take i l ⊢ a ∈ l` | no goals |

**R30 · `rcases List.mem_cons.1 h with h | h`** changes the **goal list and the context**: membership in
`b :: l` is `a = b ∨ a ∈ l`, one goal per case. Placeholders: `{α : Type} (a b : α) (l : List α)`.

| Before | After |
|---|---|
| `h : a ∈ b :: l ⊢ G` | `h : a = b ⊢ G` \| `h : a ∈ l ⊢ G` |

**R31 · `List.mem_of_mem_erase`** **closes** `a ∈ l` from `h : a ∈ l.erase b`. Placeholders:
`{α : Type} [DecidableEq α] (a b : α) (l : List α)`.

| Before | After |
|---|---|
| `h : a ∈ l.erase b ⊢ a ∈ l` | no goals |

**R32 · `Finset.insert_sdiff_of_mem`** changes the **goal**. The lemma is
`a ∈ t → insert a s \ t = s \ t`: a page already in the cache is not new. Write
`rw [Finset.insert_sdiff_of_mem _ ha]`. Placeholders: `{α : Type} [DecidableEq α] (a : α)
(s t : Finset α) (ha : a ∈ t)`.

| Before | After |
|---|---|
| `ha : a ∈ t ⊢ P (insert a s \ t)` | `⊢ P (s \ t)` |

**R33 · `Finset.sdiff_subset_sdiff`** **closes** an inclusion between differences. The lemma is
`s ⊆ t → v ⊆ u → s \ u ⊆ t \ v`: removing a smaller set leaves more. Use
`Finset.sdiff_subset_sdiff (Finset.Subset.refl s) hvu` for the same `s` on both sides. Placeholders:
`{α : Type} [DecidableEq α] (s u v : Finset α)`.

| Before | After |
|---|---|
| `hvu : v ⊆ u ⊢ s \ u ⊆ s \ v` | no goals |

**R34 · `intro y hy`, `simp only [Finset.mem_sdiff, Finset.mem_insert] at hy h ⊢`, `tauto`** (M316)
changes the **goal** step by step: an inclusion becomes a statement about one element `y`, the
membership lemmas turn it into `∧`, `∨`, `¬`, and `tauto` closes it by propositional logic. A
hypothesis about all elements, such as `hC`, must first be specialised to `y` (`have h := @hC y`, or
`have h := hut y` here) so that `simp only` and `tauto` see it. In the exercise, add `List.mem_toFinset`
to the `simp only`. Placeholders: `{α : Type} [DecidableEq α] (a : α) (s t u : Finset α)`.

| Before | After `intro y hy` | After `have`, `simp only` |
|---|---|---|
| `⊢ s \ t ⊆ insert a (s \ u)` | `hy : y ∈ s \ t ⊢ y ∈ insert a (s \ u)` | `h : y ∈ u → y = a ∨ y ∈ t, hy : y ∈ s ∧ y ∉ t ⊢ y = a ∨ y ∈ s ∧ y ∉ u` |

**R35 · `have h2 := Finset.card_insert_le a s`** changes the **context**: `(insert a s).card ≤ s.card + 1`.
Placeholders: `{α : Type} [DecidableEq α] (a : α) (s : Finset α)`.

| Before | After |
|---|---|
| `⊢ G` | `h2 : (insert a s).card ≤ s.card + 1 ⊢ G` |

---

## Part 6 · `lru_phase_bound`

Statement: if `(insert p φ.toFinset).card ≤ k`, then `lruMisses k (p :: ℓ) φ ≤ (φ.toFinset.erase p).card`.
Milestone 4 with the prefix `[p]` and the tail `ℓ` gives a bound by the card of `insert p φ.toFinset`;
it remains to relate that card to the card of `φ.toFinset.erase p`.

**R36 · `simp at h1`** changes the **context**: it simplifies `h1` (`[a] ++ l` → `a :: l`,
`[].length` → `0`, `∅ ∪ s` → `s`, `s \ ∅` → `s`, `n + 1 ≤ m` → `n < m`). `simpa using h` proves the goal
from `h` once both are simplified; use it for milestone 4's card premise. Placeholders:
`{α : Type} [DecidableEq α] (a : α) (l : List α) (s : Finset α)`.

| Before | After |
|---|---|
| `h1 : (a :: l).length + 0 ≤ (∅ ∪ s).card ⊢ l.length < s.card` | `h1 : l.length < s.card ⊢ l.length < s.card` |

**R37 · `Finset.mem_insert_self`** **closes** `a ∈ insert a s`; written `Finset.mem_insert_self a s`.

| Before | After |
|---|---|
| `⊢ a ∈ insert a s` | no goals |

**R38 · `have h2 := Finset.card_erase_add_one ha`** changes the **context**. The lemma is
`a ∈ s → (s.erase a).card + 1 = s.card`. Placeholders: `{α : Type} [DecidableEq α] (a : α)
(s : Finset α) (ha : a ∈ s)`.

| Before | After |
|---|---|
| `ha : a ∈ s ⊢ G` | `h2 : (s.erase a).card + 1 = s.card ⊢ G` |

**R39 · `Finset.erase_insert_eq_erase`** changes the **goal** (or, with `at h2`, a hypothesis):
`(insert a s).erase a = s.erase a`. Placeholders: `{α : Type} [DecidableEq α] (a : α) (s : Finset α)`.

| Before | After |
|---|---|
| `⊢ P ((insert a s).erase a)` | `⊢ P (s.erase a)` |

R38 on R37 for the set `insert p φ.toFinset`, then R39, gives the card relation without asking whether
`p ∈ φ`.

---

## Part 7 · `lru_compulsory_only`

Statement: if `σ.toFinset.card ≤ k`, then `lruMisses k [] σ = σ.toFinset.card`. No new entries: milestone 4
with `A = []`, `R = []` is the upper bound, milestone 5 at `c = []` the lower bound; R36 cleans both,
and R27 combines them.

---

## Traps

- Inducting on the spec statements directly fails: after one request the list is no longer `p :: ℓ`,
  and the `ih` is about the old start state. Generalize first (milestone 4 for every `A R`), as M317
  did with the state the loop returns to.
- `induction φ` on a statement whose `∀ A R` you already introduced gives an `ih` for the fixed `A R`
  only. Keep the `∀` in the statement and `intro` inside each case (R9, R10).
- The prefix must have no repeats: without `A.Nodup`, `A.length` can exceed the number of A's pages,
  and the bound fails in the `nil` case.
- On a miss against the prefix, `x` may still be in the tail `R`, so the cost `if x ∈ A ++ R` is not
  known: split it (R26) rather than rewrite it. On a hit it is known (R23 with `simp [hx]`).
- `rw [take_fit]` without its fact leaves the length premise for the NEW prefix as a second goal
  (`(x :: A.erase x).length ≤ k`), not for `A`; R6 and R7 bridge the two.
- `(insert p s).card` is `(s.erase p).card + 1` whether or not `p ∈ s`, but no single lemma says so;
  go through `(insert p s).erase p` (R37–R39).
- The window must fit: with `k = 2`, from `[1, 8]` the window `[2, 3, 2, 1]` costs 3 misses against 2
  new pages. Nothing in the proof works without `hk`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a prefix that fits survives `take` | `rw [List.take_append, List.take_of_length_le h]` | R1, R2 |
| unfold a definition / serve one request | `rw [lruStep]` / `rw [lruMisses]` | R3, R22 |
| erase inside / outside the prefix | `rw [List.erase_append_left _ hx]` / `rw [List.erase_append_right _ hx]` | R4, R8 |
| regroup `x :: (B ++ R)` | `rw [← List.cons_append]` | R5 |
| `x` to the front is a permutation | `have hp := List.perm_cons_erase hx` | R6 |
| what a permutation keeps | `hp.length_eq`, `hp.nodup hA`, `List.toFinset_eq_of_perm _ _ hp` | R7, R21, R19 |
| induction for every prefix | `induction φ with \| nil => ?_ \| cons x φ ih => ?_`, then `intro A R hA hk` | R9, R10 |
| length ↔ card without repeats | `rw [← List.toFinset_card_of_nodup hA]` | R11 |
| card of a part ≤ card of the union | `le_trans (Finset.card_le_card Finset.subset_union_left) hk` | R12–R14 |
| pages of `x :: φ` | `rw [List.toFinset_cons]` | R15 |
| `insert` out of a union | `rw [Finset.union_insert]` / `rw [Finset.insert_union]` | R16, R24 |
| hit or miss | `by_cases hx : x ∈ A` | R17 |
| open a milestone's `∃` | `obtain ⟨R', hR'⟩ := step_hit k A R x hx hlen` | R18 |
| `insert` of a known page | `rw [Finset.insert_eq_of_mem (by simp [hx])]` | R20 |
| known / unknown `if` | `rw [if_pos (by simp [hx])]` / `split_ifs` | R23, R26 |
| extend a list without repeats | `hA.cons hx` | R25 |
| linear arithmetic | `omega` | R27 |
| where a page of `lruStep` comes from | `List.mem_toFinset`, `List.mem_of_mem_take`, `List.mem_cons`, `List.mem_of_mem_erase` | R28–R31 |
| a known page is not new | `rw [Finset.insert_sdiff_of_mem _ hxC]` | R32 |
| smaller cache, more new pages | `Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hC` | R33 |
| an inclusion, element by element | `intro y hy`, `simp only [...]` at `hy`, `h` and the goal, `tauto` | R34 |
| card of `insert` | `Finset.card_insert_le x s` | R35 |
| clean up a milestone's instance | `simp at h1`, `simpa using h` | R36 |
| `card (s.erase p) + 1 = card (insert p s)` | `Finset.card_erase_add_one (Finset.mem_insert_self p s)`, then `rw [Finset.erase_insert_eq_erase] at h2` | R37–R39 |
| see the state | infoview | |
