# H197 · 1F1B: a valid stage order with at most p − s activations in flight: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `intro`, `exact`, `have`, `simp`, `rw`, lists and
`List.range`, natural numbers. The pipeline picture of M329 (stages, microbatches, the bubble).
**New here:** prefixes of lists (`List.take`) split at `++`, counting with `List.countP`, `List.flatMap`,
permutations (`List.Perm`), induction on the number of steady pairs, `omega` with `min` and ℕ
subtraction, and the activation-memory bound of the 1F1B schedule:

Pipeline training runs a forward and a backward pass of every microbatch on every stage. A forward
stores its activation on the stage until the matching backward has used it, so the memory a stage needs
is the largest number of forwards done minus backwards done over all prefixes of its op order. GPipe
runs all m forwards first and holds m activations. 1F1B (PipeDream-flush) starts backwards as soon as it
can: stage s runs w = min (p − s) m forwards, then alternates one backward and one forward, then drains
the w backwards still owed. For p = 4 stages, stage s = 1 and m = 6 microbatches (w = 3):

```
j (ops done)     0   1   2   3   4   5   6   7   8   9   10  11  12
op just run          F0  F1  F2  B0  F3  B1  F4  B2  F5  B3  B4  B5
1F1B inflight    0   1   2   3   2   3   2   3   2   3   2   1   0
GPipe inflight   0   1   2   3   4   5   6   5   4   3   2   1   0
```

The exercise proves that the 1F1B order runs every op once, never runs `B k` before `F k`, and stays
between 0 and w ≤ p − s, which it reaches, while GPipe reaches m. (Only the op order of one stage is
modeled, not the timing of the messages between stages.)

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P`, `Q` and `G` stand for "the rest of your goal". The step changes only the part shown inside `P (…)`.
- Placeholders are written as Lean binders: `{α : Type}` is any type, `(l₁ l₂ : List α)` lists of it,
  `(p : α → Bool)` a test on elements, `(f : ℕ → List β)` a function that makes a list from an index.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Op.F k`, `Op.B k` | the forward and the backward of microbatch `k` on this stage |
| `List.take j l` | the first `j` elements of `l` (all of `l` if `j ≥ l.length`) |
| `l.length` | the number of elements of `l` |
| `List.countP p l` | how many elements `x` of `l` have `p x = true` |
| `↑n`, `↑(min j w)` | the natural number `n` cast to `ℤ` (`inflight` is an integer) |
| `List.range n` | the list `[0, 1, …, n − 1]` |
| `List.map f l` | `f` applied to every element of `l` |
| `List.flatMap f l` | the lists `f x`, one for each `x` in `l`, joined in order |
| `[a, b]`, `a :: l` | a written-out list; `l` with `a` in front |
| `l₁ ++ l₂` | `l₁` followed by `l₂`; `a ++ b ++ c` means `(a ++ b) ++ c` |
| `l₁.Perm l₂` | `l₂` is a reordering of `l₁`: the same elements, each as often |
| `g ∘ f` | the function `x ↦ g (f x)` |
| `∃ a < r, Q a` | there is an `a` with `a < r` and `Q a` |
| `j - w` | subtraction in `ℕ`: it stops at 0, so `2 - 5 = 0`. `omega` knows this (R13) |
| `h✝` | a hypothesis whose name was reused, so it can no longer be named |
| `case succ`, `case refine_2`, `case pos`, `case inl` | goal names after `induction`, `refine`, `by_cases`, `rcases` |

---

## Part 1 · `inflight_append` (milestone 1)

Statement: the activations held after `l₁ ++ l₂` are those after `l₁` plus those after `l₂`.

**R1 · `rw [List.countP_append]`** changes the **goal**: a count over an append is the sum of the two counts.
The lemma is `List.countP p (l₁ ++ l₂) = List.countP p l₁ + List.countP p l₂`. Placeholders:
`{α : Type} (p : α → Bool) (l₁ l₂ : List α)`. Use it as `simp only [inflight, List.countP_append]`.

| Before | After |
|---|---|
| `⊢ P (List.countP p (l₁ ++ l₂))` | `⊢ P (List.countP p l₁ + List.countP p l₂)` |

**R2 · `push_cast`** changes the **goal**: it moves casts ℕ → ℤ inward, so `↑(a + b)` becomes `↑a + ↑b`.
After it, `ring` sees the counts as plain unknowns. Placeholders: `(a b : ℕ)`, a goal in `ℤ`.

| Before | After |
|---|---|
| `⊢ P ↑(a + b)` | `⊢ P (↑a + ↑b)` |

---

## Part 2 · `steady_succ` (milestone 2)

Statement: `steady w (r + 1)` is `steady w r` followed by the pair `[B r, F (w + r)]`. Induction on `r`
peels this last pair off.

**R3 · `rw [List.range_succ]`, then `rw [List.flatMap_append]`** change the **goal**:
`List.range (n + 1) = List.range n ++ [n]`, and a flatMap over `xs ++ ys` is the two flatMaps appended.
Placeholders: `{β : Type} (f : ℕ → List β) (n : ℕ)`. Inside a definition, write
`simp only [steady, List.range_succ, List.flatMap_append]`.

| Before | After `List.range_succ` | After `List.flatMap_append` |
|---|---|---|
| `⊢ P (List.flatMap f (List.range (n + 1)))` | `⊢ P (List.flatMap f (List.range n ++ [n]))` | `⊢ P (List.flatMap f (List.range n) ++ List.flatMap f [n])` |

A flatMap over `[n]` is `f n ++ []`. When `f n` is a written-out list such as `[x, y]`, that is `[x, y]` by
definition and `rfl` closes the goal.

### Worked combination (W1, on an object that is not the exercise's)

**W1: one more block adds its opens to the count.** In `guide.lean`, `trip r` is `r` blocks
`[true, true, false]` of brackets (`true` opens), and the claim is that block `r` adds 2 to the count of
opens, cast to `ℤ`. One `simp only [trip, List.range_succ, List.flatMap_append, List.countP_append]` does
R3 and R1 together; `push_cast` (R2) splits the cast; the count of the written-out last block is `2` by
definition, so `rfl` closes it:

```lean-goal
⊢ ↑(List.countP id (trip (r + 1))) = ↑(List.countP id (trip r)) + 2
⊢ ↑(List.countP id (List.flatMap (fun x => [true, true, false]) (List.range r)) + List.countP id (List.flatMap (fun x => [true, true, false]) [r])) = ↑(List.countP id (List.flatMap (fun x => [true, true, false]) (List.range r))) + 2
⊢ ↑(List.countP id (List.flatMap (fun x => [true, true, false]) (List.range r))) + ↑(List.countP id (List.flatMap (fun x => [true, true, false]) [r])) = ↑(List.countP id (List.flatMap (fun x => [true, true, false]) (List.range r))) + 2
```

---

## Part 3 · `steady_inflight` (milestone 3)

Statement: the whole steady phase holds 0 activations more than before it, and every prefix of it −1 or 0.
Each pair (B k, F (w + k)) first frees one activation, then stores one.

### Induction and splitting

**R4 · `induction r with | zero => ?_ | succ r ih => ?_`** changes the **goal list**: one goal for `0`, one
for `r + 1` with the induction hypothesis `ih`. A hypothesis that mentions `r` (here `hq : Q r`) is carried
into both cases, and `ih` gets it as a premise. Placeholders: `(P Q : ℕ → Prop) (r : ℕ)`. Write each case's
tactics after `=>`, or `?_` there and a `·` block per case below.

| Before | After |
|---|---|
| `hq : Q r ⊢ P r` | `hq : Q 0 ⊢ P 0`, `ih : Q r → P r, hq : Q (r + 1) ⊢ P (r + 1)` |

**R5 · `obtain ⟨h0, hj⟩ := h`** changes the **context**: a hypothesis `A ∧ B` becomes two hypotheses.
Placeholders: `(A : Prop) (B : ℕ → Prop)`.

| Before | After |
|---|---|
| `h : A ∧ ∀ (j : ℕ), B j ⊢ G` | `h0 : A, hj : ∀ (j : ℕ), B j ⊢ G` |

**R6 · `refine ⟨?_, fun j => ?_⟩`** changes the **goal list**: `A ∧ ∀ j, B j` becomes `A` and `B j`, with
`j` in the context. The same shape gives witnesses: `refine ⟨⟨x, ?_⟩, ⟨y, ?_⟩⟩` on
`(∃ i, Q i) ∧ ∃ i, R i` leaves `Q x` and `R y`. Placeholders: `(A : Prop) (B : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ A ∧ ∀ (j : ℕ), B j` | `⊢ A`, `j : ℕ ⊢ B j` |

### Prefixes of an append

**R7 · `rw [List.take_append]`** changes the **goal**: a prefix of `l₁ ++ l₂` is a prefix of `l₁` followed
by a prefix of `l₂` of length `j - l₁.length` (0 when the prefix ends inside `l₁`). The lemma is
`List.take i (l₁ ++ l₂) = List.take i l₁ ++ List.take (i - l₁.length) l₂`. `List.length_append` turns
`(l₁ ++ l₂).length` into a sum. Placeholders: `{α : Type} (l₁ l₂ : List α) (j : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (List.take j (l₁ ++ l₂))` | `⊢ P (List.take j l₁ ++ List.take (j - l₁.length) l₂)` |
| `⊢ P (l₁ ++ l₂).length` | `⊢ P (l₁.length + l₂.length)` |

**R8 · `by_cases hle : a ≤ b`** changes the **goal list**: the same goal twice, once with `hle : a ≤ b`
and once with `hle : ¬a ≤ b`. Placeholders: `(a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ G` | `hle : a ≤ b ⊢ G`, `hle : ¬a ≤ b ⊢ G` |

**R9 · `rw [Nat.sub_eq_zero_of_le hab]`** changes the **goal**. The lemma is `a ≤ b → a - b = 0`: here it
turns the second `take`'s length into 0. Placeholders: `(a b : ℕ) (hab : a ≤ b)`.

| Before | After |
|---|---|
| `hab : a ≤ b ⊢ P (a - b)` | `⊢ P 0` |

**R10 · `rw [List.take_of_length_le hi]`** changes the **goal**. The lemma is
`l.length ≤ i → List.take i l = l`: a prefix at least as long as the list is the whole list. Write
`List.take_of_length_le (by omega)` to prove the side condition on the spot: `rw` first finds the
`take` it rewrites, and only then runs `by omega`, on `l.length ≤ i` with `l` and `i` filled in. The same
holds for `rw [Nat.sub_eq_zero_of_le (by omega)]` (R9). If you prefer to see the side condition, write it
as a `have` first: `have e : List.take i l = l := List.take_of_length_le (by omega)`, then `rw [e]`.
Placeholders:
`{α : Type} (l : List α) (i : ℕ)`.

| Before | After |
|---|---|
| `hi : l.length ≤ i ⊢ P (List.take i l)` | `⊢ P l` |

**R11 · `rcases e with _ | _ | i`** changes the **goal list**: the natural number `e` is `0`, `1`, or `i + 2`,
and every copy of `e` in the goal is replaced. `e` can be an expression such as `a - b`. Use it on how many
ops of a two-op list a prefix takes, then `simp` each goal. Placeholders: `(a b : ℕ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (a - b)` | `⊢ P 0`, `⊢ P (0 + 1)`, `i : ℕ ⊢ P (i + 1 + 1)` |

**R12 · `simpa [lemmas] using h`** **closes** the goal: it simplifies both the goal and `h` (here
`List.take 0 l = []` and `l ++ [] = l`), then uses `h`. Placeholders: `{α : Type} (l : List α)`.

| Before | After |
|---|---|
| `h : P l ⊢ P (l ++ List.take 0 l)` | closed |

**R13 · `omega`** **closes** linear arithmetic over `ℕ` and `ℤ` from the hypotheses. It knows `min`, ℕ
subtraction and casts ℕ → ℤ. Applications it does not know (`inflight l`, `f x`) are unknowns, and an
implication `j ≤ w → x = 0` is a case split it can use. A hypothesis `∃ a < w, r + a = k` (what `simp at h`
leaves after a membership in a mapped range) it takes apart by itself, so no `obtain` is needed first
(W4 ends this way). Placeholders: `(j w : ℕ) (x : ℤ)`.

| Before | After |
|---|---|
| `h1 : -1 ≤ x, h2 : j ≤ w → x = 0, hw : 0 < w ⊢ 0 ≤ ↑(min j w) + x` | closed |

### Worked combination (W2, on an object that is not the exercise's)

**W2: past a balanced list, a four-op tail stays at depth 0 to 2.** `depth l` is (opens) − (closes) of a
`List Bool`. Given `hl : depth l = 0` and `hj : l.length ≤ j`, every prefix `List.take j` of
`l ++ [true, true, false, false]` has depth between 0 and 2. There is no induction and no case split on
the length (`hj` already says the prefix covers `l`): R7 splits the `take`, R10 with `hj` makes the first
part all of `l`, R11 gives five cases for `j - l.length` (0, 1, 2, 3, or at least 4), and
`simp [depth, List.countP_append] at hl ⊢` then `omega` (R13) close each one:

```lean-goal
⊢ 0 ≤ depth (List.take j (l ++ [true, true, false, false])) ∧ depth (List.take j (l ++ [true, true, false, false])) ≤ 2
⊢ 0 ≤ depth (l ++ List.take (j - l.length) [true, true, false, false]) ∧ depth (l ++ List.take (j - l.length) [true, true, false, false]) ≤ 2
```

Milestone 3 needs more than this: an induction on r, the hypothesis split in two (R5, R6), and the other
side of the case split, a prefix that ends inside the old list (R8, R9, R12).

---

## Part 4 · `steady_fwd` (milestone 4)

Statement: for `k ≥ w`, if a prefix of the steady phase contains `B k`, it contains `F k`. `F k` is the
second op of pair `k − w`, which comes before pair `k`. It needs `0 < w`: with `w = 0`, pair `k` is
`[B k, F k]`.

### Hypotheses in the context

**R14 · `rw [e] at h ⊢`** changes the **context and the goal**: it rewrites `h` and the goal in one step.
`simp only [lemmas] at h ⊢` works the same way. Placeholders: `(a b : ℕ) (hab : a = b)`.

| Before | After |
|---|---|
| `h : P a ⊢ P a` | `h : P b ⊢ P b` |

**R15 · `simp at h`** changes the **context**: it simplifies `h`. If `h` becomes `False` (B k is in a prefix
of `[]`, or a backward is in a list of forwards), the goal is closed. Placeholders: `(a b k : ℕ)`,
`{α : Type} (x : α) (i : ℕ)`.

| Before | After |
|---|---|
| `h : k ∈ [a, b] ⊢ G` | `h : k = a ∨ k = b ⊢ G` |
| `h : x ∈ List.take i [] ⊢ G` | closed |

### Membership

**R16 · `rcases List.mem_append.1 h with h | h`** changes the **goal list**: `a ∈ l₁ ++ l₂` gives one goal
with `a ∈ l₁` and one with `a ∈ l₂`. The old `h` stays as `h✝`. Placeholders:
`{α : Type} (a : α) (l₁ l₂ : List α)`.

| Before | After |
|---|---|
| `h : a ∈ l₁ ++ l₂ ⊢ G` | `h : a ∈ l₁ ⊢ G`, `h : a ∈ l₂ ⊢ G` |

**R17 · `have h' := List.mem_of_mem_take h`** changes the **context**: what is in a prefix is in the list.
The lemma is `a ∈ List.take i l → a ∈ l`. Placeholders: `{α : Type} (a : α) (l : List α) (i : ℕ)`.

| Before | After |
|---|---|
| `h : a ∈ List.take i l ⊢ G` | `h' : a ∈ l ⊢ G` |

**R18 · `refine List.mem_append_left _ ?_`** (or `List.mem_append_right`) changes the **goal**: to show
`a ∈ l₁ ++ l₂`, show `a ∈ l₁` (or `a ∈ l₂`). Nest them for `a ++ b ++ c`. Placeholders:
`{α : Type} (a : α) (l₁ l₂ : List α)`.

| Before | After `mem_append_left` | After `mem_append_right` |
|---|---|---|
| `⊢ a ∈ l₁ ++ l₂` | `⊢ a ∈ l₁` | `⊢ a ∈ l₂` |

**R19 · `simp only [List.mem_flatMap, List.mem_range]`** changes the **goal**: an element of a flatMap over
`List.range r` comes from some index `a < r`. Give the index with `exact ⟨k, hk, by simp …⟩`.
Placeholders: `{β : Type} (f : ℕ → List β) (b : β) (r : ℕ)`.

| Before | After |
|---|---|
| `⊢ b ∈ List.flatMap f (List.range r)` | `⊢ ∃ a < r, b ∈ f a` |

---

## Part 5 · `steady_perm` (milestone 5)

Statement: the steady phase is a reordering of its backwards `B 0, …, B (r − 1)` followed by its forwards
`F w, …, F (w + r − 1)`.

**R20 · `simp only [List.map_append, List.map_cons, List.map_nil]`** changes the **goal**: `map` goes
through `++` and into a written-out list. Placeholders: `{α β : Type} (f : α → β) (l : List α) (a : α)`.

| Before | After |
|---|---|
| `⊢ P (List.map f (l ++ [a]))` | `⊢ P (List.map f l ++ [f a])` |

**R21 · `refine h12.trans ?_`** changes the **goal**: `List.Perm.trans` chains two reorderings, so with
`h12 : l₁.Perm l₂` it is enough to show `l₂.Perm l₃`. Placeholders: `{α : Type} (l₁ l₂ l₃ : List α)`.

| Before | After |
|---|---|
| `h12 : l₁.Perm l₂ ⊢ l₁.Perm l₃` | `⊢ l₂.Perm l₃` |

**R22 · `List.Perm.append_right`, `List.Perm.append_left`** change the **goal**. `h.append_right t` turns
`h : l₁.Perm l₂` into `(l₁ ++ t).Perm (l₂ ++ t)`; `refine List.Perm.append_left l ?_` drops a common
front. Combine them to use a reordering deep inside: `((h.append_left _).append_right _).trans ?_`.
Placeholders: `{α : Type} (l l₁ l₂ t t₁ t₂ : List α)`.

| Before | After |
|---|---|
| `h : l₁.Perm l₂ ⊢ (l₁ ++ t).Perm (l₂ ++ t)` | closed by `exact h.append_right t` |
| `⊢ (l ++ t₁).Perm (l ++ t₂)` | `⊢ t₁.Perm t₂` |

**R23 · `simp only [List.append_assoc]`** changes the **goal**: every `++` is regrouped to the right, so a
common front becomes visible to R22. `rw [← List.append_assoc]` regroups one to the left. Placeholders:
`{α : Type} (a b c : List α)`.

| Before | After |
|---|---|
| `⊢ P (a ++ b ++ c)` | `⊢ P (a ++ (b ++ c))` |

**R24 · `exact List.perm_middle`** **closes** the goal. The lemma is
`(l₁ ++ a :: l₂).Perm (a :: (l₁ ++ l₂))`: an element in the middle moves to the front. `[a, b]` is
`a :: [b]` and `[a] ++ l` is `a :: l`, so `exact` accepts these forms. Placeholders:
`{α : Type} (a b : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ (l ++ [a, b]).Perm ([a] ++ (l ++ [b]))` | closed |

---

## Part 6 · `ops_perm`

Statement: the 1F1B order is a reordering of `F 0, …, F (m − 1), B 0, …, B (m − 1)`. Prove it for arbitrary
`w`, `r` with `m` written as `w + r` (forwards) and `r + w` (backwards), then specialize.

**R25 · `rw [List.range_add]`, `simp only [List.map_map]`** change the **goal**:
`List.range (a + b) = List.range a ++ List.map (fun x => a + x) (List.range b)`, and two maps fuse into one
map of the composite. Placeholders: `(a b : ℕ)`, `{α β γ : Type} (f : α → β) (g : β → γ) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.range (a + b))` | `⊢ P (List.range a ++ List.map (fun x => a + x) (List.range b))` |
| `⊢ P (List.map g (List.map f l))` | `⊢ P (List.map (g ∘ f) l)` |

**R26 · `exact List.perm_append_comm`** **closes** the goal. The lemma is `(l₁ ++ l₂).Perm (l₂ ++ l₁)`:
two blocks swap. With R22, `List.perm_append_comm.append_right d` swaps two blocks in front of `d`.
Placeholders: `{α : Type} (l₁ l₂ : List α)`.

| Before | After |
|---|---|
| `⊢ (l₁ ++ l₂).Perm (l₂ ++ l₁)` | closed |

**R27 · `have hle : min a b ≤ b := min_le_right _ _`** changes the **context**. `min_le_right` is
`min a b ≤ b`; here it gives `warm p s m ≤ m`. Placeholders: `(a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ G` | `hle : min a b ≤ b ⊢ G` |

**R28 · `rw [Nat.add_sub_cancel' hwm] at h`, `rw [Nat.sub_add_cancel hwm] at h`** change the **context**.
With `hwm : w ≤ m`, the lemmas are `w + (m - w) = m` and `m - w + w = m`. `rwa [...] at h` does both, then
closes the goal with `h`. Placeholders: `(w m : ℕ) (hwm : w ≤ m)`.

| Before | After `Nat.add_sub_cancel'` | After `Nat.sub_add_cancel` |
|---|---|---|
| `h : P (w + (m - w)) (m - w + w) ⊢ P m m` | `h : P m (m - w + w) ⊢ P m m` | `h : P m m ⊢ P m m` |

### Worked combination (W3, on an object that is not the exercise's)

**W3: swap the first two blocks and the last two at once.** On four lists `a b c d : List α`,
`rw [← List.append_assoc]` (R23) groups `a ++ b`; `refine (List.perm_append_comm.append_right _).trans ?_`
(R26 inside R22, then R21) swaps `a` and `b` and leaves the rest; `List.Perm.append_left _` (R22) with
R26 swaps `c` and `d`:

```lean-goal
⊢ (a ++ (b ++ (c ++ d))).Perm (b ++ a ++ (d ++ c))
⊢ (a ++ b ++ (c ++ d)).Perm (b ++ a ++ (d ++ c))
⊢ (b ++ a ++ (c ++ d)).Perm (b ++ a ++ (d ++ c))
```

---

## Part 7 · `ops_fwd_before_bwd`

Statement: for `s < p`, every prefix of the 1F1B order that contains `B k` also contains `F k`. One case
per phase that `B k` can sit in: never the warm-up; the steady phase (milestone 4 for `k ≥ w`, the
warm-up for `k < w`); the cool-down, by which point every forward has run.

**R29 · `rcases Nat.eq_zero_or_pos m with rfl | hm`** changes the **goal list**: `m = 0`, with `m` replaced
by `0` everywhere, or `hm : m > 0`. Placeholders: `(m : ℕ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P m` | `⊢ P 0`, `hm : m > 0 ⊢ P m` |

**R30 · `unfold capped`** changes the **goal**: a defined name is replaced by its body, so `omega` sees the
`min`. Use it on `warm`. Placeholders: `capped n := min n 3` in the guide.

| Before | After |
|---|---|
| `⊢ 0 < capped n` | `⊢ 0 < min n 3` |

**R31 · `generalize f n = x at *`** changes the **goal and the context**: every `f n` becomes a new variable
`x`. Use it for `warm p s m` and `m - w`, so the arithmetic and `rw` see plain variables. With a name,
`generalize hx : e = x at *` also keeps `hx : e = x`. Placeholders: `(f : ℕ → ℕ) (n : ℕ)`.

| Before | After |
|---|---|
| `h : f n ≤ 3 ⊢ f n + 1 ≤ 4` | `h : x ≤ 3 ⊢ x + 1 ≤ 4` |
| `h : n - 1 ≤ 3 ⊢ n - 1 < 5` | `hx : n - 1 = x, h : x ≤ 3 ⊢ x < 5` |

**R32 · `by_contra hab`** changes the **goal and the context**: the goal becomes `False`, with its negation
as a hypothesis. Use it for "the prefix is longer than w": otherwise the steady `take` is `take 0` and
`h` is false. Inside it, `rw [Nat.sub_eq_zero_of_le (by omega)] at h` turns the length into 0 (the
`by omega` sees `hab`; see R10), and `simp at h` (R15) closes the goal. Placeholders: `(a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ a < b` | `hab : ¬a < b ⊢ False` |

**R33 · `rw [← List.map_take]`, then `rw [List.take_range]`** change the **goal**: a prefix of a mapped range
is the map of a shorter range. The lemmas are `List.map f (List.take i l) = List.take i (List.map f l)`
(used right to left) and `List.take i (List.range n) = List.range (min i n)`. Placeholders:
`{β : Type} (f : ℕ → β) (n j : ℕ)`.

| Before | After `← List.map_take` | After `List.take_range` |
|---|---|---|
| `⊢ P (List.take j (List.map f (List.range n)))` | `⊢ P (List.map f (List.take j (List.range n)))` | `⊢ P (List.map f (List.range (min j n)))` |

---

## Part 8 · `ops_inflight_bounds`

Statement: for `s < p`, every prefix of the 1F1B order holds between 0 and `warm p s m` activations. Split
the prefix at the phase boundaries (R7, milestone 1): a warm-up prefix holds `min j w`, a cool-down prefix
`-(min i w)`, and the steady part −1 or 0, and 0 when the prefix ends before or after it (milestone 3).

**R34 · `rw [List.countP_map]`, then `rw [Function.comp_def]`** change the **goal**: a count over `l.map f`
is a count over `l` of the composite test. `simp [inflight, List.countP_map, Function.comp_def, Op.isF,
Op.isB]` then evaluates the test on `Op.F _` or `Op.B _` and counts. Placeholders:
`{α β : Type} (p : β → Bool) (f : α → β) (l : List α)`.

| Before | After `List.countP_map` | After `Function.comp_def` |
|---|---|---|
| `⊢ P (List.countP p (List.map f l))` | `⊢ P (List.countP (p ∘ f) l)` | `⊢ P (List.countP (fun x => p (f x)) l)` |

### Worked combination (W4, on an object that is not the exercise's)

**W4: a member of a prefix of a shifted range is bounded.** R33, written `at h`, turns the prefix in the
hypothesis into a shorter range; `simp at h` (R15) reads the membership off as a witness; `omega` (R13)
finishes:

| Before | After R33 `at h` | After `simp at h` |
|---|---|---|
| `h : y ∈ List.take j (List.map (fun x => x + 3) (List.range n)) ⊢ y < j + 3` | `h : y ∈ List.map (fun x => x + 3) (List.range (min j n)) ⊢ y < j + 3` | `h : ∃ a, (a < j ∧ a < n) ∧ a + 3 = y ⊢ y < j + 3` |

---

## Part 9 · `ops_peak`

Statement: some prefix of the 1F1B order holds exactly `warm p s m` activations (so the bound of Part 8 is
tight), and some prefix of the GPipe order holds `m`. No new entries: give the witnesses with R6, then
`simp` with R34 on each goal.

---

## Traps

- `./check lean H197` prints only the last 25 lines of Lean's output. On a FAIL those are the checker's
  own `#print` dumps of the spec definitions (`def H197.ops : (p s m : Nat) → …`), and the real error
  (`problem.lean:<line>:<col>: error: …`) is cut off above them. Run `./check -v lean H197` to see every
  line (the error comes right after the FAIL line), or read the error in the infoview.
- `ops` is `(warmup ++ steady) ++ cooldown`. One `rw [List.take_append]` splits off the cool-down only;
  rewrite it twice to reach all three phases.
- After R7 the second `take` has length `j - l₁.length`. Rewrite the lengths (`(warmup w).length = w`,
  `(steady w r).length = 2 * r`) before `omega`: it treats `(warmup w).length` as an unknown.
- `simp [steady]` writes the steady length as `r * 2`, not `2 * r`. `omega` proves the two equal.
- `rfl` proves `[n].flatMap (fun k => [x k, y k]) = [x n, y n]`, but not `[n].flatMap f = f n` for an unknown
  `f` (that is `f n ++ []`).
- `F k` before `B k` fails when `w = 0` and `m > 0`: then pair k is `[B k, F k]`. That is why the theorem
  assumes `s < p`. And `0 < w` needs `0 < m`, so split off `m = 0` first (R29).
- `generalize … at *` rewrites every hypothesis. Name it (`generalize hr : m - w = r at *`) when `omega`
  still needs the equation, for example to see `r = 0` when `m = 0`.
- The notation `l₁ ~ l₂` for `List.Perm` is scoped: it is available only after `open List`. Without it, `~`
  gives "unexpected token '~'". The exercise does not open `List`, so write `l₁.Perm l₂`.
- After `rcases List.mem_append.1 h with h | h`, the old `h` is `h✝`: use the new `h`.
- The four spec theorems end in `:=`, and the hole is the `sorry` after `-- END SPEC`. Replace it with `by`
  and indented tactics: without `by`, `intro h` gives "Unknown identifier `intro`".
- `t1 ; t2` runs `t2` on the first goal only. After `rcases … with _ | _ | i`, use `<;>`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| count over `l₁ ++ l₂` | `simp only [inflight, List.countP_append]` | R1 |
| `↑(a + b)` → `↑a + ↑b` | `push_cast` | R2 |
| last pair of a flatMap over `range (n + 1)` | `simp only [d, List.range_succ, List.flatMap_append]` | R3 |
| induction on the number of pairs | `induction r with \| zero => … \| succ r ih => …` | R4 |
| split `h : A ∧ B` | `obtain ⟨h0, hj⟩ := h` | R5 |
| prove `A ∧ ∀ j, B j` / give witnesses | `refine ⟨?_, fun j => ?_⟩` / `refine ⟨⟨x, ?_⟩, ⟨y, ?_⟩⟩` | R6 |
| prefix of `l₁ ++ l₂` | `rw [List.take_append]` | R7 |
| two cases | `by_cases hle : j ≤ l.length` | R8 |
| `a - b` with `a ≤ b` | `rw [Nat.sub_eq_zero_of_le hab]` | R9 |
| too-long prefix | `rw [List.take_of_length_le (by omega)]` | R10 |
| a prefix of a two-op list | `rcases e with _ \| _ \| i <;> simp [...]` | R11 |
| finish from `h` after simplifying | `simpa [...] using h` | R12 |
| arithmetic with `min`, ℕ subtraction, casts | `omega` | R13 |
| rewrite `h` and the goal | rw [e] at h ⊢ | R14 |
| simplify or refute `h` | `simp at h` | R15 |
| `h : a ∈ l₁ ++ l₂` | `rcases List.mem_append.1 h with h \| h` | R16 |
| `a ∈ l.take i` → `a ∈ l` | `List.mem_of_mem_take h` | R17 |
| prove `a ∈ l₁ ++ l₂` | `List.mem_append_left _ ?_` / `List.mem_append_right _ ?_` | R18 |
| membership in a flatMap over a range | `simp only [List.mem_flatMap, List.mem_range]` | R19 |
| `map` through `++` | `simp only [List.map_append, List.map_cons, List.map_nil]` | R20 |
| chain reorderings | `refine h.trans ?_` | R21 |
| a reordering inside `++` | `h.append_right t`, `List.Perm.append_left l ?_` | R22 |
| regroup `++` | `simp only [List.append_assoc]`, `rw [← List.append_assoc]` | R23 |
| move the middle element to the front | `exact List.perm_middle` | R24 |
| split `range (a + b)`, fuse maps | `rw [List.range_add]`, `simp only [List.map_map]` | R25 |
| swap two blocks | `List.perm_append_comm` | R26 |
| `warm p s m ≤ m` | `min_le_right _ _` | R27 |
| `w + (m - w)`, `m - w + w` → `m` | `rwa [Nat.add_sub_cancel' h, Nat.sub_add_cancel h] at key` | R28 |
| `m = 0` or `m > 0` | `rcases Nat.eq_zero_or_pos m with rfl \| hm` | R29 |
| show `min` to `omega` | `unfold warm` | R30 |
| name a repeated expression | `generalize hx : e = x at *` | R31 |
| prove by contradiction | `by_contra h` | R32 |
| prefix of a mapped range | `rw [← List.map_take, List.take_range]` | R33 |
| count over a mapped list | `simp [..., List.countP_map, Function.comp_def]` | R34 |
| see the state | infoview | |
