# H236 · Quicksort with an accumulator: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): pattern-matching `def`, `List`, pairs, `intro`, `exact`,
`apply`, `refine`, `obtain`, `have`, `rw … at h`, `simp`, `induction … with`, anonymous constructors, `<;>`.
**New here:** core Lean only (no Mathlib): `fun_induction` on a function that has an accumulator and calls
itself inside its own argument; the permutation relation `List.Perm` and its lemmas for `++`; the predicate
`List.Pairwise` (sortedness); moving a bound through a permutation; `List.Perm.eq_of_pairwise` (a sorted
permutation is unique).

The problem in one paragraph. Quicksort takes the head `p` (the *pivot*), splits the rest into the elements
`< p` and the elements `≥ p`, sorts both parts and puts `p` between them. The usual version glues the results
with `++`. Here `qsortAux xs acc` has a second argument `acc` (the *accumulator*), the list that must follow the
sorted `xs`. It first sorts the elements `≥ p` in front of `acc`, puts `p` in front of that, and uses the
result as the accumulator for the elements `< p`. `qsort xs` starts with `acc = []`. You prove what
`qsortAux xs acc` does for every `acc` (the milestones); the theorems about `qsort` are the case `[]`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`exact`/`refine`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before
and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal": the step changes only the part inside `P (…)`. `G : Prop` is a goal that the
  step does not touch.
- Placeholders are written as Lean binders. `{α : Type}` is any type (`Int` in the exercise).
  `R : α → α → Prop` is any relation (`(· ≤ ·)` in the exercise).
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.
  `∅` means the goal is closed.
- The guide's own functions: `evens l` (one pass that returns a pair: the even elements, and the number of odd
  ones), `flat t acc` (the labels of the binary tree `t`, in front of `acc`) and `slow t` (the same labels,
  computed with `++`). A `Tree` is `leaf` or `node l a r` (left subtree, label, right subtree).

## Reading the goals

| You see | It means |
|---|---|
| `(part p xs).fst`, `(part p xs).snd` | how Lean prints `(part p xs).1` (the elements `< p`) and `(part p xs).2` (the elements `≥ p`) |
| `l₁.Perm l₂` | `List.Perm l₁ l₂`: `l₂` is a rearrangement of `l₁`, the same elements each as often. Written `l₁ ~ l₂` in the hints |
| `List.Pairwise (fun x1 x2 => x1 ≤ x2) l` | `l.Pairwise (· ≤ ·)`: `x ≤ y` for every `x` that comes before `y` in `l`, so `l` is sorted |
| `∀ (x : Int), x ∈ l → …` | how Lean prints `∀ x ∈ l, …`. It takes two names: `intro x hx` |
| `p :: xs ++ acc` | `(p :: xs) ++ acc`: `::` binds tighter than `++` (R11) |
| `as ++ bs ++ cs` | `(as ++ bs) ++ cs`: `++` groups to the left (R13) |
| `ih1`, `ih2` | the induction hypotheses of the inner call `qsortAux (part p xs).2 acc` and of the outer call (R10) |
| `h✝` | a hypothesis without a usable name; `next h => …` names it (R2) |
| `xs.append acc` | `xs ++ acc` with the notation unfolded (see Traps) |
| `termination_by`, `decreasing_by` | the proof that `qsortAux` stops: both parts are shorter than `p :: xs`. It is given |

---

## Part 1 · `part_mem` (MILESTONE)

Statement: every element of the first part is `< p`, every element of the second part is `≥ p`. Used in Part 4.

**R1 · `simp only [f]`** changes the **goal**: a call of the recursive function `f` becomes the body of its
clause. Only a call whose argument has a visible shape such as `b :: l` unfolds. A `let r := …` in the body is
substituted away. Case nil needs only `simp [part]`. Placeholders: `(b : Nat) (l : List Nat)`,
`(P : List Nat × Nat → Prop)`.

| Before | After |
|---|---|
| `⊢ P (evens (b :: l))` | `⊢ P (if b % 2 = 0 then (b :: (evens l).fst, (evens l).snd) else ((evens l).fst, (evens l).snd + 1))` |

**R2 · `split`** changes the **goal list**: one goal per branch of an `if`, with the test, or its negation, in
the context. Name the test with `· next h => …`. Placeholders: `{α : Type} (c : Prop) [Decidable c]` (Lean can
compute whether `c` holds; `x < p` on `Int` qualifies), `(a b : α) (P : α → Prop)`.

| Before | After |
|---|---|
| `⊢ P (if c then a else b)` | `h✝ : c ⊢ P a`, `h✝ : ¬c ⊢ P b` |

**R3 · `dsimp only`** changes the **goal**: it computes `(a, b).fst` to `a` and `(a, b).snd` to `b`, which `split`
leaves behind. `split <;> dsimp only` does it in both goals. It only tidies. `exact` sees through the pairs.
Placeholders: `{α β : Type} (a : α) (b : β) (P : α → β → Prop)`.

| Before | After |
|---|---|
| `⊢ P (a, b).fst (a, b).snd` | `⊢ P a b` |

**R4 · `List.forall_mem_cons`** changes the **goal** or the **context**. The lemma is
`(∀ x ∈ a :: l, p x) ↔ p a ∧ ∀ x ∈ l, p x`: a statement about all elements is one about the head and one about
the tail. `.2 ⟨_, _⟩` builds it, `.1` takes it apart. Here `p` is any property, not the pivot. Placeholders:
`{α : Type} (p : α → Prop) (a : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ ∀ (x : α), x ∈ a :: l → p x` | after `refine List.forall_mem_cons.2 ⟨?_, ?_⟩`: `⊢ p a`, `⊢ ∀ (x : α), x ∈ l → p x` |
| `h : ∀ (x : α), x ∈ a :: l → p x ⊢ G` | after `obtain ⟨ha, hl⟩ := List.forall_mem_cons.1 h`: `ha : p a, hl : ∀ (x : α), x ∈ l → p x ⊢ G` |

**R5 · `omega`** **closes** linear arithmetic over `Int` and `Nat` from the hypotheses, equations and negations
such as `¬x < y` included. Placeholders: `(x y z : Int)`.

| Before | After |
|---|---|
| `h : ¬x < y, h' : x ≤ z ⊢ y ≤ z` | ∅ |

---

## Part 2 · `part_perm` (MILESTONE)

Statement: the two parts, glued together, are a permutation of `xs`. Used in Parts 3 and 4. Start as in Part 1
(R1, R2, R3).

**R6 · `exact .refl _`** **closes** `l.Perm l`, also when the two sides are equal only after computation. `.refl`
is short for `List.Perm.refl`. Placeholders: `{α : Type} (l : List α)`.

| Before | After |
|---|---|
| `⊢ l.Perm ([] ++ l)` | ∅ |

**R7 · `List.Perm.cons`** changes the **goal**. The lemma is `l₁.Perm l₂ → (a :: l₁).Perm (a :: l₂)`: drop a
common head. As a term: `h.cons a`. Placeholders: `{α : Type} (a : α) (l₁ l₂ : List α)`.

| Before | After `apply List.Perm.cons` |
|---|---|
| `⊢ (a :: l₁).Perm (a :: l₂)` | `⊢ l₁.Perm l₂` |

**R8 · `List.Perm.trans`** changes the **goal**. The lemma is `l₁.Perm l₂ → l₂.Perm l₃ → l₁.Perm l₃`.
`refine h.trans ?_` uses `h` for the first step, and the goal is the rest of the chain. As a term: `h.trans h'`.
Placeholders: `{α : Type} (l₁ l₂ l₃ : List α)`.

| Before | After `refine h.trans ?_` |
|---|---|
| `h : l₁.Perm l₂ ⊢ l₁.Perm l₃` | `⊢ l₂.Perm l₃` |

**R9 · `List.perm_middle`** changes the **goal**, as a step of R8. The lemma is
`(l₁ ++ a :: l₂).Perm (a :: (l₁ ++ l₂))`: an element in the middle moves to the front. Placeholders:
`{α : Type} (a : α) (l₁ l₂ m : List α)`.

| Before | After `refine List.perm_middle.trans ?_` |
|---|---|
| `⊢ (l₁ ++ a :: l₂).Perm m` | `⊢ (a :: (l₁ ++ l₂)).Perm m` |

---

## Part 3 · `aux_perm` (MILESTONE)

Statement: `qsortAux xs acc` is a permutation of `xs ++ acc`, for every `acc`. Used in Parts 4 and 5.

**R10 · `fun_induction f t acc with | case1 … => … | …`** changes the **goal list**: one goal per clause of `f`, in
which the call is already replaced by the clause's right-hand side. Each recursive call gives one induction
hypothesis, about exactly the arguments of that call, accumulator included. The inner call comes first. For
`qsortAux` the arms are `| case1 acc` and `| case2 p xs acc ih1 ih2`. Placeholders:
`(t : Tree) (acc : List Nat) (P : Tree → List Nat → List Nat → Prop)`.

| Before | After |
|---|---|
| `⊢ P t acc (flat t acc)` | `⊢ P Tree.leaf acc acc`, `ih1 : P r acc (flat r acc), ih2 : P l (a :: flat r acc) (flat l (a :: flat r acc)) ⊢ P (l.node a r) acc (flat l (a :: flat r acc))` |

**R11 · `List.cons_append`** changes the **goal**. The lemma is `a :: as ++ bs = a :: (as ++ bs)`. It shows the
common head that R7 drops. Placeholders: `{α : Type} (a : α) (as bs : List α)`.

| Before | After `rw [List.cons_append]` |
|---|---|
| `⊢ P (a :: as ++ bs)` | `⊢ P (a :: (as ++ bs))` |

**R12 · `List.Perm.append_left`** changes the **goal**, as a step of R8. The lemma is
`t₁.Perm t₂ → (l ++ t₁).Perm (l ++ t₂)`: permute what stands to the right of a `++`. The name says that the
unchanged list `l` is on the left. `l` is an explicit argument: `h.append_left _`. Placeholders:
`{α : Type} (l t₁ t₂ m : List α)`.

| Before | After `refine (h.append_left _).trans ?_` |
|---|---|
| `h : t₁.Perm t₂ ⊢ (l ++ t₁).Perm m` | `⊢ (l ++ t₂).Perm m` |

**R13 · `rw [← List.append_assoc]`** changes the **goal**. The lemma is `as ++ bs ++ cs = as ++ (bs ++ cs)`, and `←`
uses it right to left, so the first two lists stand together. Placeholders: `{α : Type} (as bs cs : List α)`.

| Before | After |
|---|---|
| `⊢ P (as ++ (bs ++ cs))` | `⊢ P (as ++ bs ++ cs)` |

**R14 · `List.Perm.append_right`** changes the **goal**. The lemma is `l₁.Perm l₂ → (l₁ ++ t).Perm (l₂ ++ t)`:
drop a common end. As a term: `h.append_right t`. Placeholders: `{α : Type} (l₁ l₂ t : List α)`.

| Before | After `apply List.Perm.append_right` |
|---|---|
| `⊢ (l₁ ++ t).Perm (l₂ ++ t)` | `⊢ l₁.Perm l₂` |

**W1 (guide): a chain** with R8 and R9, then R7, then R8 and R12:

```lean-goal
⊢ (l ++ a :: m).Perm (a :: (l ++ m'))
⊢ (a :: (l ++ m)).Perm (a :: (l ++ m'))
⊢ (l ++ m).Perm (l ++ m')
⊢ (l ++ m').Perm (l ++ m')
```

**W2, W3 (guide): why the statement must be about every `acc`.** W3 tries `flat t [] = slow t`, the special case,
by induction. In the node case, unfolding and `rw [ihr]` lead to

```lean-goal
⊢ flat l (a :: slow r) = slow l ++ a :: slow r
```

but the other induction hypothesis is `flat l [] = slow l`. It speaks about the accumulator `[]`, and the goal has
`a :: slow r`. W2 proves `flat t acc = slow t ++ acc` for every `acc`; there `ih1` and `ih2` have the right
accumulators, and W3 is a special case.

---

## Part 4 · `aux_sorted` (MILESTONE)

Statement: if `acc` is sorted and everything in `xs` is `≤` everything in `acc`, then `qsortAux xs acc` is sorted.
Used in Part 6. Also uses R4, R5.

**R15 · `fun_induction` with hypotheses about the arguments** changes the **goal list** and the **context**. A
hypothesis that mentions the accumulator (or `xs`) is carried into every case, about that case's arguments. Each
IH becomes an implication that asks for the same fact about the arguments of its call. In the exercise there are two such
hypotheses, `h` and `hl`, so `ih1` and `ih2` take two arguments each. Placeholders: `(Q P : List Nat → Prop)`.

| Before | After (second goal) |
|---|---|
| `hq : Q acc ⊢ P (flat t acc)` | `ih1 : Q acc → P (flat r acc), ih2 : Q (a :: flat r acc) → P (flat l (a :: flat r acc)), hq : Q acc ⊢ P (flat l (a :: flat r acc))` |

**R16 · `List.Perm.mem_iff`** changes the **context**. The lemma is `l₁.Perm l₂ → (a ∈ l₁ ↔ a ∈ l₂)`: permuted
lists have the same elements. As a term: `hp.mem_iff.1 hz`. Placeholders: `{α : Type} (z : α) (l₁ l₂ : List α)`.

| Before | After `rw [hp.mem_iff] at hz` |
|---|---|
| `hp : l₁.Perm l₂, hz : z ∈ l₁ ⊢ G` | `hz : z ∈ l₂ ⊢ G` |

**R17 · `List.mem_append_right`** changes the **context**. The lemma is `b ∈ bs → b ∈ as ++ bs`. Its first argument
`as` is explicit; in a term write `List.mem_append_right _ hb`. Placeholders: `{α : Type} (b : α) (as bs : List α)`.

| Before | After `have hb' := List.mem_append_right as hb` |
|---|---|
| `hb : b ∈ bs ⊢ G` | `hb' : b ∈ as ++ bs ⊢ G` |

**R18 · `List.mem_append`** changes the **context**. The lemma is `a ∈ s ++ t ↔ a ∈ s ∨ a ∈ t`. Placeholders:
`{α : Type} (z : α) (s t : List α)`.

| Before | After `rw [List.mem_append] at hz` |
|---|---|
| `hz : z ∈ s ++ t ⊢ G` | `hz : z ∈ s ∨ z ∈ t ⊢ G` |

**R19 · `rcases hz with hz | hz`** changes the **goal list**: one goal per side of an `∨`. Placeholders:
`(A B G : Prop)`.

| Before | After |
|---|---|
| `hz : A ∨ B ⊢ G` | `hz : A ⊢ G`, `hz : B ⊢ G` |

**R20 · `List.pairwise_cons`** changes the **goal**. The lemma is
`List.Pairwise R (a :: l) ↔ (∀ a' ∈ l, R a a') ∧ List.Pairwise R l`: `a :: l` is sorted when `a` is `≤` everything in
`l` and `l` is sorted. `.2 ⟨_, _⟩` builds it. Placeholders: `{α : Type} (R : α → α → Prop) (a : α) (l : List α)`.

| Before | After `refine List.pairwise_cons.2 ⟨?_, ?_⟩` |
|---|---|
| `⊢ List.Pairwise R (a :: l)` | `⊢ ∀ (a' : α), a' ∈ l → R a a'`, `⊢ List.Pairwise R l` |

**W4 (guide): a bound moved through a permutation**, with R16, R18, R19. The elements of `t` and of `u` are above
`a`, and `s` is a permutation of `t ++ u`:

| Before | After R16, R18 | After R19 |
|---|---|---|
| `hz : z ∈ s ⊢ a < z` | `hz : z ∈ t ∨ z ∈ u ⊢ a < z` | `hz : z ∈ t ⊢ a < z`, `hz : z ∈ u ⊢ a < z` |

---

## Part 5 · `qsort_perm`

Statement: `(qsort xs).Perm xs`. It is Part 3 with `acc = []`: `have := aux_perm xs []`.

**R21 · `List.append_nil`** changes the **context** (with `at`) or the goal. The lemma is `l ++ [] = l`. The two
sides are not equal by computation, because `++` recurses on its left list. Placeholders:
`{α : Type} (l m : List α)`.

| Before | After `rw [List.append_nil] at this` |
|---|---|
| `this : m.Perm (l ++ []) ⊢ m.Perm l` | `this : m.Perm l ⊢ m.Perm l` |

---

## Part 6 · `qsort_sorted`

Statement: `(qsort xs).Pairwise (· ≤ ·)`. It is Part 4 with `acc = []`: `refine aux_sorted xs [] ?_ ?_`.

**R22 · `exact .nil`, `simp`** **close** facts about the empty list. `.nil` is `List.Pairwise.nil`. `simp` knows
that `y ∈ []` is false. Placeholders: `{α : Type} (R : α → α → Prop) (l : List α)`.

| Before | After |
|---|---|
| `⊢ List.Pairwise R []` | ∅ by `exact .nil` |
| `⊢ ∀ (x : α), x ∈ l → ∀ (y : α), y ∈ [] → R x y` | ∅ by `simp` |

---

## Part 7 · `qsort_unique`

Statement: a sorted permutation `ys` of `xs` is `qsort xs`. No induction: use Parts 5 and 6, a chain (R8), and R5.

**R23 · `List.Perm.symm`** changes the **goal**: it swaps the two sides. As a term: `h.symm`. Placeholders:
`{α : Type} (l₁ l₂ : List α)`.

| Before | After `apply List.Perm.symm` |
|---|---|
| `⊢ l₁.Perm l₂` | `⊢ l₂.Perm l₁` |

**R24 · `List.Perm.eq_of_pairwise`** changes the **goal**: an equation of lists becomes a fact about two elements.
The lemma takes four arguments: `R a b` and `R b a` give `a = b` (for `a` in the first list and `b` in the second),
the two `Pairwise` facts, and the permutation. Placeholders: `{α : Type} (R : α → α → Prop) (l₁ l₂ : List α)`.

| Before | After `refine List.Perm.eq_of_pairwise ?_ h₁ h₂ hp` |
|---|---|
| `h₁ : List.Pairwise R l₁, h₂ : List.Pairwise R l₂, hp : l₁.Perm l₂ ⊢ l₁ = l₂` | `⊢ ∀ (a b : α), a ∈ l₁ → b ∈ l₂ → R a b → R b a → a = b` |

---

## Traps

- `fun_induction qsortAux xs []` runs, but it forgets that the accumulator is `[]`. For `(qsortAux xs []).Perm xs`
  its first goal is `acc✝.Perm []`, which is false. State the lemma for a variable `acc` first.
- `fun_induction qsort xs` fails with "No functional induction theorem for `qsort`": `qsort` is not recursive.
- `induction xs generalizing acc` gives an `ih` about the tail `xs`, but `qsortAux` calls itself on
  `(part p xs).1` and `(part p xs).2`. `fun_induction` gives hypotheses about these
  directly. Strong induction on `xs.length` also works, but you must unfold `qsortAux` and prove the length
  bounds yourself.
- `ih1` in `aux_sorted` says that the inner call returns a sorted list. It does not say which elements the list
  has. For a bound on them you need `aux_perm`.
- Without `rw [List.cons_append]`, `apply List.Perm.cons` still works, but the goal then shows `xs.append acc` in
  place of `xs ++ acc`.
- `exact aux_perm xs []` does not prove `qsort_perm`: `xs ++ []` does not compute to `xs` (R21).
- `simpa using aux_perm xs []` fails too: `simp` removes the `++ []`, but it does not unfold `qsort`. Write
  `simpa [qsort] using …`, or use R21 and `exact`.
- "append_left" and "append_right" name the side of the list that does not change in `List.Perm.append_left` (left)
  and `List.Perm.append_right` (right). In `List.mem_append_right` the word names the side where the element is.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold one step of a recursive function | `simp only [f]` | R1 |
| cases of an `if`, with clean pairs | `split <;> dsimp only`, then `· next h => …` | R2, R3 |
| `∀ x ∈ a :: l, …` ↔ head and tail | `List.forall_mem_cons.2 ⟨_, _⟩` / `.1 h` | R4 |
| linear arithmetic | `omega` | R5 |
| `l ~ l`, up to computation | `exact .refl _` | R6 |
| drop a common head / a common end | `h.cons a` / `h.append_right t` | R7, R14 |
| one step of a permutation chain | `refine h.trans ?_` | R8 |
| move a middle element to the front | `refine List.perm_middle.trans ?_` | R9 |
| induction along `qsortAux` | `fun_induction qsortAux xs acc with \| case1 acc => … \| case2 p xs acc ih1 ih2 => …` | R10, R15 |
| `a :: as ++ bs` → `a :: (as ++ bs)` | `rw [List.cons_append]` | R11 |
| permute to the right of `++` | `refine (h.append_left _).trans ?_` | R12 |
| `as ++ (bs ++ cs)` → `as ++ bs ++ cs` | `rw [← List.append_assoc]` | R13 |
| where can `z` come from? | `rw [hp.mem_iff, List.mem_append] at hz; rcases hz with hz \| hz` | R16, R18, R19 |
| `b ∈ bs` → `b ∈ as ++ bs` | `List.mem_append_right _ hb` | R17 |
| `a :: l` is sorted | `List.pairwise_cons.2 ⟨_, _⟩` | R20 |
| `l ++ []` → `l` | `rw [List.append_nil] at this` | R21 |
| facts about `[]` | `exact .nil` / `simp` | R22 |
| swap a permutation | `h.symm` | R23 |
| two sorted permutations are equal | `List.Perm.eq_of_pairwise ?_ h₁ h₂ hp` | R24 |
| see the state | infoview | |
