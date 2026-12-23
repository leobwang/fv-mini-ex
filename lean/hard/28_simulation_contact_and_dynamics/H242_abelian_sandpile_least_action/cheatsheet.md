# H242 · The Abelian sandpile: every stabilization topples the same sites equally often: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), including recursive functions on lists. **New here:** functions
as states (`funext`, `split_ifs`), taking one element out of a list (`List.erase`), rearrangements (`List.Perm`),
counting (`List.count`), and an exchange argument: move one step of a log to the front.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`, wherever it sits in a larger goal.
- `G` alone is any goal: the step changes a hypothesis and leaves the goal as it is.
- A name with a dagger, such as `tail✝`, was chosen by Lean and cannot be typed. The `with` form of `induction` and
  `cases` lets you choose the names.
- `[DecidableEq α]` is a requirement on the type `α`: Lean can compute whether two elements are equal. `ℕ` and
  `Fin n` meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

Replace the `sorry` of a milestone by tactics, and the `sorry` of a theorem by `by` and indented tactics. Your own
lemmas go above the theorem that uses them.

## Reading the goals

| You see | It means |
|---|---|
| `Fin n` | the numbers `0, …, n - 1`: the sites |
| `h v` | the number of grains on site `v` in the configuration `h` |
| `topple h v` | the configuration after `v` toppled; `topple h v u` is the number of grains on `u` in it |
| `topple (topple h u) v` | first `u` topples, then `v`: read from the inside out |
| `↑u` | the site `u` as a natural number (`u.val`) |
| `run h (u :: B)` | the same as `run (topple h u) B`, by definition |
| `Legal h (u :: B)` | the same as `2 ≤ h u ∧ Legal (topple h u) B`, by definition |
| `Stable h` | the same as `∀ v, h v < 2`; use `hs : Stable h` as a function: `hs v : h v < 2` |
| `B.erase v` | `B` without the FIRST `v` in it; `B` itself if there is no `v` |
| `A.Perm B` | `B` is a rearrangement of `A` (also written `A ~ B`) |
| `List.count v A` | `A.count v`: how often `v` occurs in `A` |
| `if (u == v) = true then 1 else 0` | 1 if `u` is `v`, else 0; `==` is the Boolean test for equality |

The exchange, on the grains 1, 3, 1. The legal log `B` = 1, 0, 2, 1 topples site 0 before site 2. After the first
step the grains are 2, 1, 2, so site 2 can topple at once. Moved to the front of the rest 0, 2, 1 it gives 2, 0, 1:

| Rest of the log | Grains before | after 1 step | after 2 steps | after 3 steps |
|---|---|---|---|---|
| 0, 2, 1 | 2, 1, 2 | 0, 2, 2 | 0, 3, 0 | 1, 1, 1 |
| 2, 0, 1 | 2, 1, 2 | 2, 2, 0 | 0, 3, 0 | 1, 1, 1 |

From the point where both sites have toppled, the two runs are the same.

---

## Part 1 · `topple_comm`

Statement: if `u` and `v` both hold at least 2 grains, then toppling `u` and then `v` gives the same configuration
as `v` and then `u`. This includes `u = v`.

**R1 · `funext x`** changes the **goal and the context**: two functions are equal when they agree at every `x`.
Placeholders: `{α β : Type} (f g : α → β)`.

| Before | After |
|---|---|
| `⊢ f = g` | `x : α ⊢ f x = g x` |

**R2 · `unfold D`** changes the **goal**: the name `D` becomes its body, everywhere. Placeholders:
`(f : ℕ → ℕ) (i j : ℕ)`, and `restock f i := fun j => if j = i then f j + 5 else f j`.

| Before | After |
|---|---|
| `⊢ P (restock f i j)` | `⊢ P (if j = i then f j + 5 else f j)` |

**R3 · `split_ifs`** changes the **goal list and the context**: one goal per branch, with the test or its negation as
a hypothesis. It splits every `if` of the goal, nested ones too, and drops branches whose tests contradict each other
directly. `with hc` names the test. Placeholders: `(c : Prop) [Decidable c] (a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (if c then a else b)` | `hc : c ⊢ P a`, `hc : ¬c ⊢ P b` |

**R5 · `subst_vars`** changes the **context and the goal**: every hypothesis `x = y` between two variables is used up,
and one of the two names disappears. `subst h` does this for one hypothesis `h`. You need it before R6, because `omega`
does not know that `f x` and `f y` are the same number when `x = y`. Placeholders: `(f : ℕ → ℕ) (x y : ℕ)`.

| Before | After |
|---|---|
| `h : x = y ⊢ P (f x)` | `⊢ P (f x)` |

**R6 · `omega`** **closes** linear `=`, `≤`, `<` goals over `ℕ` and `ℤ`, from the hypotheses in the context. It also
closes any goal when the context is contradictory. `f x` counts as one unknown number. It understands that
`a - 2` is `0` on `ℕ` when `a < 2`. Placeholders: `(f : ℕ → ℕ) (x : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `h : 2 ≤ f x ⊢ f x - 2 + 1 = f x + 1 - 2` | ∅ |
| `h1 : f x < 2, h2 : 2 ≤ f x ⊢ G` | ∅ |

**W1: a function made of `if`s.** `sell f i` takes 3 pieces of product `i` from the stock `f`. The claim about
`sell f i j + 3` needs `hi : 3 ≤ f i`. R2, then R3; the first goal is

```lean-goal
⊢ f j - 3 + 3 = f i
```

with `hc : j = i`. Here `omega` alone fails: for it `f j` and `f i` are two unknown numbers. After R5 there is one
name left, and `omega` closes the goal.

---

## Part 2 · `mem_of_unstable`

Statement: if `v` holds at least 2 grains and the log `B` ends in a stable configuration, then `v` occurs in `B`. A
site that never topples never loses grains. You need your own lemma for one toppling (R2, R4, R3, R6), then an
induction on `B`.

**R4 · `rw [if_neg hc]`** changes the **goal**: an `if` whose test is false becomes its `else` branch. `if_pos` takes
a proof of the test and gives the `then` branch. Placeholders: `(c : Prop) (hc : ¬c) (a b : ℕ)`.

| Before | After |
|---|---|
| `hc : ¬c ⊢ P (if c then a else b)` | `⊢ P b` |

**R7 · `induction xs generalizing b with | nil => … | cons x xs ih => …`** changes the **goal list**: one goal for
`[]`, one for `x :: xs` with the induction hypothesis (IH). `generalizing b` makes the IH hold for every `b`.
You need that when the rest of the list is used with another `b`. Hypotheses about `b` become premises of the IH.
You can list several names: `generalizing b c`. Placeholders: `{α : Type} (P : List α → ℕ → Prop) (xs : List α) (b : ℕ)`.

| Before | After |
|---|---|
| `xs : List α, b : ℕ ⊢ P xs b` | `⊢ P [] b`, `tail_ih✝ : ∀ (b : ℕ), P tail✝ b ⊢ P (head✝ :: tail✝) b` |

**R12 · `have h' : T := h a`** changes the **context**: it adds `T`. Lean accepts every `T` that equals the type of
`h a` by unfolding definitions. `omega` and `rw` do not unfold for you, so write the form that they need.
Placeholders: `(f : ℕ → ℕ) (a : ℕ)`, and `Low f := ∀ i, f i < 9`.

| Before | After |
|---|---|
| `h : Low f ⊢ G` | `h' : f a < 9 ⊢ G` |

**R9 · `by_cases h : a = b`** changes the **goal list**: one goal for each answer. Placeholders: `(a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : a = b ⊢ G`, `h : ¬a = b ⊢ G` |

**R16 · `List.mem_cons_self`** **closes** `a ∈ a :: l`: `exact List.mem_cons_self`. The two `a` must be the same term, so
use the equation first (`rw [h]`). Placeholders: `{α : Type} (a : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ a ∈ a :: l` | ∅ |

**R17 · `List.mem_cons_of_mem b h`** proves `a ∈ b :: l` from `h : a ∈ l`. With `apply` it changes the **goal**.
Placeholders: `{α : Type} (a b : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ a ∈ b :: l` | `⊢ a ∈ l` |

**R13 · `have h := ih c hc`** changes the **context**: it adds the IH at a value `c`. A generalized IH holds for every
value, so **you** choose `c`, and `hc` proves its premise. With several general names, give several values and proofs, in
the order in which `ih` lists them. A proof by arithmetic may be written in place: `(by omega)`.
Placeholders: `(A B : ℕ → Prop) (c : ℕ)`.

| Before | After |
|---|---|
| `ih : ∀ (b : ℕ), A b → B b, hc : A c ⊢ G` | `h : B c ⊢ G` |

**W2: an induction whose start value changes.** `Pays b xs` says that an account with balance `b` can pay the bills `xs`
in order. The claim is `xs.sum ≤ b`. In the `cons` goal the bills `xs` are paid from the balance `b - x`, so the IH is
used there, `ih (b - x) h2`. Then:

```lean-goal
⊢ x + xs.sum ≤ b
```

Without `generalizing b` the IH would speak about the balance `b` only.

---

## Part 3 · `move_to_front`

Statement: if `v` can topple in `h` and occurs in the legal log `B`, then toppling `v` first and then `B.erase v` is
legal, and ends where `B` ends. Induction on `B` with the configuration general (R7, R13).

**R19 · `cases h`** for `h : a ∈ []` **closes** the goal: the empty list has no member.
Placeholders: `{α : Type} (a : α) (G : Prop)`.

| Before | After |
|---|---|
| `h : a ∈ [] ⊢ G` | ∅ |

**R11 · `obtain ⟨h1, h2⟩ := h`** changes the **context**: a conjunction becomes its two parts. It works through a
definition, and the right side may be a lemma or the IH applied to arguments. Without names, `h.1` and `h.2` are the
parts. In a proof of such a claim, `⟨h1, h2⟩` puts the parts together, also through a definition.
Placeholders: `(b x : ℕ) (xs : List ℕ)`, and `Pays b (x :: xs) := x ≤ b ∧ Pays (b - x) xs`.

| Before | After |
|---|---|
| `h : Pays b (x :: xs) ⊢ G` | `h1 : x ≤ b, h2 : Pays (b - x) xs ⊢ G` |

**R20 · `rw [List.erase_cons_head]`** changes the **goal**: the element to erase is the head, so the tail is left.
Placeholders: `{α : Type} [DecidableEq α] (a : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P ((a :: l).erase a)` | `⊢ P l` |

**R18 · `rw [List.mem_cons] at h`** changes the **context**: a member of `b :: l` is `b` or a member of `l`.
Placeholders: `{α : Type} (a b : α) (l : List α)`.

| Before | After |
|---|---|
| `h : a ∈ b :: l ⊢ G` | `h : a = b ∨ a ∈ l ⊢ G` |

**R10 · `rcases h with h | h`** changes the **goal list**: one goal per side of `∨`. Placeholders: `(A B G : Prop)`.

| Before | After |
|---|---|
| `h : A ∨ B ⊢ G` | `h : A ⊢ G`, `h : B ⊢ G` |

**R15 · `exact absurd h1 h2`** **closes** any goal from `h1 : A` and `h2 : ¬A`. If `h1` is an equation the wrong way
round, `h1.symm` turns it (`h2.symm` or `Ne.symm h2` turns a `¬a = b`). Placeholders: `(A G : Prop)`.

| Before | After |
|---|---|
| `h1 : A, h2 : ¬A ⊢ G` | ∅ |

**R21 · `rw [List.erase_cons_tail (by simpa using hne)]`** changes the **goal**: the head stays, and the element is
erased from the tail. The lemma asks for `¬(b == a) = true`, and `simpa` makes that from `hne : ¬b = a`. The order
matters: head first. Placeholders: `{α : Type} [DecidableEq α] (a b : α) (l : List α)`.

| Before | After |
|---|---|
| `hne : ¬b = a ⊢ P ((b :: l).erase a)` | `⊢ P (b :: l.erase a)` |

---

## Part 4 · `least_action`

Statement: if `A` and `B` are legal from `h`, and `B` ends in a stable configuration, then no site occurs more often in
`A` than in `B`. `A` need not be finished. Induction on `A` (R7), with the milestones in the step.

**R14 · `rw [← e] at h ⊢`** changes the **context and the goal**: the right side of `e` becomes its left side. `⊢`
stands for the goal; without it only `h` changes. Placeholders: `(a b : ℕ) (e : a = b)`.

| Before | After |
|---|---|
| `h : Q b ⊢ P b` | `h : Q a ⊢ P a` |

**R22 · `List.perm_cons_erase h`** changes the **context**: from `h : a ∈ l` you get that `l` is a rearrangement of
`a :: l.erase a`. Placeholders: `{α : Type} [DecidableEq α] (a : α) (l : List α)`.

| Before | After `have hp := List.perm_cons_erase h` |
|---|---|
| `h : a ∈ l ⊢ G` | `hp : l.Perm (a :: l.erase a) ⊢ G` |

**R25 · `rw [h.count_eq a]`** changes the **goal**: a rearrangement `h : l.Perm m` has the same counts.
Placeholders: `{α : Type} [DecidableEq α] (a : α) (l m : List α)`.

| Before | After |
|---|---|
| `h : l.Perm m ⊢ P (List.count a l)` | `⊢ P (List.count a m)` |

**R26 · `rw [List.count_cons]`** changes the **goal**: the head counts 1 or 0. The same `if` on both
sides is no problem for `omega` (R6). `rw` changes one list per use, so for two lists write the lemma twice.
Placeholders: `{α : Type} [DecidableEq α] (a b : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.count a (b :: l))` | `⊢ P (List.count a l + if (b == a) = true then 1 else 0)` |

**W3: pull one element out of a list.** From `h : a ∈ l`, prove `l.sum = a + (l.erase a).sum`. R22 gives `hp`; then
`rw [hp.sum_eq]` replaces the sum of `l` by the sum of the rearrangement, on the left side only:

```lean-goal
⊢ (a :: l.erase a).sum = a + (l.erase a).sum
```

---

## Part 5 · `abelian`

Statement: if `A` and `B` are legal from `h` and both end in a stable configuration, then the two configurations are
equal and `B` is a rearrangement of `A`. The induction is the one of Part 4. The new case is an empty `A` with a
non-empty `B`.

**R8 · `cases l with | nil => … | cons x l => …`** changes the **goal list**: one goal per shape of the list, and no IH.
Placeholders: `{α : Type} (P : List α → Prop) (l : List α)`.

| Before | After |
|---|---|
| `l : List α ⊢ P l` | `⊢ P []`, `⊢ P (head✝ :: tail✝)` |

**R23 · `h.cons a`** changes the **context**: from `h : l.Perm m` you get the rearrangement with the same new head on
both sides. Placeholders: `{α : Type} (a : α) (l m : List α)`.

| Before | After `have h' := h.cons a` |
|---|---|
| `h : l.Perm m ⊢ G` | `h' : (a :: l).Perm (a :: m) ⊢ G` |

**R24 · `h1.trans h2`, `h.symm`** chain two rearrangements, or turn one around. With `apply h1.trans` the **goal** changes.
Both also work for equations. `List.Perm.refl l` proves `l.Perm l`, and `rfl` proves an equation that holds by
definition. Placeholders: `{α : Type} (k l m : List α)`.

| Before | After `apply h1.trans` |
|---|---|
| `h1 : k.Perm l ⊢ k.Perm m` | `⊢ l.Perm m` |

---

## Traps

- Subtraction on `ℕ` stops at 0. From the grains 1, 2 the log 0, 1 (illegal) ends in 1, 1 and the log 1, 0 (legal) ends in
  0, 1. So `topple_comm` needs both hypotheses, and `abelian` needs both logs legal.
- In `least_action` it is `A` that must be legal: from 1, 2 the illegal log 0, 0 topples site 0 twice, the legal stabilizing
  log 1, 0 only once. The claim is also true for an illegal `B`; `hB` is there because `move_to_front` uses it.
- `grind [topple]` closes `topple_comm` and your own lemma in one call. That is a good check that you stated the lemma
  correctly, but it skips the practice of Part 1 (R1, R2, R3, R5), so prove them by hand too. In our tests, induction
  followed by `grind` with the milestones did not prove the two theorems.
- `split_ifs <;> omega` fails for `topple_comm`: in some goals the context says `w = u`, and `omega` does not see that
  `h w` and `h u` are the same number. Use `subst_vars` in between (R5).
- `have h0 := hB v` gives `run h [] v < 2`, and `omega` does not see that this is `h v < 2`. Write the type (R12).
- If you leave out `generalizing h B` in the theorems, the premises of the IH speak about the old `h`, while the logs go
  on from `topple h u`. In `least_action` it must also be `B`: the IH is used with `B.erase u`.
- `v ≠ u` and `u ≠ v` are different texts for Lean. `Ne.symm` turns one into the other. `¬a = b` is the same as `a ≠ b`.
- `rw [topple_comm h u v hu hv]` rewrites the order `u` then `v` into `v` then `u`, not the reverse.
- `rw [List.perm_cons_erase hm]` fails with "Invalid rewrite argument": a rearrangement is not an equation. Rewrite with
  what follows from it, such as `(List.perm_cons_erase hm).count_eq v` (R25).
- `rw [List.erase_cons_tail huv]` fails with "Application type mismatch", because the lemma wants the Boolean `==` (R21).
- What the model does not check: that some legal log ends in a stable configuration (termination), that grains plus sink
  stay constant, or anything about other shapes than a path. The proof uses only two facts about `topple`: two legal
  topplings commute, and only the site that topples loses grains. It works for every sandpile where these hold.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| equal functions → equal values | `funext x` | R1 |
| open a definition | `unfold D` | R2 |
| every `if` → its branches | `split_ifs`, `split_ifs with hc` | R3 |
| an `if` with a known test | `rw [if_neg hc]`, `rw [if_pos hc]` | R4 |
| use up equations between variables | `subst_vars`, `subst h` | R5 |
| arithmetic on `ℕ`, contradictions | `omega` | R6 |
| induction for every `b` | `induction xs generalizing b with` | R7 |
| empty or non-empty list | `cases l with` | R8 |
| equal or not | `by_cases h : a = b` | R9 |
| `A ∨ B` → two cases | `rcases h with h \| h` | R10 |
| `Legal h (u :: B)` → its two parts | `obtain ⟨h1, h2⟩ := h` | R11 |
| a fact in unfolded form | `have h' : T := h a` | R12 |
| the IH at a new value | `have h := ih c hc` | R13 |
| right side → left side | `rw [← e]`, `rw [← e] at h` | R14 |
| `h1 : A` and `h2 : ¬A` | `exact absurd h1 h2` | R15 |
| the head is a member | `List.mem_cons_self` | R16 |
| a member of the tail is a member | `List.mem_cons_of_mem b h` | R17 |
| `a ∈ b :: l` → two cases | `rw [List.mem_cons] at h` | R18 |
| `a ∈ []` is impossible | `cases h` | R19 |
| erase the head | `rw [List.erase_cons_head]` | R20 |
| erase from the tail | `rw [List.erase_cons_tail (by simpa using hne)]` | R21 |
| `l` against `a :: l.erase a` | `List.perm_cons_erase h` | R22 |
| same head on both sides | `h.cons a` | R23 |
| chain, turn around | `h1.trans h2`, `h.symm` | R24 |
| counts of a rearrangement | `rw [h.count_eq a]` | R25 |
| count of `b :: l` | `rw [List.count_cons]` | R26 |
