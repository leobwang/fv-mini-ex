# H176 · Gale–Shapley ends in a stable perfect matching: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). M301 uses the same machine and proves that no run has
more than `n * n` steps and that some run reaches a stuck state; you do not need it here.
**New here:** an inductive invariant that you find yourself, runs as `Relation.ReflTransGen`, the inverse of a
bijection (`Equiv.symm`), and the pigeonhole principle for functions `Fin n → Fin n`.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal", for example `P : ℕ → Prop`. The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- `G` alone is any goal: the step changes the context only.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[DecidableEq α]` is a
  requirement on `α` (a *type class*): `[DecidableEq α]` says that equality on `α` can be computed, `[Finite α]`
  that `α` is finite, `[LinearOrder α]` that any two elements can be compared. `Fin n` meets all three.
- The examples use a shelf (`Shelf`, with the field `items : ℕ`; a step `Take s t` removes at least one item;
  `Closed s` means that no step is possible from `s`), an optional limit (`within limit x : Bool`), and two
  counters (`Two`, with fields `a` and `b`).
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `s.next m` | how many proposals man `m` has made in state `s` |
| `s.fiance w = some m` | woman `w` is engaged to man `m`; `none` means that she is free |
| `Fin n ≃ Fin n` | a bijection, here a ranking: every place is taken exactly once |
| `(P.mpref m) k` | the woman in place `k` on man `m`'s list |
| `(P.mpref m).symm w` | the inverse direction: the place of `w` on his list; `mrank P m w` unfolds to this |
| `(P.wrank w) m` | the place of man `m` on woman `w`'s list; smaller is better |
| `↑(mrank P m w)` | the same place as a number in `ℕ`, so that it can be compared with `s.next m` |
| `↑(mrank P m w) < s.next m` | `m` has asked `w` at some time |
| `⟨s.next m, hk⟩` | the number `s.next m` as an element of `Fin n`; `hk` proves that it is `< n` |
| `Function.update f i b` | the function `f` with its value at `i` replaced by `b` |
| `{ next := …, fiance := … }` | a state written out field by field; `{ … }.fiance w` is its value for `w` |
| `accepts P s w m = true` | the program `accepts` answers yes |
| `Relation.ReflTransGen (Step P) (init n) s` | what `Reachable P s` unfolds to: a run of zero or more steps to `s` |
| `b✝`, `c✝`, `h✝` | names Lean made up; you cannot type them |

---

## Part 1 · `asked_step`

Statement: after a proposal of `m`, "man `i` has asked woman `w`" holds for the pairs for which it held before,
and for one new pair: `m` and the woman he asks now. Here "has asked" is a comparison of a place with a counter.

In a milestone the proof starts after `by`: replace `sorry` by your tactics.

**R1 · `rw [Function.update_apply]`** changes the **goal**: the value of an updated function becomes an `if`.
Placeholders: `{α β : Type} [DecidableEq α] (f : α → β) (i j : α) (b : β)`.

| Before | After |
|---|---|
| `⊢ P (Function.update f i b j)` | `⊢ P (if j = i then b else f j)` |

In Part 3 the update sits inside a written-out state, in a hypothesis. There use
`simp only [Function.update_apply] at h`, which evaluates the field as well (`f : ℕ → ℕ`):

| Before | After `simp only [Function.update_apply] at h` |
|---|---|
| `h : { items := Function.update f i 5 j }.items = c ⊢ G` | `h : (if j = i then 5 else f j) = c ⊢ G` |

**R2 · `split_ifs with hc`** changes the **goal list**: one goal per branch of the `if`, with the condition or
its negation in the context. Placeholders: `(c : Prop) [Decidable c] (x y : ℕ)`. It finds an `if` anywhere in
the goal, also inside a written-out state. With `at h` it splits an `if` in a hypothesis.

| Before | After |
|---|---|
| `⊢ P (if c then x else y)` | `hc : c ⊢ P x`, `hc : ¬c ⊢ P y` |
| `h : (if c then x else y) = z ⊢ G` | `hc : c, h : x = z ⊢ G`, `hc : ¬c, h : y = z ⊢ G` |

**R3 · `subst h`** changes the **context and the goal**: `h : x = y` disappears, and `y` is replaced by `x`
everywhere. Placeholders: `{α : Type} (x y : α)`. `subst h1 h2` does two at once.

| Before | After |
|---|---|
| `h : x = y ⊢ Q x y` | `⊢ Q x x` |

**R4 · `simp only [d, l₁, l₂]`** changes the **goal**: it opens the definition `d` and applies the lemmas you
name, nothing else. `true_and` is `(True ∧ A) = A`, and an equation `i = i` counts as `True`. `false_and` and
`false_or` remove an alternative that a hypothesis `hi : ¬i = j` refutes. Placeholders: `(i j n : ℕ)
(A B : Prop)`, and `double`, defined by `def double (n : ℕ) : ℕ := n + n`.

| Before | After |
|---|---|
| `⊢ P (i = i ∧ double n = 6)` | after `simp only [double, true_and]`: `⊢ P (n + n = 6)` |
| `hi : ¬i = j ⊢ P (i = j ∧ A ∨ B)` | after `simp only [hi, false_and, false_or]`: `⊢ P B` |

**R5 · `rw [← Equiv.symm_apply_eq]`** changes the **goal**. The lemma is `e.symm x = k ↔ x = e k`, and `←` uses
it right to left: "`x` is what `e` gives for `k`" becomes "the inverse gives `k` for `x`". Placeholders:
`{α β : Type} (e : α ≃ β) (x : β) (k : α)`, where `e.symm : β ≃ α` is the inverse of `e`.

| Before | After |
|---|---|
| `⊢ P (x = e k)` | `⊢ P (e.symm x = k)` |

**R6 · `rw [Fin.ext_iff]`, then `dsimp only`** changes the **goal**: two elements of `Fin n` are equal when their
numbers are, and `dsimp only` computes the number of `⟨k, hk⟩`. Placeholders:
`(n k : ℕ) (hk : k < n) (x : Fin n)`.

| Before | After `rw [Fin.ext_iff]` | After `dsimp only` |
|---|---|---|
| `⊢ P (x = ⟨k, hk⟩)` | `⊢ P (↑x = ↑⟨k, hk⟩)` | `⊢ P (↑x = k)` |

**R7 · `omega`** **closes** linear statements over `ℕ` and `ℤ`, using the hypotheses in the context. It takes
`↔`, `∧`, `∨`, `¬` apart by itself, and it treats a term it cannot read (`s.next m`, `↑(mrank P m w)`) as an
unknown number. It also knows that `↑x < n` for `x : Fin n`. Placeholders: `(a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ a ≤ b ↔ a = b ∨ a < b` | no goals |

---

## Part 2 · `Inv`

This hole is a definition, not a proof: replace `sorry` by a Prop about `P` and `s`, a conjunction `… ∧ …`. The
SKELETON gives the roles of three parts. An invariant has three duties:

1. it holds in the first state;
2. if it holds before a step, it holds after the step;
3. it implies what you want at the end.

If duty 2 fails for the claim you want, look at the claim after the step, find out which fact about the old state
is missing, and add that fact as a new part. Then the new part has to survive steps, too.

**W2: a claim that a step does not keep.** `Two` has counters `a` and `b`. A step `Hop s t` puts the old `b` into
`a`, and the old `a + 1` into `b`. The claim is `s.a ≤ s.b`. After a step it reads `s.b ≤ s.a + 1`, and
`s.a ≤ s.b` does not give that. So the invariant gets a second part:

```lean
def Close (s : Two) : Prop := s.a ≤ s.b ∧ s.b ≤ s.a + 1
```

| After | State |
|---|---|
| R8 | `h1 : s.a ≤ s.b, h2 : s.b ≤ s.a + 1 ⊢ Close t` |
| R9 | `h1 : s.a ≤ s.b, h2 : s.b ≤ s.a + 1 ⊢ Close { a := s.b, b := s.a + 1 }` |
| `refine ⟨?_, ?_⟩`, first goal | `⊢ { a := s.b, b := s.a + 1 }.a ≤ { a := s.b, b := s.a + 1 }.b` |

The first goal is `h2`, up to computing the fields, so `exact h2` closes it.

To test a candidate on paper, try 2 men and 2 women. Is there a state that satisfies all your parts, where both
women are engaged and a pair blocks? If so, no proof of `gs_stable` can use this `Inv`, and the state shows you
which part is missing.

---

## Part 3 · `inv_step`

Statement: if `Inv P s` and `Step P s s'`, then `Inv P s'`. One man `m` proposes to one woman `w₀`. She accepts or
she refuses. In both cases his counter goes up.

### Opening the step

**R8 · `obtain ⟨h1, h2, h3⟩ := h`** changes the **context**: a conjunction becomes its parts. It opens a
definition such as `Inv`, `Free` or `Blocking` by itself. For an `∃`, the first name is the object that exists.
Placeholders: `(A B C : Prop)`, `{α : Type} (Q R : α → Prop)`. Nested patterns work:
`obtain ⟨h1, ⟨x, hq, hr⟩, h2⟩ := h`.

| Before | After |
|---|---|
| `h : A ∧ B ∧ C ⊢ G` | `h1 : A, h2 : B, h3 : C ⊢ G` |
| `h : ∃ x, Q x ∧ R x ⊢ G` | `x : α, hq : Q x, hr : R x ⊢ G` |

**R9 · `cases h with | rule a h₁ h₂ => …`** changes the **context and the goal**: a step can only come from a
rule of the relation, so you get that rule's data, and the new state is written out. You choose the names.
Placeholders: `(s t : Shelf) (h : Take s t)`; the one rule of `Take` is `take`. The rule of `Step` is `propose`.

| Before | After `cases h with \| take k hle hpos` |
|---|---|
| `h : Take s t ⊢ Q t` | `k : ℕ, hle : k ≤ s.items, hpos : 0 < k ⊢ Q { items := s.items - k }` |

**R10 · `generalize e = x at h ⊢`** changes the **context and the goal**: the term `e` becomes a new variable
`x`, in `h` and in the goal. Use it when a long term gets in the way and you no longer need to know what it is.
Placeholders: `(f : ℕ → ℕ) (a : ℕ)`, `e` is `f (a + 1)`.

| Before | After |
|---|---|
| `h : Q (f (a + 1)) ⊢ P (f (a + 1))` | `x : ℕ, h : Q x ⊢ P x` |

Everything you want to know about `e` must be in `h` before you do this: after it, `x` is any number.

**R11 · `simp only [d, hv, decide_eq_true_eq] at h`** changes the **context**: a `Bool` program that answers
`true` becomes the Prop that it tests. `hv` tells `simp` which branch of the `match` applies, and
`decide_eq_true_eq` is `(decide p = true) = p`. Placeholders: `(limit : Option ℕ) (x b : ℕ)`, and `within`:

```lean
def within (limit : Option ℕ) (x : ℕ) : Bool :=
  match limit with
  | none => true
  | some b => decide (x ≤ b)
```

| Before | After |
|---|---|
| `hv : limit = some b, h : within limit x = true ⊢ G` | `h : x ≤ b ⊢ G` |
| `hv : limit = none, h : ¬within limit x = true ⊢ G` | with `not_true_eq_false` instead of `decide_eq_true_eq`: no goals |

`simpa only [d, hv, decide_eq_true_eq] using h` does the same and then closes the goal with the result.

### Who is engaged to whom after the step

**R12 · `cases h`** for `h : some a = some b` changes the **context and the goal**: `a` and `b` become one
variable. For `h : none = some b` or `h : some a = none` it **closes** the goal, because these equations are
false. Placeholders: `{α : Type} (a b : α)`.

| Before | After |
|---|---|
| `h : some a = some b ⊢ Q a b` | `⊢ Q a a` |
| `h : none = some b ⊢ G` | no goals |

**W1: who has the value `c` after one change?** R1 and R2 on a hypothesis, then R12 in the first goal. Here
`f : Fin 4 → Option ℕ`:

| After | State |
|---|---|
| start | `h : Function.update f k (some b) j = some c ⊢ j = k ∧ b = c ∨ j ≠ k ∧ f j = some c` |
| R1 (`at h`) | `h : (if j = k then some b else f j) = some c ⊢ j = k ∧ b = c ∨ j ≠ k ∧ f j = some c` |
| R2 (`at h`), first goal | `hj : j = k, h : some b = some c ⊢ j = k ∧ b = c ∨ j ≠ k ∧ f j = some c` |
| R2 (`at h`), second goal | `hj : ¬j = k, h : f j = some c ⊢ j = k ∧ b = c ∨ j ≠ k ∧ f j = some c` |

**R13 · `exact absurd h h'`** **closes** any goal, from a proof `h : A` and a proof `h' : ¬A`. Placeholders:
`(A G : Prop)`. `hfree : Free s m` is a function: `hfree w` proves `s.fiance w ≠ some m`, and `≠` is a `¬`.

| Before | After |
|---|---|
| `h : A, h' : ¬A ⊢ G` | no goals |

### Using milestone 1

**R14 · `h.mp`, `h.mpr`** use one direction of `h : A ↔ B`. `h.mp : A → B` turns a fact into a new fact;
`refine h.mpr ?_` changes the goal `A` into `B`. If `h` begins with `∀ i w`, write `(h i w).mp`. Placeholders:
`(A B : Prop)`.

| Before | After |
|---|---|
| `h : A ↔ B ⊢ A` | after `refine h.mpr ?_`: `h : A ↔ B ⊢ B` |
| `h : A ↔ B, ha : A ⊢ G` | after `have hb := h.mp ha`: `hb : B ⊢ G` |

To prove an `∨`, give a proof of one side: `.inl ha` for the left side, `.inr hb` for the right side.

| Before | After `exact .inr hb` |
|---|---|
| `hb : B ⊢ A ∨ B` | no goals |

**R15 · `rcases h with ⟨h1, h2⟩ | h3`** changes the **goal list**: one goal for each side of an `∨`. The pattern
on each side may take that side apart. Placeholders: `(A B C : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ∨ C ⊢ G` | `h1 : A, h2 : B ⊢ G`, `h3 : C ⊢ G` |

**R16 · `refine ⟨w, ?_, ?_⟩`** changes the **goal**: you name the witness `w` of an `∃`, and prove what is
claimed about it. If you have the proofs, `exact ⟨w, hq, hr⟩` closes the goal at once. Placeholders:
`{α : Type} (Q R : α → Prop) (w : α)`.

| Before | After |
|---|---|
| `⊢ ∃ x, Q x ∧ R x` | `⊢ Q w`, `⊢ R w` |

A claim about an `if` whose condition you know: `if_pos hc` proves it.

| Before | After `exact if_pos hc` |
|---|---|
| `hc : c ⊢ (if c then x else y) = x` | no goals |

**R17 · `lt_trans`, `.le`, `.trans`, `not_lt`** work with chains. `lt_trans h1 h2` chains two `<`. `h1.le` weakens
`a < b` to `a ≤ b`, and `h1.le.trans h2` chains two `≤`. `not_lt : ¬a < b ↔ b ≤ a`, used with `.mp` and `.mpr`.
`le_refl _` proves `a ≤ a`. Placeholders: `{α : Type} [LinearOrder α] (a b c : α)`.

| Before | After |
|---|---|
| `h1 : a < b, h2 : b < c ⊢ a < c` | `exact lt_trans h1 h2`: no goals |
| `h1 : a < b, h2 : b ≤ c ⊢ a ≤ c` | `exact h1.le.trans h2`: no goals |
| `h : ¬a < b ⊢ G` | after `have h1 := not_lt.mp h`: `h1 : b ≤ a ⊢ G` |
| `h : b ≤ a ⊢ ¬a < b` | `exact not_lt.mpr h`: no goals |

**R18 · `cases hv : e with | none => … | some b => …`** changes the **goal list**: one goal for each possible
value of `e`. `hv` records the value, and `e` is replaced by it in the goal. Placeholders:
`(f : ℕ → Option ℕ) (i : ℕ)`, `e` is `f i`.

| Before | After |
|---|---|
| `⊢ P (f i)` | `hv : f i = none ⊢ P none`, `b : ℕ, hv : f i = some b ⊢ P (some b)` |

---

## Part 4 · `free_has_next`

Statement: with the invariant, a free man `m` has `s.next m < n`. Otherwise he has asked all `n` women, so all
`n` women are engaged, to `n` different men, and none of them is `m`. That is one man too many.

**R19 · `by_contra h`** changes the **context and the goal**: the negation of the goal becomes a hypothesis, and
the goal is `False`. Placeholders: `(A : Prop)`.

| Before | After |
|---|---|
| `⊢ A` | `h : ¬A ⊢ False` |

**R20 · `choose g hg using h`** changes the **context**: from "for every `x` there is a `y`" it makes a function
`g` that picks such a `y`. Placeholders: `{α β : Type} (R : α → β → Prop)`.

| Before | After |
|---|---|
| `h : ∀ (x : α), ∃ y, R x y ⊢ G` | `g : α → β, hg : ∀ (x : α), R x (g x) ⊢ G` |

**R21 · `intro x y he`** on `Function.Injective g` changes the **goal**: injective means that equal values come
from equal arguments. Placeholders: `{α β : Type} (g : α → β)`.

| Before | After |
|---|---|
| `⊢ Function.Injective g` | `x y : α, he : g x = g y ⊢ x = y` |

**R22 · `rw [he] at h`** changes the **context**: it rewrites in `h` instead of the goal. Placeholders:
`{α : Type} (Q : α → Prop) (a b : α)`.

| Before | After |
|---|---|
| `he : a = b, h : Q a ⊢ G` | `he : a = b, h : Q b ⊢ G` |

**R23 · `obtain ⟨x, hx⟩ := Finite.surjective_of_injective hg y`** changes the **context**. This is the pigeonhole
principle: an injective function from a finite type to itself hits every `y`. Placeholders:
`{α : Type} [Finite α] (g : α → α) (hg : Function.Injective g) (y : α)`.

| Before | After |
|---|---|
| `hg : Function.Injective g ⊢ G` | `x : α, hx : g x = y ⊢ G` |

**W3: the pigeonhole as a chain**, with R20, R21, R22, R23. Every `x : Fin n` is worth some points `k : Fin n`,
and no two of them are worth the same. Then every number of points occurs:

| After | State |
|---|---|
| start | `hall : ∀ (x : Fin n), ∃ k, Worth x k ⊢ ∃ x, Worth x k` |
| R20 | `g : Fin n → Fin n, hg : ∀ (x : Fin n), Worth x (g x) ⊢ ∃ x, Worth x k` |
| `have hgi : Function.Injective g` | `hgi : Function.Injective g ⊢ ∃ x, Worth x k` |
| R23 | `x : Fin n, hx : g x = k ⊢ ∃ x, Worth x k` |
| `have h1 := hg x`, R22 | `hx : g x = k, h1 : Worth x k ⊢ ∃ x, Worth x k` |

---

## Part 5 · `stuck_perfect`

Statement: with the invariant, a stuck state has a perfect matching. If a man were free, he would have a next woman
by milestone 4, and a step would be possible. So all men are engaged, and a second pigeonhole, now from men to
women, says that all women are.

To prove `s.fiance w ≠ none`, use `intro hw`: `≠` is a `¬`, so you get `hw : s.fiance w = none` and the goal
`False`.

**R24 · `push Not at h`** changes the **context**: it moves `¬` inwards, so "there is no `x`" becomes "for every
`x`, not". Placeholders: `{α β : Type} (f : α → β) (b : β)`.

| Before | After |
|---|---|
| `h : ¬∃ x, f x = b ⊢ G` | `h : ∀ (x : α), f x ≠ b ⊢ G` |

**R25 · `exact hst _ (.rule a h₁ h₂)`** **closes** the goal `False`: `hst` says that no step leads anywhere, and
`.rule a h₁ h₂` is a step. Lean reads the state after the step off the rule, so `_` is enough. Placeholders:
`(s : Shelf)`, `Closed s := ∀ t, ¬ Take s t`, and the rule `take`.

| Before | After `exact hst _ (.take s.items (le_refl _) hpos)` |
|---|---|
| `hst : Closed s, hpos : 0 < s.items ⊢ False` | no goals |

---

## Part 6 · `gs_stable`

Statement: a state that is reachable and stuck holds a stable matching: a perfect matching that no pair blocks.

This theorem ends in `:=`, so a tactic proof starts with `by`: replace `sorry` with `by`, and write the tactics
indented below it.

**R26 · `induction hr with | refl => … | tail _ hstep ih => …`** changes the **goal list**: one goal per rule of
`Relation.ReflTransGen r a b`, which says that finitely many `r`-steps lead from `a` to `b`. `refl` is the run of
zero steps. `tail` is a run to `b✝` followed by one step to `c✝`; `ih` is the claim for `b✝`, and the goal is the
claim for `c✝`. It also works on `h : Reachable P t`. Placeholders:
`{α : Type} (r : α → α → Prop) (Q : α → Prop) (a b : α)`.

| Before | After |
|---|---|
| `hr : Relation.ReflTransGen r a b ⊢ Q b` | `⊢ Q a`, `hstep : r b✝ c✝, ih : Q b✝ ⊢ Q c✝` |

In the `tail` goal, `exact my_step _ _ ih hstep` is enough when `my_step` is the lemma about one step: Lean fills
in the two states. The second half of W2 in `guide.lean` shows the whole pattern, with `simp [Close]` for the
first state.

---

## Traps

- "She is engaged to somebody at least as good" and "no man has two women" are **not enough** for `gs_stable`. A
  state in which two men are engaged and both counters are 0 satisfies both, and a pair may block in it. No run
  reaches such a state, but your `Inv` has to say so.
- While `Inv` is `sorry`, `obtain ⟨…⟩ := h` in milestone 3 fails with "Tactic `rcases` failed: `h : sorry` is not
  an inductive datatype". Define `Inv` first.
- `rw` does not look inside a written-out state. `rw [Function.update_apply] at h1` on
  `{ next := …, fiance := Function.update … }.fiance w = some i` fails with "Did not find an occurrence of the
  pattern". Use `simp only [Function.update_apply] at h1` (R1).
- In milestone 1, do R4 before R6. While `i = i` is still in the goal, `rw [Fin.ext_iff]` rewrites that equation
  and not the one you want, and the `dsimp only` of R6 fails with "`dsimp` made no progress". If you leave out
  `dsimp only`, `omega` fails: it reads `↑⟨s.next i, hk⟩` as an unknown number.
- `generalize` before the `have` of milestone 1 loses the link between `w₀` and the place `s.next m`. First put
  the fact into the context, then name `w₀` in both places: `at hnew ⊢`.
- `split_ifs at h1 h2 with hw hw'` makes four goals but uses each name once: in the last two, the condition about
  `w'` is called `h✝`. Give more names (`with hw hw' hw''`) if you need it.
- After `cases hf : s.fiance w`, the goal contains `some m'` in place of `s.fiance w`. The first claim about your
  witness is then `some m' = some m'`: prove it by `rfl`, not by `hf`.
- `hlt : mrank P m w < mrank P m w'` compares in `Fin n`, `h1 : ↑(mrank P m w') < s.next m` in `ℕ`.
  `lt_trans hlt h1` works, and so does `omega`; `hlt.trans h1` fails with "Application type mismatch".
- `hm : ¬∃ w', s.fiance w' = some m` is not accepted as a proof of `Free s m` ("Application type mismatch").
  `push Not at hm` gives it the right form (R24). Older texts write `push_neg`, which is deprecated.
- In `gs_stable`, induction on `hr` itself takes `hs : Stuck P s` along, and the hypothesis becomes
  `ih : Stuck P b✝ → Inv P b✝`. That is useless, because `b✝` is not stuck. State the `have` for every `t`.
- `grind` and `try?` are banned: given that `mpref m` and its inverse undo each other,
  `grind` proves all of milestone 3 in one line. Working out
  what one step changes is the technique to learn here.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| value of an updated function | `rw [Function.update_apply]`, or `simp only [Function.update_apply] at h` | R1 |
| cases of an `if` | `split_ifs with hc`, `split_ifs at h with hc` | R2 |
| use `h : x = y` everywhere | `subst h` | R3 |
| open a definition, drop `True` / `False` | `simp only [d, true_and]`, `simp only [hi, false_and, false_or]` | R4 |
| `x = e k` → `e.symm x = k` | `rw [← Equiv.symm_apply_eq]` | R5 |
| equation in `Fin n` → equation in `ℕ` | `rw [Fin.ext_iff]`, `dsimp only` | R6 |
| linear arithmetic on `ℕ` | `omega` | R7 |
| parts of an `∧` or `∃` | `obtain ⟨x, h1, h2⟩ := h` | R8 |
| take a step apart | `cases hstep with \| propose m hfree hk => …` | R9 |
| short name for a long term | `generalize e = x at h`, with ⊢ added at the end to change the goal too | R10 |
| `Bool` program → Prop | `simp only [accepts, hv, decide_eq_true_eq] at h` | R11 |
| `some a = some b`, `none = some b` | `cases h` | R12 |
| contradiction | `exact absurd h h'` | R13 |
| one direction of `↔`; one side of `∨` | `(h i w).mp`, `refine (h i w).mpr ?_`; `.inl ha`, `.inr hb` | R14 |
| cases of an `∨` | `rcases h with ⟨h1, h2⟩ \| h3` | R15 |
| prove an `∃` | `exact ⟨w, h1, h2⟩` | R16 |
| chains, `¬a < b` | `lt_trans h1 h2`, `h1.le.trans h2`, `not_lt.mp h`, `not_lt.mpr h` | R17 |
| cases on a value, keep the equation | `cases hv : e with \| none => … \| some b => …` | R18 |
| suppose not | `by_contra h` | R19 |
| `∀ x, ∃ y` → a function | `choose g hg using h` | R20 |
| prove injective | `intro x y he` | R21 |
| rewrite in a hypothesis | `rw [he] at h` | R22 |
| pigeonhole | `obtain ⟨x, hx⟩ := Finite.surjective_of_injective hg y` | R23 |
| `¬∃` → `∀ … ≠` | `push Not at h` | R24 |
| a step from a stuck state | `exact hst _ (.propose m hm hlt)` | R25 |
| a fact about every reachable state | `induction ht with \| refl => … \| tail _ hstep ih => …` | R26 |
| see the state | infoview | |
