# H145 · The attribute-closure algorithm is sound and complete: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). The functional-dependency definitions are those of E146 and
M246, repeated here. **New here:** iterating a function (`f^[n]`), unions of a family of finite sets
(`Finset.biUnion`), counting elements (`Finset.card`), and using a hypothesis
about every relation by choosing one relation.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal", and `G` is a goal that the step does not touch.
- Placeholders are written as Lean binders. `{α : Type}` is any type. `[DecidableEq α]` says that equality on
  `α` can be computed; `∪` on finite sets needs it. `[Fintype α]` says that `α` has finitely many elements.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The guide works on other objects. This is what they stand for:

| Guide | Exercise |
|---|---|
| `Below S f c`: `c` is an upper bound for `f` on `S` (a `∀ x ∈ S` behind a name) | `Agree`, `SatFD`, `SatAll` |
| `withHalves S`: `S` with the halves of its numbers (a `∪` behind a name) | `step F X` |
| `halvesAfter n S`: `n` rounds of `withHalves` | `closure F X` |

## Reading the goals

| You see | It means |
|---|---|
| X → Y (in the text) | a functional dependency, not Lean's `→` |
| `fd.1`, `fd.2` | the left and the right side of the dependency `fd = (L, M)` |
| `F.toFinset` | the list `F` as a finite set |
| `{fd ∈ F.toFinset \| fd.1 ⊆ Z}` | the dependencies in `F` whose left side lies inside `Z` (a `Finset.filter`) |
| `I.biUnion g` | the union of the sets `g i` for all `i ∈ I` |
| `….biUnion Prod.snd` | the union of the right sides; `Prod.snd fd` is `fd.2` |
| `f^[n] x` | `f` applied `n` times to `x` |
| `(step F)^[k] X` | what `k` rounds of the algorithm reach from `X` |
| `S.card` | the number of elements of the finite set `S` |
| `Fintype.card A` | the number of elements of the type `A` |
| `S ⊂ T` | `S ⊆ T` and `S ≠ T` |
| `{fun x => true, fun a => decide (a ∈ C)}` | a relation with two tuples: true everywhere; true exactly on `C` |
| `decide p` | the `Bool` that is `true` if `p` holds, `false` if not |
| `(fun x => true) b` | the first tuple at `b`; it is `true` by computation |
| `(fun a => decide (a ∈ C)) b` | the second tuple at `b`; it is `decide (b ∈ C)` by computation |

---

## Part 1 · `step_sound` (milestone 1)

Statement: if `R` satisfies `F`, and X → Z holds in `R`, then X → (one round from `Z`) holds in `R`. Most of
the work is to take the membership `a ∈ step F Z` apart.

**R1 · `intro x hx`** changes the **context and the goal**. `Below S f c` does not start with `∀`, but its
body does, and `intro` looks through the name. Placeholders: `{α : Type} (S : Finset α) (f : α → ℤ) (c : ℤ)`.

| Before | After |
|---|---|
| `⊢ Below S f c` | `x : α, hx : x ∈ S ⊢ f x ≤ c` |

`SatFD` is a longer `∀`: `intro t ht u hu hX a ha` goes all the way down to one attribute.

**R2 · `have e := h x hx`** changes the **context**: a `∀` behind a name is used like a function, on an
element and its membership proof. Placeholders: `(h : Below S f c) (x : α) (hx : x ∈ S)`.

| Before | After |
|---|---|
| `h : Below S f c, hx : x ∈ S ⊢ G` | `e : f x ≤ c ⊢ G` |

**R3 · `rcases Finset.mem_union.mp hx with hS | hT`** changes the **goal list**: one goal per side. The lemma
is `Finset.mem_union : x ∈ S ∪ T ↔ x ∈ S ∨ x ∈ T`, and `.mp` is its left-to-right direction. It also works
when the `∪` is inside a definition. Placeholders: `{α : Type} [DecidableEq α] (S T : Finset α) (x : α)`.

| Before | After |
|---|---|
| `hx : x ∈ S ∪ T ⊢ G` | `hS : x ∈ S ⊢ G`, `hT : x ∈ T ⊢ G` |
| `hx : x ∈ withHalves S ⊢ G` | `hS : x ∈ S ⊢ G`, `hI : x ∈ Finset.image (fun n => n / 2) S ⊢ G` |

**R4 · `obtain ⟨i, hi, hix⟩ := Finset.mem_biUnion.mp hx`** changes the **context**: an element of a union
comes from some index. The lemma is `x ∈ I.biUnion g ↔ ∃ i ∈ I, x ∈ g i`. Placeholders:
`{ι α : Type} [DecidableEq α] (I : Finset ι) (g : ι → Finset α) (x : α)`.

| Before | After |
|---|---|
| `hx : x ∈ I.biUnion g ⊢ G` | `i : ι, hi : i ∈ I, hix : x ∈ g i ⊢ G` |

**R5 · `obtain ⟨hS, hp⟩ := Finset.mem_filter.mp hx`** changes the **context**: membership in a filter is
membership plus the condition. Placeholders:
`{α : Type} (S : Finset α) (p : α → Prop) [DecidablePred p] (x : α)` (`p` can be computed).

| Before | After |
|---|---|
| `hx : x ∈ Finset.filter p S ⊢ G` | `hS : x ∈ S, hp : p x ⊢ G` |
| `hn : n ∈ {m ∈ S \| m ≤ 7} ⊢ G` | `hS : n ∈ S, hp : n ≤ 7 ⊢ G` |

**R6 · `have hl := List.mem_toFinset.mp hx`** changes the **context**: back from the finite set to the list.
Placeholders: `{α : Type} [DecidableEq α] (l : List α) (x : α)`.

| Before | After |
|---|---|
| `hx : x ∈ l.toFinset ⊢ G` | `hl : x ∈ l ⊢ G` |

**R7 · `have hT := hST hx`** changes the **context**. An inclusion `S ⊆ T` is used as a function; the element
is implicit, so you do not write it. Placeholders: `(S T : Finset α) (x : α)`.

| Before | After |
|---|---|
| `hST : S ⊆ T, hx : x ∈ S ⊢ G` | `hT : x ∈ T ⊢ G` |

**R8 · `refine h ?_ x hx`** changes the **goal** to the premise of `h`. The conclusion of `h` is a `∀` behind
a name, so it takes the element and its proof after the premise. Placeholders:
`(S T : Finset α) (f : α → ℤ) (c d : ℤ)`.

| Before | After |
|---|---|
| `h : Below S f c → Below T f d, hx : x ∈ T ⊢ f x ≤ d` | `⊢ Below S f c` |

---

## Part 2 · `grow_or_stable` (milestone 2)

Statement: after `k` rounds, either one more round changes nothing, or there are at least `X.card + k`
attributes.

**R9 · `induction n with`** changes the **goal list**: one goal for `0`, one for `n + 1` with the induction
hypothesis `ih`. `f^[0] x` is `x` by computation, so `exact` accepts a proof about `x`. For a `≤`
that proof is often `le_rfl : a ≤ a` (second row). Placeholders:
`{α : Type} (f : α → α) (x : α) (n : ℕ) (P : α → Prop)`; in the second row `α` is `ℕ`.

| Before | After |
|---|---|
| `n : ℕ ⊢ P (f^[n] x)` | `⊢ P (f^[0] x)`, `ih : P (f^[n] x) ⊢ P (f^[n + 1] x)` |
| `⊢ x ≤ f^[0] x` | closed by `exact le_rfl` |

**R10 · `rw [Function.iterate_succ_apply']`** changes the **goal**: the last application comes out in front.
Placeholders: as in R9.

| Before | After |
|---|---|
| `⊢ P (f^[n + 1] x)` | `⊢ P (f (f^[n] x))` |

**R11 · `by_cases he : a = b`** changes the **goal list**: one goal per answer. Placeholders:
`{α : Type} (a b : α)`.

| Before | After |
|---|---|
| `⊢ G` | `he : a = b ⊢ G`, `he : ¬a = b ⊢ G` |

**R12 · `rw [he]` with `he : f a = a`** changes the **goal**: every `f a` becomes `a`. In `f (f a) = f a` that
removes one `f` on each side. Placeholders: `{α : Type} (f : α → α) (a : α)`.

| Before | After |
|---|---|
| `he : f a = a ⊢ f (f a) = f a` | `⊢ f a = a` |

**R13 · `have hB := h.resolve_left hA`** changes the **context**: if one side of an "or" is false, the other
holds. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `h : A ∨ B, hA : ¬A ⊢ G` | `hB : B ⊢ G` |

**R14 · `Finset.subset_union_left`** **closes** `S ⊆ S ∪ T`, also when the `∪` is inside a definition. In a
`have`, write the type of the new fact out. Placeholders: `{α : Type} [DecidableEq α] (S T : Finset α)`.

| Before | After |
|---|---|
| `⊢ S ⊆ S ∪ T` | closed |
| `⊢ G` | `hsub : S ⊆ withHalves S ⊢ G` |

The second row is `have hsub : S ⊆ withHalves S := Finset.subset_union_left`.

**R15 · `have hs := hST.ssubset_of_ne hne`** changes the **context**: an inclusion between different sets is
strict. The argument must have the type `S ≠ T`, in that direction; `Ne.symm` flips it. Placeholders:
`{α : Type} (S T : Finset α)`.

| Before | After `have hs := hST.ssubset_of_ne (Ne.symm hne)` |
|---|---|
| `hST : S ⊆ T, hne : ¬T = S ⊢ G` | `hs : S ⊂ T ⊢ G` |

**R16 · `have hlt := Finset.card_lt_card hs`** changes the **context**: a strictly smaller set has fewer
elements. Placeholders: `{α : Type} (S T : Finset α)`.

| Before | After |
|---|---|
| `hs : S ⊂ T ⊢ G` | `hlt : S.card < T.card ⊢ G` |

**R17 · `omega`** **closes** a goal of linear arithmetic over `ℕ` and `ℤ`, and it uses the hypotheses in the
context. Each `S.card` is an unknown number to it. Placeholders: `(S T : Finset α) (n k : ℕ)`.

| Before | After |
|---|---|
| `h : n + k ≤ S.card, hlt : S.card < T.card ⊢ n + (k + 1) ≤ T.card` | closed |

---

## Part 3 · `closure_fixed` (milestone 3)

Statement: one more round after the closure changes nothing. Milestone 2 at `k = Fintype.card A` leaves one
case: the closure has at least as many elements as `A` has.

**R18 · `have hu := Finset.card_le_univ S`** changes the **context**: no set has more elements than its type.
Placeholders: `{α : Type} [Fintype α] (S : Finset α)`.

| Before | After |
|---|---|
| `⊢ G` | `hu : S.card ≤ Fintype.card α ⊢ G` |

**R19 · `unfold d at h ⊢`** changes the **context and the goal**: the name `d` becomes its body, in `h` and in
the goal (`⊢` stands for the goal). Placeholders: `d` is `halvesAfter`, `(S : Finset ℕ) (b : ℕ)`.

| Before | After |
|---|---|
| `h : b ≤ (halvesAfter 3 S).card ⊢ (halvesAfter 3 S).card + b ≤ 10` | `h : b ≤ (withHalves^[3] S).card ⊢ (withHalves^[3] S).card + b ≤ 10` |

**R20 · `have e := Finset.eq_of_subset_of_card_le hST hle`** changes the **context**: a subset with at least as
many elements is the whole set. Placeholders: `{α : Type} (S T : Finset α)`.

| Before | After |
|---|---|
| `hST : S ⊆ T, hle : T.card ≤ S.card ⊢ G` | `e : S = T ⊢ G` |

**W3** chains R18, R17 and R20: `S ⊆ T` and `S.card = Fintype.card α` give `S = T`.

---

## Part 4 · `start_subset_closure` (milestone 4)

Statement: the closure of `X` contains `X`.

**R21 · `have key : ∀ n : ℕ, P n`** changes the **goal list**: first the general claim, then the old goal with
`key` in the context. Use it when the goal is about one fixed number: the claim for every `n` gives induction a
variable to run on.
Placeholders: `{α : Type} [Fintype α] (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (Fintype.card α)` | `⊢ ∀ (n : ℕ), P n`, `⊢ P (Fintype.card α)` |

Close the old goal with `exact key (Fintype.card α)`.

**R22 · `refine hST.trans ?_`** changes the **goal**: the first half of a chain of inclusions is done. With
both halves, `exact hST.trans hTU` closes it. `subset_rfl` closes `S ⊆ S`. Placeholders:
`{α : Type} (S T U : Finset α)`.

| Before | After |
|---|---|
| `hST : S ⊆ T ⊢ S ⊆ U` | `⊢ T ⊆ U` |
| `⊢ S ⊆ S` | closed by `exact subset_rfl` |

---

## Part 5 · `two_tuples_sat` (milestone 5)

Statement: if a round changes nothing in `C`, then the relation with the two tuples "true everywhere" and
"true exactly on `C`" satisfies `F`. It is the countermodel for
completeness: when `X ⊆ C`, it satisfies X → Y only if `Y ⊆ C`.

**R23 · `rw [← he]` with `he : f S = S`** changes the **goal**: it writes `S` as `f S`. The goal gets longer,
but `f S` may be easier to enter. Placeholders: `(f : Finset α → Finset α) (S : Finset α) (x : α)`.

| Before | After |
|---|---|
| `he : f S = S ⊢ x ∈ S` | `⊢ x ∈ f S` |

**R24 · `refine Finset.mem_union_right S ?_`** changes the **goal**: prove that `x` is in the second part. The
explicit argument is the other set, the first part. Placeholders: `(S T : Finset α) (x : α)`.

| Before | After |
|---|---|
| `⊢ x ∈ S ∪ T` | `⊢ x ∈ T` |
| `⊢ x ∈ withHalves S` | `⊢ x ∈ Finset.image (fun n => n / 2) S` |

**R25 · `refine Finset.mem_biUnion.mpr ⟨i, ?_, hix⟩`** changes the **goal**: you name the index `i` and give
the proof `hix : x ∈ g i`; `i ∈ I` is left. Placeholders: as in R4.

| Before | After |
|---|---|
| `hix : x ∈ g i ⊢ x ∈ I.biUnion g` | `⊢ i ∈ I` |

**R26 · `refine Finset.mem_filter.mpr ⟨?_, hp⟩`, then `refine List.mem_toFinset.mpr ?_`** change the **goal**,
one layer each. Placeholders:
`{α : Type} [DecidableEq α] (l : List α) (p : α → Prop) [DecidablePred p] (x : α)`.

| Before | After the first | After the second |
|---|---|---|
| `hp : p x ⊢ x ∈ Finset.filter p l.toFinset` | `⊢ x ∈ l.toFinset` | `⊢ x ∈ l` |

**R27 · `rcases hs with rfl | rfl`** changes the **goal list**: one goal per element of the two-element set,
with `s` replaced. Membership in `{a, b}` is by definition `s = a ∨ s = b`. Placeholders:
`{β : Type} (f : ℕ → β) (s : β) (P : β → Prop)`.

| Before | After |
|---|---|
| `hs : s ∈ {f 0, f 1} ⊢ P s` | `⊢ P (f 0)`, `⊢ P (f 1)` |

For two variables, `rcases hs with rfl | rfl <;> rcases ht with rfl | rfl` gives four goals. In **W5** they are

```lean-goal
⊢ 0 * 0 = 0 ∨ 0 = 0
⊢ 0 * 5 = 0 ∨ 0 = 5
⊢ 5 * 0 = 0 ∨ 5 = 0
⊢ 5 * 5 = 0 ∨ 5 = 5
```

**R28 · `of_decide_eq_true h`, `decide_eq_true hp`** change the **context**: from the `Bool` equation to the
proposition, and back. Placeholders: `(p : Prop) [Decidable p]`; `a ∈ C` qualifies.

| Before | After |
|---|---|
| `h : decide p = true ⊢ G` | `hp : p ⊢ G` |
| `hp : p ⊢ G` | `h : decide p = true ⊢ G` |

**R29 · `have e := h.symm`** changes the **context**: the equation the other way round. In a proof term, write
`(…).symm`. Placeholders: `{β : Type} (a b : β)`.

| Before | After |
|---|---|
| `h : a = b ⊢ G` | `e : b = a ⊢ G` |

---

## Part 6 · `closure_sound`

Statement: if `Y ⊆ closure F X`, then X → Y holds in every relation that satisfies `F`. This is milestone 1
repeated: R21 with the claim "X → (what `k` rounds reach) holds", then R9 and R10.

**W1** shows an induction about `f^[n]` where `f` adds at least 2. After R10 the goal is about
`f (f^[n] x)`, so the fact about `f` is used at the point `f^[n] x`:

```lean-goal
⊢ x + 2 * (n + 1) ≤ f^[n + 1] x
⊢ x + 2 * (n + 1) ≤ f (f^[n] x)
```

---

## Part 7 · `closure_complete`

Statement: if X → Y holds in every relation over `Bool` that satisfies `F`, then `Y ⊆ closure F X`. The
hypothesis is about every relation, and you get to choose one.

**R30 · `have e := h _ hs`** changes the **context**: `h` holds for every object, and Lean reads off from `hs`
which one you mean. Placeholders: `{β : Type} (Good Nice : Set β → Prop) (a b : β)`.

| Before | After |
|---|---|
| `h : ∀ (s : Set β), Good s → Nice s, hs : Good {a, b} ⊢ G` | `e : Nice {a, b} ⊢ G` |

**R31 · `simp`** **closes** membership in a set that is written out. As an argument, write `(by simp)`.
Placeholders: `{β : Type} (a b : β)`.

| Before | After |
|---|---|
| `⊢ b ∈ {a, b}` | closed |

**W4** is the idea on a small object: `h` speaks about every colouring `c : β → Bool`, and the colouring that is
`true` exactly on `S` turns `h` into a membership (R30, R28):

| Before | After `have e := h _ hc` |
|---|---|
| `hc : ∀ x ∈ S, (fun z => decide (z ∈ S)) x = true ⊢ y ∈ S` | `e : decide (y ∈ S) = true ⊢ y ∈ S` |

---

## Traps

- `rw [Finset.mem_union] at ha` fails on `ha : a ∈ step F Z` with "Did not find an occurrence of the pattern":
  `rw` looks at the text and sees no `∪`. `Finset.mem_union.mp ha` looks through the definition (R3).
- `Function.iterate_succ_apply` without the `'` gives `(step F)^[k] (step F X)`. The induction hypothesis is
  about `(step F)^[k] X`, so it no longer fits (R10).
- `induction Fintype.card A` at the start of `closure_sound` is useless. The goal `SatFD R X Y` does not contain
  that number, so both cases keep the same goal, and `ih : SatFD R X Y` is the goal itself. `unfold closure at hY ⊢`
  does not help: "Tactic `unfold` failed to unfold `closure`". State a claim about `k` rounds first (R21).
- `omega` cannot do the zero case of `grow_or_stable`, `X.card + 0 ≤ ((step F)^[0] X).card`: it does not compute
  `(step F)^[0] X`, and fails with "omega could not prove the goal". Use `exact le_rfl` (R9).
- `omega` sees `(closure F X).card` and `((step F)^[Fintype.card A] X).card` as two unknowns and fails with "omega
  could not prove the goal". Make them the same text first (R19).
- `hsub.ssubset_of_ne he` with `he : ¬step F S = S` is an "Application type mismatch": it needs `S ≠ step F S`.
  Use `Ne.symm he` (R15). In the same way, R20 gives `closure F X = step F (closure F X)`, the reverse of
  `closure_fixed`.
- `have hsub := Finset.subset_union_left` without a type fails with "typeclass instance problem is stuck": nothing
  says which sets are meant (R14).
- After R27, goals and hypotheses contain unreduced tuples such as `(fun x => true) b`. `exact` computes them;
  `rw` does not. `rw [decide_eq_true …]` fails there with "Did not find an occurrence of the pattern".
- `of_decide_eq_true` needs `decide p = true`. For `true = decide p`, flip the equation first (R29).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| open `SatFD`, `SatAll`, `Agree`, `⊆` in the goal | `intro …` | R1 |
| use such a fact | `h t ht u hu hX a ha` | R2, R8 |
| use an inclusion | `hST hx` | R7 |
| split `x ∈ S ∪ T`, also inside `step` | `rcases Finset.mem_union.mp hx with h \| h` | R3 |
| open `x ∈ I.biUnion g` / a filter / `toFinset` | `Finset.mem_biUnion.mp` / `Finset.mem_filter.mp` / `List.mem_toFinset.mp` | R4, R5, R6 |
| build such a membership | `Finset.mem_union_right S`, then the three with `.mpr` | R24, R25, R26 |
| `f^[k + 1] x → f (f^[k] x)` | `rw [Function.iterate_succ_apply']` | R10 |
| a claim about a fixed number of rounds | `have key : ∀ k : ℕ, …`, induction on `k` | R21, R9 |
| `a ≤ a`, also when only equal by computation | `le_rfl` | R9 |
| did the round change anything? | `by_cases he : step F S = S` | R11, R12 |
| drop the false side of an "or" | `h.resolve_left hA` | R13 |
| one round only adds | `have hsub : S ⊆ step F S := Finset.subset_union_left` | R14 |
| `⊆` and `≠` → a larger count | `Finset.card_lt_card (hST.ssubset_of_ne hne)` | R15, R16 |
| at most all attributes | `Finset.card_le_univ S` | R18 |
| arithmetic on counts | `unfold closure` in every place that has it, then `omega` | R19, R17 |
| `⊆` and enough elements → `=` | `Finset.eq_of_subset_of_card_le hST hle` | R20 |
| chain inclusions / `S ⊆ S` | `h₁.trans h₂` / `subset_rfl` | R22 |
| write `C` as `step F C` | `rw [← hC]` | R23 |
| a tuple of a two-tuple relation | `rcases ht with rfl \| rfl` | R27 |
| `decide p = true` ↔ `p` | `of_decide_eq_true h` / `decide_eq_true hp` | R28 |
| flip an equation | `h.symm` | R29 |
| use a `∀ R` hypothesis on a chosen relation | `h _ hs` | R30 |
| `t ∈ {t, u}` | `by simp` | R31 |
