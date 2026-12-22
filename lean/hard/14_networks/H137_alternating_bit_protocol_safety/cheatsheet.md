# H137 · Alternating-bit protocol over lossy FIFO channels: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `structure`, `inductive`, `List`, `have`, `intro`, `simp`.
M226 (stop-and-wait with sequence numbers) is useful preparation: there the invariant is given.
**New here:** finding the invariant yourself, FIFO channels as lists (append at the end, take the head), loss
as a sublist, and `List.Pairwise` for the order of the elements in a list.

The *alternating-bit protocol* is stop-and-wait with one-bit sequence numbers. The sender repeats the
packet `(sb, input[i])` until it takes an *ack* (acknowledgement) with the bit `sb`. Then it flips `sb` and
moves on to element `i + 1`. The receiver appends an element only if its bit is the expected one, `rb`. It
then flips `rb`. It acks every packet with the packet's own bit.

A bit is a very short name: elements 0, 2, 4, … all have the bit `false`. If the channels could reorder
packets, a late copy of element 0 would pass for element 2 (M227 proves this). A FIFO channel rules that out,
and your invariant has to say how.

A property is *inductive* when every step keeps it. `Safe` holds in every reachable state, but it is not
inductive, because it says nothing about the packets in transit. An *inductive invariant* is a property that
holds at the start, is kept by every step, and implies the claim you want.

## How to read an entry

Each entry is one tactic, one lemma or one proof term. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℕ → Prop`, or another type). The step changes only the part inside
  `P (…)`, wherever it sits in a larger goal. `G : Prop` is any goal.
- Placeholders are written as Lean binders. `{α : Type}` and `{β : Type}` are any types.
- Entries that need a concrete step relation use the guide's toy: a machine paints items white (`false`) or
  red (`true`) and puts them on a conveyor belt. Its state is `Belt`, with fields `red : Bool` (the current
  colour) and `items : List Bool` (the colours on the belt, oldest first). `Work e e'` has four actions:
  `paint` (append an item of the current colour), `switch` (change from white to red, for good), `take`
  (remove the head) and `steal` (keep any sublist). `Tidy e` is the claim: behind a red item, every item is
  red. `BeltInv e` adds: while the machine paints white, every item is white.
  In the exercise, `send` appends like `paint`, `ack` takes the head like `take`, `loseD` and `loseA` work
  like `steal`, and `recv` does both: it takes from one channel and appends to the other.
- "no goals" means the tactic closed the goal.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `s.i`, `s.sb`, `s.rb`, `s.out`, `s.dch`, `s.ach` | the fields of the state `s` |
| `{ s with ach := l }` | the state `s` with one field replaced. Lean prints it with every field written out |
| `if b = s.rb then !s.rb else s.rb` | the receiver's bit after `recv`; `!` flips a bit |
| `(b, m) :: rest` | a channel whose oldest packet is `(b, m)`; `rest` stands behind it |
| `s.dch ++ [(s.sb, m)]` | the channel after a packet was sent: the newest one is at the end |
| `p.1`, `p.2` | the two halves of a packet: its bit and its element |
| `l₁ <+: l₂` | `l₁` is a prefix of `l₂`: `l₂` is `l₁` followed by some list |
| `l₁.Sublist l₂` | `l₁` is `l₂` with some elements left out, order kept |
| `List.Pairwise R l` | `R x y` holds whenever `x` stands before `y` in `l`, at any distance |
| `l[n]?` | `some a` if `a` is the element of `l` at position `n` (from 0), and `none` past the end |
| `List.take n l` | the first `n` elements of `l` |
| `a ≠ b`, `¬a = b` | the same thing; Lean prints one or the other |
| `∀ a_1 ∈ l, …`, `∀ b_1 ∈ s.ach ++ [b], …` | Lean renamed a bound variable because the name was taken |
| `Relation.ReflTransGen S a b` | `b` is reached from `a` by zero or more `S`-steps |
| `b✝`, `c✝`, `a✝` | names Lean made up |

---

## Part 1 · `Inv`

Here you write a definition: the facts that hold in every reachable state and that make the induction work.

A conjunct can hold in one phase only: write it as a conditional `s.rb = s.sb → … ∧ …`. The toy does the same.
`Tidy` alone is not inductive (W1), and the second conjunct of `BeltInv` speaks only about the time when the
machine paints white:

```lean
def Tidy (e : Belt) : Prop := e.items.Pairwise (fun x y => x = true → y = true)
def BeltInv (e : Belt) : Prop := Tidy e ∧ (e.red = false → ∀ x ∈ e.items, x = false)
```

`Pairwise (fun x y => x = true → y = true)` says that along the belt the colour changes at most once, from
white to red. That is how to say "old ones first, current ones behind".

**W1: `Tidy` is not inductive.** Take a machine that paints white and a belt with one red item. The state is
`Tidy`. After `paint` it is not. `refine ⟨⟨false, [true]⟩, _, ?_, Work.paint, ?_⟩` leaves two computations;
the first one is

```lean-goal
⊢ Tidy { red := false, items := [true] }
```

That state is not reachable, but the claim `Tidy` alone cannot exclude it. If a proof of `inv_step` gets stuck
in a state that looks impossible, the invariant has to exclude that state: add a conjunct, and start again.

---

## Part 2 · `inv_init`

Statement: `Inv` holds in `init`, where both bits are `false` and all lists are empty.

**R22 · `simp [D]`** **closes** a goal about a literal state: it unfolds the definition `D` and computes. A
claim about every element of `[]`, and `Pairwise` on `[]`, are true. `init` is a definition too, so name it.

| Before | After |
|---|---|
| `⊢ BeltInv { red := false, items := [] }` | no goals |

---

## Part 3 · `pairwise_once_append`

Statement: if a list says "after an element with bit `b`, only elements with bit `b`", and you append an element
with bit `b`, then the longer list says so too. `f x` is the bit of `x`: use `Prod.fst` for packets and `id` for
acks, which are bits themselves (`id x` is `x`).

**R13 · `rw [List.pairwise_append]`** changes the **goal**: a `Pairwise` claim about `l₁ ++ l₂` becomes three
claims, one for each part and one for an `x` in the first part and a `y` in the second. Placeholders:
`{β : Type} (R : β → β → Prop) (l₁ l₂ : List β)`.

| Before | After |
|---|---|
| `⊢ List.Pairwise R (l₁ ++ l₂)` | `⊢ List.Pairwise R l₁ ∧ List.Pairwise R l₂ ∧ ∀ a ∈ l₁, ∀ b ∈ l₂, R a b` |

For the second part, a list `[a]` has no pairs. `List.pairwise_singleton R a` proves it; write `_ _` and Lean
fills in `R` and `a`.

| Before | After `exact List.pairwise_singleton R a` |
|---|---|
| `⊢ List.Pairwise R [a]` | no goals |

**R8 · `simp only [List.mem_append, List.mem_singleton] at hx`** changes the **context**: a member of
`l ++ [a]` is a member of `l`, or it is `a`. For `hx : x ∈ [a]`, `List.mem_singleton` alone gives `hx : x = a`.
Placeholders: `{β : Type} (a x : β) (l : List β) (G : Prop)`.

| Before | After |
|---|---|
| `hx : x ∈ l ++ [a] ⊢ G` | `hx : x ∈ l ∨ x = a ⊢ G` |

---

## Part 4 · `inv_step`

Statement: if `Inv` holds in `s` and one action leads from `s` to `t`, then `Inv` holds in `t`. This is the long
part. Work in the order of the SKELETON: the two loss actions are the easiest test of your invariant.

### Taking a step apart

**R1 · `obtain ⟨ha, hb⟩ := h`** changes the **context**: it splits a hypothesis `A ∧ B`. It also works when `h`
is stated with a definition that unfolds to an `∧`. Placeholders: `(e : Belt) (G : Prop)`.

| Before | After |
|---|---|
| `h : BeltInv e ⊢ G` | `ht : Tidy e, hw : e.red = false → ∀ x ∈ e.items, x = false ⊢ G` |

For a conditional conjunct `h : A → B ∧ C`, apply it to a proof of `A` first: `obtain ⟨hb, hc⟩ := h ha`.

| Before | After |
|---|---|
| `h : A → B ∧ C, ha : A ⊢ G` | `hb : B, hc : C ⊢ G` |

**R2 · `cases hst`** changes the **goal list**: one goal per action that can make the step, with the new state
replaced by that action's result. Write `cases hst with`, then `| take x tl h => …`, to name the action's
arguments and its guard `h`. Placeholders: `(e e' : Belt) (Q : Belt → Prop)`.

| Before | After |
|---|---|
| `hst : Work e e' ⊢ Q e'` | `⊢ Q { red := e.red, items := e.items ++ [e.red] }`, `h✝ : e.red = false ⊢ Q { red := true, items := e.items }`, `h✝ : e.items = x✝ :: tl✝ ⊢ Q { red := e.red, items := tl✝ }`, `h✝ : l✝.Sublist e.items ⊢ Q { red := e.red, items := l✝ }` |

**R3 · `simp only [D₁, D₂]`** changes the **goal**: it unfolds the definitions and evaluates the fields of the
literal, so that `{ red := a, items := l }.items` becomes `l`. Placeholders: `(e : Belt) (l : List Bool)`.

| Before | After |
|---|---|
| `⊢ BeltInv { red := e.red, items := l }` | `⊢ List.Pairwise (fun x y => x = true → y = true) l ∧ (e.red = false → ∀ x ∈ l, x = false)` |

### Cases

**R4 · `by_cases h : A`** changes the **goal list**: one goal where `A` holds and one where it does not.
Placeholders: `(a b : Bool) (G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : a = b ⊢ G`, `h : ¬a = b ⊢ G` |

**R5 · `simp only [if_pos h]`, `simp only [if_neg h]`** change the **goal**: every `if` with the condition `A` is
replaced by its first branch when `h : A`, and by its second when `h : ¬A`. The condition must be written as in
`h`. Give it together with the unfolding: `simp only [Inv, if_pos h]`. Placeholders:
`{β : Type} (a b : Bool) (u v : β) (P Q : β → Prop)`.

| Before | After |
|---|---|
| `h : a = b ⊢ P (if a = b then u else v) ∧ Q (if a = b then u else v)` | `⊢ P u ∧ Q u` |
| `h : ¬a = b ⊢ P (if a = b then u else v) ∧ Q (if a = b then u else v)` | `⊢ P v ∧ Q v` |

**R6 · `exact absurd h hn`** **closes** any goal from `h : A` and `hn : ¬A`. A conditional whose condition is
false needs no more than that: `fun h => absurd h hn` proves `A → B`. Placeholders: `(A B G : Prop)`.

| Before | After |
|---|---|
| `h : A, hn : ¬A ⊢ G` | no goals |
| `hn : ¬A ⊢ A → B` | no goals, by `exact fun h => absurd h hn` |

**R25 · `h₁.trans h₂`, `h.symm`** are proofs of equations. From `h₁ : a = b` and `h₂ : b = c`, `h₁.trans h₂` proves
`a = c`; `h.symm` turns `a = b` into `b = a`. With `have` they change the **context**. You need them in `recv`:
the cases speak about `b = s.rb`, the invariant about `b = s.sb`. Placeholders: `(a b c : Bool) (G : Prop)`.

| Before | After `have h : a = c := h₁.trans h₂` |
|---|---|
| `h₁ : a = b, h₂ : b = c ⊢ G` | `h : a = c ⊢ G` |

| Before | After `exact h₁.symm.trans h₂` |
|---|---|
| `h₁ : a = b, h₂ : a = c ⊢ b = c` | no goals |

### What is in a channel

**R7 · `rw [h] at h₁ h₂`** changes the **context**: the guard `h : l = x :: tl` says what the channel contains,
and `rw` puts that into every hypothesis you name. Placeholders:
`{β : Type} (l tl : List β) (x : β) (A B : List β → Prop) (G : Prop)`.

| Before | After |
|---|---|
| `h₁ : A l, h₂ : B l ⊢ G` | `h₁ : A (x :: tl), h₂ : B (x :: tl) ⊢ G` |

**R9 · `rcases hx with hx | rfl`** changes the **goal list**: one goal per side of the `∨`. In the second goal the
pattern `rfl` uses up the equation `x = a`: one name replaces the other everywhere, so look at which one is left.
Placeholders: `{β : Type} (a x : β) (l : List β) (Q : β → Prop)`.

| Before | After |
|---|---|
| `hx : x ∈ l ∨ x = a ⊢ Q x` | `hx : x ∈ l ⊢ Q x`, `⊢ Q x` |

**R10 · `List.mem_cons_self`, `List.mem_cons_of_mem`** are proofs of `x ∈ x :: tl` and, from `hy : y ∈ tl`, of
`y ∈ x :: tl`. With them, a claim about every element of `x :: tl` gives the claim about the head, or about an
element of the tail. Placeholders: `{β : Type} (x : β) (tl : List β) (Q : β → Prop)`.

| Before | After `have hx : Q x := h x List.mem_cons_self` |
|---|---|
| `h : ∀ y ∈ x :: tl, Q y ⊢ Q x` | `hx : Q x ⊢ Q x` |

| Before | After `intro y hy` | After `exact h y (List.mem_cons_of_mem _ hy)` |
|---|---|---|
| `h : ∀ y ∈ x :: tl, Q y ⊢ ∀ y ∈ tl, Q y` | `hy : y ∈ tl ⊢ Q y` | no goals |

**R11 · `h.subset`**, for `h : l₁.Sublist l₂`, takes a proof of `x ∈ l₁` to a proof of `x ∈ l₂`. With `apply` it
changes the **goal**; `h.subset hx` is the proof itself. Placeholders: `{β : Type} (l₁ l₂ : List β) (x : β)`.

| Before | After `apply h.subset` |
|---|---|
| `h : l₁.Sublist l₂ ⊢ x ∈ l₂` | `⊢ x ∈ l₁` |

### The order in a channel

**R12 · `rw [List.pairwise_cons] at h`** changes the **context**: a `Pairwise` claim about `x :: l` is a claim
about `x` against every element behind it, and a `Pairwise` claim about the rest. `h.1` and `h.2` are the two
parts. Placeholders: `{β : Type} (R : β → β → Prop) (x : β) (l : List β) (G : Prop)`.

| Before | After |
|---|---|
| `h : List.Pairwise R (x :: l) ⊢ G` | `h : (∀ a' ∈ l, R x a') ∧ List.Pairwise R l ⊢ G` |

**R14 · `hp.sublist h`** is the proof that `Pairwise` survives leaving elements out. Placeholders:
`{β : Type} (R : β → β → Prop) (l₁ l₂ : List β)`.

| Before | After `exact hp.sublist h` |
|---|---|
| `h : l₁.Sublist l₂, hp : List.Pairwise R l₂ ⊢ List.Pairwise R l₁` | no goals |

**R15 · `apply List.pairwise_of_forall_mem_list`** changes the **goal**: it is enough to prove `R x y` for all
members, whatever their order. Use it when `R x y` is a conditional whose condition is false for every member:
`exact List.pairwise_of_forall_mem_list fun x hx y _ hxb => absurd hxb …`, where `hxb` is the condition
(R6). Placeholders: `{β : Type} (R : β → β → Prop) (l : List β)`.

| Before | After |
|---|---|
| `⊢ List.Pairwise R l` | `⊢ ∀ a ∈ l, ∀ b ∈ l, R a b` |

### Bits

**R16 · `simp` and `Bool.eq_not_of_ne`.** `simp` knows that `b` and `!b` differ: it **closes** `b ≠ !b`, and any
goal when a hypothesis says that they are equal. `simp [h] at hc` rewrites `hc` with `h` first.
`Bool.eq_not_of_ne : a ≠ b → a = !b` holds because there are only two bits. Placeholders:
`(a b : Bool) (G : Prop)`.

| Before | After |
|---|---|
| `⊢ b ≠ !b` | no goals, by `simp` |
| `h : a = b, hc : (!a) = b ⊢ G` | no goals, by `simp [h] at hc` |
| `h : ¬a = b ⊢ a = !b` | no goals, by `exact Bool.eq_not_of_ne h` |

### The prefix claim, in the step that delivers

**R17 · `rw [List.prefix_iff_eq_take] at hp ⊢`** changes the **goal and the context**. The lemma is
`l₁ <+: l₂ ↔ l₁ = List.take l₁.length l₂`: a prefix is what you get by taking its own length. `at hp ⊢` rewrites
both `hp` and the goal. Placeholders: `{β : Type} (l₁ l₂ l : List β)`.

| Before | After |
|---|---|
| `hp : l₁ <+: l ⊢ l₂ <+: l` | `hp : l₁ = List.take l₁.length l ⊢ l₂ = List.take l₂.length l` |

**R18 · `rw [List.length_append]`, then `rw [List.length_singleton]`** changes the **goal**: the length of a list
with one element appended. Placeholders: `{β : Type} (l : List β) (a : β)`.

| Before | After `List.length_append` | After `List.length_singleton` |
|---|---|---|
| `⊢ P (l ++ [a]).length` | `⊢ P (l.length + [a].length)` | `⊢ P (l.length + 1)` |

**R19 · `rw [List.take_add_one]`** changes the **goal**. The lemma is
`List.take (n + 1) l = List.take n l ++ l[n]?.toList`: taking one more element appends the element at position
`n`, if there is one. (`(some a).toList` is `[a]`, and `none.toList` is `[]`.) Placeholders:
`{β : Type} (l : List β) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (List.take (n + 1) l)` | `⊢ P (List.take n l ++ l[n]?.toList)` |

Then `rw` with `hm : l[n]? = some a` turns `l[n]?.toList` into `(some a).toList`.

**R20 · `rfl`** **closes** an equation whose two sides compute to the same value. Placeholders:
`{β : Type} (l : List β) (a : β)`.

| Before | After |
|---|---|
| `⊢ l ++ [a] = l ++ (some a).toList` | no goals |

### Automation

**R24 · `grind [D]`** **closes** the goal or fails. It unfolds `D`, splits cases and combines the hypotheses. Use
it to test a candidate invariant: with an invariant of the form the SKELETON describes, `grind [Inv]` proves
`send`, `loseD` and `loseA`. A failure on one of these is a hint that a conjunct is wrong or missing.
`grind [Inv]` alone fails on `recv` and `ack`, also when the invariant is right. `ack` needs preparation: R7, the
splits on `s.rb = s.sb` (`hb`) and `b = s.sb` (`hc`), then `simp only [Inv, hb, hc]`. After that, `grind` with the
lemmas R12 and R15 closes every case. The same preparation, with the lemmas R13, R17 and R19 added, was not
enough for `recv`: do that one by hand.

| Before | After |
|---|---|
| `h : BeltInv e ⊢ BeltInv { red := true, items := e.items }` | no goals |

### Worked combinations (W2–W4, on the belt)

**W2: an action that appends.** Which phase? `by_cases hr : e.red = false` (R4). While the machine paints white,
all items are white, so R15 and R6 give the order. When it paints red, R13 splits the order claim:

| Before | After `simp only [BeltInv, Tidy]` |
|---|---|
| `⊢ BeltInv { red := e.red, items := e.items ++ [e.red] }` | `⊢ List.Pairwise (fun x y => x = true → y = true) (e.items ++ [e.red]) ∧ (e.red = false → ∀ x ∈ e.items ++ [e.red], x = false)` |

**W3: an action that takes the head.** R7 comes first. Then R12 splits the order claim, and its second part is
what the new state needs:

| Before | After `rw [h] at ht hw` | After `rw [List.pairwise_cons] at ht` |
|---|---|---|
| `ht : List.Pairwise (fun x y => x = true → y = true) e.items ⊢ BeltInv { red := e.red, items := tl }` | `ht : List.Pairwise (fun x y => x = true → y = true) (x :: tl) ⊢ BeltInv { red := e.red, items := tl }` | `ht : (∀ a' ∈ tl, x = true → a' = true) ∧ List.Pairwise (fun x y => x = true → y = true) tl ⊢ BeltInv { red := e.red, items := tl }` |

The belt never needs the first part, `ht.1`. The exercise does, in the two steps that change the phase: if the
head has the current bit, then so does everything behind it.

**W4: an action that loses items.** `⟨ht.sublist h, fun hr x hx => hw hr x (h.subset hx)⟩` closes

```lean-goal
⊢ List.Pairwise (fun x y => x = true → y = true) l ∧ (e.red = false → ∀ x ∈ l, x = false)
```

---

## Part 5 · `inv_safe`

Statement: `Inv` implies `Safe`. If this fails, your invariant is too weak, even when every step keeps it.

**R21 · `omega`** **closes** linear arithmetic over `ℕ` and `ℤ` from the hypotheses that are `=`, `≤`, `<` or `¬`
of these. It treats `l.length` as an unknown number, and it does not unfold `Safe`, so split the goal first:
`exact ⟨hp, by omega, by omega⟩`. Placeholders: `{β : Type} (l : List β) (i : ℕ)`.

| Before | After |
|---|---|
| `h : l.length = i + 1 ⊢ i ≤ l.length` | no goals |

---

## Part 6 · `safe`

Statement: `Safe` holds in every state reached from `init` by zero or more actions.

**R23 · `induction hr with | refl => … | tail _ hst ih => …`** changes the **goal list**: one goal for a run of
zero steps, and one for a run followed by a last step. In the second goal, `hst` is the last step and `ih` says
that the property holds just before it. The `_` skips the shorter run, which you do not need. Placeholders:
`{α : Type} (S : α → α → Prop) (Q : α → Prop) (a x : α)`. (The guide writes `induction hr` without names, so
the infoview shows `a✝` for the step and `a_ih✝` for the induction hypothesis.)

| Before | After |
|---|---|
| `hr : Relation.ReflTransGen S a x ⊢ Q x` | `⊢ Q a`, `a✝ : S b✝ c✝, a_ih✝ : Q b✝ ⊢ Q c✝` |

**W5: from one step to every reachable state.** The goal `Tidy e` is too weak for the induction. So
`have hinv : BeltInv e := by …` proves the invariant by R23, and `hinv.1` is the claim:

| Before | After the `have` |
|---|---|
| `⊢ Tidy e` | `hinv : BeltInv e ⊢ Tidy e` |

---

## Traps

- `safe` ends in `:=`, and its hole is the `sorry` after `-- END SPEC`. Replace that one with `by` and indented
  tactics. The milestones already have their `by`.
- Do not run the induction of Part 6 on `Safe`. The induction hypothesis is then `Safe input b✝`, and
  `inv_step ih hst` fails with "Application type mismatch", because it needs `Inv`.
- Do R7 in `recv` and `ack` before you use a claim about the channel. Without it, `rw [List.pairwise_cons]` fails
  with "Did not find an occurrence of the pattern", because the claim still says `s.dch`, and
  `List.mem_cons_self` fails with "Application type mismatch".
- `if_pos h` works only for the condition as it is written. The `if`s of `recv` ask `b = s.rb`. A proof of
  `b = s.sb` does nothing there, although the two bits are equal in that phase: Lean warns "This simp argument
  is unused", and the `if` stays in the goal.
- In `hpre`, with `hp : s.out = List.take s.out.length input`, use `rw [← hp]`. `rw [hp]` replaces every `s.out`
  in the goal, also the one inside `s.out.length`.
- In `hpre`, `rw [hm]` with `hm : input[s.i]? = some m` fails with "Did not find an occurrence of the pattern"
  while the goal says `input[s.out.length]?`. Rewrite with the length fact `s.out.length = s.i` first.
- `rw … at hp` changes `hp` for the rest of that proof. Inside `have hpre : … := by` the change is local, and
  afterwards `hp` is again the prefix fact.
- `omega` treats `(s.out ++ [m]).length` as an unknown number that has nothing to do with `s.out.length`.
  Rewrite with R18 first.
- After `ack` with the current bit, the new phase condition is about `!s.sb`, not `s.sb`: the proof that the
  phase `rb ≠ sb` is over starts from `hc : s.rb ≠ !s.sb`. It contradicts `Bool.eq_not_of_ne hb`, not `hb` itself.
- An invariant that is false in some reachable state cannot be proved. Check a candidate against the paper
  run, in particular against states with old packets or old acks still in transit.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| name the parts of an `∧` | `obtain ⟨h1, h2, h3⟩ := h` | R1 |
| the parts of a conditional conjunct | `obtain ⟨h1, h2⟩ := h hb` | R1 |
| one goal per action | `cases hst with`, then `\| send m h => …` | R2 |
| unfold and evaluate fields | `simp only [Inv]` | R3 |
| which phase, which bit | `by_cases hb : s.rb = s.sb` | R4 |
| decide the `if`s | `simp only [Inv, if_pos h]`, `simp only [Inv, if_neg h]` | R5 |
| a condition that is false | `fun h => absurd h hn` | R6 |
| chain two equations, turn one round | `h₁.trans h₂`, `h.symm` | R25 |
| the channel's contents | `rw [h] at h₁ h₂` | R7 |
| old element or new element | `simp only [List.mem_append, List.mem_singleton] at hx`, `rcases hx with hx \| rfl` | R8, R9 |
| a claim for the head, for the tail | `h x List.mem_cons_self`, `h y (List.mem_cons_of_mem _ hy)` | R10 |
| member of a sublist | `h.subset hx` | R11 |
| order: head against the rest | `rw [List.pairwise_cons] at h` | R12 |
| order: after an append | `rw [List.pairwise_append]` | R13 |
| order: after a loss | `hp.sublist h` | R14 |
| order: from a claim about all members | `List.pairwise_of_forall_mem_list` | R15 |
| `b` against `!b` | `simp`, `Bool.eq_not_of_ne h` | R16 |
| `<+:` as an equation | `rw [List.prefix_iff_eq_take] at hp`, with ⊢ added for the goal | R17 |
| length after appending | `rw [List.length_append, List.length_singleton]` | R18 |
| `take (n + 1)` | `rw [List.take_add_one]` | R19 |
| `(some a).toList` against `[a]` | `rfl` | R20 |
| `ℕ` inequalities | `omega` | R21 |
| a fact about a literal state | `simp [D]` | R22 |
| induct over a run | `induction hr with`, then `\| refl => …` and `\| tail _ hst ih => …` | R23 |
| test an invariant on an easy action | `grind [Inv]` | R24 |
| see the state | infoview | |
