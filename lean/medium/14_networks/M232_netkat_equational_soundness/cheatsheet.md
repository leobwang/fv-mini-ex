# M232 · A NetKAT-style equational theory is sound: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `inductive`, `induction`, `∃`, `∧`, `∨`, `rw`. E141 (one NetKAT
axiom) is a good warm-up, but everything you need from it is repeated here.
**New here:** an inductive relation used as a set of rewrite rules, induction on a derivation, Mathlib's `Set`
with unions `⋃ x ∈ s, …`, and `Function.update`.
`grind`, `aesop` and `try?` are banned: one line such as
`induction h <;> ext pk x <;> simp_all [sem] <;> grind [Function.update_comm]` proves every rule of
Part 1. `simp` is allowed: `simp [sem]` closes the routine rules (R5), but not `seq_union` or `mod_test_comm`.
Those two are the core of Part 1: in one you follow a packet through a union, in the other a test reads a field that was not written.

There are two ways to say that two policies are the same. `sem p = sem q` is about *meaning*: on every packet,
the outputs are the same set. `Eqv p q` is about *text*: a chain of rules turns `p` into `q`, and no packet is
mentioned. A proof of `Eqv p q` is called a *derivation*. The rules are *sound* when everything they derive is
true of the meaning. That is Part 1, and it is what allows an optimizer to rewrite policies by rules alone,
as you do in Part 2.

## How to read an entry

Each entry is one tactic, one lemma or one proof term. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (for example `P : Set β → Prop`). The step changes only the part inside
  `P (…)`, wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{α β : Type}` are any types. `[DecidableEq α]` means that equality
  on `α` can be decided by a program; `ℕ` has it, and the exercise assumes it for the field names `F`.
- Entries that need a small language use the guide's toy, programs on one counter: `Prog`, with `stay`,
  `add k` and `both p q` (run `p` and `q` separately from the same start). `ends p n` is the set of values the
  counter can end with when it starts at `n`. `Same p q` is a set of rewrite rules for these programs, as `Eqv`
  is for policies.
- "no goals" means the tactic closed the goal.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `p.seq q`, `p.union q` | the infoview's way to print `.seq p q` and `.union p q` |
| `(Pol.mod f v).seq (Pol.test f v)` | `.seq (.mod f v) (.test f v)`, in NetKAT `f ← v ; f = v` |
| `sem p pk` | the set of packets that policy `p` outputs on packet `pk` |
| `∅`, `{a}`, `s ∪ t` | the empty set, the set whose only member is `a`, the union of two sets |
| `⋃ x ∈ s, t x` | the union of the sets `t x`, one for each member `x` of `s` |
| `∃ i ∈ s, A i` | short for `∃ i, i ∈ s ∧ A i` |
| `Function.update pk f v` | the packet `pk` after writing `v` into field `f` |
| `Function.update pk f v g` | that new packet read at field `g`: `(Function.update pk f v) g` |
| `if c then s else t` | `s` when `c` holds, `t` otherwise |
| `p✝`, `f✝`, `p'✝` | names Lean made up for arguments you did not name. You do not need to type them |
| `Eqv p q` | a chain of rules turns `p` into `q` (`p ≡ q`) |

---

## Part 1 · `sound`

Statement: for every type of field names `F`, if `h : Eqv p q`, then `sem p = sem q`. There are thirteen rules, so
the induction gives thirteen goals. Six of them take one line (`rfl`, R2, R5), and most
others two or three steps.

### Induction on a derivation

**R1 · `induction h`** changes the **goal list**: one goal per rule that can end the derivation. Where a rule
has a smaller derivation as an argument, you also get an induction hypothesis `ih`, the claim for that one. Write
`induction h with`, then one line per rule to choose the names: `| symm _ ih => …`,
`| trans _ _ ih₁ ih₂ => …`, `| mod_test_comm hfg v w => …`. The names are the rule's arguments in `(…)`, in order,
and then the `ih`s; arguments in `{…}` are skipped. Placeholders: `(Q : ℕ → ℕ → Prop)`, and `Up m n`, the guide's
relation with the rules `here n : Up n n` and `step : Up m n → Up m (n + 2)`.

| Before | After |
|---|---|
| `h : Up m n ⊢ Q m n` | `⊢ Q m m`, `h_ih✝ : Q m n✝ ⊢ Q m (n✝ + 2)` |

**R2 · `h.symm`, `h₁.trans h₂`** are proofs of equations: `h.symm : b = a` from `h : a = b`, and
`h₁.trans h₂ : a = c` from `h₁ : a = b` and `h₂ : b = c`. Use them with `exact`. Placeholders:
`{α : Type} (a b c : α)`.

| Before | After `have h : a = c := h₁.trans h₂` | After `exact h.symm` |
|---|---|---|
| `h₁ : a = b, h₂ : b = c ⊢ c = a` | `h : a = c ⊢ c = a` | no goals |

### Evaluating both sides on one input

**R3 · `funext x`** changes the **goal and the context**. Two functions are equal when they agree on every
input. Placeholders: `{α β : Type} (g k : α → β)`. In the exercise the input is a packet: `funext pk`.

| Before | After |
|---|---|
| `⊢ g = k` | `x : α ⊢ g x = k x` |

**R4 · `simp only [D]`** changes the **goal**. `D` is a function defined by cases; where it is applied to a known
constructor, it is replaced by the body of that case, and this repeats inside the result. `D` of a variable
stays. Placeholders: `(p : Prog) (k n : ℕ)`. In the exercise: `simp only [sem]`.

| Before | After |
|---|---|
| `⊢ P (ends ((Prog.add k).both p) n)` | `⊢ P ({n + k} ∪ ends p n)` |

**R5 · `simp [D]`** changes the **goal**, and often closes it. It evaluates `D` as R4 does, and it also uses every
lemma that Mathlib marks for simplification, such as `s ∪ s = s`, `s ∪ ∅ = s` and `⋃ x ∈ ∅, t x = ∅`. Use it
for a rule that holds by such lemmas alone. Use R4 when you want to do the next step yourself, because `simp`
without `only` may rewrite more than you expect. Placeholders: `(p : Prog) (n : ℕ)`.

| Before | After `simp [ends]` |
|---|---|
| `⊢ ends (p.both p) n = ends p n` | no goals |

**R6 · `rw [h]`** with an equation of functions `h : g = g'` changes the **goal**. It also works under `⋃ x ∈ s`,
because `g` itself does not mention `x`. The `ih`s of the exercise are such equations, `sem p✝ = sem p'✝`; write
both in one `rw [ih₁, ih₂]`. Placeholders: `{α β : Type} (s : Set α) (g g' : α → Set β)`.

| Before | After |
|---|---|
| `⊢ P (⋃ x ∈ s, g x)` | `⊢ P (⋃ x ∈ s, g' x)` |

### Equality of sets, element by element

**R7 · `ext x`** changes the **goal and the context**: two sets are equal when they have the same members.
Placeholders: `{α : Type} (s t : Set α)`.

| Before | After |
|---|---|
| `⊢ s = t` | `x : α ⊢ x ∈ s ↔ x ∈ t` |

**R8 · `simp only [Set.mem_iUnion, exists_prop, Set.mem_union]`** changes the **goal**: it says what membership
in a `⋃` and in a `∪` means. `x ∈ ⋃ y ∈ s, t y` becomes "some `y` in `s` has `x ∈ t y`", and `x ∈ a ∪ b` becomes
an `∨`. (`exists_prop` turns the form `∃ (_ : A), B` into `A ∧ B`.) Put `sem` in the same list to do R4 at the same
time. Placeholders: `{α β : Type} (s : Set α) (t u : α → Set β) (x : β)`.

| Before | After |
|---|---|
| `⊢ P (x ∈ ⋃ y ∈ s, t y ∪ u y)` | `⊢ P (∃ i ∈ s, x ∈ t i ∨ x ∈ u i)` |

**R9 · `constructor`** on an `↔` changes the **goal list**: one goal per direction. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R10 · `rintro ⟨y, hy, hx⟩`** changes the **goal and the context**: it introduces the hypothesis of an `→` and
takes it apart at once. Patterns nest like the statement: for `(∃ y, A y ∧ B y) ∧ C` write
`⟨⟨y, hy, hx⟩, hc⟩`. Placeholders: `{α : Type} (A B : α → Prop) (G : Prop)`.

| Before | After |
|---|---|
| `⊢ (∃ y, A y ∧ B y) → G` | `y : α, hy : A y, hx : B y ⊢ G` |

**R11 · `rintro (ha | hb)`** changes the **goal list**: one goal per alternative of an `∨`. Inside `⟨…⟩` the
parentheses are not needed: `rintro ⟨y, hy, ha | hb⟩`. Placeholders: `(A B G : Prop)`.

| Before | After |
|---|---|
| `⊢ A ∨ B → G` | `ha : A ⊢ G`, `hb : B ⊢ G` |

**R12 · `refine ⟨y, hy, ?_⟩`** changes the **goal**: it gives the witness and the first fact of an `∃`, and leaves
the rest. When you have all the parts, `exact ⟨y, hy, hx⟩` closes the goal. An `∃` inside an `∃` needs no inner
brackets when it comes last: `⟨y, hy, z, hz, hx⟩`. Placeholders:
`{α : Type} (A B : α → Prop) (y : α) (hy : A y)`.

| Before | After |
|---|---|
| `⊢ ∃ z, A z ∧ B z` | `⊢ B y` |

**R13 · `Or.inl ha`, `Or.inr hb`** prove `A ∨ B` from a proof of the left or of the right side. They fit inside a
bracket: `⟨y, hy, Or.inl hx⟩`. Placeholders: `(A B : Prop)`.

| Before | After `refine Or.inl ?_` |
|---|---|
| `⊢ A ∨ B` | `⊢ A` |

**W2: R7 to R13 on one example**, with `s : Set ℕ` and `t : ℕ → Set ℕ`. After R7, and then after R8:

```lean-goal
⊢ x ∈ ⋃ y ∈ s, t y ∪ {y} ↔ x ∈ ⋃ y ∈ s, {y} ∪ t y
⊢ (∃ i ∈ s, x ∈ t i ∨ x ∈ {i}) ↔ ∃ i ∈ s, x ∈ {i} ∨ x ∈ t i
```

Then `constructor`, and in each direction `rintro ⟨y, hy, hx | hx⟩`, closed by `exact ⟨y, hy, Or.inr hx⟩` or
`exact ⟨y, hy, Or.inl hx⟩`.

### Rewriting with `∅` and one-element sets

**R14 · `rw [Set.biUnion_empty]`** changes the **goal**. The lemma is `⋃ x ∈ ∅, t x = ∅`: a union over no elements
is empty. Placeholders: `{α β : Type} (t : α → Set β)`.

| Before | After |
|---|---|
| `⊢ P (⋃ x ∈ ∅, t x)` | `⊢ P ∅` |

**R15 · `rw [Set.biUnion_singleton]`** changes the **goal**. The lemma is `⋃ x ∈ {a}, s x = s a`: a union over one
element is that element's set, with `a` put in for `x` everywhere. One `rw` treats one such union, so use it
twice when there are two. Placeholders: `{α β : Type} (a : α) (s : α → Set β)`.

| Before | After |
|---|---|
| `⊢ P (⋃ x ∈ {a}, s x)` | `⊢ P (s a)` |

### Reading and writing fields

**R16 · `rw [Function.update_self]`** changes the **goal**: reading the place just written gives the value
written. Placeholders: `{α β : Type} [DecidableEq α] (g : α → β) (a : α) (b : β)`.

| Before | After |
|---|---|
| `⊢ P (Function.update g a b a)` | `⊢ P b` |

**R17 · `rw [Function.update_of_ne hc]`** changes the **goal**: reading another place gives the old value. In
`hc : c ≠ a`, the place you *read* comes first and the place *written* second. If you have the inequality the other
way round, use `hac.symm`. Placeholders: `{α β : Type} [DecidableEq α] (g : α → β) (a c : α) (b : β)`.

| Before | After |
|---|---|
| `hc : c ≠ a ⊢ P (Function.update g a b c)` | `⊢ P (g c)` |

**R18 · `rw [Function.update_comm hac]`** changes the **goal**: two writes to different places change order.
Here `hac : a ≠ c`, where `a` is the place written first. Placeholders:
`{α β : Type} [DecidableEq α] (g : α → β) (a c : α) (b d : β)`.

| Before | After |
|---|---|
| `⊢ P (Function.update (Function.update g a b) c d)` | `⊢ P (Function.update (Function.update g c d) a b)` |

### `if`

**R19 · `rw [if_pos hc]`, `rw [if_neg hd]`** change the **goal**: an `if` whose condition is known becomes its
`then` branch (`hc : c`) or its `else` branch (`hd : ¬d`; a hypothesis `v ≠ w` is `¬(v = w)`, so it fits). When the
condition is `b = b`, write `rw [if_pos rfl]`. Placeholders:
`{α : Type} (c d : Prop) [Decidable c] [Decidable d] (s t u : α)`. `[Decidable c]` means a program can decide `c`;
equality of numbers qualifies.

| Before | After `rw [if_pos hc]` | After `rw [if_neg hd]` |
|---|---|---|
| `⊢ P (if c then s else t) (if d then t else u)` | `⊢ P s (if d then t else u)` | `⊢ P s u` |

**R20 · `split_ifs with hc`** changes the **goal list and the context**: one goal where the condition holds and one
where it fails. Every `if` with that condition is resolved at once, also one that stands inside `⋃ x ∈ …`.
Placeholders: `{α : Type} (c : Prop) [Decidable c] (s t : α)`.

| Before | After |
|---|---|
| `⊢ P (if c then s else t)` | `hc : c ⊢ P s`, `hc : ¬c ⊢ P t` |

**W1: a whole induction on a derivation.** The guide proves that every rule of `Same` keeps `top p`, the largest
number a program can add: `top p = top q` from `h : Same p q`. Its rules `refl`, `symm`, `trans`, a congruence and
three program rules give one short case each. The values of `top` are numbers, so R3 is not needed there; in the
exercise the values of `sem` are functions, and it is.

---

## Part 2 · `p₁_eqv_p₂`

Statement: `Eqv p₁ p₂`, where `p₁` is `(dst ← 5 ; port ← 80) ; (dst = 5 + dst = 6)` and `p₂` is
`port ← 80 ; dst ← 5`. The first test always passes and the second never does, and the rules can show both. Here you
build a derivation yourself, so each step is a rule, and `sem` does not appear.

**R21 · `refine .trans rule ?_`** changes the **goal**. If `rule : Same p q`, the goal `Same p r` becomes `Same q r`:
the left side has been rewritten once. Write `_` for the arguments that Lean can read off the goal, and
`(by decide)` for a condition on concrete numbers, such as `1 ≠ 2`. `.trans` is short for `Same.trans` (in the
exercise `Eqv.trans`). The last step is `exact rule`. Placeholders: `(p r : Prog)`, and the rule
`swap (h : j ≠ k) (p) : Same (.both (.add j) (.both (.add k) p)) (.both (.add k) (.both (.add j) p))`.

| Before | After `refine .trans (.swap (by decide) _) ?_` |
|---|---|
| `⊢ Same ((Prog.add 1).both ((Prog.add 2).both p)) r` | `⊢ Same ((Prog.add 2).both ((Prog.add 1).both p)) r` |

**R22 · a congruence rule** changes the **goal**, in one part of it. A rule must fit the *whole* left side. To use it
on one part, wrap it: `.both_congr rule₁ rule₂` applies `rule₁` to the first part and `rule₂` to the second, and
`.refl _` leaves a part alone. In the exercise these are `.seq_congr` and `.union_congr`. Placeholders:
`(p r : Prog)`, and the rule `zero : Same (.add 0) .stay`.

| Before | After `refine .trans (.both_congr (.refl _) .zero) ?_` |
|---|---|
| `⊢ Same (p.both (Prog.add 0)) r` | `⊢ Same (p.both Prog.stay) r` |

**R23 · `.symm rule`** changes the **goal**: the rule is used from right to left. Placeholders: `(r : Prog)`.

| Before | After `refine .trans (.symm .zero) ?_` |
|---|---|
| `⊢ Same Prog.stay r` | `⊢ Same (Prog.add 0) r` |

**R24 · `unfold D`** changes the **goal**: a defined name is replaced by its body. You can give several names,
`unfold D₁ D₂`. Placeholders: `twice`, defined by `def twice : Prog := .both (.add 2) (.add 2)`.

| Before | After |
|---|---|
| `⊢ Same twice r` | `⊢ Same ((Prog.add 2).both (Prog.add 2)) r` |

**W3: a derivation of three steps.** `swap` (R21), then `zero` two levels inside (R22 inside R22). The goal before,
between and after these two:

```lean-goal
⊢ Same ((Prog.add 1).both ((Prog.add 2).both (Prog.add 0))) ((Prog.add 2).both ((Prog.add 1).both (Prog.stay.both Prog.stay)))
⊢ Same ((Prog.add 2).both ((Prog.add 1).both (Prog.add 0))) ((Prog.add 2).both ((Prog.add 1).both (Prog.stay.both Prog.stay)))
⊢ Same ((Prog.add 2).both ((Prog.add 1).both Prog.stay)) ((Prog.add 2).both ((Prog.add 1).both (Prog.stay.both Prog.stay)))
```

Now the two sides differ in one place only, and the last step is an `exact` with `.symm` (R23) inside R22.

---

## Traps

- A spec theorem ends in `:=`, and the hole is the `sorry` after `-- END SPEC`. Replace it with `by` and
  indented tactics.
- **R16 or R17 before R15** fails with "Did not find an occurrence of the pattern". Inside the union the test reads
  `x f`, where `x` is the union's own variable. Only R15 turns `x` into the updated packet.
- **R15 without R3** fails with the same message: both sides are still `fun x => …`, and `rw` does not rewrite
  under `fun`.
- **R19 before R16** fails too: the condition is still `Function.update pk f v f = v`, and `rfl` only fits a
  condition with the same thing on both sides.
- **`Function.update_of_ne hfg`** in `mod_test_comm` fails: with `hfg : f ≠ g` it looks for a read of `f` after a
  write to `g`. The goal has the opposite, so give it `hfg.symm`.
- **`rintro ⟨…⟩ | ⟨…⟩` without parentheses** breaks inside `induction h with`: Lean takes the `|` for the start of
  the next case and reports "unexpected token '⟨'". Write `rintro (⟨…⟩ | ⟨…⟩)`.
- **`rw [h5]` with `h5 : Eqv a b`** fails with "Invalid rewrite argument: Expected an equality or iff proof". `Eqv` is
  not `=`. Rewriting is done by R21 and R22.
- **A rule for a part, used on the whole policy**, does not fit. With `.mod_test_comm (by decide) _ _` the message is
  the confusing "Expected type must not contain metavariables": Lean could not find the fields, so `decide` had
  nothing to decide. Wrap the rule in `.seq_congr` (R22).
- **"Type mismatch" or "Application type mismatch" at `.seq_assoc _ _ _`** usually means the wrong
  direction. The rule goes from `(p ; q) ; r` to `p ; (q ; r)`; for the other way write `.symm (.seq_assoc _ _ _)`.
- **`constructor` on a goal `Eqv p q`** is no help: it takes the first rule that fits, and that is `symm`, which only
  turns the goal around.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one goal per rule | `induction h with`, then `\| symm _ ih => …` | R1 |
| turn around, chain equations | `exact h.symm`, `exact h₁.trans h₂` | R2 |
| functions equal → values equal | `funext pk` | R3 |
| evaluate a function defined by cases | `simp only [sem]` | R4 |
| evaluate and simplify, for a routine rule | `simp [sem]` | R5 |
| replace a function, also under `⋃` | `rw [ih₁, ih₂]` | R6 |
| sets equal → same members | `ext x` | R7 |
| membership → `∃`, `∧`, `∨` | `simp only [sem, Set.mem_iUnion, exists_prop, Set.mem_union]` | R8 |
| both directions of `↔` | `constructor` | R9 |
| take an `∃` or `∨` apart | `rintro ⟨y, hy, hx⟩`, `rintro (ha \| hb)` | R10, R11 |
| prove an `∃` or `∨` | `exact ⟨y, hy, hx⟩`, `Or.inl ha`, `Or.inr hb` | R12, R13 |
| `⋃ x ∈ ∅, t x → ∅` | `rw [Set.biUnion_empty]` | R14 |
| `⋃ x ∈ {a}, s x → s a` | `rw [Set.biUnion_singleton]` | R15 |
| read the field just written | `rw [Function.update_self]` | R16 |
| read another field | `rw [Function.update_of_ne hc]` | R17 |
| swap two writes | `rw [Function.update_comm hac]` | R18 |
| `if` with a known condition | `rw [if_pos rfl]`, `rw [if_neg h]` | R19 |
| `if` with an unknown condition | `split_ifs with hw` | R20 |
| apply a rule to the left side | `refine .trans rule ?_` | R21 |
| apply a rule to one part | `.seq_congr (.refl _) rule`, `.union_congr rule₁ rule₂` | R22 |
| apply a rule right to left | `.symm rule` | R23 |
| see what a name stands for | `unfold p₁ p₂` | R24 |
| see the state | infoview | |
