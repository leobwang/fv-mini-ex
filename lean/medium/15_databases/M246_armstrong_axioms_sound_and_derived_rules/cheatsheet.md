# M246 · Armstrong's axioms: soundness and derived rules: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `intro`, `exact`, `have`, `induction` on numbers and lists. E146
(trivial dependencies hold) is a good warm-up; it uses the same `Agree` and `SatFD`.
**New here:** a *derivation* as an inductive predicate, induction on a derivation (*rule induction*), building
derivations from rules, and unions of `Finset`s (Mathlib's finite sets).

## How to read an entry

Each entry is one tactic, or one lemma or rule used in a tactic. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (or of your hypothesis).
- Placeholders are written as Lean binders. `{α : Type}` is any type. `[DecidableEq α]` says that equality on `α`
  can be decided by a program; `∪` on `Finset α` needs it. `ℕ`, `ℤ`, `Fin n` and `String` qualify.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The entries use three toy definitions from the top of the guide:

| Toy object | It is | It plays the part of |
|---|---|---|
| `Reach E a b` | there is a route from `a` to `b`. Rules: `edge` (a road listed in `E`), `shift c` (move both ends by `c`), `join` (one route after another) | `Derives F X Y` |
| `AllUp E` | `∀ e ∈ E, e.1 ≤ e.2`: every listed road goes up | `SatAll R F` |
| `Below S f c` | `∀ x ∈ S, f x ≤ c`: `c` is an upper bound for `f` on `S` | `Agree X t u` |

## Reading the goals

| You see | It means |
|---|---|
| `Finset A` | a finite set of elements of `A`, here a set of attributes |
| `X ∪ Z`, `Y ⊆ X` | union; "every element of `Y` is in `X`" |
| `t : A → V`, `R : Set (A → V)` | a row (attribute ↦ value), and a table (a set of rows) |
| `Agree X t u` | `∀ a ∈ X, t a = u a`: the rows `t`, `u` have the same values on `X` |
| `SatFD R X Y` | the dependency X → Y holds in the table `R`. X → Y is not Lean's `→` |
| `SatAll R F` | every dependency listed in `F` holds in `R` |
| `Derives F X Y` | X → Y can be derived from `F` with the four rules |
| `h₁.trans h₂`, `h.augment Z` | short for `Derives.trans h₁ h₂` and `Derives.augment Z h` |
| `(X, Y).1`, `(X, Y).2` | the parts of a pair. They compute to `X` and `Y` |
| `X✝`, `a✝` | a variable that `induction` introduced and you did not name |
| `inst✝ : DecidableEq A` | the unnamed `[DecidableEq A]` from the statement |

---

## Part 1 · `derives_sound`

Statement: if X → Y can be derived from `F`, and the table `R` satisfies every dependency in `F`, then `R`
satisfies X → Y. The proof fixes two rows `t`, `u` (R1), then goes through the rules that can end a derivation
(R2, R3), with one short argument per rule (R4–R9).

### Induction on a derivation

**R1 · `intro x hx`** changes the **goal and the context**. `Below S f c` is a name for `∀ x ∈ S, f x ≤ c`, and
`intro` looks through the name. `∀ x ∈ S, …` takes two names: the element, then its membership proof.
Placeholders: `{α : Type} (S : Finset α) (f : α → ℤ) (c : ℤ)`.

| Before | After |
|---|---|
| `⊢ Below S f c` | `x : α, hx : x ∈ S ⊢ f x ≤ c` |

**R2 · `induction h with | edge h => … | shift c h ih => … | join h₁ h₂ ih₁ ih₂ => …`** changes the **goal
list**: one goal per rule. `h : Reach E a b` is a proof, and the induction is on how it was built. In each case
you get the premises of the rule, and an induction hypothesis for every premise that is itself a `Reach`. Write
each case's proof after its `=>`. (The guide writes `=> ?_` to postpone the proofs and show all goals together.)
Placeholders: `(E : List (ℕ × ℕ)) (a b : ℕ) (P : ℕ → ℕ → Prop)`.

| Case | State |
|---|---|
| before | `h : Reach E a b ⊢ P a b` |
| `edge h` | `h : (a✝, b✝) ∈ E ⊢ P a✝ b✝` |
| `shift c h ih` | `h : Reach E a✝ b✝, ih : P a✝ b✝ ⊢ P (a✝ + c) (b✝ + c)` |
| `join h₁ h₂ ih₁ ih₂` | `ih₁ : P a✝ b✝, ih₂ : P b✝ c✝ ⊢ P a✝ c✝` |

**R3 · a hypothesis about an endpoint goes along** changes the **context**. If `hs : P a` is in the context when you
call `induction h`, then `a` differs from case to case, so Lean restates `hs` in each case and makes it a premise
of each `ih`. Placeholders: `(E : List (ℕ × ℕ)) (a b : ℕ) (P : ℕ → Prop)`.

| Case | State |
|---|---|
| before | `hs : P a, h : Reach E a b ⊢ P b` |
| `edge h` | `h : (a✝, b✝) ∈ E, hs : P a✝ ⊢ P b✝` |
| `shift c h ih` | `ih : P a✝ → P b✝, hs : P (a✝ + c) ⊢ P (b✝ + c)` |
| `join h₁ h₂ ih₁ ih₂` | `ih₁ : P a✝ → P b✝, ih₂ : P b✝ → P c✝, hs : P a✝ ⊢ P c✝` |
| then `have hm := ih₁ hs` | `ih₂ : P b✝ → P c✝, hm : P b✝ ⊢ P c✝` |

### Using facts of the form `∀ x ∈ S, …`

**R4 · `have e := hE _ h`** changes the **context**. `hE : AllUp E` is a function: give it a pair and a proof that the
pair is in `E`. Lean reads the pair off `h`, so write `_`. The new fact shows `(a, b).1` and `(a, b).2`, which
compute to `a` and `b`, so `exact e` works as it stands. Placeholders: `(E : List (ℕ × ℕ)) (a b : ℕ)`.

| Before | After |
|---|---|
| `h : (a, b) ∈ E ⊢ a ≤ b` | `h : (a, b) ∈ E, e : (a, b).1 ≤ (a, b).2 ⊢ a ≤ b` |

**R5 · `have e := h x hx`** changes the **context**: a `∀` behind a name, applied to an element and its membership
proof. When the result is exactly the goal, write `exact h x hx`. Placeholders:
`{α : Type} (S : Finset α) (f : α → ℤ) (c : ℤ) (x : α)`.

| Before | After |
|---|---|
| `h : Below S f c, hx : x ∈ S ⊢ G` | `h : Below S f c, hx : x ∈ S, e : f x ≤ c ⊢ G` |

With two bounded `∀`s and then a premise, the arguments follow the order of the statement: an element, its
membership, the second element, its membership, the premise. `SatFD R X Y` has this shape: two rows, each followed by
its membership in `R`, then the agreement on `X`. The tactic below is `have e := h x hx y hy hxy`, with
`h : ∀ x ∈ S, ∀ y ∈ S, f x ≤ f y → g x ≤ g y`. Placeholders: `{α : Type} (S : Finset α) (f g : α → ℤ) (x y : α)`.

| Before | After |
|---|---|
| `hx : x ∈ S, hy : y ∈ S, hxy : f x ≤ f y ⊢ G` | `hxy : f x ≤ f y, e : g x ≤ g y ⊢ G` |

**R6 · `have hT := hST hx`** changes the **context**: `hST : S ⊆ T` turns a proof of `x ∈ S` into one of `x ∈ T`. The
element `x` is implicit, so it is not written. Placeholders: `{α : Type} (S T : Finset α) (x : α)`.

| Before | After |
|---|---|
| `hST : S ⊆ T, hx : x ∈ S ⊢ G` | `hST : S ⊆ T, hx : x ∈ S, hT : x ∈ T ⊢ G` |

**R7 · `rcases Finset.mem_union.mp hx with hS | hT`** changes the **goal list**: one goal becomes two. The lemma is
`Finset.mem_union : x ∈ S ∪ T ↔ x ∈ S ∨ x ∈ T`; `.mp` uses it left to right, and `rcases` splits the `∨`.
Placeholders: `{α : Type} [DecidableEq α] (S T : Finset α) (x : α)`.

| Before | After |
|---|---|
| `hx : x ∈ S ∪ T ⊢ G` | `hS : x ∈ S ⊢ G`, `hT : x ∈ T ⊢ G` |

**R8 · `Finset.mem_union_left T`, `Finset.mem_union_right S`** change the **goal**. The lemmas are
`Finset.mem_union_left (T) : x ∈ S → x ∈ S ∪ T` and `Finset.mem_union_right (S) : x ∈ T → x ∈ S ∪ T`. The explicit
argument is the *other* set. With `hx : x ∈ S` at hand, `Finset.mem_union_left T hx` is the whole proof.
Placeholders: `{α : Type} [DecidableEq α] (S T : Finset α) (x : α)`.

| Tactic | Before | After |
|---|---|---|
| `refine Finset.mem_union_left T ?_` | `⊢ x ∈ S ∪ T` | `⊢ x ∈ S` |
| `refine Finset.mem_union_right S ?_` | `⊢ x ∈ S ∪ T` | `⊢ x ∈ T` |

**R9 · `refine ih ?_ x hx`** changes the **goal**: it becomes the premise of `ih`. `ih` ends in `Below T f d`, which is
a `∀` behind a name, so after the premise it still takes `x` and `hx` (R5). Placeholders:
`{α : Type} (S T : Finset α) (f : α → ℤ) (c d : ℤ) (x : α)`.

| Before | After |
|---|---|
| `hx : x ∈ T, ih : Below S f c → Below T f d ⊢ f x ≤ d` | `hx : x ∈ T, ih : Below S f c → Below T f d ⊢ Below S f c` |

### Worked combinations (on objects that are not the exercise's)

**W1: rule induction with a list hypothesis.** `AllUp E` and `Reach E a b` give `a ≤ b`. The states of the three cases
(R2) are below. R4 closes the first, and `omega` (linear arithmetic on `ℕ` and `ℤ`) closes the other two.

| Step | State |
|---|---|
| `edge h` | `h : (a✝, b✝) ∈ E ⊢ a✝ ≤ b✝` |
| `shift c h ih` | `ih : a✝ ≤ b✝ ⊢ a✝ + c ≤ b✝ + c` |
| `join h₁ h₂ ih₁ ih₂` | `ih₁ : a✝ ≤ b✝, ih₂ : b✝ ≤ c✝ ⊢ a✝ ≤ c✝` |

**W2: a bound on `S ∪ T` is a bound on `T ∪ S`.** R1, then R7. In each half, R8 puts `x` back into `S ∪ T`, and
`h` answers (R5):

| Step | State |
|---|---|
| before | `h : Below (S ∪ T) f c ⊢ Below (T ∪ S) f c` |
| after `intro x hx` | `hx : x ∈ T ∪ S ⊢ f x ≤ c` |
| after `rcases`, first goal | `hT : x ∈ T ⊢ f x ≤ c` |
| after `rcases`, second goal | `hS : x ∈ S ⊢ f x ≤ c` |

---

## Part 2 · `derives_decomposition`

Statement: from X → Y ∪ Z derive X → Y. No induction: you build a derivation. A rule of `Derives` is a function
that takes derivations and returns a derivation, so you can call it (R10) or apply it to the goal (R11).

**R10 · `refine h₁.join ?_`** changes the **goal**: the first half of the route is `h₁`, and the second half is the new
goal. `h₁.join h₂` is short for `Reach.join h₁ h₂`. When both halves are at hand, write `exact h₁.join h₂`.
Placeholders: `(E : List (ℕ × ℕ)) (a b c : ℕ)`.

| Before | After |
|---|---|
| `h₁ : Reach E a b ⊢ Reach E a c` | `h₁ : Reach E a b ⊢ Reach E b c` |

**R11 · `apply Reach.edge`** changes the **goal**: the conclusion of a rule becomes its premise. Placeholders:
`(E : List (ℕ × ℕ)) (a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ Reach E a b` | `⊢ (a, b) ∈ E` |

**R12 · `exact Finset.subset_union_left`** **closes** `S ⊆ S ∪ T`. `Finset.subset_union_right` closes `T ⊆ S ∪ T`. All
arguments are implicit. Placeholders: `{α : Type} [DecidableEq α] (S T : Finset α)`.

---

## Part 3 · `derives_pseudotrans`

Statement: from X → Y and Y ∪ W → Z derive X ∪ W → Z. It is transitivity, once the middle sets match.

**R13 · `have e := h.shift c`** changes the **context**: a new derivation, built from `h` by a rule. `h` goes to the
first explicit argument that is a `Reach`, so `h.shift c` is `Reach.shift c h`. Placeholders:
`(E : List (ℕ × ℕ)) (a b c : ℕ)`.

| Before | After |
|---|---|
| `h : Reach E a b ⊢ G` | `h : Reach E a b, e : Reach E (a + c) (b + c) ⊢ G` |

---

## Part 4 · `derives_union`

Statement: from X → Y and X → Z derive X → Y ∪ Z. Uses R10 and R13, and two rewrites that repair the sets, because
a rule often produces the right set written differently (`X ∪ X` for `X`, `Z ∪ Y` for `Y ∪ Z`).

**R14 · `rw [Finset.union_self] at h`** changes the **context**. The lemma is `S ∪ S = S`. Placeholders:
`{α : Type} [DecidableEq α] (S : Finset α) (P : Finset α → Prop)`.

| Before | After |
|---|---|
| `h : P (S ∪ S) ⊢ G` | `h : P S ⊢ G` |

**R15 · `rw [Finset.union_comm S T] at h`** changes the **context**. The lemma is `S ∪ T = T ∪ S`, and the arguments
`S T` say which union to swap. Placeholders:
`{α : Type} [DecidableEq α] (S T : Finset α) (P : Finset α → Prop)`.

| Before | After |
|---|---|
| `h : P (S ∪ T) ⊢ G` | `h : P (T ∪ S) ⊢ G` |

**W3: a new rule for routes.** From `Reach E a b` and `Reach E b c` build `Reach E (a + d) (d + c)`: R10 and R13 in one
term, `(h₁.join h₂).shift d`, then a repair with `rw [Nat.add_comm c d] at h`:

| Step | State |
|---|---|
| after `have h := (h₁.join h₂).shift d` | `h : Reach E (a + d) (c + d) ⊢ Reach E (a + d) (d + c)` |
| after `rw` | `h : Reach E (a + d) (d + c) ⊢ Reach E (a + d) (d + c)` |

---

## Traps

- `grind`, `aesop`, `try?` and `solve_by_elim` are banned here, because rule induction and building derivations by
  hand are the point.
  `induction h <;> grind [Agree, SatFD, SatAll]` closes `derives_sound`, and
  `aesop (add unsafe constructors Derives)` closes decomposition and pseudotransitivity. Neither
  `aesop (add unsafe constructors Derives)` nor `grind [Derives]` finds the union rule. `solve_by_elim` tries the rules you
  list, backwards: `solve_by_elim [Derives.trans, Derives.augment]` closes pseudotransitivity, and
  `solve_by_elim [Derives.trans, Derives.refl, Finset.subset_union_left]` closes decomposition.
- **Introduce `t`, `u` and `hX` before `induction`, but not the attribute `a`.** With `a` already introduced, `ih₁` in the
  `trans` case is `Agree X✝ t u → a ∈ Y✝ → t a = u a`: a fact about one attribute, where `ih₂` needs all of
  `Agree Y✝ t u`.
- In `augment`, `ih hX` fails with "Application type mismatch": `hX` is about `X✝ ∪ Z` and `ih` wants `Agree X✝ t u`. Get
  the smaller agreement from the larger one (R9, then R1, R8, R5).
- `rcases ha with haY | haZ` directly on `ha : a ∈ Y✝ ∪ Z` fails with "is not an inductive datatype". Membership in a
  `Finset` union is not an `∨` until you use `Finset.mem_union.mp` (R7).
- While `rcases … with haY | haZ` is the last line of the `augment` case, Lean reads the next line `| trans …` as one more
  pattern of `rcases`. You get three errors: "Alternative `trans` has not been provided" at `induction`, "is not an
  inductive datatype" at `rcases` (about `Z.val`, even with `Finset.mem_union.mp` in place), and "unexpected identifier;
  expected command" at `trans`. Write the two `·` bullets below `rcases` first (`· sorry` is enough); all three go away.
- `induction h` in `derives_decomposition` fails with "Index in target's type is not a variable", because the right side
  of `h` is `Y ∪ Z`, not a variable. No induction is needed there.
- `apply Derives.augment` on `⊢ Derives F X (Y ∪ Z)` fails with "could not unify the conclusion": the rule's left side must
  be a union that ends in the same set as the right side. Go forward from `h₁` and `h₂` instead (R13).
- `h₁.trans h₂` needs the two middle sets to be the same text. `Y ∪ X` and `X ∪ Y` are equal but not the same text, and
  Lean reports "Application type mismatch". Swap one of them first (R15).
- `rw [Finset.union_comm] at h` without arguments swaps the first union it meets. On `Derives F (X ∪ X) (Y ∪ X)` that is
  `X ∪ X`, so nothing changes. Write `Finset.union_comm Y X`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| open a `∀` behind a name | `intro x hx` | R1 |
| one goal per rule of a derivation | `induction h with \| rule₁ … => … \| rule₂ … => …` | R2 |
| a hypothesis that follows the endpoints | introduce it before `induction`; then `ih` takes it as a premise | R3 |
| a fact about a listed pair | `have e := hE _ h` | R4 |
| use a `∀ x ∈ S` behind a name | `h x hx` | R5 |
| use `∀ x ∈ S, ∀ y ∈ S, … → …` | `h x hx y hy hxy` | R5 |
| `S ⊆ T`, `x ∈ S` → `x ∈ T` | `hST hx` | R6 |
| split `x ∈ S ∪ T` | `rcases Finset.mem_union.mp hx with hS \| hT` | R7 |
| prove `x ∈ S ∪ T` | `Finset.mem_union_left T hx`, `Finset.mem_union_right S hx` | R8 |
| use an `ih` with a premise | `refine ih ?_ x hx` | R9 |
| chain two derivations | `refine h₁.join ?_`, `exact h₁.join h₂` | R10 |
| a rule applied to the goal | `apply Reach.edge` | R11 |
| `S ⊆ S ∪ T`, `T ⊆ S ∪ T` | `Finset.subset_union_left`, `Finset.subset_union_right` | R12 |
| a new derivation from an old one | `have e := h.shift c` | R13 |
| `S ∪ S → S` in `h` | `rw [Finset.union_self] at h` | R14 |
| `S ∪ T → T ∪ S` in `h` | `rw [Finset.union_comm S T] at h` | R15 |
| see the state | infoview | |
