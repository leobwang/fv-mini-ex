# M248 · Conflict-equivalent schedules have the same precedence graph: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular lists, recursive definitions, induction, `rfl`,
`constructor` on an `↔`, and `refine ⟨x, ?_⟩` on an `∃`.
E147 (a serialization order rules out 2-cycles) uses the same schedule model and is a good warm-up.
**New here:** swaps as an inductive relation between lists, Mathlib's `Relation.ReflTransGen` for "any number
of steps", and these database notions:

- **A schedule** is the list of operations in the order they ran. The head of the list runs first.
- **A conflict** is a pair of operations whose order matters: different transactions, same item, at least one
  write. Two reads never conflict.
- **The precedence graph** has an edge `Ti → Tj` when some operation of `Ti` ran before a conflicting
  operation of `Tj`.
- **A swap** exchanges two neighbours in the schedule that belong to different transactions and do not
  conflict. The database cannot tell the difference: every read returns the same value, and the final
  contents are the same.
- **Conflict-equivalent** schedules can be turned into each other by swaps.
- **Conflict-serializable** means that some injective `rank : T → ℕ` increases along every edge. The rank must
  be injective on the whole type `T`, not only on the transactions in `s`. For a type `T` too large for that (sets
  of numbers, say) not even the empty schedule passes. When `T` is finite this is the textbook notion "conflict-equivalent to a schedule that runs whole
  transactions one after another"; that schedule runs them by increasing rank.

Example: `T1` writes `x`, `T2` reads `y`, `T2` reads `x`. The first two operations touch different items, so they
may be swapped. The last two belong to the same transaction, so they may not. Before and after the swap the only
edge is `T1 → T2`, from the conflict on `x`.

## How to read an entry

Each entry is one tactic or one lemma used with `simp only`, `refine` or `exact`. It says what changes
(**goal**, **context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `G` alone is any goal (`G : Prop`), used when a step changes only the context.
- `P (…)` is "the rest of your goal". The step changes only the part inside `P (…)`, wherever it sits in a
  larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The guide works on toys, defined at its top:

| Toy object | It is | It plays the role of |
|---|---|---|
| `Has c l` | "`c` occurs in the list `l`", defined by recursion: `x = c ∨ Has c l` for `x :: l` | a recursive definition such as `Edge` |
| `Clear m m'` | one step: the last number of `m`, if at most 9, is set to zero | an inductive relation such as `SwapStep` |
| `InOrder a b c d` | a name for `a ≤ b ∧ b ≤ c ∧ c ≤ d` | a name for a three-part `∧`, such as `Conflict` |
| `Below S f c` | a name for `∀ x ∈ S, f x ≤ c` | a name for a `∀`, such as `SerializableBy` |
| `Bounded S f` | a name for `∃ c, 0 ≤ c ∧ Below S f c` | a name for an `∃`, such as `ConflictSerializable` |

## Reading the goals

| You see | It means |
|---|---|
| `Op T X` | one read or write by a transaction in `T` on an item in `X` |
| `a.txn`, `a.item`, `a.isWrite` | the transaction, the item, and `true` for a write or `false` for a read |
| `Conflict a b` | different transactions, same item, at least one write |
| `Edge s Ti Tj` | the precedence graph of schedule `s` has an edge `Ti → Tj` |
| `pre ++ a :: b :: post` | the list `pre`, then `a`, then `b`, then the list `post` |
| `∃ b_1 ∈ post, Conflict b b_1 ∧ b_1.txn = Tj` | some operation in `post` conflicts with `b` and belongs to `Tj`; Lean writes `b_1` because `b` is taken |
| `∃ x ∈ post, Conflict a x ∧ x.txn = Tj` | the same about `a`; the bound name may be `b`, `b_1` or `x`, and that never changes the meaning or stops `or_left_comm` |
| `SwapStep s s'` | one swap leads from `s` to `s'` |
| `Relation.ReflTransGen r x y` | zero or more `r`-steps lead from `x` to `y` |
| `Function.Injective rank` | no two transactions have the same rank |
| `b✝`, `c✝` | a variable that a tactic introduced and you did not name; you cannot type it, but you can write `_` |
| `case swap.nil` | the goal for the constructor `swap`, then for the empty list |

---

## Part 1 · `swap_keeps_edges`

Statement: if one swap leads from `s` to `s'`, then `s` has the edge `Ti → Tj` exactly when `s'` has it.
Only the pair `a`, `b` changes its order, and that pair gives no edge in either order.

### From a swap to a list with a prefix

**R1 · `cases h with | clear l y hy => …`** changes the **goal and the context**: the two endpoints of the step
are replaced by the form that the constructor gives them, everywhere, and `h` is gone. The relation has one
constructor, so there is one case. You choose the names; they follow the order of the constructor's
arguments. In the guide the arm is `?_`, so the goal stays open. Placeholders:
`(P : List ℕ → List ℕ → Prop) (m m' : List ℕ) (h : Clear m m')`.

| Before | After |
|---|---|
| `h : Clear m m' ⊢ P m m'` | `l : List ℕ, y : ℕ, hy : y ≤ 9 ⊢ P (l ++ [y]) (l ++ [0])` |

**R2 · `induction l with | nil => … | cons x l ih => …`** changes the **goal list and the context**: one goal for
the empty list, one for `x :: l` with the induction hypothesis `ih` about `l`. Everything else in the goal
stays fixed. Placeholders: `(P : List ℕ → Prop) (l : List ℕ)`.

| Before | After |
|---|---|
| `l : List ℕ ⊢ P l` | `⊢ P []`, `x : ℕ, l : List ℕ, ih : P l ⊢ P (x :: l)` |

### The pair does not conflict in the other order either

**R3 · `rintro ⟨h₁, h₂, h₃⟩`** changes the **goal and the context**. `¬ D` means `D → False`, so the step
assumes `D` and takes it apart at once. It looks through the name `D` to the `∧` in its body. Placeholders:
`(a b c d : ℕ)`.

| Before | After |
|---|---|
| `⊢ ¬InOrder a b c d` | `h₁ : a ≤ b, h₂ : b ≤ c, h₃ : c ≤ d ⊢ False` |

**R4 · `refine h ⟨?_, ?_, ?_⟩`, with `h : ¬ D`** changes the **goal list**: to prove `False`, it is enough to
prove `D`, one goal per part. If you have all the parts, write them in: `exact h ⟨k₁, k₂, k₃⟩`. Placeholders:
`(a b c d : ℕ)`.

| Before | After |
|---|---|
| `h : ¬InOrder a b c d ⊢ False` | `⊢ a ≤ b`, `⊢ b ≤ c`, `⊢ c ≤ d` |

**R5 · `h.symm`** is a **term**, a fact turned around. Lean picks the lemma by the shape of `h`: from `x ≠ y` it
makes `y ≠ x`, from `x = y` it makes `y = x`, from `p ∨ q` it makes `q ∨ p`. Placeholders:
`{α : Type} (x y : α) (p q : Prop)`.

| Goal | Closed by |
|---|---|
| `h₁ : x ≠ y, h₂ : p ∨ q ⊢ y ≠ x ∧ (q ∨ p)` | `exact ⟨h₁.symm, h₂.symm⟩` |

### Computing the graph

**R6 · `simp only [List.nil_append, List.cons_append]`** changes the **goal**. The lemmas are `[] ++ l = l` and
`x :: l ++ m = x :: (l ++ m)`. The second one brings `x` to the front of the whole list. Placeholders:
`(l m : List ℕ) (x : ℕ)`.

| Before | After |
|---|---|
| `⊢ P ([] ++ l) ∧ P (x :: l ++ m)` | `⊢ P l ∧ P (x :: (l ++ m))` |

**R7 · `simp only [D]`, for a recursive `D`** changes the **goal**: it unfolds `D` once for each `::` at the front
of the list and stops at a variable or a `++`. That is why R6 comes first; both fit into one call,
`simp only [List.cons_append, D]`. Placeholders: `(c x y : ℕ) (l : List ℕ)`.

| Before | After |
|---|---|
| `⊢ P (Has c (x :: y :: l))` | `⊢ P (x = c ∨ y = c ∨ Has c l)` |

**R8 · `simp only [List.exists_mem_cons_iff]`** changes the **goal**: "some element of `a :: l`" becomes "`a`, or
some element of `l`". Placeholders: `{α : Type} (a : α) (l : List α) (Q : α → Prop)`.

| Before | After |
|---|---|
| `⊢ P (∃ x ∈ a :: l, Q x)` | `⊢ P (Q a ∨ ∃ x ∈ l, Q x)` |

**R9 · `simp only [h, false_and, false_or]`, with `h : ¬ A`** changes the **goal**: `h` replaces `A` by `False`,
then the lemmas `(False ∧ p) = False` and `(False ∨ p) = p` delete it. You can give several such `h` in one call.
Placeholders: `(A B C : Prop)`.

| Before | After |
|---|---|
| `h : ¬A ⊢ P (A ∧ B ∨ C)` | `h : ¬A ⊢ P C` |

### Goals of the form `_ ∨ _ ↔ _ ∨ _`

**R10 · `exact or_left_comm`** **closes** the goal. The lemma says that the first two parts of a three-part `∨`
may trade places. Placeholders: `(A B C : Prop)`; each may be a long formula.

| Goal | Closed by |
|---|---|
| `⊢ A ∨ B ∨ C ↔ B ∨ A ∨ C` | `exact or_left_comm` |

**R11 · `refine or_congr ?_ h`, with `h : B ↔ B'`** changes the **goal**. The lemma is
`or_congr : (A ↔ A') → (B ↔ B') → (A ∨ B ↔ A' ∨ B')`. `h` settles the right parts, and the left parts are the new
goal. Placeholders: `(A A' B B' : Prop)`.

| Before | After |
|---|---|
| `h : B ↔ B' ⊢ A ∨ B ↔ A' ∨ B'` | `h : B ↔ B' ⊢ A ↔ A'` |

### Two lists with the same members

**R12 · `simp only [List.mem_append, List.mem_cons]`** changes the **goal**: being a member of a list that is
built with `++` and `::` becomes an `∨`. To prove a statement `∀ x, x ∈ l₁ ↔ x ∈ l₂`, start with `intro x`.
Placeholders: `{α : Type} (x a : α) (l m : List α)`.

| Before | After |
|---|---|
| `⊢ P (x ∈ l ++ a :: m)` | `⊢ P (x ∈ l ∨ x = a ∨ x ∈ m)` |

**R13 · `tauto`** **closes** a goal that follows by the rules for `∧`, `∨`, `¬`, `→` and `↔` alone. The parts,
such as `x ∈ l` and `x = a`, are opaque to it. Placeholders: `(A B C : Prop)`.

| Goal | Closed by |
|---|---|
| `⊢ A ∨ B ∨ C ↔ (C ∨ A) ∨ B` | `tauto` |

**R14 · `simp only [h]`, with `h : ∀ x, x ∈ l ↔ x ∈ m`** changes the **goal**, also under an `∃`. If the two sides
of an `↔` become the same formula, `simp only` closes the goal. Placeholders:
`{α : Type} (l m : List α) (Q : α → Prop)`.

| Before | After |
|---|---|
| `h : ∀ (x : α), x ∈ l ↔ x ∈ m ⊢ P (∃ x ∈ l, Q x)` | `h : ∀ (x : α), x ∈ l ↔ x ∈ m ⊢ P (∃ x ∈ m, Q x)` |

**W1 · clearing the last number does not matter when you look for a `c` above 9** (guide W1): the same tools on
a recursive definition with a simpler body. **W2 · an `∃` does not see the order of two joined lists**: prove the
membership fact with R12 and R13, then use it with R14.

| Before | With `h` | After R14 |
|---|---|---|
| `⊢ ∃ x ∈ l ++ m, Q x` | `h : ∀ (x : ℕ), x ∈ l ++ m ↔ x ∈ m ++ l ⊢ ∃ x ∈ l ++ m, Q x` | `⊢ ∃ x ∈ m ++ l, Q x` |

---

## Part 2 · `same_precedence_graph`

Statement: conflict-equivalent schedules `s` and `s'` have the same edges. Each swap keeps the edges, so any
number of swaps does.

**R15 · `induction h with | refl => … | tail hc hstep ih => …`** changes the **goal list and the context**. The
hypothesis `h : Relation.ReflTransGen r a b` says that zero or more steps lead from `a` to `b`. `refl` is zero
steps, so `b` is `a`. `tail` is a chain `hc` from `a` to some `b✝`, followed by one last step `hstep`. The
induction hypothesis `ih` is about `b✝`, and the goal is about the new end `c✝`. Placeholders:
`{α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α)`.

| Before | After |
|---|---|
| `h : Relation.ReflTransGen r a b ⊢ P b` | `⊢ P a`, `hc : Relation.ReflTransGen r a b✝, hstep : r b✝ c✝, ih : P b✝ ⊢ P c✝` |

**R16 · `exact h₁.trans h₂`** **closes** the goal by chaining two `↔` at their common middle. The lemma is
`Iff.trans : (A ↔ B) → (B ↔ C) → (A ↔ C)`. Placeholders: `(A B C : Prop)`.

| Goal | Closed by |
|---|---|
| `h₁ : A ↔ B, h₂ : B ↔ C ⊢ A ↔ C` | `exact h₁.trans h₂` |

**W3 · any number of clearings never makes the sum larger** (guide W3): R15, where the last step is opened with
R1.

---

## Part 3 · `same_serializability`

Statement: for conflict-equivalent `s` and `s'`, `s` is conflict-serializable exactly when `s'` is. The condition
on `rank` mentions the schedule only through its edges, and the edges are the same.

**R17 · `rintro ⟨c, hc, hb⟩`** changes the **goal and the context**: it assumes the left side of `→` and takes the
`∃` apart into the witness and its properties. It looks through the name. Placeholders:
`{α : Type} (S : Set α) (f : α → ℤ) (G : Prop)`.

| Before | After |
|---|---|
| `⊢ Bounded S f → G` | `c : ℤ, hc : 0 ≤ c, hb : Below S f c ⊢ G` |

**R18 · `intro x hx`, and `h x hx`** are the two uses of a `∀` behind a name. In the **goal**, `intro` names an
arbitrary `x` with its hypothesis. In the **context**, `h` is applied like a function to an `x` and a proof.
Placeholders: `{α : Type} (S : Set α) (f : α → ℤ) (c d : ℤ) (h : Below S f c)`.

| Before | After `intro x hx` | After `have e := h x hx` |
|---|---|---|
| `⊢ Below S f d` | `x : α, hx : x ∈ S ⊢ f x ≤ d` | `x : α, hx : x ∈ S, e : f x ≤ c ⊢ f x ≤ d` |

**R19 · `h.mpr hb`, `h.mp ha`, with `h : A ↔ B`** change the **context**: `h.mp` turns a proof of the left side
into one of the right side, and `h.mpr` goes back. Placeholders: `(A B G : Prop)`.

| Before | After |
|---|---|
| `h : A ↔ B, hb : B ⊢ G` | `h : A ↔ B, hb : B, ha : A ⊢ G` |

**W4 · a bound for `f` on `S` is a bound on every smaller set** (guide W4): R17, then
`refine ⟨c, hc, ?_⟩`, which gives the witness and the known part and leaves the other part, then R18.

| Before | After R17 | After `refine` | After R18 |
|---|---|---|---|
| `⊢ Bounded S f → Bounded S' f` | `hb : Below S f c ⊢ Bounded S' f` | `⊢ Below S' f c` | `x : α, hx : x ∈ S' ⊢ f x ≤ c` |

---

## Traps

- `simp only [Edge]` alone reports "`simp` made no progress" while the list starts with `[] ++` or
  `c :: pre ++`. Give it the `++` lemma in the same call (R6).
- `exact hab k.symm`, with `k : Conflict b a`, is an "Application type mismatch". Lean sees an `∧` and uses
  `And.symm`, which swaps the two sides of the `∧`, not `a` and `b`. Take the conflict apart first (R3).
- Without `hba`, step 3d leaves `Conflict b a ∧ a.txn = Tj` on one side, and `exact or_left_comm` is a
  "Type mismatch". You need both `hab` and `hba`.
- `tauto` fails on the last goal of the empty case and on the goal after unfolding in the cons case. Those
  goals have `∃` inside. Use `or_left_comm` (R10) and `or_congr` (R11).
- If a `have` comes between `cases h` and `induction pre`, then `rw [ih]` can fail with "Invalid rewrite
  argument: Expected an equality or iff proof or definition name", although `ih` is an `↔`.
  `refine or_congr ?_ ih` works either way.
- `rw [hmem]` fails with "Did not find an occurrence of the pattern": the variable is bound by the `∃`. Use
  `simp only [hmem]` (R14).
- In `same_precedence_graph`, `cases h` gives the last swap but no `ih`, so nothing is known about the earlier
  swaps. Use `induction h`.
- The order in `h₁.trans h₂` matters. `(swap_keeps_edges hstep Ti Tj).trans ih` is an "Application type
  mismatch": the chain goes from `s` to `b✝` first, then to `c✝`.
- The proof never uses `hne`. It is part of `SwapStep` because a transaction's own operations must keep their
  order; `¬ Conflict a b` alone would let two operations of one transaction trade places.
- `rw [same_precedence_graph h]` finds nothing in `ConflictSerializable s`: "Did not find an occurrence of the
  pattern". The edges are hidden behind two names. Open them first (R17, R18).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a step of an inductive relation → its form | `cases h with \| clear l y hy => …` | R1 |
| induction on a list | `induction l with \| nil => … \| cons x l ih => …` | R2 |
| prove `¬ D`, `D` a three-part `∧` | `rintro ⟨h₁, h₂, h₃⟩` | R3 |
| `False` from `h : ¬ D` | `exact h ⟨k₁, k₂, k₃⟩` | R4 |
| turn `x ≠ y`, `x = y` or `p ∨ q` around | `h.symm` | R5 |
| compute a recursive definition on `x :: l ++ m` | `simp only [List.cons_append, D]` | R6, R7 |
| `∃ x ∈ a :: l, …` → head or tail | `simp only [List.exists_mem_cons_iff]` | R8 |
| delete a part known to be false | `simp only [h, false_and, false_or]` | R9 |
| `A ∨ B ∨ C ↔ B ∨ A ∨ C` | `exact or_left_comm` | R10 |
| `A ∨ B ↔ A' ∨ B'` with `h : B ↔ B'` | `refine or_congr ?_ h` | R11 |
| two lists have the same members | `intro x; simp only [List.mem_append, List.mem_cons]; tauto` | R12, R13 |
| rewrite membership under `∃` | `simp only [h]` | R14 |
| induction on any number of steps | `induction h with \| refl => … \| tail hc hstep ih => …` | R15 |
| `A ↔ A` | `rfl` | |
| chain two `↔` | `exact h₁.trans h₂` | R16 |
| split `↔` | `constructor` | |
| use, then prove, an `∃` behind a name | `rintro ⟨c, hc, hb⟩`, `refine ⟨c, hc, ?_⟩` | R17, W4 |
| prove, then use, a `∀` behind a name | `intro x hx`, `h x hx` | R18 |
| one side of `↔` → the other | `h.mp ha`, `h.mpr hb` | R19 |
| see the state | infoview | |
