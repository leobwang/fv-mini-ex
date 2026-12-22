# M244 · Datalog transitive closure is the least fixed point: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `∃`, `∧`, `∨`, `induction`, inductive predicates.
**New here:** Datalog, whose recursive queries are defined by a *least fixed point*; Mathlib's least fixed point
of a monotone function, `OrderHom.lfp`; and Mathlib's paths of one or more steps, `Relation.TransGen`.

A *fixed point* of `f` is an `a` with `f a = a`. For a Datalog program, `f` applies every rule once. A set `T` with
`f T ⊆ T` is *closed under the rules*: applying them to `T` gives nothing new. The least fixed point is contained in
every such `T`. Mathlib defines it for a monotone `f` on a *complete lattice*, that is, an order in which every
collection of elements has a greatest lower bound. Sets ordered by `⊆` are one, so you do not have to check anything.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[CompleteLattice α]`
  is a requirement on `α` (a *type class*). `Set X` meets both brackets used here, for every type `X`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

Some entries use a toy operator on sets of numbers, defined at the top of the guide:

| Toy object | It is | In the exercise |
|---|---|---|
| `Twice S` | the numbers `2 * m` with `m ∈ S` | `J E T` |
| `Dbl` | `S ↦ {1} ∪ Twice S`: one round of the rules "1 is in" and "if `m` is in, `2 * m` is in" | `TP E` |

## Reading the goals

| You see | It means |
|---|---|
| `V × V`, `(x, z)` | the type of pairs of nodes, and one pair |
| `p.1`, `p.2` | the first and second component of `p`. `(x, z).1` is `x` by computation |
| `{p \| A p}` | the set of all `p` for which `A p` holds |
| `Set (V × V) →o Set (V × V)` | monotone functions from sets of pairs to sets of pairs |
| `(TP E) T` | the function inside `TP E`, applied to `T`; equal to `E ∪ J E T` by definition |
| `OrderHom.lfp f` | the least fixed point of the monotone function `f` |
| `a ≤ b`, `S ⊆ T` | for sets these are the same: every member of `S` is in `T`. The infoview prints `⊆` |
| `Relation.TransGen r a b` | a path of one or more `r`-steps from `a` to `b` |
| `fun a b => (a, b) ∈ E` | the edge table read as a relation: a step from `a` to `b` is an edge |
| `a✝`, `c✝` | nodes that `induction` introduced and you did not name |

---

## Part 1 · `tc_eq_lfp`

Statement: the least fixed point of `TP E` is the set of pairs `(x, z)` such that a path of one or more edges
leads from `x` to `z`. "Least" proves one inclusion (R2–R6), "fixed point" proves the other (R7–R11).

### From an equation to two inclusions

**R1 · `apply le_antisymm`** changes the **goal list**: an equation becomes two goals. The lemma is
`a ≤ b → b ≤ a → a = b`. Placeholders: `{α : Type} [PartialOrder α] (a b : α)`. On sets the two goals are
printed with `⊆`.

| Before | After |
|---|---|
| `⊢ a = b` | `⊢ a ≤ b`, `⊢ b ≤ a` |

### Upper bound: the least fixed point is inside every closed set

**R2 · `apply OrderHom.lfp_le`** changes the **goal**. The lemma is `f a ≤ a → OrderHom.lfp f ≤ a`: to bound the
least fixed point by `a`, check that one application of `f` does not leave `a`. You never look at the fixed point
itself. Placeholders: `{α : Type} [CompleteLattice α] (f : α →o α) (a : α)`.

| Before | After |
|---|---|
| `⊢ OrderHom.lfp f ≤ a` | `⊢ f a ≤ a` |

**R3 · `rintro n (h | ⟨m, hm, hn⟩)`** changes the **goal list and the context**. `rintro` is `intro` that takes the
new hypothesis apart at once: `(_ | _)` splits an "or", and a union is an "or"; `⟨_, _, _⟩` opens `∃ m, A ∧ B`. It
looks through the names `Dbl` and `Twice` by itself. Placeholders: `(T : Set ℕ)`.

| Before | After |
|---|---|
| `⊢ Dbl T ⊆ T` | `n : ℕ, h : n ∈ {1} ⊢ n ∈ T`, `n m : ℕ, hm : m ∈ T, hn : n = 2 * m ⊢ n ∈ T` |

**R4 · `rintro ⟨x, z⟩ h`** changes the **goal and the context**: it introduces a pair as two variables, then the
membership hypothesis. The pattern in place of `h` can be the one of R3. Placeholders:
`{V : Type} (S T : Set (V × V))`.

| Before | After |
|---|---|
| `⊢ S ⊆ T` | `x z : V, h : (x, z) ∈ S ⊢ (x, z) ∈ T` |

**R5 · `exact Relation.TransGen.single h`** **closes** the goal: one step is a path. Placeholders:
`{V : Type} (r : V → V → Prop) (a b : V)`.

| Closes |
|---|
| `h : r a b ⊢ Relation.TransGen r a b` |

**R6 · `apply Relation.TransGen.head h`** changes the **goal**: `h` is the first step, and the rest of the path is
left to prove. With the rest in hand, `exact Relation.TransGen.head h k` closes the goal. Placeholders:
`{V : Type} (r : V → V → Prop) (a b c : V)`.

| Before | After |
|---|---|
| `h : r a b ⊢ Relation.TransGen r a c` | `⊢ Relation.TransGen r b c` |

R5 and R6 also close a goal of the form `(x, z) ∈ {p | Relation.TransGen r p.1 p.2}`, because `exact` compares up
to computation.

### Lower bound: every path is in the least fixed point

**R7 · `simp only [Set.mem_setOf_eq] at h`** changes the **context**: membership in `{p | A p}` becomes `A` of the
element, and the components of a pair are computed. The lemma is `(a ∈ {x | A x}) = A a`. Placeholders:
`{V : Type} (r : V → V → Prop) (x z : V) (G : Prop)`.

| Before | After |
|---|---|
| `h : (x, z) ∈ {p \| Relation.TransGen r p.1 p.2} ⊢ G` | `h : Relation.TransGen r x z ⊢ G` |

**R8 · `induction h using Relation.TransGen.head_induction_on with | single h' => … | head h' hc ih => …`** changes
the **goal list and the context**. Either the path is one step, or it is a first step `h'` followed by a shorter
path `hc`. The end point `b` never changes; `ih` is the claim for the node after the first step. Placeholders:
`{V : Type} (r : V → V → Prop) (P : V → Prop) (a b : V)`.

| Before | After |
|---|---|
| `h : Relation.TransGen r a b ⊢ P a` | `a✝ : V, h' : r a✝ b ⊢ P a✝`, `a✝ c✝ : V, h' : r a✝ c✝, hc : Relation.TransGen r c✝ b, ih : P c✝ ⊢ P a✝` |

**R9 · `rw [← OrderHom.map_lfp]`** changes the **goal**. The lemma is `f (OrderHom.lfp f) = OrderHom.lfp f`. Used
from right to left it unrolls one round: to be in the fixed point, it is enough to be produced by `f` from the
fixed point. Placeholders: `{α : Type} [CompleteLattice α] (f : α →o α)`.

| Before | After |
|---|---|
| `⊢ P (OrderHom.lfp f)` | `⊢ P (f (OrderHom.lfp f))` |

**R10 · `apply Or.inl`, `apply Or.inr`** change the **goal**: choose the left or the right set of a union.
Membership in a union is an "or" by definition, also when the union is behind a name. Placeholders:
`(n : ℕ) (S : Set ℕ)`.

| Before | After |
|---|---|
| `⊢ n ∈ Dbl S` | `⊢ n ∈ {1}` by `apply Or.inl` |
| `⊢ n ∈ Dbl S` | `⊢ n ∈ Twice S` by `apply Or.inr` |

**R11 · `exact ⟨_, h₁, h₂⟩`** **closes** a goal `∃ m, A m ∧ B m`, also behind a name. `_` asks Lean to read the
witness off `h₁`, which is how you supply a node called `c✝`. R10 and R11 combine to `exact Or.inr ⟨_, h₁, h₂⟩`.
Placeholders: `(n m : ℕ) (S : Set ℕ)`.

| Closes |
|---|
| `h₁ : m ∈ S, h₂ : n = 2 * m ⊢ n ∈ Twice S` |

### Worked combinations (W1–W3, on objects that are not the exercise's)

**W1: an upper bound.** Every number in `OrderHom.lfp Dbl` is positive. R2 leaves "one round keeps numbers positive",
and R3 gives one goal per rule:

```lean-goal
⊢ Dbl {n | 0 < n} ⊆ {n | 0 < n}
```

**W2: concrete members.** `1`, then `2`, then `4` is in `OrderHom.lfp Dbl`. Each step is R9, then R10 (with R11 for the
second rule), and uses the member before it:

```lean-goal
⊢ 4 ∈ Dbl (OrderHom.lfp Dbl)
```

**W3: induction on a path between components of a pair.** If every step goes from `n` to `n + 1`, a path from `x` to
`z` has `x < z`. R4 and R7 come first and leave `h : Relation.TransGen (fun a b => b = a + 1) x z`, a path between two
variables; then R8 on `h`:

```lean-goal
⊢ x < z
```

---

## Traps

- **Name the components of the pair before the induction.** With `intro p h`, or without R7, R8 stops with "Invalid
  target: Index in target's type is not a variable": `p.1` and `(x, z).1` are not variables. Use R4, then R7.
- **Plain `induction hxz` takes edges off the wrong end.** Its second case is `tail`: a path from `x` to a node `b✝`,
  then a last edge from `b✝` to `c✝`. The recursive rule needs the *first* edge and a pair of `T` after it, so the IH
  `(x, b✝) ∈ OrderHom.lfp (TP E)` does not fit.
- Do not skip R9. On `(x, z) ∈ OrderHom.lfp (TP E)`, `exact Or.inr ⟨_, h, ih⟩` fails with "Invalid `⟨...⟩` notation":
  the goal is not yet a union.
- The arrow in R9 matters. `rw [OrderHom.map_lfp]` looks for `f (lfp f)` and reports "Did not find an occurrence of
  the pattern".
- Use `rw`, not `simp`, for R9. `simp only [← OrderHom.map_lfp]` unrolls again and again and fails with "maximum
  recursion depth has been reached".
- R2 needs the whole inclusion as the goal. After `ext ⟨x, z⟩`, `constructor` and `intro h`, the goal is about one
  pair, and `apply OrderHom.lfp_le` fails with "could not unify the conclusion". Use R1 instead of `ext`.
- Unrolling (R9) does not prove the first inclusion. After it, the second rule gives
  `(y, z) ∈ OrderHom.lfp (TP E)`, which is the claim you started with, one edge later, and there is no IH for it. R2
  replaces the fixed point by the set of paths, which you do know.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `S = T` → two inclusions | `apply le_antisymm` | R1 |
| `lfp f ⊆ T` → `f T ⊆ T` | `apply OrderHom.lfp_le` | R2 |
| a member of a union or an `∃`, taken apart | `rintro p (h \| ⟨y, h₁, h₂⟩)` | R3 |
| a pair as two variables | `rintro ⟨x, z⟩ h` | R4 |
| one step is a path | `exact Relation.TransGen.single h` | R5 |
| a step, then a path | `exact Relation.TransGen.head h k` | R6 |
| `h : a ∈ {x \| p x}` → `h : p a` | `simp only [Set.mem_setOf_eq] at h` | R7 |
| induction from the front of a path | `induction h using Relation.TransGen.head_induction_on with …` | R8 |
| unroll the fixed point once | `rw [← OrderHom.map_lfp]` | R9 |
| choose a side of a union | `apply Or.inl` / `apply Or.inr` | R10 |
| give the witness of an `∃` | `exact ⟨_, h₁, h₂⟩` | R11 |
| see the state | infoview | |
