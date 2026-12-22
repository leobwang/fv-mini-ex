# M247 · Heath's theorem: lossless two-way decomposition: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `intro`, `exact`, `have`, `rcases`, `∃`, `∧`, `∨`. The definitions
`Agree` and `SatFD` are those of [E146](../../../easy/E146_trivial_fd_holds/problem.lean); they are repeated here.
**New here:** splitting a table into two and joining it back; proving two sets equal and two functions equal;
finite sets of attributes with `∩`, `∪` and `Finset.univ`; and refuting a "for every table" claim with one table.

A split is *lossless* if joining the parts gives back the original table. The name is misleading: a bad split never
loses rows. It produces extra rows, called *spurious*, and you can no longer tell which rows were real.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `G : Prop` is any goal, and `P` is any property.
- Placeholders are written as Lean binders. `{α : Type}` is any type. `[DecidableEq α]` (equality on `α` can be
  computed) is what `∩` and `∪` on `Finset α` need. `[Fintype α]` (`α` has finitely many elements) is what
  `Finset.univ` needs. The exercise assumes both for its attributes `A`, so you never have to prove them.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The entries use two toy definitions from the top of the guide:

| Toy | It is | In the exercise |
|---|---|---|
| `Below S f c` | `∀ x ∈ S, f x ≤ c`: `c` is an upper bound for `f` on `S` | `Agree X t u`, a `∀ a ∈ X` behind a name |
| `fill S` | the integers between two members of `S` | `natJoin R X Y`, a set-builder with two `∃` behind a name |

## Reading the goals

| You see | It means |
|---|---|
| `t : A → V` | a row; `t a` is its value in column `a` |
| `R : Set (A → V)` | a table: a set of rows, finite or not |
| `X ∩ Y`, `X ∪ Y` | the attributes in both sets, and in at least one of them |
| `X ∪ Y = Finset.univ` | every attribute is in `X` or in `Y`; `Finset.univ` is the set of all of them |
| `Agree X t u` | `∀ a ∈ X, t a = u a`: the two rows are equal in every column of `X` |
| `SatFD R X Y` | the dependency X → Y holds in `R`: rows of `R` that agree on `X` agree on `Y` |
| `natJoin R X Y` | the rows `t` with `(∃ u ∈ R, Agree X t u) ∧ (∃ w ∈ R, Agree Y t w)` |
| `{x \| p x}` | the set of all `x` for which `p x` holds |
| `S ⊆ T` | every element of `S` is in `T` |
| `Fin 3` | the type with the three elements `0, 1, 2`: here, three columns |
| `![a, b, c]` | the function on `Fin 3` with `0 ↦ a`, `1 ↦ b`, `2 ↦ c`: here, a row with three columns |
| `{![0, 0, 0], ![1, 0, 1]}` | the set with these two elements: here, a table with two rows |

In `natJoin` you do not see the usual join condition "equal on the shared columns". It is there: `t` has only one value
in each shared column, and both `u` and `w` must have that value.

---

## Part 1 · `join_keeps_rows`

Statement: every row of `R` is in `natJoin R X Y`. There is no hypothesis: not a dependency, and not even that `X` and
`Y` cover every attribute.

**R1 · `intro x hx`** on `S ⊆ T` changes the **goal and the context**. `S ⊆ T` means `∀ x, x ∈ S → x ∈ T`, and `intro`
sees that. It takes two names: the element, then its membership in `S`. Placeholders: `{α : Type} (S T : Set α)`.

| Before | After |
|---|---|
| `⊢ S ⊆ T` | `x : α, hx : x ∈ S ⊢ x ∈ T` |

**R2 · `refine ⟨⟨a, ?_, ?_⟩, b, ?_, ?_⟩`** changes the **goal list**: you give the two witnesses, and get one goal per
`?_`. `refine` looks through the name `fill`. The brackets follow the shape `(∃ a ∈ S, …) ∧ (∃ b ∈ S, …)`: one
`⟨_, _⟩` for the `∧`, and for each `∃ a ∈ S, …` a witness, its membership and the property. The last component needs no
brackets of its own. If you already have a proof of a part, write it in place of the `?_`. The two witnesses may be the
same element. Placeholders: `(S : Set ℤ) (n a b : ℤ)`.

| Before | After |
|---|---|
| `⊢ n ∈ fill S` | `⊢ a ∈ S`, `⊢ a ≤ n`, `⊢ b ∈ S`, `⊢ n ≤ b` |

**R3 · `intro x hx`** on a defined predicate changes the **goal and the context**. The goal does not start with `∀`, but
`intro` unfolds the name to find one. It takes two names: the element, then its membership. Placeholders:
`{α : Type} (S : Finset α) (f : α → ℤ) (c : ℤ)`.

| Before | After |
|---|---|
| `⊢ Below S f c` | `x : α, hx : x ∈ S ⊢ f x ≤ c` |

---

## Part 2 · `heath`

Statement: if `X ∪ Y` is every attribute and `R` satisfies X ∩ Y → Y, then `natJoin R X Y = R`. By the symmetry of the
join, X ∩ Y → X works as well. One inclusion is Part 1; the other is where the dependency is used.

### Equality of sets

**R4 · `ext x`** changes the **goal and the context**. The lemma is `Set.ext : (∀ x, x ∈ S ↔ x ∈ T) → S = T`: two sets
are equal when they have the same members. Placeholders: `{α : Type} (S T : Set α)`. In the exercise the members are
rows, so `α` is `A → V`.

| Before | After |
|---|---|
| `⊢ S = T` | `x : α ⊢ x ∈ S ↔ x ∈ T` |

**R5 · `constructor`** on `↔` changes the **goal list**: one goal per direction. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R6 · `rintro ⟨⟨a, ha, h₁⟩, b, hb, h₂⟩`** changes the **goal and the context**. `rintro` is `intro` that takes the new
hypothesis apart at once, and it looks through the name `fill`. The brackets are those of R2, with a new name in each
place: the witness, its membership and the property, twice. Placeholders: `(S : Set ℤ) (n : ℤ)`.

| Before | After |
|---|---|
| `⊢ n ∈ fill S → G` | `a : ℤ, ha : a ∈ S, h₁ : a ≤ n, b : ℤ, hb : b ∈ S, h₂ : n ≤ b ⊢ G` |

### Using bounded `∀` statements

**R7 · `have hx' := Finset.mem_inter.mp hx`** changes the **context**. The lemma is
`Finset.mem_inter : x ∈ S ∩ T ↔ x ∈ S ∧ x ∈ T`, and `.mp` uses it from left to right. Then `hx'.1 : x ∈ S` and
`hx'.2 : x ∈ T`. Placeholders: `{α : Type} [DecidableEq α] (S T : Finset α) (x : α)`.

| Before | After |
|---|---|
| `hx : x ∈ S ∩ T ⊢ G` | `hx' : x ∈ S ∧ x ∈ T ⊢ G` |

**R8 · `have e := h x hx`** changes the **context**: it adds the fact that `h` states for `x`. A proof of a
`∀ x ∈ S, …` statement, also behind a name, is a function of the element and its membership proof. A longer statement
takes more arguments in the same way: `SatFD R X Y` takes a row and its membership in `R`, a second row and its
membership, and a proof that they agree on `X`. Placeholders: `{α : Type} (S : Finset α) (f : α → ℤ) (c : ℤ) (x : α)`.

| Before | After |
|---|---|
| `h : Below S f c, hx : x ∈ S ⊢ G` | `e : f x ≤ c ⊢ G` |

**R9 · `have e := e₁.symm.trans e₂`** changes the **context**: two equations with a common value give a third.
`e₁.symm` turns `a = b` into `b = a`. `e.trans e'` turns `a = b` and `b = c` into `a = c`: the right side of the first
must be the left side of the second, so decide which equation to turn around. Placeholders: `{β : Type} (a b c : β)`.

| Before | After |
|---|---|
| `e₁ : a = b, e₂ : a = c ⊢ G` | `e : b = c ⊢ G` |

### Equality of functions, one argument at a time

**R10 · `funext x`** changes the **goal and the context**: two functions are equal when they are equal at every argument.
Rows are functions, so this proves that two rows are equal. Placeholders: `{α β : Type} (f g : α → β)`.

| Before | After |
|---|---|
| `⊢ f = g` | `x : α ⊢ f x = g x` |

**R11 · `rw [h]`, then `exact Finset.mem_univ x`** changes, then **closes** the goal. If `S` and `T` cover the type, every
`x` is in their union. The lemma is `Finset.mem_univ x : x ∈ Finset.univ`. Placeholders:
`{α : Type} [DecidableEq α] [Fintype α] (S T : Finset α) (x : α)`.

| Before | After `rw [h]` |
|---|---|
| `h : S ∪ T = Finset.univ ⊢ x ∈ S ∪ T` | `⊢ x ∈ Finset.univ` |

**R12 · `rcases Finset.mem_union.mp hx with hx | hx`** changes the **goal list and the context**: one goal per set. The
lemma is `Finset.mem_union : x ∈ S ∪ T ↔ x ∈ S ∨ x ∈ T`. Placeholders:
`{α : Type} [DecidableEq α] (S T : Finset α) (x : α)`.

| Before | After |
|---|---|
| `hx : x ∈ S ∪ T ⊢ G` | `hx : x ∈ S ⊢ G`, `hx : x ∈ T ⊢ G` |

### Using an inclusion

**R13 · `have e := h hx`** for `h : S ⊆ T` changes the **context**: a member of `S` is a member of `T`. `h` takes only the
membership proof, and Lean reads the element off it. A theorem that states a `⊆` is used in the same way, after its own
arguments. Placeholders: `{α : Type} (S T : Set α) (x : α)`.

| Before | After |
|---|---|
| `h : S ⊆ T, hx : x ∈ S ⊢ G` | `e : x ∈ T ⊢ G` |

### Worked combinations (W1, W2, on objects that are not the exercise's)

**W1: `S ⊆ T` gives `fill S ⊆ fill T`.** `rintro n ⟨…⟩` does R1 and R6 in one step. R2 puts the membership together
again, reusing `h₁` and `h₂`, and leaves two goals, which R13 closes:

```lean-goal
⊢ a ∈ T
⊢ b ∈ T
```

**W2: two bounds on two sets that cover the type give a bound everywhere.** R11 proves `hx : x ∈ S ∪ T`, R12 splits it,
and in each case R8 uses the bound that is known there:

| Start | After R11 | After R12 |
|---|---|---|
| `hS : Below S f c, hT : Below T f d ⊢ f x ≤ max c d` | `hx : x ∈ S ∪ T ⊢ f x ≤ max c d` | one goal with `hx : x ∈ S`, one with `hx : x ∈ T` |

---

## Part 3 · `fd_needed`

Statement: for three columns split into `{0, 1}` and `{1, 2}`, it is false that every table of natural numbers is equal
to its join. The shared column is `1`, so your table must break the dependency {1} → {1, 2}. R2 is used again, to show
that your spurious row is in the join.

**R14 · `intro h`** on `¬ A` changes the **goal and the context**. `¬ A` means `A → False`. Placeholders: `(A : Prop)`.

| Before | After |
|---|---|
| `⊢ ¬A` | `h : A ⊢ False` |

**R15 · `have h1 := h s`** changes the **context**: it adds the claim `h : ∀ S, P S` for an `s` that you choose. The type
of `s` is known from `h`, so a bare set literal is enough. Placeholders: `(P : Set ℤ → Prop)`.

| Before | After |
|---|---|
| `h : ∀ (S : Set ℤ), P S ⊢ G` | `h1 : P {0, 5} ⊢ G` |

**R16 · `simp`, `simp [D]`** **closes** a true goal about literals. Membership in a literal set needs no name. If the goal
is stated with a definition `D` of the file, pass its name. In the second row below, `D` is `Below`.

| Closes | With |
|---|---|
| `⊢ ![3, 4] ∈ {![7, 7], ![3, 4]}` | `simp` |
| `⊢ Below {0, 1} ![3, 4, 9] 5` | `simp [Below]` |

**R17 · `simp at h`** **closes** any goal when it can compute `h` to `False`.

| Closes |
|---|
| `h : ![3, 5] ∈ {![7, 7], ![3, 4]} ⊢ G` |

**W3: shifting a set by one does not always give the set back** (guide W3): assume it (R14), use it for `{0}` (R15),
show that `1` is in the shifted set (R16), and move that fact across the equation with `rw [h1] at h2`. What is left
is false (R17):

| After `rw [h1] at h2` |
|---|
| `h2 : 1 ∈ {0} ⊢ False` |

---

## Traps

- **You cannot apply `hfd` to `t`.** `hfd t` asks for `t ∈ R` first, and that is the goal. Apply it to the two rows you
  know to be in `R`. The dependency is about `X ∩ Y`, so `htw : Agree Y t w` is not the proof it wants either
  ("Application type mismatch").
- **Prove `t = u`, not `t = w`.** `t = w` can be false. The dependency X ∩ Y → Y tells you that `u` and `w` agree
  on `Y`, and nothing about them on the rest of `X`.
- `htu.symm` fails with "Invalid field `symm`": `Agree` is a `∀`, not an equation. Take the equation at one attribute
  first, `(htu a haX).symm`.
- `ha.1` on `ha : a ∈ X ∩ Y` fails with "Invalid projection". Use R7 first.
- `grind` and `try?` are banned here, because Part 1 is there to practise building a membership by hand, and
  `grind [natJoin, Agree]` closes `join_keeps_rows` at once. It would not carry you further:
  `grind [natJoin, SatFD, Agree]` fails on `heath`, and so does `aesop (add norm unfold [natJoin, SatFD, Agree])`.
- `join_keeps_rows R X Y t ht` fails with "Application type mismatch": a proof of `S ⊆ T` takes the membership proof
  only, `join_keeps_rows R X Y ht` (R13).
- **Not every table with a repeated value in column 1 is a counterexample.** `{![0, 0, 0], ![0, 0, 1]}` comes back
  unchanged. It breaks {1} → {1, 2}, but it satisfies {1} → {0, 1}, and one of the two is enough.
- `simp` alone leaves a goal such as `Agree {0, 1} t₀ u₀` untouched, and `decide` stops with "failed to synthesize
  Decidable". Use `simp [Agree]` (R16).
- State step 2 of `fd_needed` as a fact about one row. `simp [natJoin, Agree] at h1` leaves an equation between a
  set-builder and your table, and no row to compare.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| open the goal `R ⊆ T` | `intro t ht` | R1 |
| use `h : S ⊆ T` on `hx : x ∈ S` | `h hx` | R13 |
| equal sets → "iff" about one member | `ext t` | R4 |
| `A ↔ B` → two goals | `constructor` | R5 |
| take `t ∈ natJoin R X Y` apart | `rintro ⟨⟨u, hu, htu⟩, w, hw, htw⟩` | R6 |
| open the goal `Agree X t u` | `intro a ha` | R3 |
| `a ∈ X ∩ Y` → both memberships | `Finset.mem_inter.mp ha` | R7 |
| use `h : Agree X t u` at `a` | `h a haX` | R8 |
| use `hfd : SatFD R X Y` on two rows | `hfd u hu w hw huw` | R8 |
| `a = b`, `a = c` → `b = c` | `e₁.symm.trans e₂` | R9 |
| equal rows → equal values | `funext a` | R10 |
| `a ∈ X ∪ Y` when they cover everything | `rw [hXY]; exact Finset.mem_univ a` | R11 |
| `a ∈ X ∪ Y` → two cases | `rcases Finset.mem_union.mp ha with ha \| ha` | R12 |
| prove membership in the join | `refine ⟨⟨u, ?_, ?_⟩, w, ?_, ?_⟩` | R2 |
| prove `¬ ∀ R, …` | `intro h`, then `have h1 := h R₀` | R14, R15 |
| a true fact about literals | `simp`, `simp [Agree]` | R16 |
| a false hypothesis about literals | `simp at h` | R17 |
| see the state | infoview | |
