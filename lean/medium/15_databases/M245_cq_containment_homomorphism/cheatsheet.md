# M245 · Conjunctive-query containment via homomorphisms (Chandra–Merlin): cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `structure`, `∃`, `∧`, `intro`, `rw`, `rfl`.
**New here:** *conjunctive queries* (joins of copies of a table, with some columns kept), *containment* of one
query in another on all databases, Mathlib's `Set` with set-builder notation, hypotheses that hold for every
type, and `decide` as a search through finitely many functions.

## How to read an entry

Each entry is one tactic or one way to use a hypothesis. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The entries use three toy definitions from the top of the guide. Each plays the part of a definition in the
exercise:

| Toy object | It is | Plays the part of |
|---|---|---|
| `Hits f S` | the set `{y \| ∃ x, x ∈ S ∧ y = f x}` of the values of `f` on `S` | `ans Q D`: an `∃` and an `∧` behind `∈` |
| `Inside F G` | `∀ (α : Type) (S : Set α), F α S ⊆ G α S` | `Contained Q₁ Q₂`: a `∀` over all types behind a name |
| `Swaps f` | `∀ i, f i ≠ i ∧ f (f i) = i`, for `f : Fin n → Fin n` | `IsHom Q₂ Q₁ θ`: a property Lean can compute |

## Reading the goals

| You see | It means |
|---|---|
| `Fin k` | the numbers `0, …, k - 1`. Here they are the variables of a query |
| `Fin 2 → V` | a row with two columns: column number ↦ value |
| `CQ k` | a conjunctive query with `k` variables. `Q.body` is its list of atoms, `Q.head` its pair of head variables |
| `a ∈ Q.body` | `a` is an atom of `Q`; `a.1` and `a.2` are its two variables |
| `D : Set (V × V)` | the stored table `E`: a set of pairs of values |
| `ν : Fin k → V` | a valuation: variable ↦ value |
| `θ : Fin k₂ → Fin k₁` | a map from the variables of `Q₂` to the variables of `Q₁` |
| `ans Q D` | the set of answers of `Q` on the table `D` |
| `{t \| p t}` | the set of all `t` for which `p t` holds |
| `{a \| a ∈ Q₁.body}` | the atoms of `Q₁` as a set instead of a list |
| `S ⊆ T` | every member of `S` is a member of `T`: `∀ x, x ∈ S → x ∈ T` |
| `ν ∘ u` | the function `fun i => ν (u i)`; `ν ∘ θ ∘ u` is `ν ∘ (θ ∘ u)` |
| `id` | the function that returns its argument: `id x` is `x` |
| `∃ θ, IsHom Q₂ Q₁ θ` | there is a homomorphism from `Q₂` to `Q₁` |
| `![a, b, c]` | the function on `Fin 3` with `0 ↦ a`, `1 ↦ b`, `2 ↦ c` |

---

## Part 1 · `contained_iff_hom`

Statement: `Q₁` is contained in `Q₂` on every database exactly when some map from the variables of `Q₂` to the
variables of `Q₁` sends every atom of `Q₂` to an atom of `Q₁` and the head of `Q₂` to the head of `Q₁`.

Textbooks state this theorem for finite databases, while `Contained` also ranges over infinite tables. The theorem
is the same either way: the proof uses containment on one database only, the *canonical database* of `Q₁` (its
values are the variables of `Q₁`, its rows are the atoms of `Q₁`), and that one is finite.

### Statements with a `∀` or an `↔`

**R1 · `constructor`** changes the **goal list**: `A ↔ B` becomes the two implications, and `A ∧ B` becomes `A`
and `B`. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R2 · `intro α S x hx`** changes the **goal and the context**: each `∀` and each `→` in front of the goal becomes
a name in the context. `intro` unfolds the definition `Inside` by itself. Then `S ⊆ T` is `∀ x, x ∈ S → x ∈ T`,
and `∀ y ∈ l, p y` is `∀ y, y ∈ l → p y`, so each of them takes two names. Placeholders:
`(F G : (α : Type) → Set α → Set α)`; `{α : Type} (l : List α) (p : α → Prop)`.

| Before | After |
|---|---|
| `⊢ Inside F G` | `α : Type, S : Set α, x : α, hx : x ∈ F α S ⊢ x ∈ G α S` |
| `⊢ ∀ y ∈ l, p y` | `y : α, hy : y ∈ l ⊢ p y` |

**R3 · `have h2 := h ℕ _ hx`** changes the **context**. `h : Inside F G` holds for every type and every set, so you
may choose both. Its arguments come in the order of the definition: the type, the set, and then, because
`S ⊆ T` is a function from membership in `S` to membership in `T`, the proof `hx`. The `_` asks Lean to
read the set off `hx`. The choice of the type and the set is where the idea of a proof goes (W1).
Placeholders: `(F G : (α : Type) → Set α → Set α)`, `(Q : Prop)`.

| Before | After |
|---|---|
| `h : Inside F G, hx : 1 ∈ F ℕ {n \| n < 3} ⊢ Q` | `h2 : 1 ∈ G ℕ {n \| n < 3} ⊢ Q` |

### Members of a set `{y | ∃ x, … ∧ …}`

**R4 · `refine ⟨x, ?_, ?_⟩`** changes the **goal list**. Membership in `{y | ∃ x, A ∧ B}` is an `∃`, so give the
witness first and leave a `?_` for each part. This works although the goal shows only the name `Hits`. If you
have all the parts, write `exact ⟨x, hx, hy⟩`. A `∀ y ∈ l, …` part can be given as a function
`fun y hy => …`. Placeholders: `{α β : Type} (f : α → β) (S : Set α) (x : α) (y : β)`.

| Before | After |
|---|---|
| `⊢ y ∈ Hits f S` | `⊢ x ∈ S`, `⊢ y = f x` |

**R5 · `obtain ⟨x, hx, hy⟩ := h`** changes the **context**: the same brackets open a hypothesis. With `rfl` in
place of `hy : y = f x`, Lean replaces `y` by `f x` everywhere instead of adding an equation; this needs a
variable alone on one side. `rintro` is `intro` that accepts these patterns. Placeholders:
`{α β : Type} (f : α → β) (S : Set α) (y : β) (P : β → Prop)`.

| Before | After |
|---|---|
| `h : y ∈ Hits f S ⊢ P y` | `x : α, hx : x ∈ S, hy : y = f x ⊢ P y` by `obtain ⟨x, hx, hy⟩ := h` |
| `⊢ ∀ y ∈ Hits f S, P y` | `x : α, hx : x ∈ S ⊢ P (f x)` by `rintro y ⟨x, hx, rfl⟩` |

**R6 · `show G'`** changes the **goal** to `G'`, which must be equal to it by computing. The three rows are the
computations you need. `exact k` compares in the same way, so with a proof `k` of the "After" goal you can skip
`show`. Placeholders: `{α β γ : Type} (p : α → Prop) (f : α → β) (g : β → γ)`; `S` is a set of the right type.

| Before | After |
|---|---|
| `⊢ a ∈ {x \| p x}` | `⊢ p a` |
| `⊢ (g ∘ f) x ∈ S` | `⊢ g (f x) ∈ S` |
| `⊢ id x ∈ S` | `⊢ x ∈ S` |

**R7 · `rw [← h]`, then `rfl`** changes the **goal**, then **closes** it. With `h : f ∘ g = u`, `rw [← h]`
replaces `u` by `f ∘ g`. The two sides are then two groupings of the same composition, and that is true by
computing. `h.symm` is the equation `h` turned around. Placeholders:
`{α β γ δ : Type} (g : α → β) (f : β → γ) (e : γ → δ) (u : α → γ)`.

| Before | After |
|---|---|
| `⊢ e ∘ u = (e ∘ f) ∘ g` | `⊢ e ∘ f ∘ g = (e ∘ f) ∘ g` by `rw [← h]`; `rfl` closes it |
| `⊢ u = id ∘ u` | closed by `rfl` |
| `h : a = b ⊢ b = a` | closed by `exact h.symm` |

### Worked combinations (W1–W2, on objects that are not the exercise's)

**W1: choose the set.** `l : List ℕ`. A number `x` that lies in *every* set containing the entries of `l` must be an
entry of `l`:

```lean-goal
⊢ (∀ (S : Set ℕ), (∀ y ∈ l, y ∈ S) → x ∈ S) ↔ x ∈ l
```

After `constructor` (R1) and `intro h`, the hypothesis can be used at any set. A large set tells you little. The
smallest set allowed, `{y | y ∈ l}`, gives the goal at once (R3, R6). The other direction is `intro` and one
application (R2).

**W2: open, then build.** `Hits g (Hits f S) ⊆ Hits (g ∘ f) S`. One `rintro` with nested patterns opens both
memberships and replaces both variables (R2, R5). The goal that is left asks for a witness (R4):

```lean-goal
⊢ g (f x) ∈ Hits (g ∘ f) S
```

---

## Part 2 · `two_ways_equiv_path`

Statement: the query that finds a two-step path twice and the query that finds it once are contained in each
other. In database terms, the two extra joins are redundant and an optimizer may drop them. Split the
`∧` with R1.

**R8 · `rw [L]`** with `L : ∀ n, A n ↔ B n` changes the **goal**: it replaces a statement by an equivalent one, also
under `¬` or inside a larger formula. Lean finds `n` by looking for `A` in the goal. Placeholders:
`(A B : ℕ → Prop) (L : ∀ n, A n ↔ B n)`.

| Before | After |
|---|---|
| `⊢ ¬A 3` | `⊢ ¬B 3` |

**R9 · `decide`** **closes** a statement that Lean can compute to `true`. For `∃ f : Fin m → Fin n, …` it tries the
$n^m$ functions, and `¬ ∃` means that all of them fail. It needs an instance `Decidable (…)` for the property
being tested; the guide supplies `decSwaps` for `Swaps`, and the exercise supplies `decIsHom` for `IsHom`.
The infoview does not show the type of `f`: below, it is `Fin 2 → Fin 2` in the first row and `Fin 3 → Fin 3` in
the second.

| Closes |
|---|
| `⊢ ∃ f, Swaps f` |
| `⊢ ¬∃ f, Swaps f` |

**R10 · `refine ⟨![1, 0, 3, 2], ?_⟩`** changes the **goal**: you give the function, and only its property is left.
The vector lists the values at `0, 1, 2, …`. Then `decide` (R9) checks this one function instead of
searching. Placeholders: none; here `f : Fin 4 → Fin 4`.

| Before | After |
|---|---|
| `⊢ ∃ f, Swaps f` | `⊢ Swaps ![1, 0, 3, 2]` |

---

## Part 3 · `path_not_in_edge`

Statement: the two-step query is not contained in the one-step query. A direct proof needs a database with a
two-step answer that is not a one-step answer. With the theorem you do not have to find one: no homomorphism
exists, and R8 and R9 show that by trying every map.

**W3: from a statement Lean cannot compute to one it can.** `Pairs : ℕ → Prop` is unknown, but
`L : ∀ n, Pairs n ↔ ∃ f : Fin n → Fin n, Swaps f` is given. For `Pairs 2 ∧ ¬Pairs 3`, split (R1), then `rw [L]`
(R8) and `decide` (R9) in each goal:

```lean-goal
⊢ Pairs 2 ∧ ¬Pairs 3
⊢ ∃ f, Swaps f
⊢ ¬∃ f, Swaps f
```

---

## Traps

- **The homomorphism runs backwards.** `Contained Q₁ Q₂` gives a map from the variables of `Q₂` to those of `Q₁`.
  A valuation of `Q₁` is then turned into one of `Q₂` by applying the homomorphism first.
- A database is a `Set`, and `Q₁.body` is a `List`. `h (Fin k₁) Q₁.body` fails with "Application type mismatch".
  Write the set-builder set.
- State `hc` with its database before you use `h`. In `h (Fin k₁) _ ⟨id, fun a ha => ha, rfl⟩` nothing tells Lean
  what `_` is, and it stops at "expected to have type `(id a.1, id a.2) ∈ ?m.4`" (the number may differ).
- `ans` stores the head equation as `t = ν ∘ Q.head`, and `IsHom` as `θ ∘ Q₂.head = Q₁.head`. When you go from
  one to the other you need `.symm` (R7).
- The pattern `rfl` works on `t = ν ∘ Q₁.head` because `t` is a variable. On `Q₁.head = θ ∘ Q₂.head` it fails with
  "Tactic `subst` failed": neither side is a variable.
- `rw [hh]` from left to right fails in the head goal with "Did not find an occurrence of the pattern
  `θ ∘ Q₂.head`": the goal contains `(ν ∘ θ) ∘ Q₂.head`, which groups the composition the other way. Use
  `rw [← hh]`.
- `decide` straight on `¬ Contained path edge` fails with "failed to synthesize `Decidable ¬Contained path edge`".
  Containment speaks about all types and all databases, so there is no finite search until you apply the theorem.
- `rw [contained_iff_hom]` rewrites only the first of two different containments. Split the `∧` first.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| split `↔` or `∧` | `constructor` | R1 |
| prove a `∀`, `⊆` or `∀ a ∈ l` | `intro V D t ht` | R2 |
| use a `∀` at a chosen type and set | `have h2 := h T A hx` | R3 |
| prove `y ∈ {y \| ∃ x, A ∧ B}` | `refine ⟨x, ?_, ?_⟩` or `exact ⟨x, hA, hB⟩` | R4 |
| open `h : y ∈ {y \| ∃ x, A ∧ B}` | `obtain ⟨x, hA, hB⟩ := h` | R5 |
| `intro` and open in one step | `rintro ⟨x, hA, rfl⟩` | R5 |
| `a ∈ {x \| p x}`, `(g ∘ f) x`, `id x` → computed form | `show …`, or just `exact …` | R6 |
| compare compositions | `rw [← h]`, then `rfl` | R7 |
| turn an equation around | `h.symm` | R7 |
| replace a statement by an equivalent one | `rw [L]` | R8 |
| search all functions between finite types | `decide` | R9 |
| give a function on `Fin n` by its values | `![a, b, c]` | R10 |
| see the state | infoview | |
