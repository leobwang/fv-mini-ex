# H146 · BCNF-style decomposition trees are lossless: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `intro`, `exact`, `have`, `rw`, `∃`, `∧`, `∨`. The definitions `Agree` and
`SatFD` are those of [E146](../../../easy/E146_trivial_fd_holds/problem.lean); they are repeated here. If you have done
[M247](../../../medium/15_databases/M247_heath_lossless_decomposition/problem.lean), you know the argument for one split
of all the columns; here a split starts from any column set, and splits are nested.
**New here:** an intersection `⋂` over a list; set difference on finite sets of attributes; a recursive predicate over a
tree; and an induction on a tree in which a second argument changes from call to call.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `G : Prop` is any goal. `P (…)` is "the rest of your goal": the step changes only the part inside.
- Placeholders are written as Lean binders. `{α : Type}` is any type. `[DecidableEq α]` (equality on `α` can be
  computed) is what `∪` and `\` on `Finset α` need. `[Fintype α]` (`α` has finitely many elements) is what
  `Finset.univ` needs. The exercise assumes them for its attributes `A`, so you never have to prove them.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The entries use toy definitions from the top of the guide:

| Toy | It is | In the exercise |
|---|---|---|
| `Below S f c` | `∀ x ∈ S, f x ≤ c`: `c` is an upper bound for `f` on `S` | `Agree X t u`, a `∀ a ∈ X` behind a name |
| `above S` | `{n \| ∃ a ∈ S, a ≤ n}`: the integers at or above a member of `S` | `cyl S R`, a set-builder with an `∃` behind a name |
| `Cut` | a plan for cutting a rod: `stop`, or `cut k l r` | `Decomp A`, with `leaf` and `split L M l r` |
| `pieces c n` | the lengths you get from a rod of length `n`, as a list | `leaves d S`, the final column sets |
| `Fits c n` | every cut fits in the piece it is made in | `Valid R d S` |

## Reading the goals

| You see | It means |
|---|---|
| `t : A → V` | a row; `t a` is its value in column `a` |
| `R : Set (A → V)` | a table: a set of rows, finite or not |
| `Agree X t u` | `∀ a ∈ X, t a = u a`: the two rows are equal in every column of `X` |
| `SatFD R L M` | the dependency L → M holds in `R`: rows of `R` that agree on `L` agree on `M` |
| `cyl S R` | the rows `t` with `∃ u ∈ R, Agree S t u`: `R` cut down to the columns `S` |
| `L ∪ M`, `M \ L` | the attributes in `L` or in `M`; those in `M` but not in `L` |
| `S \ (M \ L)` | the columns of `S` that are in `L` or not in `M` |
| `Finset.univ` | the set of all attributes |
| `l₁ ++ l₂` | the list `l₁` followed by the list `l₂` |
| `⋂ S' ∈ l, cyl S' R` | the rows that are in `cyl S' R` for every `S'` in the list `l` |
| `⋂ S' ∈ l, cyl S' R = T` | `(⋂ S' ∈ l, cyl S' R) = T`: the infoview drops these parentheses |
| `Decomp.split L M l r` | the tree that splits with L → M, then uses `l` and `r` on the two parts |
| `Valid R d S` | the tree `d` may be applied to the columns `S`: each dependency holds in `R` and has its columns |

What the theorem says about databases: a designer who normalizes a schema (the list of a table's columns) picks a
dependency L → M, splits the table with it, and repeats on both parts. The usual aim is Boyce–Codd normal form (BCNF):
in each final table, the left side of every dependency that is not trivial determines all the columns. The theorem says
that joining the final tables gives back the original one, so no information is lost. It holds for any valid tree `d`: it
does not ask that the final tables are in BCNF, and does not prove it.

Why a join is an intersection: a table with the columns `S` is stored here as all full-width rows that match it on `S`.
A row `t` is in the join of two such tables if its `S₁`-part is in the first and its `S₂`-part is in the second. That is
`t ∈ cyl S₁ R ∩ cyl S₂ R`.

---

## Part 1 · `cyl_antitone` (milestone 1)

Statement: if `S ⊆ S'`, then `cyl S' R ⊆ cyl S R`. Matching a row of `R` on more columns is a stronger condition.

**R1 · `rintro n ⟨a, ha, h⟩`** changes the **goal and the context**. A goal `S ⊆ T` is `∀ n, n ∈ S → n ∈ T`, so you can
name a member of the left side. The pattern takes its membership `∃ a ∈ S, …` apart: the witness, its membership, the
property. Placeholders: `(S T : Set ℤ)`.

| Before | After |
|---|---|
| `⊢ above S ⊆ T` | `n a : ℤ, ha : a ∈ S, h : a ≤ n ⊢ n ∈ T` |

**R2 · `refine ⟨a, ha, ?_⟩`** changes the **goal**: you give the witness and its membership, and the property is left.
Placeholders: `(S : Set ℤ) (n a : ℤ)`.

| Before | After |
|---|---|
| `ha : a ∈ S ⊢ n ∈ above S` | `⊢ a ≤ n` |

**R3 · `intro x hx`** on a defined predicate changes the **goal and the context**. The goal does not start with `∀`, but
`intro` unfolds the name to find one. It takes two names: the element, then its membership. Placeholders:
`{α : Type} (S : Finset α) (f : α → ℤ) (c : ℤ)`.

| Before | After |
|---|---|
| `⊢ Below S f c` | `x : α, hx : x ∈ S ⊢ f x ≤ c` |

**R4 · `have e := h x (hST hx)`** changes the **context**: it adds the fact that `h` states for `x`. A proof of
`∀ x ∈ T, …`, also behind a name, is a function of the element and its membership in `T`. A proof of `S ⊆ T` is a
function from `x ∈ S` to `x ∈ T`, with the element implicit. `SatFD R L M` takes more arguments in the same way: a row and
its membership in `R`, a second row and its membership, and a proof that the two agree on `L`. Placeholders:
`{α : Type} (S T : Finset α) (f : α → ℤ) (c : ℤ) (x : α)`.

| Before | After |
|---|---|
| `h : Below T f c, hST : S ⊆ T, hx : x ∈ S ⊢ G` | `e : f x ≤ c ⊢ G` |

---

## Part 2 · `split_lossless` (milestone 2)

Statement: if `L ∪ M ⊆ S` and `R` satisfies L → M, then `cyl (L ∪ M) R ∩ cyl (S \ (M \ L)) R = cyl S R`. One split of a
table with the columns `S`, joined back, gives that table. The inclusion from left to right uses the dependency; the
other one is milestone 1, twice.

### Equality of sets, and `∩`

**R5 · `ext x`** changes the **goal and the context**. The lemma is `Set.ext : (∀ x, x ∈ S ↔ x ∈ T) → S = T`: two sets
are equal when they have the same members. Placeholders: `{α : Type} (S T : Set α)`.

| Before | After |
|---|---|
| `⊢ S = T` | `x : α ⊢ x ∈ S ↔ x ∈ T` |

**R6 · `constructor`** on `↔` changes the **goal list**: one goal per direction. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R7 · `rintro ⟨⟨a, ha, h₁⟩, b, hb, h₂⟩`** changes the **goal and the context**: a member of `∩` is a pair, and each half
is taken apart as in R1. The last component needs no brackets of its own. To prove a membership in `∩`, give a pair
`⟨_, _⟩`. Placeholders: `(S T : Set ℤ) (n : ℤ)`.

| Before | After |
|---|---|
| `⊢ n ∈ above S ∩ above T → G` | `a : ℤ, ha : a ∈ S, h₁ : a ≤ n, b : ℤ, hb : b ∈ T, h₂ : b ≤ n ⊢ G` |

### Finite sets: `∪` and `\`

**R8 · `Finset.mem_union_left T hx`, `Finset.mem_union_right S hy`** change the **context**: they put a member of one set
into the union. `left` is for a member of the left set. The explicit argument is the *other* set. Placeholders:
`{α : Type} [DecidableEq α] (S T : Finset α) (x y : α)`.

| Before | After |
|---|---|
| `hx : x ∈ S, hy : y ∈ T ⊢ G` | `hx' : x ∈ S ∪ T, hy' : y ∈ S ∪ T ⊢ G` |

**R9 · `refine Finset.mem_sdiff.mpr ⟨hx, ?_⟩`, then `intro h`** changes the **goal**, then the **goal and the context**.
The lemma is `Finset.mem_sdiff : x ∈ S \ T ↔ x ∈ S ∧ x ∉ T`, and `.mpr` uses it from right to left. `x ∉ T` means
`x ∈ T → False`, so `intro` works on it. If you already have a proof `h : x ∉ T`, write it in place of the `?_`.
Placeholders: `{α : Type} [DecidableEq α] (S T : Finset α) (x : α)`.

| Before | After `refine` | After `intro h` |
|---|---|---|
| `hx : x ∈ S ⊢ x ∈ S \ T` | `⊢ x ∉ T` | `h : x ∈ T ⊢ False` |

**R10 · `have hx' := Finset.mem_sdiff.mp hx`** changes the **context**: the same lemma, from left to right. Then
`hx'.1 : x ∈ S`, and `hx'.2 : x ∉ T` turns a proof of `x ∈ T` into `False`. Placeholders: as in R9.

| Before | After |
|---|---|
| `hx : x ∈ S \ T ⊢ G` | `hx' : x ∈ S ∧ x ∉ T ⊢ G` |

### Joining equations, and a case split

**R11 · `have e := e₁.symm.trans e₂`** changes the **context**: two equations with a common value give a third.
`e₁.symm` turns `a = b` into `b = a`. `e.trans e'` turns `a = b` and `b = c` into `a = c`: the right side of the first
must be the left side of the second, so decide which equation, if any, to turn around. Placeholders:
`{β : Type} (a b c : β)`.

| Before | After |
|---|---|
| `e₁ : a = b, e₂ : a = c ⊢ G` | `e : b = c ⊢ G` |

**R12 · `by_cases h : x ∈ T`** changes the **goal list and the context**: one goal in which it holds, one in which it does
not. The proposition is your choice. Placeholders: `{α : Type} (T : Finset α) (x : α)`.

| Before | After |
|---|---|
| `⊢ G` | `h : x ∈ T ⊢ G`, `h : x ∉ T ⊢ G` |

**R13 · `exact Finset.sdiff_subset`** **closes** the goal that a difference is a part of its first set. Both sets are
implicit. Placeholders: `{α : Type} [DecidableEq α] (S T : Finset α)`.

| Closes |
|---|
| `⊢ S \ T ⊆ S` |

**W1: bounds on `T` and on the rest of `S` give a bound on `S`** (guide W1). R3 names `x`, R12 asks whether it is in `T`,
R4 uses the bound that is known in each case, and in the second case R9 proves the membership in `S \ T`:

| Start | After R3 | After R12 |
|---|---|---|
| `hT : Below T f c, hr : Below (S \ T) f d ⊢ Below S f d` | `x : α, hx : x ∈ S ⊢ f x ≤ d` | `h : x ∈ T ⊢ f x ≤ d`, `h : x ∉ T ⊢ f x ≤ d` |

---

## Part 3 · `inter_append` (milestone 3)

Statement: `(⋂ S' ∈ l₁ ++ l₂, cyl S' R) = (⋂ S' ∈ l₁, cyl S' R) ∩ (⋂ S' ∈ l₂, cyl S' R)`. It is logic about lists. The
table `R` plays no part in it.

**R14 · `simp only [Set.mem_inter_iff, Set.mem_iInter₂, List.mem_append]`** changes the **goal**: memberships become `∧`,
`∀` and `∨`. The table shows one lemma at a time; in the proof, give all three to one `simp only`. Placeholders:
`{α ι : Type} (S T : Set α) (l l₁ l₂ : List ι) (f : ι → Set α) (x : α) (a : ι)`.

| Lemma | Before | After |
|---|---|---|
| `Set.mem_inter_iff` | `⊢ P (x ∈ S ∩ T)` | `⊢ P (x ∈ S ∧ x ∈ T)` |
| `Set.mem_iInter₂` | `⊢ P (x ∈ ⋂ a ∈ l, f a)` | `⊢ P (∀ i ∈ l, x ∈ f i)` |
| `List.mem_append` | `⊢ P (a ∈ l₁ ++ l₂)` | `⊢ P (a ∈ l₁ ∨ a ∈ l₂)` |

**R15 · `have e := h a (Or.inl ha)`** changes the **context**. `h` wants a proof of `a ∈ l₁ ∨ a ∈ l₂`. `Or.inl` makes one
from a proof of the left side, `Or.inr` from a proof of the right side. Placeholders:
`{ι : Type} (l₁ l₂ : List ι) (Q : ι → Prop) (a : ι)`.

| Before | After |
|---|---|
| `h : ∀ (a : ι), a ∈ l₁ ∨ a ∈ l₂ → Q a, ha : a ∈ l₁ ⊢ G` | `e : Q a ⊢ G` |

**R16 · `rintro a (ha | ha)`** changes the **goal list and the context**: `(… | …)` splits an `∨` as it is introduced. You
can put more patterns in one `rintro`, for example `⟨h₁, h₂⟩` for an `∧` in front. Placeholders: as in R15.

| Before | After |
|---|---|
| `⊢ ∀ (a : ι), a ∈ l₁ ∨ a ∈ l₂ → Q a` | `a : ι, ha : a ∈ l₁ ⊢ Q a`, `a : ι, ha : a ∈ l₂ ⊢ Q a` |

**W2: a longer list gives a smaller intersection** (guide W2). `intro x`, R14 with
`List.mem_cons : a ∈ b :: l ↔ a = b ∨ a ∈ l`, then R15 with `Or.inr`:

| After `simp only` | After `intro h a ha` |
|---|---|
| `⊢ (∀ (i : ι), i = b ∨ i ∈ l → x ∈ f i) → ∀ i ∈ l, x ∈ f i` | `ha : a ∈ l ⊢ x ∈ f a` |

---

## Part 4 · `cyl_univ` (milestone 4)

Statement: `cyl Finset.univ R = R`. A row that matches a row of `R` on every column is that row.

**R17 · `funext x`** changes the **goal and the context**: two functions are equal when they are equal at every argument.
Rows are functions, so this proves that two rows are equal. Placeholders: `{α β : Type} (f g : α → β)`.

| Before | After |
|---|---|
| `⊢ f = g` | `x : α ⊢ f x = g x` |

**R18 · `exact Finset.mem_univ x`** **closes** the goal that `x` is in the set of all elements. As a term,
`Finset.mem_univ a` is the membership proof that an `Agree Finset.univ t u` asks for (R4). Placeholders:
`{α : Type} [Fintype α] (x : α)`.

| Closes |
|---|
| `⊢ x ∈ Finset.univ` |

---

## Part 5 · `tree_lossless`

Statement: if `Valid R d S`, then `(⋂ S' ∈ leaves d S, cyl S' R) = cyl S R`. The join of the final tables is the table you
started from, whatever the tree `d` and the columns `S` are.

**R19 · `induction c generalizing n with`** changes the **goal list and the context**: one goal per constructor, with one
induction hypothesis per subtree. `generalizing n` makes each hypothesis a statement about *all* `n`. You need it when the
subtrees are used with another `n` than the whole tree. Write each case's proof after its `=>`. (The guide writes `=> ?_` to
postpone the proofs and show both goals.) Placeholders: `(Q : Cut → ℕ → Prop) (c : Cut) (n : ℕ)`.

| Before | After: `stop` | After: `cut k l r ihl ihr` |
|---|---|---|
| `⊢ Q c n` | `⊢ Q Cut.stop n` | `ihl : ∀ (n : ℕ), Q l n, ihr : ∀ (n : ℕ), Q r n ⊢ Q (Cut.cut k l r) n` |

**R20 · `simp [pieces]`** **closes** the goal: the list computes to `[n]`, and an intersection over a one-element list is
that one set. Placeholders: `{α : Type} (f : ℕ → Set α) (n : ℕ)`.

| Closes |
|---|
| `⊢ ⋂ a ∈ pieces Cut.stop n, f a = f n` |

**R21 · `obtain ⟨hk, hl, hr⟩ := h`** changes the **context**: a recursive predicate, at a constructor, is replaced by the
parts of its `∧`. You need no `unfold` first. Placeholders: `(k n : ℕ) (l r : Cut)`.

| Before | After |
|---|---|
| `h : Fits (Cut.cut k l r) n ⊢ G` | `hk : k ≤ n, hl : Fits l k, hr : Fits r (n - k) ⊢ G` |

**R22 · `rw [pieces]`** changes the **goal**: a recursive function, at a constructor, is replaced by the matching right
side of its definition. Placeholders: `(k n : ℕ) (l r : Cut) (P : List ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (pieces (Cut.cut k l r) n)` | `⊢ P (pieces l k ++ pieces r (n - k))` |

**R23 · `rw [ih _ h]`** changes the **goal**: it rewrites with an equation that holds under a premise. `h` proves the
premise, and Lean reads the value of `_` from the type of `h`. Placeholders:
`(c : Cut) (k : ℕ) (F E : ℕ → ℕ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `ih : ∀ (n : ℕ), Fits c n → F n = E n, h : Fits c k ⊢ P (F k)` | `⊢ P (E k)` |

**W3: cutting a rod always leaves at least one piece** (guide W3). R19, R20 for `stop`, R22 for `cut`. The left part has
length `k`, so the proof uses `ihl k`. Without `generalizing n`, there would be no such fact:

| After R22 | After `have h := ihl k` |
|---|---|
| `ihl : ∀ (n : ℕ), pieces l n ≠ [] ⊢ pieces l k ++ pieces r (n - k) ≠ []` | `h : pieces l k ≠ [] ⊢ pieces l k ++ pieces r (n - k) ≠ []` |

---

## Part 6 · `tree_lossless_univ`

Statement: if you start from all the columns, the join of the final tables is `R` itself. It needs no new entry: `rw` with
the previous theorem, with its arguments written out (`tree_lossless R d Finset.univ hd`), then milestone 4.

---

## Traps

- **Without `generalizing S` the induction is stuck.** The hypothesis is then `ihl : Valid R l S → …`, about the columns of
  the whole table, and `ihl hl` fails with "Application type mismatch": `hl` is `Valid R l (L ∪ M)`.
- **The witness is `w`, not `u`.** `u` matches `t` on `L ∪ M` only. With `u`, the last step `htu a ha` fails: `ha` is
  `a ∈ S`, "but is expected to have type `a ∈ L ∪ M`".
- **You cannot apply `hfd` to `t`.** It asks for `t ∈ R`, and a row of the join is not known to be in `R`. Apply it to the
  two rows that are. It also wants `Agree L u w`, not `Agree (L ∪ M) t u`.
- **`Valid` has two conditions, and you need both.** Without `L ∪ M ⊆ S` the theorem is false. Take one row, `S = {0}`, and
  a split with `L = M = {1}`: the dependency holds, but the final tables have the columns `{1}` and `{0}`, so their join
  also fixes column 1, and `cyl {0} R` does not. In the proof, `hS` gives `ha₂` and the second direction of milestone 2.
- `S \ (M \ L)` still contains `L`. The second table keeps `L`, as the key that joins it to the first. It loses only the
  columns of `M` outside `L`.
- `h.1` on `h : a ∈ S \ T` fails with "Invalid projection". Use R10 first.
- `rw [List.mem_append]` after `rw [Set.mem_iInter₂]` fails with "Did not find an occurrence of the pattern", although you
  can see `i ∈ l₁ ++ l₂`: it is under a `∀`, and `rw` does not rewrite there. `simp only` does (R14).
- `rw [ihl _ hl]` directly after `rw [leaves]` fails in the same way: the goal has one `⋂` over `… ++ …`, not two. Use
  milestone 3 in between.
- `rfl` does not close the leaf case. An intersection over a one-element list equals that set, but not by computation
  alone. Use R20.
- `grind` is banned because it does the thinking of milestone 2 for you: after `ext t` and `simp [cyl]`,
  `grind [SatFD, Agree]` closes it. On its own it does not prove `tree_lossless`, which needs the induction.
- `aesop` is allowed, but it helps only with the milestones around the main idea: plain `aesop` closes milestone 3, and
  `aesop (add norm [Agree, cyl])` closes milestone 1. If you use it there, you skip R14–R16 and R1–R4, and you need R1–R4
  again in milestone 2. `aesop` proves neither milestone 2 nor `tree_lossless`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `cyl S' R ⊆ cyl S R` | `rintro t ⟨u, hu, htu⟩` | R1 |
| prove `t ∈ cyl S R` with the row `u` | `refine ⟨u, hu, ?_⟩` | R2 |
| open the goal `Agree X t u` | `intro a ha` | R3 |
| use `h : Agree X t u` at `a` | `h a haX` | R4 |
| use `hfd : SatFD R L M` on two rows | `hfd u hu w hw hL` | R4 |
| equal sets → two directions | `ext t`, then `constructor` | R5, R6 |
| take a membership in `cyl _ R ∩ cyl _ R` apart | `rintro ⟨⟨u, hu, htu⟩, w, hw, htw⟩` | R7 |
| `a ∈ L` or `a ∈ M` → `a ∈ L ∪ M` | `Finset.mem_union_left M ha`, `Finset.mem_union_right L ha` | R8 |
| prove `a ∈ S \ T` | `Finset.mem_sdiff.mpr ⟨haS, haT⟩` | R9 |
| use `h : a ∈ S \ T` | `(Finset.mem_sdiff.mp h).1`, `.2` | R10 |
| `a = b`, `a = c` → `b = c` | `e₁.symm.trans e₂` | R11 |
| is `a` in `T` or not? | `by_cases h : a ∈ T` | R12 |
| `S \ T ⊆ S` | `Finset.sdiff_subset` | R13 |
| membership in `∩`, `⋂`, `++` → logic | `simp only [Set.mem_inter_iff, Set.mem_iInter₂, List.mem_append]` | R14 |
| prove an `∨` | `Or.inl h`, `Or.inr h` | R15 |
| introduce and split an `∨` | `rintro a (h \| h)` | R16 |
| equal rows → equal values | `funext a` | R17 |
| `a ∈ Finset.univ` | `Finset.mem_univ a` | R18 |
| induct on a tree whose second argument changes | `induction d generalizing S with` | R19 |
| `⋂` over the list of a leaf | `simp [leaves]` | R20 |
| take `hd : Valid R (.split L M l r) S` apart | `obtain ⟨hS, hfd, hl, hr⟩ := hd` | R21 |
| compute `leaves` at a split | `rw [leaves]` | R22 |
| rewrite with a conditional hypothesis | `rw [ihl _ hl]` | R23 |
| see the state | infoview | |
