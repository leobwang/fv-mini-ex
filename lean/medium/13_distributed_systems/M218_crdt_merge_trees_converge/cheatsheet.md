# M218 · State-based CRDTs: any merge pattern converges: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). E137 (the G-counter) is the warm-up: its states
`Fin n → ℕ`, merged slot by slot with `max`, are one example of the type `α` here. **New here:** `⊔` in an
arbitrary order, induction on a tree with two subtrees, and `∀ x ∈ …` over a list built with `++`.

- **A replica** is one copy of the data. Replicas update their copies independently and send each other
  whole states. A state may travel through relays, which merge it with other states on the way.
- **`a ≤ b`** on states means "`b` has seen everything `a` has seen". The **merge** `a ⊔ b` is the least
  state above both.
- **A merge tree** `t : MTree α` records how one replica got its state. A `leaf x` is a state `x` that some
  replica produced, and the replica's own starting state is a leaf too: a replica merges what arrives into
  what it already holds. A `node l r` merges the results of `l` and `r`.
- **Strong convergence** means that replicas into which the same set of states went are in the same state,
  with no further communication. So the network may reorder, regroup and duplicate messages. It is a safety
  property, and it is what `converge` proves.
- **Strong eventual consistency** asks for more: strong convergence, and also that every update eventually
  reaches every replica. That second part is a liveness property and is not proved here.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`, `simp only`, `apply` or `exact`. It says what changes
(**goal**, **context**, or **goal list**), lists the placeholders with their types, then shows the proof
state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℕ → Prop`). The step changes only the part inside `P (…)`, wherever
  it sits in a larger goal. `Q`, `A`, `B`, `C : α → Prop` are any statements about an element.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket is a requirement on `α` (a
  *type class*): `[PartialOrder α]` says α has an order `≤`, `[SemilatticeSup α]` says that in addition every
  two elements have a least upper bound `⊔`. `ℕ`, `ℤ` and `Fin n → ℕ` meet both.
- The guide's toy tree is a `Crate`: `Crate.parcel w` (one parcel of weight `w`) or `Crate.pack a b` (two
  crates packed together). `parcel` plays the role of the exercise's `leaf` and `pack` that of `node`. Its
  functions are `total` (the weight) and `items` (the list of parcel weights).
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `MTree.leaf y` | a tree with one state, `y` |
| `l.node r` | `MTree.node l r`: the merge of the trees `l` and `r` |
| `t.eval` | the state after all the merges in `t` |
| `t.leaves` | the list of the states that went into `t` |
| `a ⊔ b` | the least upper bound of `a` and `b` |
| `[y]` | the list with the one element `y` |
| `l.leaves ++ r.leaves` | the first list followed by the second |
| `x ∈ t.leaves` | `x` occurs in the list, once or more |
| `∀ x ∈ xs, x ≤ c` | `∀ x, x ∈ xs → x ≤ c`: every element of `xs` is at most `c` |
| `inst✝ : SemilatticeSup α` | the assumption that `α` has `≤` and `⊔`; nothing to do with it |
| `case leaf`, `case node` | which constructor of the tree the goal is about |
| `case a` | one of the two goals that `apply le_antisymm` made; both have this label |

---

## Part 1 · `eval_le_iff` (the milestone)

Statement: `t.eval ≤ c ↔ ∀ x ∈ t.leaves, x ≤ c`. A state `c` is above the merged state exactly when it is
above every state that went in. The right side does not mention the shape of the tree, which is why this
fact is the key to Part 2.

### Induction on the tree

**R1 · `induction t with | … => … | … => …`** changes the **goal list**: one goal for each constructor of the
tree type. In the case with two subtrees, the context gains the statement for each subtree, the *induction
hypotheses*; you choose all the names. Write the proof of a case after its `=>`, on indented lines, or write
`=> ?_` to leave it as a goal for later. Placeholders: `(Q : Crate → Prop) (t : Crate)`.

| Before | After |
|---|---|
| `⊢ Q t` | `w : ℕ ⊢ Q (Crate.parcel w)`, `iha : Q a, ihb : Q b ⊢ Q (a.pack b)` |

**R2 · `simp only [f]`** for a recursive function `f` changes the **goal**: `f` applied to a constructor is
replaced by the matching line of the definition of `f`. Give several functions at once with
`simp only [f, g]`. Placeholders: `(a b : Crate) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (a.pack b).total` | `⊢ P (a.total + b.total)` |

### A list with one element

**R3 · `simp only [List.mem_singleton]`** changes the **goal**. The lemma is `x ∈ [a] ↔ x = a`. Placeholders:
`{α : Type} (a : α) (Q : α → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ x ∈ [a], Q x` | `⊢ ∀ (x : α), x = a → Q x` |

**R4 · `rw [forall_eq]`** changes the **goal**: a statement about every `x` equal to `a` is a statement about
`a`. The lemma is `(∀ x, x = a → Q x) ↔ Q a`. Placeholders: as in R3.

| Before | After |
|---|---|
| `⊢ ∀ (x : α), x = a → Q x` | `⊢ Q a` |

After every rewrite, `rw` tries `rfl`, and `rfl` proves `A ↔ A`. So when the two sides of your `↔` have become
the same, `rw` also closes the goal.

### The bound on a merge

**R5 · `rw [sup_le_iff]`** changes the **goal**. The lemma is `sup_le_iff : a ⊔ b ≤ c ↔ a ≤ c ∧ b ≤ c`: it says
that `⊔` is the *least* upper bound. Placeholders: `{α : Type} [SemilatticeSup α] (a b c : α)`.

| Before | After |
|---|---|
| `⊢ a ⊔ b ≤ c` | `⊢ a ≤ c ∧ b ≤ c` |

**R6 · `rw [e]`** with `e : A ↔ B` changes the **goal**: `rw` replaces a statement by an equivalent one in the
same way as it replaces a number by an equal one. `e` can be an induction hypothesis or a theorem you have
proved. Placeholders: `(A B : Prop) (P : Prop → Prop) (e : A ↔ B)`.

| Before | After |
|---|---|
| `⊢ P A` | `⊢ P B` |

### Two lists joined by `++`

**R7 · `simp only [List.mem_append]`** changes the **goal**. The lemma is `x ∈ l ++ r ↔ x ∈ l ∨ x ∈ r`.
Placeholders: `{α : Type} (l r : List α) (Q : α → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ x ∈ l ++ r, Q x` | `⊢ ∀ (x : α), x ∈ l ∨ x ∈ r → Q x` |

**R8 · `simp only [or_imp]`** changes the **goal**. The lemma is `(A ∨ B → C) ↔ (A → C) ∧ (B → C)`: something
that follows from "A or B" follows from each. Placeholders: `{α : Type} (A B C : α → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ (x : α), A x ∨ B x → C x` | `⊢ ∀ (x : α), (A x → C x) ∧ (B x → C x)` |

**R9 · `rw [forall_and]`** changes the **goal**: one `∀` over an `∧` becomes two `∀`. The lemma is
`(∀ x, A x ∧ B x) ↔ (∀ x, A x) ∧ ∀ x, B x`. Placeholders: `{α : Type} (A B : α → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ (x : α), A x ∧ B x` | `⊢ (∀ (x : α), A x) ∧ ∀ (x : α), B x` |

The three can go in one call, `simp only [List.mem_append, or_imp, forall_and]`.

**W1: the weight of a crate is the sum of the weights of its parcels.** Induction on a tree with an equation as
the statement. The goals of the `pack` case, after R1, R2 and `rw [List.sum_append]`:

```lean-goal
⊢ (a.pack b).items.sum = (a.pack b).total
⊢ (a.items ++ b.items).sum = a.total + b.total
⊢ a.items.sum + b.items.sum = a.total + b.total
```

`rw [iha, ihb]` makes the two sides the same and closes the goal.

**W2: a bound on every element of `l ++ [k]`.** The goals after R7, R8, R9 and R3; R4 closes the last one
(the rewrites rename the bound `w` to `x`, which changes nothing):

```lean-goal
⊢ (∀ w ∈ l ++ [k], w ≤ 5) ↔ (∀ w ∈ l, w ≤ 5) ∧ k ≤ 5
⊢ (∀ (w : ℕ), w ∈ l ∨ w ∈ [k] → w ≤ 5) ↔ (∀ w ∈ l, w ≤ 5) ∧ k ≤ 5
⊢ (∀ (w : ℕ), (w ∈ l → w ≤ 5) ∧ (w ∈ [k] → w ≤ 5)) ↔ (∀ w ∈ l, w ≤ 5) ∧ k ≤ 5
⊢ ((∀ x ∈ l, x ≤ 5) ∧ ∀ x ∈ [k], x ≤ 5) ↔ (∀ w ∈ l, w ≤ 5) ∧ k ≤ 5
⊢ ((∀ x ∈ l, x ≤ 5) ∧ ∀ (x : ℕ), x = k → x ≤ 5) ↔ (∀ x ∈ l, x ≤ 5) ∧ k ≤ 5
```

---

## Part 2 · `converge`

Statement: if `t₁` and `t₂` have the same states among their leaves, then `t₁.eval = t₂.eval`. The trees may
have different shapes and sizes. There is no induction here: Part 1 has already removed the shape. It is
used with `rw [eval_le_iff]` (R6), where Lean finds the tree and the bound in the goal.

**R10 · `apply le_antisymm`** changes the **goal list**: to prove an equation, prove `≤` in both directions.
The lemma is `a ≤ b → b ≤ a → a = b`. Placeholders: `{α : Type} [PartialOrder α] (a b : α)`.

| Before | After |
|---|---|
| `⊢ a = b` | `⊢ a ≤ b`, `⊢ b ≤ a` |

**R11 · `intro x hx`** changes the **goal and the context**: it fixes one element of the list. `∀ x ∈ l, Q x` is
short for `∀ x, x ∈ l → Q x`, so there are two things to name. Placeholders:
`{α : Type} (l : List α) (Q : α → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ x ∈ l, Q x` | `x : α, hx : x ∈ l ⊢ Q x` |

**R12 · `rw [e x] at hx`** changes the **context**: the statement `hx` is replaced by an equivalent one. With
`rw [← e x] at hx` the equivalence is used from right to left. Placeholders:
`{α : Type} (A B : α → Prop) (e : ∀ x, A x ↔ B x) (x : α)`.

| Step | Before | After |
|---|---|---|
| `rw [e x] at hx` | `hx : A x ⊢ G` | `hx : B x ⊢ G` |
| `rw [← e x] at hx` | `hx : B x ⊢ G` | `hx : A x ⊢ G` |

**R13 · `(e m).mp le_rfl`** proves `Q m`, so `exact (e m).mp le_rfl` **closes** that goal. Here `e` describes
all upper bounds `c` of `m`. Choose `c := m`: the left side `m ≤ m` holds by `le_rfl`, and `.mp` (`↔` from left
to right) gives the right side. Placeholders:
`{α : Type} [PartialOrder α] (m : α) (Q : α → Prop) (e : ∀ c, m ≤ c ↔ Q c)`.

| Before | After |
|---|---|
| `⊢ Q m` | no goals |

When `Q m` is itself a `∀ x ∈ l, …`, the proof can be applied further: `(e m).mp le_rfl x hx`.

**W3: two numbers with the same upper bounds are equal.** `hm` says that the upper bounds of `m` are the common
upper bounds of `a` and `b`, and `hk` says the same of `k`. The goals after R10 (first goal) and `rw [hm]` (R6):

```lean-goal
⊢ m = k
⊢ m ≤ k
⊢ a ≤ k ∧ b ≤ k
```

R13 on `hk` gives both bounds, `hbounds : b ≤ k ∧ a ≤ k`. The second goal, `k ≤ m`, is the mirror image.

**Remark.** If all replicas merged into an accumulator one message at a time (`List.foldl`), Mathlib's lemmas on
folds of `⊔` would give convergence almost at once. They do not apply directly to a tree of relays.

---

## Traps

- Induction on `t₁` in `converge` gets stuck. In the `node` case the hypothesis for `l` is
  `(∀ (x : α), x ∈ l.leaves ↔ x ∈ t₂.leaves) → l.eval = t₂.eval`, and its premise is false in general:
  only a part of the states in `t₂` went into `l`.
- `rw [List.mem_append]` on `∀ x ∈ l.leaves ++ r.leaves, x ≤ c` fails with "Did not find an occurrence of the
  pattern", although the infoview shows `∈` and `++`. The `x` is bound by the `∀`, and `rw` does not rewrite
  there. Use `simp only`. The same goes for `List.mem_singleton` and `or_imp`.
- `rw [sup_le_iff]` or `rw [ihl]` before `simp only [MTree.eval, MTree.leaves]` fails with the same message: the
  goal still says `(l.node r).eval`, with no `⊔` and no `l.eval` in it.
- Write `MTree.eval`, not `eval`: `simp only [eval]` gives "Unknown identifier `eval`".
- `simp only [MTree.eval]` on `t.eval` with `t` a variable gives "`simp` made no progress". The function can
  be computed only once the constructor is known, so do the induction first.
- In the second goal of `converge`, `rw [h x] at hx` fails with "Did not find an occurrence of the pattern
  `x ∈ t₁.leaves`": `hx` is about `t₂` there. Use `rw [← h x] at hx`.
- `rw [eval_le_iff]` on the goal `x ≤ t₂.eval` fails: the lemma is about `t.eval ≤ c`, with `eval` on the left.
  That goal needs R13.
- `(eval_le_iff t₂ t₂.eval).mp x hx` gives "Application type mismatch: The argument x has type α … but is
  expected to have type t₂.eval ≤ t₂.eval". The first argument of `.mp` is the left side of the `↔`: `le_rfl`.
- An extra `rfl` after the last `rw` or `simp only` of a case gives "No goals to be solved". Delete it.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about every tree | `induction t with \| leaf y => … \| node l r ihl ihr => …` | R1 |
| compute a recursive function on a constructor | `simp only [f, g]` | R2 |
| `∀ x ∈ [a], Q x` → `Q a` | `simp only [List.mem_singleton]`, then `rw [forall_eq]` | R3, R4 |
| `a ⊔ b ≤ c` → two bounds | `rw [sup_le_iff]` | R5 |
| replace a statement by an equivalent one | `rw [e]` / `rw [e x] at hx` / `rw [← e x] at hx` | R6, R12 |
| `∀ x ∈ l ++ r, Q x` → one `∀` per list | `simp only [List.mem_append, or_imp, forall_and]` | R7–R9 |
| `a = b` from two inequalities | `apply le_antisymm` | R10 |
| fix one element of `∀ x ∈ l, …` | `intro x hx` | R11 |
| `m` satisfies its own description by upper bounds | `(e m).mp le_rfl` | R13 |
| see the state | infoview | |
