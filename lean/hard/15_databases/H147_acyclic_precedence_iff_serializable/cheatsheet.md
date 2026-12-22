# H147 · Conflict-serializable iff the precedence graph is acyclic: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `induction`, `structure` and `∃`. E147 (a
serialization order rules out 2-cycles) uses the same schedule model and is the best preparation. Nothing is
imported from it. **New here:** chains of steps (`Relation.TransGen`), counting with finite sets (`Finset`),
and numbering the elements of a finite type (`Fintype.equivFin`).

**The model.**

- **A schedule** `s : List (Op T X)` lists reads and writes in the order they ran. `T` is the type of
  transactions and `X` the type of items.
- **A conflict** is a pair of operations of different transactions on the same item, at least one of them a
  write. Swapping two operations that conflict can change the result.
- **The precedence graph** has an edge `Ti → Tj` when some operation of `Ti` ran before a conflicting operation
  of `Tj`. Any equivalent serial schedule (whole transactions, one after another) must run `Ti` first.
- **Conflict-serializable** means that some numbering of the transactions, without repeats, increases along
  every edge. Running the transactions in that order is the equivalent serial schedule.
- **A cycle** is a chain of one or more edges from a transaction back to itself.

**Why the theorem is useful.** The definition asks for an order, and `n` transactions have `n!` of them. The
theorem replaces this search by a cycle check on a graph with `n` nodes.

**Where finiteness is needed.** `[Fintype T]` gives the count of ancestors and the numbering. The theorem is
false without it: if `T` is `ℝ`, the empty schedule has no edge and so no cycle, but no injective function
`ℝ → ℕ` exists.

**The plan of the proof.**

| Milestone | It says | Used by |
|---|---|---|
| `rank_mono_transGen` | a rank that increases along edges increases along chains | the theorem, → |
| `mem_anc` | `u` is an ancestor of `t` exactly when a chain leads from `u` to `t` | `anc_card_lt` |
| `anc_card_lt` | without cycles, an edge `a → b` gives `b` more ancestors than `a` | the theorem, ← |
| `tiebreak_injective` | `c t * n + (number of t)` is different for different `t` | the theorem, ← |
| `tiebreak_lt` | it increases whenever the count `c` does | the theorem, ← |

Example with edges `0 → 2` and `1 → 2`, so `n = 3`. The ancestor counts are 0, 0, 2: transactions 0 and 1 tie.
If the numbers of 0, 1, 2 are 0, 1, 2, the ranks are `0 * 3 + 0`, `0 * 3 + 1`, `2 * 3 + 2`, that is 0, 1, 8.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`. `G : Prop` is a goal that the
  entry leaves alone.
- "**closes**" means that no goal is left.
- `r`, `R : α → α → Prop` is any relation: `r a b` says that one step leads from `a` to `b`. In the exercise it
  is `Edge s`.
- The guide's own definitions play the roles of the exercise's:

| Guide | It is | It plays the role of |
|---|---|---|
| `Shrinks size R` | `∀ x y, R x y → size y < size x` | `SerializableBy rank s` |
| `sat p` | the finite set of all `x` with `p x` | `anc s t` |
| `mix u v x` | `u x * 2 + v x` | `tiebreak c t` |
| `Between a b` | `∃ m, a < m ∧ m < b` | `ConflictSerializable s` |
| `Arrow l x y` | the list `l` contains `x`, and `y` is `x + 1`; computed by recursion | `Edge s Ti Tj` |

- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Edge s Ti Tj` | the precedence graph of `s` has an edge `Ti → Tj` |
| `Relation.TransGen r a b` | a chain of **one or more** `r`-steps leads from `a` to `b` |
| `b✝`, `c✝` | names Lean made up for points of a chain (R1): in case `tail`, `c✝` is the last point and `b✝` the one before it |
| `anc s t` | the finite set of ancestors of `t`: all `u` with a chain from `u` to `t` |
| `(anc s t).card` | how many there are |
| `{x \| p x}` | after unfolding a filter: the finite set of all `x` with `p x` (R7) |
| `A ⊆ B`, `A ⊂ B` | subset; subset and not equal |
| `∃ x ∈ B, x ∉ A` | some element of `B` is not in `A` |
| `Fintype.card T` | the number of elements of the finite type `T` |
| `↑((Fintype.equivFin T) t)` | the number of `t` in a fixed list of `T`, counted from 0. `(Fintype.equivFin T) t` is in `Fin (Fintype.card T)`, and `↑` turns it into a natural number |
| `tiebreak fun t => (anc s t).card` | the rank built from the count of ancestors |
| `{ txn := 0, item := (), isWrite := true }` | one operation; `()` is the only element of `Unit` |

---

## Part 1 · `rank_mono_transGen` (milestone 1)

Statement: if `SerializableBy rank s` and a chain of edges leads from `a` to `b`, then `rank a < rank b`. One edge
gives one inequality, and a chain joins them.

**R1 · `induction hab with | single hstep => … | tail _ hstep ih => …`** changes the **goal list**: one goal per
way to build a chain. `single` is a chain of one step, from `a` to some `b✝`. `tail` is a chain from `a` to some
`b✝`, then one step `hstep : r b✝ c✝`; `ih` is the goal for `b✝`. The start `a` never changes. The `_` skips the
shorter chain, which you do not need. Placeholders: `{α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α)`.

| Before | After |
|---|---|
| `hab : Relation.TransGen r a b ⊢ P b` | `hstep : r a b✝ ⊢ P b✝` (case `single`) |
| | `hstep : r b✝ c✝, ih : P b✝ ⊢ P c✝` (case `tail`) |

**R2 · `have h₁ := h _ _ hxy`** changes the **context**: it adds the conclusion of `h` for these arguments. `h` is
stated with a defined name, and Lean looks through it to the `∀`. The two `_` are `x` and `y`, which Lean reads off
`hxy`. That helps when they are called `b✝` and `c✝` and cannot be typed. Placeholders:
`{α : Type} (size : α → ℕ) (R : α → α → Prop) (x y : α) (G : Prop)`.

| Before | After |
|---|---|
| `h : Shrinks size R, hxy : R x y ⊢ G` | `hxy : R x y, h₁ : size y < size x ⊢ G` |

**R3 · `exact h₁.trans h₂`** **closes** the goal. The lemma is `lt_trans : x < y → y < z → x < z`. Placeholders:
`(x y z : ℕ)`. `omega` closes such a goal too, once both inequalities are in the context.

| Goal | Closed by |
|---|---|
| `h₁ : x < y, h₂ : y < z ⊢ x < z` | `exact h₁.trans h₂` |

**W1 · every step adds 2, so a chain keeps the parity** (guide W1): R1, then R2 in each case, then `omega`.

| Before |
|---|
| `h : ∀ (x y : α), r x y → f y = f x + 2, hab : Relation.TransGen r a b ⊢ f b % 2 = f a % 2` |

---

## Part 2 · `mem_anc` (milestone 2)

Statement: `u ∈ anc s t ↔ Relation.TransGen (Edge s) u t`. With this lemma you never have to unfold `anc` again.

**R7 · `simp only [D]`, then `simp only [Finset.mem_filter_univ]`** changes the **goal**: `D` is replaced by its
body, a filter; then "`x` is in the filter" becomes the property itself. `simp [D]` does both steps, and closes
the goal if nothing is left to prove. Placeholders: `{α : Type} [Fintype α] (p : α → Prop) (x : α)`; `[Fintype α]`
says that `α` is finite.

| Before | After `simp only [sat]` | After `simp only [Finset.mem_filter_univ]` |
|---|---|---|
| `⊢ x ∈ sat p` | `⊢ x ∈ {x \| p x}` | `⊢ p x` |

---

## Part 3 · `anc_card_lt` (milestone 3)

Statement: if the graph has no cycle and `Edge s a b`, then `(anc s a).card < (anc s b).card`. Every ancestor of
`a` is an ancestor of `b`, and `a` itself is an ancestor of `b` but not of `a`.

### The subset

**R8 · `intro x hx`** changes the **goal and the context**: `s ⊆ t` means that every member of `s` is a member of
`t`. Placeholders: `{α : Type} (s t : Finset α)`.

| Before | After |
|---|---|
| `⊢ s ⊆ t` | `x : α, hx : x ∈ s ⊢ x ∈ t` |

**R9 · `rw [hmem] at h ⊢`** changes the **context and the goal** in one step; `⊢` stands for the goal. `hmem` is an
`↔` between two properties, such as milestone 2, and its left side is replaced by its right side. In each place
(`h`, then the goal) the first match fixes `x` and `y`, and all copies with those same arguments are replaced.
Repeat the `rw`, or use `simp only [hmem]`, for other arguments. Placeholders:
`{α : Type} (M N : α → α → Prop) (a b c : α)`.

| Before | After |
|---|---|
| `hmem : ∀ (x y : α), M x y ↔ N x y, h : M a b ⊢ M a c` | `h : N a b ⊢ N a c` |

**R5 · `exact h.tail hstep`** **closes** the goal: one more step at the end of a chain. The lemma is
`Relation.TransGen.tail : TransGen r a b → r b c → TransGen r a c`. Placeholders:
`{α : Type} (r : α → α → Prop) (a b c : α)`.

| Goal | Closed by |
|---|---|
| `h : Relation.TransGen r a b, hstep : r b c ⊢ Relation.TransGen r a c` | `exact h.tail hstep` |

### Fewer elements

**R10 · `apply Finset.card_lt_card`** changes the **goal**. The lemma is `s ⊂ t → s.card < t.card`: a strict subset
of a finite set has fewer elements. Placeholders: `{α : Type} (s t : Finset α)`.

| Before | After |
|---|---|
| `⊢ s.card < t.card` | `⊢ s ⊂ t` |

**R11 · `rw [Finset.ssubset_iff_of_subset hsub]`** changes the **goal**. For `hsub : s ⊆ t` the lemma says
`s ⊂ t ↔ ∃ x ∈ t, x ∉ s`. Placeholders: `{α : Type} (s t : Finset α)`.

| Before | After |
|---|---|
| `hsub : s ⊆ t ⊢ s ⊂ t` | `hsub : s ⊆ t ⊢ ∃ x ∈ t, x ∉ s` |

**R12 · `refine ⟨a, ?_, ?_⟩`** changes the **goal list**: you name the element, and two goals remain. `∃ x ∈ t, Q x`
is short for `∃ x, x ∈ t ∧ Q x`. Placeholders: `{α : Type} (t : Finset α) (Q : α → Prop) (a : α)`.

| Before | After |
|---|---|
| `⊢ ∃ x ∈ t, Q x` | `⊢ a ∈ t`, `⊢ Q a` |

**R4 · `exact Relation.TransGen.single h`** **closes** the goal: one step is a chain. Placeholders:
`{α : Type} (r : α → α → Prop) (a b : α)`.

| Goal | Closed by |
|---|---|
| `h : r a b ⊢ Relation.TransGen r a b` | `exact Relation.TransGen.single h` |

**W2 · erasing a member makes a set smaller** (guide W2). `s.erase a` is `s` without `a`.

| Before | After R10 | After R11 | After R12 |
|---|---|---|---|
| `⊢ (s.erase a).card < s.card` | `⊢ s.erase a ⊂ s` | `⊢ ∃ x ∈ s, x ∉ s.erase a` | `⊢ a ∈ s`, `⊢ a ∉ s.erase a` |

---

## Part 4 · `tiebreak_injective` (milestone 4)

Statement: `Function.Injective (tiebreak c)`, for any count `c : T → ℕ`. The value `c t * n + i` with `i < n` is a
number in base `n` with last digit `i`. Equal values have equal last digits, and the last digit identifies `t`.

**R13 · `intro x y hxy`** changes the **goal and the context**: `Function.Injective f` means
`∀ x y, f x = f y → x = y`. Placeholders: `{α β : Type} (f : α → β)`.

| Before | After |
|---|---|
| `⊢ Function.Injective f` | `x y : α, hxy : f x = f y ⊢ x = y` |

**R14 · `simp only [D] at h`** changes the **context**: a named function applied to an argument is replaced by its
body. Without `at h` the same step works on the goal. Placeholders: `(u v : ℕ → ℕ) (x y : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `h : mix u v x = y ⊢ G` | `h : u x * 2 + v x = y ⊢ G` |

**R15 · `have hm := congrArg (· % n) h`** changes the **context**: it applies the same function to both sides of an
equation. `(· % n)` is short for `fun x => x % n`, the remainder after division by `n`. Placeholders:
`(x y n : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `h : x = y ⊢ G` | `h : x = y, hm : x % n = y % n ⊢ G` |

**R16 · `simp only [Nat.mul_add_mod']`** changes the **goal**, or a hypothesis with `at hm`. The lemma is
`(c * n + i) % n = i % n`: multiples of `n` leave no remainder. Placeholders: `(c n i : ℕ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P ((c * n + i) % n)` | `⊢ P (i % n)` |

**R17 · `simp only [Nat.mod_eq_of_lt hi]`** changes the **goal**, or a hypothesis with `at hm`. The lemma is
`i < n → i % n = i`. Give it the proof `hi`; `simp only` does not search the context for it. Placeholders:
`(n i : ℕ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `hi : i < n ⊢ P (i % n)` | `hi : i < n ⊢ P i` |

**R18 · `have hx := (Fintype.equivFin α x).isLt`** changes the **context**. `Fintype.equivFin α` numbers the elements
of the finite type `α`, one number for each element and one element for each number. The number of `x` is a
`Fin (Fintype.card α)`, so it carries the proof that it is below `Fintype.card α`. Placeholders:
`{α : Type} [Fintype α] (x : α) (G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `hx : ↑((Fintype.equivFin α) x) < Fintype.card α ⊢ G` |

**R19 · `apply (Fintype.equivFin α).injective`, then `apply Fin.ext`** changes the **goal**: two elements are equal
if their numbers are equal in `Fin`, and two elements of `Fin` are equal if they are equal as natural numbers. In
one line, with `h` the last goal of the table: `exact (Fintype.equivFin α).injective (Fin.ext h)`. Placeholders:
`{α : Type} [Fintype α] (x y : α)`.

| Before | After `.injective` | After `Fin.ext` |
|---|---|---|
| `⊢ x = y` | `⊢ (Fintype.equivFin α) x = (Fintype.equivFin α) y` | `⊢ ↑((Fintype.equivFin α) x) = ↑((Fintype.equivFin α) y)` |

**W3 · the other half of the number** (guide W3). Division by `n` keeps the main digit and drops the last one:

| Before | After `congrArg (· / n) h` (R15) | After `Nat.mul_add_div hn` |
|---|---|---|
| `h : n * c + i = n * d + j ⊢ c = d` | `hq : (n * c + i) / n = (n * d + j) / n ⊢ c = d` | `hq : c + i / n = d + j / n ⊢ c = d` |

---

## Part 5 · `tiebreak_lt` (milestone 5)

Statement: if `c a < c b`, then `tiebreak c a < tiebreak c b`. Use R18 for `a`, then R14 on the goal.

**R20 · `nlinarith`** **closes** a goal `u < v` or `u ≤ v` by adding up hypotheses and products of two hypotheses.
Here it needs a product: `(y - x - 1) * z ≥ 0`. `omega` and `linarith` treat `x * z` and `y * z` as two unrelated
unknowns and fail. Placeholders: `(x y z w : ℕ)`.

| Goal | Closed by |
|---|---|
| `h : x < y, hw : w < z ⊢ x * z + w < y * z` | `nlinarith` |

---

## Part 6 · `serializable_iff_acyclic`

Statement: `ConflictSerializable s ↔ ∀ t, ¬ Relation.TransGen (Edge s) t t`. Split the `↔` with `constructor`.

### Direction →

**R21 · `rintro ⟨m, _, hm⟩ x hx`** changes the **goal and the context**: it introduces the hypothesis and takes it
apart in one step. The pattern looks through the defined name to the `∃` and the `∧`. `_` marks a part you do not
need. `¬ P x` means `P x → False`, so one more name, `hx`, leaves the goal `False`. Placeholders:
`(a b : ℕ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ Between a b → ∀ (x : ℕ), ¬P x` | `m : ℕ, hm : m < b, x : ℕ, hx : P x ⊢ False` |

**R22 · `exact lt_irrefl _ h`** **closes** the goal `False`: no number is smaller than itself. Placeholders:
`(x : ℕ)`.

| Goal | Closed by |
|---|---|
| `h : x < x ⊢ False` | `exact lt_irrefl _ h` |

### Direction ←

**R23 · `refine ⟨m, hm, ?_⟩`** changes the **goal**: you give the witness and the proof of the first part, and the
last part remains. The goal may be stated with a defined name. In place of `hm` you can write a lemma, such as
`tiebreak_injective _`. Placeholders: `(a b m : ℕ)`.

| Before | After |
|---|---|
| `hm : a < m ⊢ Between a b` | `hm : a < m ⊢ m < b` |

---

## Part 7 · `lost_update_rejected`

Statement: `(∃ t, Relation.TransGen (Edge lostUpdate) t t) ∧ ¬ ConflictSerializable lostUpdate`: the graph has a
cycle, and so the schedule is not conflict-serializable.

In this schedule transactions 0 and 1 both read the item, then 0 writes it, then 1 writes it. Two withdrawals
from one account behave like this: both read the balance 100, the first writes 90, the second writes 80, and the
first withdrawal is lost.

Prove the chain once, as a fact, and use it in both halves. `constructor` splits the `∧`, and `exact ⟨t, h⟩`
proves an `∃` from the element and the proof `h` of its property.

### The cycle

**R26 · `simp [D]`** **closes** a goal that a recursive definition `D` computes on a concrete list. Name every
definition that has to be unfolded.

| Goal | Closed by |
|---|---|
| `⊢ Arrow [7, 3, 9] 3 4` | `simp [Arrow]` |

**R6 · `exact Relation.TransGen.head hstep h`** **closes** the goal: one more step at the front of a chain. The
lemma is `Relation.TransGen.head : r a b → TransGen r b c → TransGen r a c`. Placeholders:
`{α : Type} (r : α → α → Prop) (a b c : α)`.

| Goal | Closed by |
|---|---|
| `hstep : r a b, h : Relation.TransGen r b c ⊢ Relation.TransGen r a c` | `exact Relation.TransGen.head hstep h` |

**W4 · a chain through a concrete list** (guide W4): compute each arrow as a fact (R26), then join them with R6
and R4.

| After both facts |
|---|
| `h₁ : Arrow [4, 8, 3] 3 4, h₂ : Arrow [4, 8, 3] 4 5 ⊢ Relation.TransGen (Arrow [4, 8, 3]) 3 5` |

### Not serializable

**R24 · `rw [h]`, with `h : A ↔ B`** changes the **goal**, also below a `¬`. `h` can be a theorem such as
`serializable_iff_acyclic`; Lean finds its arguments. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `h : A ↔ B ⊢ ¬A` | `h : A ↔ B ⊢ ¬B` |

**R25 · `intro h`** changes the **goal and the context**: `¬A` means `A → False`. Placeholders: `(A : Prop)`.

| Before | After |
|---|---|
| `⊢ ¬A` | `h : A ⊢ False` |

---

## Traps

- After `simp only [anc]`, `rw [Finset.mem_filter_univ]` fails with "failed to synthesize instance of type class
  `DecidablePred …`". `rw` looks for a way to decide membership, and `open Classical in` covers only the
  definition of `anc`. Use `simp` (R7).
- `rw [mem_anc]` on the goal `anc s a ⊆ anc s b` fails with "Did not find an occurrence of the pattern": there is no
  `∈` yet. `intro u hu` first (R8).
- With `hmem : ∀ x y, M x y ↔ N x y`, one `rw [hmem]` turns the goal `M a b ∧ M a c` into `N a b ∧ M a c`: the
  second `M` has other arguments. `simp only [hmem]` rewrites both (R9).
- `hu.tail hab` with `hu : u ∈ anc s a` fails with "Invalid field `tail`". Turn the membership into a chain first
  (R9).
- `rw [Finset.card_lt_card]` fails with "Invalid rewrite argument": the lemma is an implication, not an equation or
  an `↔`. Use `apply` (R10).
- `rw [Finset.ssubset_iff_of_subset]` without `hsub` works, but the subset comes back as a second goal.
- `refine ⟨fun t => (anc s t).card, ?_, ?_⟩` leaves the goal `Function.Injective fun t => (anc s t).card`, which is
  false in general: two transactions without edges both have 0 ancestors. That is why the rank needs `tiebreak`.
- `simp only [Nat.mul_add_mod', Nat.mod_eq_of_lt] at hm` leaves the remainders
  `… % Fintype.card T` in `hm`, with the warning "This simp argument is unused". Give the lemma its proof:
  `Nat.mod_eq_of_lt ht` (R17).
- `(Fintype.equivFin T).injective hm` fails with "Application type mismatch": `hm` is about natural numbers, and an
  equation in `Fin` is expected. Wrap it: `Fin.ext hm` (R19).
- `nlinarith` fails with "linarith failed to find a contradiction" if the goal still says `tiebreak c a`, or if the
  bound on the number of `a` is not in the context. Do R18 and R14 first.
- `h _ _ ht` with `h : SerializableBy rank s` and a chain `ht` fails with "Application type mismatch": `h` accepts one
  edge. For a chain you need milestone 1.
- `decide` cannot compute an edge: "failed to synthesize `Decidable (Edge lostUpdate 0 1)`". Use `simp` (R26), and
  name `lostUpdate`, `Edge` and `Conflict`. Without `Conflict`, `simp` stops at goals about `Conflict`.
- In the second half, after `rw [serializable_iff_acyclic]`, `simp [lostUpdate, Edge, Conflict]` does not finish the proof: it computes
  the edges but does not search for a chain.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about every chain | `induction hab with \| single hstep => … \| tail _ hstep ih => …` | R1 |
| use a `∀ x y, _ → _` behind a name | `have h₁ := h _ _ hxy` | R2 |
| `x < y` and `y < z` give `x < z` | `exact h₁.trans h₂` | R3 |
| build a chain | `Relation.TransGen.single h`, `h.tail hstep`, `Relation.TransGen.head hstep h` | R4, R5, R6 |
| membership in a named filter → the property | `simp [D]` | R7 |
| prove `s ⊆ t` | `intro x hx` | R8 |
| rewrite a hypothesis and the goal together | `rw [hmem] at h`, then `rw [hmem]` (R9 does both at once) | R9 |
| `s.card < t.card` | `apply Finset.card_lt_card`, then `rw [Finset.ssubset_iff_of_subset hsub]` | R10, R11 |
| prove `∃ x ∈ t, Q x` | `refine ⟨a, ?_, ?_⟩` | R12 |
| prove `Function.Injective f` | `intro x y hxy` | R13 |
| unfold a named function | `simp only [D] at h` | R14 |
| apply a function to both sides | `have hm := congrArg (· % n) h` | R15 |
| `(c * n + i) % n → i`, with `hi : i < n` | `simp only [Nat.mul_add_mod', Nat.mod_eq_of_lt hi]` | R16, R17 |
| the number of `x` is below the size | `have hx := (Fintype.equivFin α x).isLt` | R18 |
| equal numbers → equal elements | `exact (Fintype.equivFin α).injective (Fin.ext h)` | R19 |
| an inequality with a product | `nlinarith` | R20 |
| assume and take apart a named `∃` | `rintro ⟨m, _, hm⟩ x hx` | R21 |
| `h : x < x` | `exact lt_irrefl _ h` | R22 |
| prove a named `∃ m, _ ∧ _` | `refine ⟨m, hm, ?_⟩` | R23 |
| use an `↔` below `¬` | `rw [h]` | R24 |
| prove `¬A` | `intro h` | R25 |
| compute on a concrete list | `simp [names]` | R26 |
| see the state | infoview | |
