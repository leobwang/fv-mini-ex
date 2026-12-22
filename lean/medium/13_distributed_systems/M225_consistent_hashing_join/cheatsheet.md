# M225 · Consistent hashing: a join moves keys only to the new node: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). No earlier problem is needed. **New here:** the smallest
element of a finite set (`Finset.exists_min_image`), adding one element to a set (`insert`), and removing a
`%` whose modulus is a variable. `grind`, `try?` and `aesop` are banned here: once `cw_inj` is there, they can do
most of the rest, and the steps they skip are the exercise.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`, `apply` or `exact`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before
and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℕ → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal. `G` is a goal that the step does not touch.
- Placeholders are written as Lean binders. `{α : Type}` is any type; in the exercise it is `ℕ`. A bracket such
  as `[Decidable c]` is a requirement: Lean can compute whether `c` holds. `≤` and `<` on `ℕ` meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The guide uses two definitions of its own. `next m x := (x + 1) % m` is a counter that wraps around.
`NearTop S x := x ∈ S ∧ ∀ y ∈ S, y ≤ x + 3` says that `x` is in `S` and no member is more than 3 above it.

## Reading the goals

| You see | It means |
|---|---|
| `cw m p q` | the steps clockwise from position `p` to position `q`, on a ring of `m` positions |
| `IsOwner m N p q` | node `q` owns the key at `p`: `q` is in `N` and no node of `N` is closer |
| `x % m` | the remainder of `x` divided by `m` |
| `a - b` in `ℕ` | subtraction that stops at 0 |
| `Finset ℕ`, `N.Nonempty` | a finite set of natural numbers; it has at least one member |
| `insert n N` | the set `N` with `n` added |
| `∀ q < m, B q` | `∀ q, q < m → B q` |
| `∀ x ∈ N, B x` | `∀ x, x ∈ N → B x` |
| `∃ q ∈ N, B q` | `∃ q, q ∈ N ∧ B q` |
| `q'_1` | a second bound variable called `q'`; Lean renamed it because a `q'` is already in the context |
| `a ≠ b`, `x ∉ S` | `a = b → False`, `x ∈ S → False` |
| `h✝`, `left✝` | a hypothesis without a usable name; `omega` still uses it |

---

## Part 1 · `cw_inj` (the milestone)

Statement: if `p`, `a` and `b` are positions (`< m`) and `cw m p a = cw m p b`, then `a = b`. You may change or
delete this lemma, but theorems 2 and 4 need the fact.

**R1 · `intro x hx`** changes the **goal and the context**: the variable and its condition become hypotheses.
Placeholders: `(m : ℕ) (B : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ x < m, B x` | `x : ℕ, hx : x < m ⊢ B x` |

**R2 · `unfold D`** changes the **goal**: a defined name is replaced by its body. Placeholders: `D` is `next`,
with `(m x : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (next m x)` | `⊢ P ((x + 1) % m)` |

**R3 · `split_ifs`** changes the **goal list**: one goal for each branch of an `if`. `split_ifs with hc` works on
the goal and names the condition `hc` in the first goal, its negation `hc` in the second. `split_ifs at h` works on
the hypothesis `h`; two `if`s in `h` give four goals. Placeholders: `(c : Prop) [Decidable c] (t a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ t = if c then a else b` | `hc : c ⊢ t = a`, `hc : ¬c ⊢ t = b` |
| `h : t = if c then a else b ⊢ G` | `h : t = a ⊢ G`, `h : t = b ⊢ G` |

**R4 · `omega`** **closes** a linear equation or inequality over `ℕ` or `ℤ` that follows from the hypotheses in
the context. It reads `+`, `-`, multiplication by a numeral, `<`, `≤`, `=` and `¬`. Anything else is an unknown
number: `cw m p q`, and also `x % m` when `m` is a variable. Placeholders: `(a b c : ℕ)`.

| Before | After |
|---|---|
| `h : ¬a ≤ b, hc : a < c ⊢ b + c - a < c` | no goals |

**R5 · `rw [Nat.add_mod_right]`** changes the **goal**: one full turn does not change the remainder. The lemma
is `(x + z) % z = x % z`, so the number must be written as "something `+ m`". Placeholders: `(x m : ℕ)`.

| Before | After |
|---|---|
| `⊢ P ((x + m) % m)` | `⊢ P (x % m)` |

**R6 · `apply Nat.mod_eq_of_lt`** changes the **goal**: a number is its own remainder when it is below the
modulus. The lemma is `a < b → a % b = a`. The same `x` must stand on both sides. Placeholders: `(x m : ℕ)`.

| Before | After |
|---|---|
| `⊢ x % m = x` | `⊢ x < m` |

**R7 · `rw [hf x hx] at h`** changes the **context**: it rewrites in `h` with a rule that holds only for `x < m`.
`hf` is a function: give it `x`, then the proof `hx`. Placeholders:
`(f g : ℕ → ℕ) (hf : ∀ y, y < m → f y = g y) (x : ℕ) (hx : x < m)`.

| Before | After |
|---|---|
| `h : P (f x) ⊢ G` | `h : P (g x) ⊢ G` |

**W1: a fact proved on the spot.** `have hnext : ∀ x, x + 1 < m → next m x = x + 1 := by …` proves the fact in an
indented block (R1, R2, R6). Then `rw [hnext a ha]` (R7, here in the goal) uses it for `a`:

```lean-goal
⊢ P (next m a)
⊢ P (a + 1)
```

**W2: replacing `%` by an `if`,** for every `x` below `m`, with the counter `next`. The goals at the start and after
R1, R2 and R3; the last two lines are the two cases:

```lean-goal
⊢ ∀ x < m, next m x = if x + 1 < m then x + 1 else 0
⊢ next m x = if x + 1 < m then x + 1 else 0
⊢ (x + 1) % m = if x + 1 < m then x + 1 else 0
⊢ (x + 1) % m = x + 1
⊢ (x + 1) % m = 0
```

R6 closes the first case. In the second, `have hs : x + 1 = 0 + m := by omega` writes the number as "rest `+ m`".
The goals after `rw [hs]`, R5 and R6; `omega` closes the last one:

```lean-goal
⊢ (0 + m) % m = 0
⊢ 0 % m = 0
⊢ 0 < m
```

**W3: two `if`s in one hypothesis.** `split_ifs at h` (R3) on
`h : (if a ≤ 5 then a else a + 3) = if b ≤ 5 then b else b + 3` leaves four goals `a = b`, and `all_goals omega`
closes them. Two of the four cases are impossible, and `omega` finds the contradiction itself.

---

## Part 2 · `owner_exists`

Statement: if there is at least one node, every key has an owner. One step proves it:

**R8 · `exact Finset.exists_min_image S f hS`** **closes** the goal: on a nonempty finite set, a function has a
smallest value. The function `f` may be a partly applied one: `g a` is a function when `g : ℕ → ℕ → ℕ`.
Placeholders: `{α : Type} (S : Finset α) (f : α → ℕ) (hS : S.Nonempty)`.

| Before | After |
|---|---|
| `⊢ ∃ x ∈ S, ∀ y ∈ S, f x ≤ f y` | no goals |

---

## Part 3 · `owner_unique`

Statement: two owners of the same key are the same node.

**R9 · `obtain ⟨hx, hall⟩ := h`** changes the **context**: `h : A ∧ B` is replaced by its two parts. It opens a
definition that is an `∧`, so no `unfold` is needed. For `A ∧ B ∧ C` write three names, and `_` for a part you do
not need. Placeholders: `(S : Finset ℕ) (x : ℕ)`.

| Before | After |
|---|---|
| `h : NearTop S x ⊢ G` | `hx : x ∈ S, hall : ∀ y ∈ S, y ≤ x + 3 ⊢ G` |

**R10 · `apply f ha`** changes the **goal**: `f` proves `C` from `A` and `B`. You give the proof of `A`, and `B` is
left to prove. It works the same way for a theorem with hypotheses. Placeholders:
`(A B C : Prop) (f : A → B → C) (ha : A)`.

| Before | After |
|---|---|
| `⊢ C` | `⊢ B` |

**R11 · `le_antisymm`** changes the **goal list**: two numbers are equal when each is at most the other. In one
step, `exact le_antisymm h₁ h₂` with `h₁ : a ≤ b` and `h₂ : b ≤ a`. The table shows `apply le_antisymm`.
Placeholders: `(a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ a = b` | `⊢ a ≤ b`, `⊢ b ≤ a` |

**R12 · `have hy' := h y hy`** changes the **context**: it uses a fact about all members of `S` for the member `y`.
You can also write `h y hy` directly as an argument, or `exact h y hy`. Placeholders:
`{α : Type} (S : Finset α) (B : α → Prop) (h : ∀ x ∈ S, B x) (y : α) (hy : y ∈ S)`.

| Before | After |
|---|---|
| `⊢ G` | `hy' : B y ⊢ G` |

---

## Part 4 · `join_moves_only_to_new`

Statement: `q` owns the key before node `n` joins and `q'` owns it after. Then `q'` is `q` or `n`. R9 is used
again.

**R13 · `rw [Finset.mem_insert] at h`** changes the **context**: a member of `insert a S` is `a` or a member of `S`.
Placeholders: `(S : Finset ℕ) (a x : ℕ)`.

| Before | After |
|---|---|
| `h : x ∈ insert a S ⊢ G` | `h : x = a ∨ x ∈ S ⊢ G` |

**R14 · `rw [Finset.forall_mem_insert]`** changes the **goal**, or with `at h` the **context**: a statement about
every member of `insert a S` is the statement for `a`, and for every member of `S`. The `∀ … ∈ insert …` must be
visible, so open a definition that hides it first (R2). Placeholders: `(S : Finset ℕ) (a : ℕ) (B : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ x ∈ insert a S, B x` | `⊢ B a ∧ ∀ x ∈ S, B x` |
| `h : ∀ x ∈ insert a S, B x ⊢ G` | `h : B a ∧ ∀ x ∈ S, B x ⊢ G` |

**R15 · `rcases h with h₁ | h₂`** changes the **goal list and the context**: one goal for each side of the `∨`.
Placeholders: `(A B G : Prop)`.

| Before | After |
|---|---|
| `h : A ∨ B ⊢ G` | `h₁ : A ⊢ G`, `h₂ : B ⊢ G` |

**R16 · `left`, `right`** change the **goal**: you choose which side of the `∨` to prove. Placeholders:
`(A B : Prop)`.

| Before | After `left` | After `right` |
|---|---|---|
| `⊢ A ∨ B` | `⊢ A` | `⊢ B` |

**R17 · `exact ⟨ha, hb⟩`, `refine ⟨ha, ?_⟩`** proves an `∧` from its parts. `exact` **closes** the goal; `refine`
changes the **goal**: each `?_` is a part left to prove. For `A ∧ B ∧ C` write three parts. Like R9, it opens a
definition that is an `∧`, and you can write `⟨ha, hb⟩` directly as an argument of a theorem. The table shows
`exact ⟨hx, hall⟩` and `refine ⟨ha, hb, ?_⟩`. Placeholders: `(S : Finset ℕ) (x : ℕ)`, `(A B C : Prop)`.

| Before | After |
|---|---|
| `hx : x ∈ S, hall : ∀ y ∈ S, y ≤ x + 3 ⊢ NearTop S x` | no goals |
| `ha : A, hb : B ⊢ A ∧ B ∧ C` | `⊢ C` |

**W4: a fact about every member of `insert 4 S`.** `hS` says that every member of `S` is at most 9. R14 splits the
claim. With `have h4 : 4 ≤ 12 := by omega`, the step `refine ⟨h4, ?_⟩` (R17) leaves the part about `S`. After
`intro y hy` (R1), `have h9 := hS y hy` (R12) and `omega` finish:

```lean-goal
⊢ ∀ y ∈ insert 4 S, y ≤ 12
⊢ 4 ≤ 12 ∧ ∀ x ∈ S, x ≤ 12
⊢ ∀ x ∈ S, x ≤ 12
⊢ y ≤ 12
```

---

## Part 5 · `new_owns_iff_closer`

Statement: `n` was not a node and `q` owned the key. After `n` joins, `n` owns the key exactly when
`cw m p n < cw m p q`. R1, R2, R4, R9, R12, R14 and R17 are used again.

**R18 · `constructor` on `↔`** changes the **goal list**: one goal for each direction. Placeholders:
`(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R19 · `apply lt_of_le_of_ne h`** changes the **goal**: given `h : a ≤ b`, it is enough that `a` and `b` differ.
Placeholders: `(a b : ℕ) (h : a ≤ b)`.

| Before | After |
|---|---|
| `⊢ a < b` | `⊢ a ≠ b` |

**R20 · `intro heq` on `a ≠ b`, `exact hn hx` with `hn : x ∉ S`** use a negation, which is a function into `False`.
`intro heq` changes the **goal and the context**: assume the equality and look for a contradiction. `exact hn hx`
**closes** the goal `False`; both facts must be about the same element, so you may have to rewrite one of them first
(W5). Placeholders: `(a b : ℕ)`, `(S : Finset ℕ) (x : ℕ)`.

| Before | After |
|---|---|
| `⊢ a ≠ b` | `heq : a = b ⊢ False` |
| `hn : x ∉ S, hx : x ∈ S ⊢ False` | no goals |

**R21 · `Finset.mem_insert_self a S`, `le_refl a`** **close** the goal with `exact`, or stand as a part inside
`⟨…⟩` (R17): the added element is a member, and a number is at most itself. In `le_refl _`, Lean finds the number.
Placeholders: `(S : Finset ℕ) (a : ℕ)`.

| Before | After |
|---|---|
| `⊢ a ∈ insert a S` | no goals |
| `⊢ a ≤ a` | no goals |

**W5: `<` from `≤` and a contradiction.** From `hle : a ≤ b`, `ha : a ∉ S` and `hb : b ∈ S`, prove `a < b`. The goals
after R19 and R20; then `rw [heq] at ha` turns `ha` into `b ∉ S`, and `exact ha hb` (R20) closes the goal:

```lean-goal
⊢ a < b
⊢ a ≠ b
⊢ False
```

---

## Traps

- `omega` right after `unfold cw` or after `split_ifs` fails with "omega could not prove the goal". Its list shows
  `↑(q + m - p) % ↑m` as one unknown. With a numeral such as `% 10` it would work; here `m` is a variable, so
  remove the `%` with R5 and R6 first.
- `rw [Nat.add_mod_right]` on `(q + m - p) % m` fails with "Did not find an occurrence of the pattern
  (?x + ?z) % ?z": the `+ m` is not last. Rewrite with `hs` first.
- `hval` needs its condition `q < m`. Without it, the `intro q hq` fails with "There are no additional binders",
  and the statement is false: with `m = 5`, `p = 0`, `q = 7`, the distance is 2, not 7.
- After `split_ifs at h` there are four goals. A single `omega` works on the first only, and Lean reports
  "unsolved goals" for the other three. Use `all_goals omega`.
- `apply cw_inj` without arguments leaves six goals: `?p < ?m`, `q₁ < ?m`, `q₂ < ?m`,
  `cw ?m ?p q₁ = cw ?m ?p q₂`, and the unknown numbers `m` and `p` themselves. Give it the three bounds
  (`hN q₁ hq₁` proves `q₁ < m`), and only the equation is left.
- `rcases hq' with hnew | hold` before R13 fails with "is not an inductive datatype": `q' ∈ insert n N` is not yet
  an `∨`.
- `rw [Finset.forall_mem_insert]` on a goal that still says `IsOwner …` fails with "Did not find an occurrence of
  the pattern ∀ x ∈ insert ?a ?s, ?p x". Use `unfold IsOwner` first. In `hmin'` (Part 4) the `∀` is already visible,
  because `obtain` opened the definition.
- `⟨hold, hmin'⟩` as the proof of `IsOwner m N p q'` fails with "Application type mismatch": `hmin'` is still about
  the members of `insert n N`. Use its part about `N` (R14, then R9).
- `apply lt_of_le_of_ne` without the `≤` fact leaves two goals, `≤` first. An `intro heq` then fails with "There
  are no additional binders".
- `exact hnew hq` with `hnew : n ∉ N` and `hq : q ∈ N` fails with "Application type mismatch": it expects
  `n ∈ N`. Use `rw [hnq] at hnew` first.
- `omega` does not look inside `hmin`, a fact about all nodes. Without `have hqx := hmin x hx` (R12) it fails, and
  its list shows `cw m p q` and `cw m p x` as unrelated unknowns.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `∀ x, A x → B x` | `intro x hx` | R1 |
| open a definition in the goal | `unfold D` | R2 |
| `if` in the goal / in a hypothesis | `split_ifs with hc` / `split_ifs at h` | R3 |
| linear arithmetic over `ℕ` | `omega` | R4 |
| `(x + m) % m → x % m` | `rw [Nat.add_mod_right]` | R5 |
| `x % m = x` | `apply Nat.mod_eq_of_lt` | R6 |
| rewrite with a rule that has a condition | `rw [hf x hx] at h` | R7 |
| a smallest value on a finite set | `Finset.exists_min_image S f hS` | R8 |
| split a hypothesis `A ∧ B` | `obtain ⟨h₁, h₂⟩ := h` | R9 |
| prove `A ∧ B` | `exact ⟨ha, hb⟩` / `refine ⟨ha, ?_⟩` | R17 |
| split `A ↔ B` | `constructor` | R18 |
| use a theorem backwards | `apply f ha` | R10 |
| `a = b` from two `≤` | `exact le_antisymm h₁ h₂` | R11 |
| use `∀ x ∈ S, …` for `y` | `h y hy` | R12 |
| `x ∈ insert a S` in a hypothesis | `rw [Finset.mem_insert] at h`, then `rcases h with h₁ \| h₂` | R13, R15 |
| `∀ x ∈ insert a S, …` | `rw [Finset.forall_mem_insert]`, or with `at h` | R14 |
| choose a side of `∨` | `left` / `right` | R16 |
| `a < b` from `a ≤ b` | `apply lt_of_le_of_ne h`, then `intro heq` | R19, R20 |
| `False` from `x ∉ S` and `x ∈ S` | `exact hn hx` | R20 |
| `a ∈ insert a S`, `a ≤ a` | `Finset.mem_insert_self a S`, `le_refl a` | R21 |
