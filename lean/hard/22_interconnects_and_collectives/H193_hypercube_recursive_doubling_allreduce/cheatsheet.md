# H193 · Recursive-doubling (butterfly) all-reduce on 2^k nodes and a warp of 32: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `def` by pattern matching, `intro`, `exact`,
`constructor`, `have`. The collectives of the topic warm-up E170 (all-reduce leaves every node the sum
over all nodes) and the `#eval` design test of M323. **New here:** bit vectors `Fin k → Bool` as
hypercube nodes, `Function.update`, finite sets as filters (`Finset.filter`) and equations between them,
moving sums around (`Finset.sum_union`, `Finset.sum_nbij'`), induction over a list that generalizes the
input, and recursive-doubling all-reduce itself:

Recursive doubling (the butterfly) runs on 2^k nodes, numbered by k-bit numbers. In round t every node
swaps its current value with the node whose number differs only in bit t, its partner across dimension t,
and adds what it receives. After one round each node holds the sum of a pair, after two rounds of a
group of 4, and after k rounds of all 2^k nodes: k rounds instead of the ring's 2(n − 1) steps, but each
round sends the whole vector, not one chunk. A CUDA warp reduction is the same algorithm on the 32 lanes
of a warp: `__shfl_xor_sync(0xffffffff, val, o)` returns `val` from lane `l ^ o`, and with `o = 1 << t`
that lane is the partner across dimension t. The usual loop runs `o = 16, 8, 4, 2, 1`, so it uses the
dimensions in the order 4, 3, 2, 1, 0. The order does not matter, as long as each dimension is used once.

## How to read an entry

Each entry is one tactic, one command or one lemma. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[AddCommMonoid M]`
  is a requirement on `M` (a *type class*). Each entry says which familiar types meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin k → Bool` | a node: `v j` is bit `j` of its number, for `j : Fin k = {0, …, k−1}`. There are 2^k nodes |
| `x : (Fin k → Bool) → R` | the starting value of every node; `R` is the value type |
| `[AddCommMonoid R]` | `R` has `0` and a commutative, associative `+`: `ℕ`, `ℤ`, `ℝ`, vectors `Fin m → ℝ` |
| `Function.update f a b` | the function `f` with its value at `a` replaced by `b` |
| `!b` | Boolean not; `flipAt t v = Function.update v t (!v t)` flips bit `t` of `v` |
| `flipAt t v` | the partner of `v` across dimension `t` |
| `step t b v` | `b v + b (flipAt t v)`: what node `v` holds after a round on `t` from the values `b` |
| `run ds x` | the values after one round per entry of the list `ds`, first entry first |
| `t :: ts` | the list with first entry `t` and the rest `ts`; `[]` is the empty list |
| `ds.Nodup` | no entry of `ds` occurs twice |
| `∑ u, x u` | `x` summed over all 2^k nodes |
| `Finset.filter p s`, `{u \| p u}` | the elements of `s` (here of `Finset.univ`, all nodes) that satisfy `p`; Lean prints `{u \| p u}` only when `p` is written as a `fun`, otherwise `Finset.filter p Finset.univ` |
| `∑ u ∈ s, x u` | `x` summed over the finite set `s` |
| `∑ i with p i, f i` | `∑ i ∈ Finset.univ.filter p, f i`: how Lean prints a sum over a filter of `univ` |
| `Disjoint s t` | `s` and `t` have no common element |
| `j ∉ ts` | `¬(j ∈ ts)`, that is `j ∈ ts → False` |
| `head✝`, `tail_ih✝` | names Lean made up and you cannot type; give your own with `with` or `case` (R19) |

---

## Part 1 · `subcube` (definition body)

You write a function: from a list of rounds `ts` and a node `v`, the finite set of nodes whose starting
value has reached `v` after those rounds. Milestone 5 says what it must satisfy: `run ts x v` is the sum
of `x` over `subcube ts v`. Before any round, that is `v` alone. `run (t :: ts) x` does the round on `t`
FIRST: it replaces each `x u` by `x u + x (flipAt t u)`, and the later rounds `ts` then gather these
pair sums over `subcube ts v`. So they gather `x` over `subcube ts v` and over its mirror image across
`t`, which is `subcube ts (flipAt t v)` (milestone 4): the set of `t :: ts` is the set of `ts` around `v`
together with the set of `ts` around `flipAt t v` (milestone 3). Do not peel the last round: `run` is
defined by its first. Find the closed form from that
recurrence: which bits of a member are free and which must equal `v`'s.

**R1 · `Finset.mem_filter`, `Finset.mem_univ`, `true_and`** change the **goal**: membership in
`Finset.univ.filter p` (all `a` with `p a`) becomes `p a`. `Finset.mem_filter` is
`a ∈ s.filter p ↔ a ∈ s ∧ p a`; with `s = Finset.univ` the first half is `True` (`Finset.mem_univ`), and
`true_and` drops it. Use `simp only [your def, Finset.mem_filter, Finset.mem_univ, true_and]`, also
`at h`. Placeholders: `{α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (a : α)`. `[Fintype α]`
means `α` is finite, as `Fin k → Bool` is. `[DecidablePred p]` means `p` can be evaluated; a predicate
built from `∀` over a finite type, `∈` on a list, `=` on `Bool`, `¬`, `∧` and `→` can.

| Before | After |
|---|---|
| `⊢ a ∈ Finset.filter p Finset.univ` | `⊢ p a` |

**R2 · `#eval e`** changes no goal: Lean prints the value of `e`. A filter over `Finset.univ` is
computable, so a sum over it prints. The guide prints `10101` for the sum of `10 ^ i` over the even `i : Fin 6`:
digit `i` is 1 exactly when `i` is in the set. `n.testBit j` is bit `j` of the number `n`, so
`fun j => n.val.testBit j` is the node of number `n`. The guide prints the nodes of 0–3 for k = 2:

```
[[false, false], [true, false], [false, true], [true, true]]
```

To test your `subcube` for k = 3, `ts = [0, 1]` and all 8 nodes:

```
#eval (List.finRange 8).map fun n =>
  let x : (Fin 3 → Bool) → ℕ := fun u => 10 ^ (∑ j : Fin 3, if u j then 2 ^ (j : ℕ) else 0)
  let v : Fin 3 → Bool := fun j => n.val.testBit j
  (run [0, 1] x v, ∑ u ∈ subcube [0, 1] v, x u)
```

`x u` is 10 to the power of the number of `u`, so digit d of a value counts node d's contribution. The
correct design prints the pairs `(1111, 1111)` for the nodes 0–3 and `(11110000, 11110000)` for 4–7.
Try other lists too.

---

## Part 2 · `flipAt_flipAt`

Statement: `flipAt t (flipAt t v) = v`. One `simp [flipAt]` proves it with R3 and R4.

**R3 · `Function.update_self`** changes the **goal**: an updated function read at the updated point gives
the new value, `Function.update f a b a = b`. Placeholders:
`{α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β)`. `[DecidableEq α]` means `=` on `α` can be
evaluated; `Fin k` qualifies.

| Before | After `rw [Function.update_self]` |
|---|---|
| `⊢ P (Function.update f a b a)` | `⊢ P b` |

**R4 · `Bool.not_not`, `Function.update_idem`, `Function.update_eq_self`** change the **goal**.
`Bool.not_not : (!!b) = b`. `Function.update_idem : update (update f a b) a c = update f a c`: the second
update at the same point wins. `Function.update_eq_self : update f a (f a) = f`: putting back the value
that is already there changes nothing. `simp` applies all three by itself. Placeholders:
`{α : Type} [DecidableEq α] (f : α → Bool) (a : α) (b : Bool)`.

| Before | After `rw [Bool.not_not]` | After `rw [Function.update_idem]` | After `rw [Function.update_eq_self]` |
|---|---|---|---|
| `⊢ P (Function.update (Function.update f a b) a !!f a)` | `⊢ P (Function.update (Function.update f a b) a (f a))` | `⊢ P (Function.update f a (f a))` | `⊢ P f` |

---

## Part 3 · `subcube_cons`

Statement, for `t ∉ ts`: `subcube (t :: ts) v = subcube ts v ∪ subcube ts (flipAt t v)`, and the two sets
are disjoint. With a filter design, after R5, R6, R1 and R7 the union half is an `↔` between your
predicate for `t :: ts` and the `∨` of your predicate for `ts` at `v` and at `flipAt t v`: a statement
about the bits of `u`. The case split is on bit `t` of `u`.

### Equations between finite sets

**R5 · `ext u`** changes the **goal and the context**: two finite sets are equal when they have the same
members (`Finset.ext`). Placeholders: `{α : Type} (s t : Finset α)`.

| Before | After |
|---|---|
| `⊢ s = t` | `u : α ⊢ u ∈ s ↔ u ∈ t` |

**R6 · `Finset.mem_union`** changes the **goal**: `a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t`. Placeholders:
`{α : Type} [DecidableEq α] (s t : Finset α) (a : α)`; `Fin k → Bool` has decidable `=`.

| Before | After |
|---|---|
| `⊢ P (a ∈ s ∪ t)` | `⊢ P (a ∈ s ∨ a ∈ t)` |

**R7 · `List.mem_cons`, `not_or`** change the **goal**. `List.mem_cons : a ∈ b :: l ↔ a = b ∨ a ∈ l` and
`not_or : ¬(p ∨ q) ↔ ¬p ∧ ¬q`, so `a ∉ b :: l` becomes a pair. Placeholders:
`{α : Type} (a b : α) (l : List α)`.

| Before | After `simp only [List.mem_cons, not_or]` |
|---|---|
| `⊢ P (a ∉ b :: l)` | `⊢ P (¬a = b ∧ a ∉ l)` |

### Case splits and choices

**R8 · `by_cases h : p`** changes the **goal list and the context**: two copies of the goal, one with
`h : p` and one with `h : ¬p`. Placeholders: `(p G : Prop)`. Here `p` is `u t = v t` or `j = t`.

| Before | After |
|---|---|
| `⊢ G` | `h : p ⊢ G`, `h : ¬p ⊢ G` |

**R9 · `left`, `right`** change the **goal**: to prove `A ∨ B`, commit to one side. Placeholders:
`(A B : Prop)`.

| Before | After `right` |
|---|---|
| `⊢ A ∨ B` | `⊢ B` |

**R10 · `subst h`** changes the **context and the goal**: with `h : j = t` between two variables, it
replaces `t` by `j` everywhere and removes `t` and `h`. Every hypothesis about `t` (such as `t ∉ ts`) is
now about `j`. Placeholders: `{α : Type} (j t : α) (P : α → α → Prop)`.

| Before | After |
|---|---|
| `h : j = t ⊢ P j t` | `⊢ P j j` |

**R11 · `Bool.eq_not`** is the lemma `a = !b ↔ ¬a = b`. `exact Bool.eq_not.mpr h` **closes** the goal
`a = !b` from `h : ¬a = b`: on `Bool`, "not equal to `b`" is "equal to `!b`". Placeholders: `(a b : Bool)`.

| Before | After `exact Bool.eq_not.mpr h` |
|---|---|
| `h : ¬a = b ⊢ a = !b` | no goal |

**R12 · `Function.update_of_ne`** changes the **goal**: away from the updated point the function is
unchanged, `a' ≠ a → Function.update f a b a' = f a'`. Write `rw [Function.update_of_ne hne]` with
`hne : a' ≠ a` (`¬a' = a` is the same thing). Placeholders:
`{α β : Type} [DecidableEq α] (f : α → β) (a a' : α) (b : β)`.

| Before | After |
|---|---|
| `⊢ P (Function.update f a b a')` | `⊢ P (f a')` |

**R13 · `rintro (h | h) j ⟨h1, h2⟩`** changes the **goal list and the context**: it introduces
an `∨` hypothesis as two cases, a variable, and an `∧` hypothesis as its two halves, in one line.
Placeholders: `{α : Type} (A B : Prop) (Q S G : α → Prop)`.

| Before | After |
|---|---|
| `⊢ A ∨ B → ∀ (j : α), Q j ∧ S j → G j` | `h : A, j : α, h1 : Q j, h2 : S j ⊢ G j`, `h : B, j : α, h1 : Q j, h2 : S j ⊢ G j` |

### Disjointness and contradictions

**R14 · `Finset.disjoint_left`** changes the **goal**: `Disjoint s t ↔ ∀ ⦃a⦄, a ∈ s → a ∉ t`. Since
`a ∉ t` is `a ∈ t → False`, `intro a h1 h2` then leaves `False`. Placeholders:
`{α : Type} (s t : Finset α)`.

| Before | After `rw [Finset.disjoint_left]` | After `intro a h1 h2` |
|---|---|---|
| `⊢ Disjoint s t` | `⊢ ∀ ⦃a : α⦄, a ∈ s → a ∉ t` | `a : α, h1 : a ∈ s, h2 : a ∈ t ⊢ False` |

**R15 · `h1.symm.trans h2`** is a term: `h1.symm : b = a` (`Eq.symm`), and `.trans h2` chains it with
`h2 : a = c` (`Eq.trans`) into `b = c`. Use it in `have h := …`, which changes the **context**.
Placeholders: `{α : Type} (a b c : α)`. Here `a` is bit `t` of `u`, which both groups pin.

| Before | After `have h := h1.symm.trans h2` |
|---|---|
| `h1 : a = b, h2 : a = c ⊢ G` | `h : b = c ⊢ G` |

**R16 · `rw [l] at h`** changes the **context**: it rewrites the hypothesis `h`, not the goal.
Placeholders: as in R3, with `(c : β)`.

| Before | After `rw [Function.update_self] at h` |
|---|---|
| `h : c = Function.update f a b a ⊢ G` | `h : c = b ⊢ G` |

**R17 · `simp at h`** **closes** the goal when `h` simplifies to `False`. `b = !b` is false for every
Boolean `b`, and `simp` knows it. Placeholders: `(b : Bool) (G : Prop)`.

| Before | After `simp at h` |
|---|---|
| `h : b = !b ⊢ G` | no goal |

---

## Part 4 · `sum_flip`

Statement: `∑ u ∈ subcube ts v, x (flipAt t u) = ∑ u ∈ subcube ts (flipAt t v), x u`. The map
`u ↦ flipAt t u` sends the set around `v` onto the set around the partner, and it is its own inverse
(milestone 2). That is a change of summation variable, R18. Prove first, for every centre `w`, that the
map sends `subcube ts w` into `subcube ts (flipAt t w)` (`key`). The backward direction is `key` at the
centre `flipAt t v`, followed by milestone 2 (R16).

**R18 · `Finset.sum_nbij' i j hi hj left_inv right_inv h`** changes the **goal list**: two sums are
equal if `i` maps `s` into `t`, `j` maps `t` into `s`, they are inverse to each other, and the summands
agree along `i`. `apply Finset.sum_nbij' i j` leaves those five goals in that order. Placeholders:
`{ι κ M : Type} [AddCommMonoid M] (s : Finset ι) (t : Finset κ) (f : ι → M) (g : κ → M) (i : ι → κ)
(j : κ → ι)`.

| Before | After `apply Finset.sum_nbij' i j` |
|---|---|
| `⊢ ∑ a ∈ s, f a = ∑ b ∈ t, g b` | `⊢ ∀ a ∈ s, i a ∈ t`, `⊢ ∀ a ∈ t, j a ∈ s`, `⊢ ∀ a ∈ s, j (i a) = a`, `⊢ ∀ a ∈ t, i (j a) = a`, `⊢ ∀ a ∈ s, f a = g (i a)` |

A worked reindexing on `Fin 6` is W3 at the end of Part 5.

---

## Part 5 · `run_eq_sum_subcube`

Statement, for `ts.Nodup`: `run ts x v = ∑ u ∈ subcube ts v, x u`. This is the invariant. The proof is
an induction on `ts`, and the induction hypothesis is used at another input: `run (t :: ts) x` is
`run ts (step t x)`. So it must be generalized over the input `x` and the node `v` (R19).

**R19 · `induction l generalizing b`** changes the **goal list and the context**: one goal for `[]` and
one for `a :: l`, and in the second the induction hypothesis is stated for every `b`. Lean names the new
variables `head✝ tail✝ tail_ih✝`. Name them yourself with
`induction l generalizing b with | nil => … | cons a l ih => …`, or with `case cons a l ih => …` after the
plain form. Placeholders: `{α β : Type} (P : List α → β → Prop) (l : List α) (b : β)`.

| Before | After |
|---|---|
| `l : List α, b : β ⊢ P l b` | `b : β ⊢ P [] b`, `tail_ih✝ : ∀ (b : β), P tail✝ b, b : β ⊢ P (head✝ :: tail✝) b` |

**R20 · `Finset.mem_singleton`, `funext_iff`** change the **goal**: `a ∈ {b} ↔ a = b`, and two functions
are equal iff they agree everywhere, `funext_iff : f = g ↔ ∀ x, f x = g x`. In the base case,
`ext u; simp [subcube, funext_iff]` proves `subcube [] v = {v}`. Placeholders:
`{α β : Type} [DecidableEq (α → β)] (u v : α → β)`.

| Before | After `rw [Finset.mem_singleton]` | After `rw [funext_iff]` |
|---|---|---|
| `⊢ u ∈ {v}` | `⊢ u = v` | `⊢ ∀ (x : α), u x = v x` |

**R21 · `rw [d]`** on a definition by pattern matching changes the **goal**: it rewrites with the equation
of `d` that matches, here `addAll (a :: l) b = addAll l (b + a)`. `rw [run]` does the same for `run`: on
`run [] b` it gives `b`, on `run (t :: ts) b` it gives `run ts (step t b)`. Placeholders:
`(a : ℕ) (l : List ℕ) (b : ℕ)`, with the guide's `addAll`.

| Before | After |
|---|---|
| `⊢ P (addAll (a :: l) b)` | `⊢ P (addAll l (b + a))` |

**R22 · `Finset.sum_singleton`** changes the **goal**: a sum over one element is that term,
`∑ x ∈ {a}, f x = f a`. Placeholders: `{ι M : Type} [AddCommMonoid M] (f : ι → M) (a : ι)`.

| Before | After |
|---|---|
| `⊢ P (∑ x ∈ {a}, f x)` | `⊢ P (f a)` |

**R23 · `List.nodup_cons`** is `(a :: l).Nodup ↔ a ∉ l ∧ l.Nodup`. With `rw … at h` it changes the
**context**. Placeholders: `{α : Type} (a : α) (l : List α)`.

| Before | After `rw [List.nodup_cons] at h` |
|---|---|
| `h : (a :: l).Nodup ⊢ G` | `h : a ∉ l ∧ l.Nodup ⊢ G` |

**R24 · `obtain ⟨h1, h2⟩ := h`** changes the **context**: a conjunction becomes its two halves. `h` may be
any term, such as a milestone applied to arguments: `obtain ⟨hcup, hdisj⟩ := subcube_cons ht v`.
Placeholders: `(A B G : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ⊢ G` | `h1 : A, h2 : B ⊢ G` |

**R25 · `unfold d`** changes the **goal**: it replaces `d` by its body everywhere, also under `∑`. `rw [d]`
cannot do that when the argument of `d` is the summation variable. Placeholders: `{ι : Type}
(s : Finset ι) (f : ι → ℤ)`, with the guide's `twice f u = f u + f u`. In the exercise, `unfold step`.

| Before | After |
|---|---|
| `⊢ P (∑ u ∈ s, twice f u)` | `⊢ P (∑ u ∈ s, (f u + f u))` |

**R26 · `Finset.sum_add_distrib`** changes the **goal**: the sum of a `+` is the `+` of the sums.
Placeholders: `{ι M : Type} [AddCommMonoid M] (s : Finset ι) (f g : ι → M)`. Lean renames the bound
variable to `x`; that changes nothing.

| Before | After |
|---|---|
| `⊢ P (∑ i ∈ s, (f i + g i))` | `⊢ P (∑ x ∈ s, f x + ∑ x ∈ s, g x)` |

**R27 · `Finset.sum_union`** is `Disjoint s t → ∑ x ∈ s ∪ t, f x = ∑ x ∈ s, f x + ∑ x ∈ t, f x`. Right
to left, `rw [← Finset.sum_union hd]` changes the **goal**: two sums become one over the union.
Placeholders: `{ι M : Type} [DecidableEq ι] [AddCommMonoid M] (s t : Finset ι) (f : ι → M)
(hd : Disjoint s t)`.

| Before | After `rw [← Finset.sum_union hd]` |
|---|---|
| `⊢ P (∑ x ∈ s, f x + ∑ x ∈ t, f x)` | `⊢ P (∑ x ∈ s ∪ t, f x)` |

In the cons case, after `rw [run, ih hnd]` and `unfold step`, the chain
`rw [Finset.sum_add_distrib, sum_flip, ← Finset.sum_union hdisj, ← hcup]` turns the left side into the
right side, and `rw` closes the goal.

### Worked combinations (W1–W3, on objects that are not the exercise's)

**W1: an accumulator needs `generalizing`.** `addAll l b = b + l.sum`. The step is
`addAll (a :: l) b = addAll l (b + a)`, so the hypothesis is needed at `b + a`. With
`induction l generalizing b with`, `rw [addAll, ih (b + a)]` fits; without `generalizing`, `ih` is about
`b` only and nothing fits.

```lean-goal
⊢ addAll l b = b + l.sum
```

**W2: a sum over `Fin 6` split into two halves.** Prove the union (`ext i`, R1 and R6, then `omega`) and
the disjointness (R14, R1 at the two hypotheses, `omega`) as `have`s, then
`rw [← Finset.sum_union hdisj, ← hcup]` (R27):

```lean-goal
⊢ ∑ i, f i = ∑ i with ↑i < 3, f i + ∑ i with 3 ≤ ↑i, f i
```

**W3: a reindexing on `Fin 6`.** `Fin.rev i` is `5 − i`, its own inverse, and it maps the lower half
`{0, 1, 2}` onto the upper half. After `apply Finset.sum_nbij' Fin.rev Fin.rev` the first goal is a
membership statement, which R1 and `omega` close:

```lean-goal
⊢ ∑ i with ↑i < 3, f i.rev = ∑ i with 3 ≤ ↑i, f i
⊢ ∀ a ∈ {i | ↑i < 3}, a.rev ∈ {i | 3 ≤ ↑i}
```

The inverse goals are `Fin.rev_rev`; the last goal, `∀ a ∈ {i | ↑i < 3}, f a.rev = f a.rev`, is `rfl`.

---

## Part 6 · `run_allreduce`

Statement: if `ds.Nodup` and every dimension is in `ds`, then `run ds x v = ∑ u, x u`. With milestone 5
it remains to see that the subcube of such a list is every node, `Finset.univ`: every node passes
the filter.

**R28 · `Finset.filter_true_of_mem`** is `(∀ x ∈ s, p x) → s.filter p = s`. `apply` changes the **goal**
to that hypothesis. With your filter `subcube`, `apply` unfolds the name by itself. Placeholders:
`{α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p]`.

| Before | After `apply Finset.filter_true_of_mem` |
|---|---|
| `⊢ Finset.filter p s = s` | `⊢ ∀ x ∈ s, p x` |

**R29 · `absurd h hn`** **closes** any goal from `h : a` and `hn : ¬a`. Here `hall j : j ∈ ds` and
`hj : j ∉ ds`. Placeholders: `(a G : Prop)`.

| Before | After `exact absurd h hn` |
|---|---|
| `h : a, hn : ¬a ⊢ G` | no goal |

---

## Part 7 · `warp_allreduce`

Statement: `Fintype.card (Fin 5 → Bool) = 32`, and `run [4, 3, 2, 1, 0] x v = ∑ u, x u` for every input
`x` over `ℤ` and lane `v`. The list is the CUDA loop `o = 16, 8, 4, 2, 1`.

**R30 · `Fintype.card_fun`** changes the **goal**: the number of functions `α → β` is
`card β ^ card α`. `simp` applies it, then counts `Bool` (2) and `Fin m` (m) and computes the power, so
`simp` alone closes a goal like `Fintype.card (Fin 3 → Bool) = 8`. Placeholders: `(P : ℕ → Prop)`.

| Before | After `rw [Fintype.card_fun]` |
|---|---|
| `⊢ P (Fintype.card (Fin 3 → Bool))` | `⊢ P (Fintype.card Bool ^ Fintype.card (Fin 3))` |

**R31 · `decide` on list facts** **closes** `l.Nodup` and `∀ t : Fin m, t ∈ l` for a literal list `l`:
both can be evaluated. Inside a term, write `(by decide)` where a proof of such a fact is an argument:
`exact hQ [2, 0, 1] (by decide) (by decide)`.

| Before | After `decide` |
|---|---|
| `⊢ [2, 0, 1].Nodup ∧ ∀ (t : Fin 3), t ∈ [2, 0, 1]` | no goal |

---

## Part 8 · `offset_loop_bugs`

Statement: each of `run [4, 3, 2, 1]` (the loop `o > 1`, which never runs offset 1) and
`run [4, 3, 2, 1, 1]` (offset 2 twice) misses the sum for some input and lane. You choose the inputs
and lanes (TACTIC_STATES `refine ⟨x, ?_⟩`, nested: `refine ⟨⟨x₁, v₁, ?_⟩, ⟨x₂, v₂, ?_⟩⟩`). Then nothing
in the goal is a variable, and `decide` evaluates it. Find the inputs with `#eval` (R2) first:
`#eval (run [4, 3, 2, 1] x₁ (fun _ => false), run [4, 3, 2, 1, 1] x₁ (fun _ => false), ∑ u, x₁ u)` for a
candidate `x₁`, so you see both lists at once. Give `x₁` its type first, `let x₁ : (Fin 5 → Bool) → ℤ := …`
(as in R2): with an inline `fun _ => (1 : ℤ)` Lean cannot infer `k` and stops at "typeclass instance
problem is stuck". At lane 0 no single input catches both bugs: the constant input `fun _ => 1` prints
`(16, 32, 32)`, and the one-hot input (1 at lane 0, 0 elsewhere) prints `(1, 2, 1)`. So the missing round
needs the constant input, and the repeated round the one-hot (see Traps).

**R32 · `decide` on a closed `≠`** **closes** it by evaluating both sides, sums over `Fin m → Bool` and
`if u = fun _ => false` included. The values must be in a type whose `=` can be evaluated: `ℤ` works,
`ℝ` does not.

| Before | After `decide` |
|---|---|
| `⊢ (∑ u, if u = fun x => false then 1 else 0) ≠ 2` | no goal |

---

## Traps

- The three spec theorems end in `:=`, and the hole is the `sorry` after `-- END SPEC`. Replace it with
  `by` and indented tactics. Without `by`, Lean reads the first tactic as a term: "Unknown identifier
  `rw`" or "Unknown identifier `refine`".
- `induction ts` without `generalizing x v` gives a hypothesis about the original `x` only. The step
  needs it at `step t x`, so `rw [ih hnd]` fails with "Did not find an occurrence of the pattern
  run ts x v" (W1).
- `rw [step]` cannot unfold `step t x u` under `∑ u ∈ …` (the `u` is bound): "Failed to rewrite using
  equation theorems for `step`". Use `unfold step` (R25).
- `subst hjt` with `hjt : j = t` removes `t`, not `j`: afterwards `ht` reads `j ∉ ts` (R10).
- `rw [flipAt]` rewrites one instance. With `flipAt t u` and `flipAt t w` in the same goal, unfold both
  with `simp only [flipAt, …]`.
- No single input at lane 0 catches both bugs. Use one input per bug:
  - missing round `[4, 3, 2, 1]`: the constant input `fun _ => 1` (16 at every lane against 32). The
    one-hot input (1 at lane 0, 0 elsewhere) read at lane 0 does NOT catch it: lane 0 gets the sum over
    its own subcube, which contains lane 0, so 1 = 1, and `decide` reports "proved that the proposition
    … ≠ … is false". (Read at a lane whose bit 0 differs from lane 0's, the one-hot gives 0 ≠ 1.)
  - repeated round `[4, 3, 2, 1, 1]`: the one-hot input at lane 0, read at lane 0 (2 against 1). The
    constant input does NOT catch it: `run [4, 3, 2, 1, 1] (fun _ => 1)` is 32 at every lane, the right
    sum, because the double count and the missing half cancel out on equal values.

  Run the R2 `#eval` on both lists before you write the `decide` proof.
- `./check lean H193` prints only the last 25 lines of Lean's output. On a FAIL those are the checker's
  own `#print` dumps of the spec definitions (`def H193.step … (b v) (b (@H193.flipAt k t v))`), and the
  real error (`problem.lean:<line>:<col>: error: …`) is cut off above them. Run `./check -v lean H193`
  to see every line, or read the error in the infoview. With `-v` the PASS/FAIL verdict and the
  `#eval` output come FIRST and the long `#print` dumps LAST, so `./check -v lean H193 | tail` hides
  the verdict: read the head, or `./check -v lean H193 | grep -E 'PASS|FAIL|TODO|error'`.
- `decide` needs values in `ℤ` (or `ℕ`), not `ℝ`; that is why the warp statements are over `ℤ`.
- A predicate in `Finset.univ.filter` must be decidable. Build it from the pieces R1 lists; an `∃` over `ℕ` fails with "failed to synthesize instance of type
  class DecidablePred".

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the set of all `u` with `p u` | `Finset.univ.filter fun u => p u` | R1 |
| membership in a filter → predicate | `simp only [d, Finset.mem_filter, Finset.mem_univ, true_and]` | R1 |
| test a design | `#eval (List.finRange 8).map fun n => …` with `x u = 10 ^ (number of u)` | R2 |
| bit `j` of the number `n` | `n.testBit j` | R2 |
| `update f a b` at `a` / away from `a` | `Function.update_self` / `Function.update_of_ne h` | R3, R12 |
| two updates at one point | `simp` (`Bool.not_not`, `update_idem`, `update_eq_self`) | R4 |
| set equation → membership | `ext u` | R5 |
| `∈ ∪`, `∉ t :: ts` | `Finset.mem_union`; `List.mem_cons, not_or` | R6, R7 |
| case on a fact | `by_cases h : p` | R8 |
| pick a side of `∨` | `left` / `right` | R9 |
| replace a variable by an equal one | `subst h` | R10 |
| `¬a = b` → `a = !b` | `Bool.eq_not.mpr h` | R11 |
| several intros with `∨`, `∧` | `rintro (h \| h) j ⟨h1, h2⟩` | R13 |
| disjointness → a common element is absurd | `rw [Finset.disjoint_left]; intro a h1 h2` | R14 |
| chain two equations | `h1.symm.trans h2` | R15 |
| rewrite a hypothesis | `rw [l] at h` | R16 |
| `h : b = !b` closes the goal | `simp at h` | R17 |
| change of summation variable | `apply Finset.sum_nbij' i j` (5 goals) | R18 |
| induction for every input | `induction ts generalizing x v with \| nil => … \| cons t ts ih => …` | R19 |
| `u ∈ {v}`, function equality | `Finset.mem_singleton`, `funext_iff` | R20 |
| one equation of a recursive def | `rw [run]` | R21 |
| sum over `{a}` | `Finset.sum_singleton` | R22 |
| no duplicates in `t :: ts` | `rw [List.nodup_cons] at h` | R23 |
| split `∧` | `obtain ⟨h1, h2⟩ := h` | R24 |
| unfold under `∑` | `unfold d` | R25 |
| sum of `+` | `Finset.sum_add_distrib` | R26 |
| two sums → one over the union | `rw [← Finset.sum_union hd]` | R27 |
| filter of an always-true predicate | `apply Finset.filter_true_of_mem` | R28 |
| `a` and `¬a` | `absurd h hn` | R29 |
| count `Fin m → Bool` | `simp` (`Fintype.card_fun`) | R30 |
| `Nodup`, membership of a literal list | `decide`, `(by decide)` | R31 |
| closed `≠` over `ℤ` | `decide` | R32 |
| see the state | infoview | |
