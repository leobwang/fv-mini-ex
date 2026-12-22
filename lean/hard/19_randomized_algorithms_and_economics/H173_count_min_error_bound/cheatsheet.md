# H173 · Count-min error bound with a random hash: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). M293 (count-min never underestimates) is a good warm-up: it
uses the same counters, with fixed hash functions. **New here:** averages over a finite type of functions,
sums over lists and over finite types, counting by a bijection, overwriting one value of a function
(`Function.update`), and inequalities between fractions in `ℝ`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`/`refine`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before and
after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[Fintype α]` is a
  requirement on `α` (a *type class*). `[Fintype α]` means that α is finite, and `[DecidableEq α]` that equality
  can be computed. `Fin n` meets both, and so does the type `U → Fin w` of all hash functions when `U` does.
  `[Decidable A]` and `[DecidablePred p]` mean that Lean can decide the condition, as `if` and `filter` need.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `counter h s x` | how many items of the stream (list) `s` the hash function `h` sends to the column of `x` |
| `↑(counter h s x) - ↑(List.count x s)` | the excess: how far the counter is above the true count of `x`, because of collisions |
| `E X`, with `X : (U → Fin w) → ℝ` | the average of `X h` over all functions `h : U → Fin w` (`U` is finite) |
| `Pr A`, with `A : (U → Fin w) → Prop` | the fraction of all functions `h : U → Fin w` for which `A h` holds |
| `↑n` with `n : ℕ`, in `ℝ` | the number `n` cast into the reals |
| `List.countP p l` | how many items of the list `l` pass the test `p` |
| `List.count x l` | how many times `x` occurs in `l` |
| `List.filter p l` | the items of `l` that pass `p`, in order |
| `(List.map f l).sum` | the sum of `f a` over the items `a` of `l` |
| `decide A`, `a == b` | the condition `A`, or `a = b`, as a `Bool` |
| `∑ h, X h` | the sum of `X h` over all elements `h` of a finite type |
| `Finset.univ` | the finite set of all elements of a finite type |
| `{h \| A h}`, `Finset.filter A Finset.univ` | the finite set of the elements `h` with `A h` |
| `s.card`, `Fintype.card α` | the number of elements of the finite set `s`, of the finite type `α` |
| `s ×ˢ t` | the set of pairs `(a, b)` with `a ∈ s` and `b ∈ t`; type `\xs` |
| `↑s` with `s : Finset α` | the finite set `s` seen as a `Set α` |
| `Set.MapsTo i ↑s ↑t` | `i` sends every element of `s` into `t` |
| `Set.LeftInvOn j i ↑s` | `j (i a) = a` for every `a ∈ s` |
| `Set.RightInvOn j i ↑t` | `i (j b) = b` for every `b ∈ t` |
| `Function.update f a v` | the function `f`, except that its value at `a` is `v` |
| `n • t` | `t` added `n` times |
| `(fun p => …) q` | a function applied to `q`; `simp` puts `q` in the place of `p` |
| `[NeZero w]` | the assumption `w ≠ 0`, found by Lean without a name |

---

## Part 1 · `excess_eq` (milestone 1)

Statement: `counter h s x - s.count x`, in `ℝ`, is the sum over the items `y ≠ x` of the stream of 1 if `y`
collides with `x` and 0 if not. In the milestones, `sorry` stands after `by`: put the tactics in its place.

**R1 · `unfold D`** changes the **goal**: a defined name becomes its body. Placeholders: `countSmall`, defined by
`def countSmall (l : List ℕ) : ℕ := l.countP fun a => a < 10`.

| Before | After |
|---|---|
| `⊢ P (countSmall l)` | `⊢ P (List.countP (fun a => decide (a < 10)) l)` |

**R2 · `induction l with …`** changes the **goal list and the context**: one goal for `[]` and one for `a :: l`,
which also gets the induction hypothesis `ih`. Placeholders: `{α : Type} (Q : List α → Prop) (l : List α)`.

```lean
induction l with
| nil => …
| cons a l ih => …
```

| Before | After (`nil`) | After (`cons`) |
|---|---|---|
| `⊢ Q l` | `⊢ Q []` | `ih : Q l ⊢ Q (a :: l)` |

**R3 · `rw [List.countP_cons]`** changes the **goal**: the first item is counted separately. Placeholders:
`{α : Type} (p : α → Bool) (a : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.countP p (a :: l))` | `⊢ P (List.countP p l + if p a = true then 1 else 0)` |

**R4 · `rw [List.count_cons]`** changes the **goal**: the same for the number of occurrences of `b`.
Placeholders: `{α : Type} [DecidableEq α] (a b : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.count b (a :: l))` | `⊢ P (List.count b l + if (a == b) = true then 1 else 0)` |

**R5 · `by_cases hA : A`** changes the **goal list and the context**: one goal where `A` holds, one where it does
not. Placeholders: `(A G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `hA : A ⊢ G`, `hA : ¬A ⊢ G` |

**R6 · `rw [List.filter_cons_of_neg ha]`** changes the **goal**: the filter drops the first item, which fails the
test. In your goal the test is `a ≠ x`, and `(by simp [hy])` proves `ha` from what you know. Placeholders:
`{α : Type} (p : α → Bool) (a : α) (l : List α) (ha : ¬p a = true)`.

| Before | After |
|---|---|
| `⊢ P (List.filter p (a :: l))` | `⊢ P (List.filter p l)` |

**R7 · `rw [List.filter_cons_of_pos ha]`** changes the **goal**: the filter keeps the first item, which passes the
test. Placeholders: as in R6, but `(ha : p a = true)`.

| Before | After |
|---|---|
| `⊢ P (List.filter p (a :: l))` | `⊢ P (a :: List.filter p l)` |

**R8 · `rw [List.map_cons, List.sum_cons]`** changes the **goal**: the first term leaves a list sum. Placeholders:
`{α : Type} (f : α → ℝ) (a : α) (l : List α)`.

| Before | After `rw [List.map_cons]` | After `rw [List.sum_cons]` |
|---|---|---|
| `⊢ P (List.map f (a :: l)).sum` | `⊢ P (f a :: List.map f l).sum` | `⊢ P (f a + (List.map f l).sum)` |

**R9 · `simp [hA]`** changes the **goal**, and often closes it: it decides every `if` whose condition follows from
`hA`, removes `decide`, and moves the cast `↑` inside `+`. Give it all the case hypotheses you have. Placeholders:
`(A : Prop) [Decidable A] (n : ℕ) (hA : A)`.

| Before | After |
|---|---|
| `⊢ P ↑(n + if decide A = true then 1 else 0)` | `⊢ P (↑n + 1)` |

---

## Part 2 · `collide` (milestone 2)

Statement: for `y ≠ x`, `w` times the number of hash functions with `h y = h x` is the number of all hash
functions. In other words, one hash function in `w` makes `y` and `x` collide.

**Finding the two maps.** One side holds pairs of a column `k : Fin w` and a colliding hash `h`; the other holds all
hash functions. Forward: `h y` is only a copy of `h x`, so which value of `h` can you overwrite without losing
anything, and what do you store there? Back, from any `g`: which column must you write down before you change `g`,
and which value makes the changed `g` collide?

### Equal sizes by two maps

**R10 · `refine Finset.card_nbij' i j ?_ ?_ ?_ ?_`** changes the **goal list**: two finite sets have the same size
if `i` and `j` go back and forth between them and undo each other. Prove each `?_` with its own `·` block.
Placeholders: `{α β : Type} (s : Finset α) (t : Finset β) (i : α → β) (j : β → α)`.

| Before | After (maps) | After (undo each other) |
|---|---|---|
| `⊢ s.card = t.card` | `⊢ Set.MapsTo i ↑s ↑t`, `⊢ Set.MapsTo j ↑t ↑s` | `⊢ Set.LeftInvOn j i ↑s`, `⊢ Set.RightInvOn j i ↑t` |

**R11 · `intro b hb`, then `simp`** changes the **goal and the context**. All four goals of R10 start with a
hidden "for every element of the set", so `intro` works on each. `simp` then reduces a membership to the condition
that the element has to meet. Placeholders: `{α β : Type} [Fintype α] [Fintype β] (p : α → Prop) (t : Finset β)
(j : β → α × β)`.

| Before | After `intro b hb` | After `simp` |
|---|---|---|
| `⊢ Set.MapsTo j ↑t ↑(Finset.filter p Finset.univ ×ˢ Finset.univ)` | `hb : b ∈ ↑t ⊢ j b ∈ ↑(Finset.filter p Finset.univ ×ˢ Finset.univ)` | `⊢ p (j b).1` |

**R12 · `have h' : T := by simpa using hm`** changes the **context**: it states the condition hidden in the
membership `hm`. `simpa using hm` simplifies `hm` and `T` until they agree. Placeholders:
`(p : β → Prop) (q : α × β)`; here `T` is `p q.2`.

| Before | After |
|---|---|
| `hm : q ∈ ↑(Finset.univ ×ˢ Finset.filter p Finset.univ) ⊢ G` | `h' : p q.2 ⊢ G` |

### Overwriting one value

`simp` applies R13 and R15 by itself. For R14 it needs the `≠`, in the direction shown there.

**R13 · `Function.update_self`** changes the **goal**: at the overwritten place, the value is the new one.
Placeholders: `{α β : Type} [DecidableEq α] (f : α → β) (a : α) (v : β)`.

| Before | After |
|---|---|
| `⊢ P (Function.update f a v a)` | `⊢ P v` |

**R14 · `Function.update_of_ne hb`** changes the **goal**: at any other place, the value is the old one.
Placeholders: as in R13, and `(b : α) (hb : b ≠ a)`. `h.symm` turns `h : a ≠ b` into `b ≠ a`.

| Before | After |
|---|---|
| `hb : b ≠ a ⊢ P (Function.update f a v b)` | `hb : b ≠ a ⊢ P (f b)` |

**R15 · `Function.update_idem`, `Function.update_eq_self`** change the **goal**. Of two overwrites at the same
place, only the later one counts, and writing back the value that is already there changes nothing. Placeholders:
as in R13.

| Before | After `rw [Function.update_idem]` | After `rw [Function.update_eq_self]` |
|---|---|---|
| `⊢ P (Function.update (Function.update f a v) a (f a))` | `⊢ P (Function.update f a (f a))` | `⊢ P f` |

### From sizes to numbers

Use R16–R18 on your fact: `rw [… ] at h1`.

**R16 · `rw [Finset.card_product]`** changes the **goal**: the size of a set of pairs is the product of the sizes.
Placeholders: `{α β : Type} (s : Finset α) (t : Finset β)`.

| Before | After |
|---|---|
| `⊢ P (s ×ˢ t).card` | `⊢ P (s.card * t.card)` |

**R17 · `rw [Finset.card_univ]`** changes the **goal**: the size of the set of all elements is the size of the
type. One `rw` handles one type; write the lemma twice for two types. Placeholders: `{α : Type} [Fintype α]`.

| Before | After |
|---|---|
| `⊢ P Finset.univ.card` | `⊢ P (Fintype.card α)` |

**R18 · `rw [Fintype.card_fin]`** changes the **goal**: `Fin n` has `n` elements. Placeholders: `(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (Fintype.card (Fin n))` | `⊢ P n` |

### Worked combinations

**W1: a size by a bijection.** There are `n` pairs `(a, b)` of elements of `Fin n` with `a = b`. State the fact
`h1` about two sizes and prove it with R10, R11 and R12. Then turn `h1` into numbers with R17 and R18:

```lean-goal
⊢ {p | p.1 = p.2}.card = n
```

| After the fact | After R17 → R18 `at h1` |
|---|---|
| `h1 : {p \| p.1 = p.2}.card = Finset.univ.card ⊢ {p \| p.1 = p.2}.card = n` | `h1 : {p \| p.1 = p.2}.card = n ⊢ {p \| p.1 = p.2}.card = n` |

**W2: the size of a set of pairs.** `Finset.univ` alone does not say of which type. Inside a product, write the type
after a colon, in brackets: `((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ.filter p)).card`. Placeholders:
`{β : Type} [Fintype β] (n : ℕ) (p : β → Prop)`. The left side after R16, R17 and R18, one at a time (the last
`rw` closes the goal):

```lean-goal
⊢ (Finset.univ ×ˢ Finset.filter p Finset.univ).card = n * (Finset.filter p Finset.univ).card
⊢ Finset.univ.card * (Finset.filter p Finset.univ).card = n * (Finset.filter p Finset.univ).card
⊢ Fintype.card (Fin n) * (Finset.filter p Finset.univ).card = n * (Finset.filter p Finset.univ).card
```

**W3: `simp` on `Function.update`.** `simp` alone proves that overwriting `f` at `a` and then writing back `f a`
gives `f`. For the value at another place `b`, with `hab : a ≠ b`, it needs `simp [hab.symm]`.

---

## Part 3 · `expected_collisions` (milestone 3)

Statement: if every item of the list `L` is different from `x`, the expected number of items of `L` that collide
with `x` is `L.length / w`. By linearity, each item contributes `1 / w`.

### Linearity

**R19 · `hl a List.mem_cons_self`, `hl b (List.mem_cons_of_mem a hb)`** change the **context**: a fact about all
items of `a :: l` gives one about `a` and one about all items of `l`. The second is what your `ih` asks for:
`ih fun b hb => …`. Placeholders: `{α : Type} (Q : α → Prop) (a : α) (l : List α)`.

| Before | After |
|---|---|
| `hl : ∀ b ∈ a :: l, Q b ⊢ G` | `ha : Q a, hl' : ∀ b ∈ l, Q b ⊢ G` |

**R20 · `simp only [e]`** changes the **goal**: it rewrites with `e` everywhere, also under `fun h => …` and `∑`,
where `rw` cannot reach. It accepts definitions too (`simp only [E]`). `at ih' ⊢` applies it to a hypothesis and
to the goal. Placeholders: `{α : Type} [Fintype α] (f g : α → ℝ) (e : ∀ a, f a = g a)`.

| Before | After |
|---|---|
| `⊢ P (∑ a, f a)` | `⊢ P (∑ x, g x)` |

**R21 · `rw [Finset.sum_add_distrib]`** changes the **goal**: a sum of sums becomes two sums. Placeholders:
`{α : Type} [Fintype α] (f g : α → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ a, (f a + g a))` | `⊢ P (∑ x, f x + ∑ x, g x)` |

**R22 · `rw [add_div]`** changes the **goal**: it splits a fraction. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P ((a + b) / c)` | `⊢ P (a / c + b / c)` |

**R23 · `rw [Finset.sum_boole]`** changes the **goal**: a sum of 1s and 0s counts the 1s. Placeholders:
`{α : Type} [Fintype α] (p : α → Prop) [DecidablePred p]`.

| Before | After |
|---|---|
| `⊢ P (∑ a, if p a then 1 else 0)` | `⊢ P ↑{x \| p x}.card` |

**W4: linearity over a list.** Every bill `b` of the list `l` is split among `n` guests, and guest `g` pays the
share `c g` of it. The average payment, by induction on `l`. In the `cons` case, R20 with the lemmas of R8 opens
both sums:

```lean-goal
⊢ (∑ g, (List.map (fun b => b * c g) l).sum) / ↑n = l.sum * ((∑ g, c g) / ↑n)
```

### Compare term by term

**R24 · `rw [List.length_cons, Nat.cast_add_one]`** changes the **goal**: the length of `a :: l`, with the cast
moved inside. Placeholders: `{α : Type} (a : α) (l : List α)`.

| Before | After `rw [List.length_cons]` | After `rw [Nat.cast_add_one]` |
|---|---|---|
| `⊢ P ↑(a :: l).length` | `⊢ P ↑(l.length + 1)` | `⊢ P (↑l.length + 1)` |

**R25 · `rw [add_comm]`** changes the **goal**: it swaps the two terms of the first sum it meets, here the one on
the left. Placeholders: `(a b c d : ℝ)`.

| Before | After |
|---|---|
| `⊢ a + b = c + d` | `⊢ b + a = c + d` |

**R26 · `congr 1`** changes the **goal**: to prove `a + b = a + c`, prove `b = c`. It compares the two sides
position by position, so equal terms must stand in the same position. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ a + b = a + c` | `⊢ b = c` |

### Facts in `ℝ`, then cross-multiply

**R27 · `exact_mod_cast e`** **closes** a goal in `ℝ` with the same fact `e` in `ℕ`. Use it in a `have` whose type
you write in `ℝ`: `have hc : (w : ℝ) * … = … := by exact_mod_cast …`. Placeholders:
`(a b c : ℕ) (e : a * b = c)`.

| Before | After |
|---|---|
| `⊢ ↑a * ↑b = ↑c` | closed |

**R28 · `Nat.cast_ne_zero.2`, `Nat.cast_pos.2`** change the **context**: `≠ 0` and `0 <` facts in `ℕ` become facts in
`ℝ`. `NeZero.ne n` and `NeZero.pos n` come from `[NeZero n]`, `Fintype.card_ne_zero` says that a nonempty finite
type has elements, and `List.length_pos_iff.2 hl` turns `hl : l ≠ []` into `0 < l.length`. Lean finds by itself that
`U → Fin w` is nonempty: by `[NeZero w]`, `Fin w` has an element. Placeholders:
`(n : ℕ) [NeZero n] {α : Type} [Fintype α] [Nonempty α] (l : List α)`.

| Write | New fact |
|---|---|
| `have h1 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)` | `h1 : ↑n ≠ 0 ⊢ G` |
| `have h2 : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero` | `h2 : ↑(Fintype.card α) ≠ 0 ⊢ G` |
| `have h3 : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)` | `h3 : 0 < ↑n ⊢ G` |
| `have h4 : (0 : ℝ) < l.length := Nat.cast_pos.2 (List.length_pos_iff.2 hl)` | `h4 : 0 < ↑l.length ⊢ G` |

**R29 · `rw [div_eq_div_iff hb hd]`** changes the **goal**: it cross-multiplies an equation of fractions.
Placeholders: `(a b c d : ℝ) (hb : b ≠ 0) (hd : d ≠ 0)`.

| Before | After |
|---|---|
| `⊢ a / b = c / d` | `⊢ a * d = c * b` |

`linarith` then closes the goal from the fact of milestone 2. It treats a product such as `↑w * ↑(…).card` as one
unknown, in any order of the factors.

---

## Part 4 · `markov_finite` (milestone 4)

Statement (Markov's inequality): if `X h ≥ 0` for every `h` and `t > 0`, then `Pr (t ≤ X h) ≤ E X / t`.

### The inequality without fractions

**R30 · `rw [← nsmul_eq_mul]`** changes the **goal**: `n` times `t` is written as `n • t`, the form that R32 uses.
Placeholders: `(n : ℕ) (t : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (↑n * t)` | `⊢ P (n • t)` |

**R31 · `refine le_trans h1 ?_`** changes the **goal**: with `h1 : a ≤ b` it is enough to prove `b ≤ c`. `h1` can be
a lemma with its arguments. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `h1 : a ≤ b ⊢ a ≤ c` | `h1 : a ≤ b ⊢ b ≤ c` |

**R32 · `Finset.card_nsmul_le_sum s f t`** changes the **goal**: if every term is at least `t`, the sum is at least
`s.card • t`. As the `h1` of R31, write `(Finset.card_nsmul_le_sum _ f t fun a ha => …)`. Placeholders:
`{α : Type} (s : Finset α) (f : α → ℝ) (t : ℝ)`.

| Before | After |
|---|---|
| `⊢ s.card • t ≤ ∑ a ∈ s, f a` | `⊢ ∀ x ∈ s, t ≤ f x` |

**R33 · `Finset.mem_filter`** changes the **goal**: membership in a filtered set is membership and the condition.
As a term, `(Finset.mem_filter.1 ha).2` is the condition, for `ha : a ∈ s.filter p`. Placeholders:
`{α : Type} (s : Finset α) (p : α → Prop) (a : α)`.

| Before | After |
|---|---|
| `⊢ P (a ∈ Finset.filter p s)` | `⊢ P (a ∈ s ∧ p a)` |

**R34 · `refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_`** changes the **goal list**: a sum over a smaller set is
at most the sum over a larger one if the extra terms are `≥ 0`. `Finset.filter_subset _ _` proves the first goal
for a filtered set. Placeholders: `{α : Type} (s t : Finset α) (f : α → ℝ)`.

| Before | After |
|---|---|
| `⊢ ∑ a ∈ s, f a ≤ ∑ a ∈ t, f a` | `⊢ s ⊆ t`, `⊢ ∀ i ∈ t, i ∉ s → 0 ≤ f i` |

### Back to fractions

**R35 · `rw [div_right_comm]`** changes the **goal**: it swaps two divisions. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a / b / c)` | `⊢ P (a / c / b)` |

**R36 · `gcongr`** changes the **goal**: both sides have the same shape, so only the parts that differ are compared.
It proves the side condition `0 ≤ ↑n` by itself. Placeholders: `(a b : ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ a / ↑n ≤ b / ↑n` | `⊢ a ≤ b` |

**R37 · `rw [le_div_iff₀ hc]`** changes the **goal**: it moves a positive divisor to the other side. Type `₀` as
`\0`. Placeholders: `(a b c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `⊢ a ≤ b / c` | `⊢ a * c ≤ b` |

---

## Part 5 · `expected_excess`

Statement: `E (counter h s x - s.count x) = (s.length - s.count x) / w`. Each of the
`s.length - s.count x` items other than `x` collides with `x` with probability `1 / w`. Replace `sorry` with `by`,
and write the tactics indented below it. Milestones 1 and 3 do most of the work: R20 with `excess_eq`, then
`rw` with `expected_collisions`. What is left is the length of the filtered list.

**R38 · `rw [← List.countP_eq_length_filter]`** changes the **goal**: the length of a filtered list is a count.
Placeholders: `{α : Type} (p : α → Bool) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.filter p l).length` | `⊢ P (List.countP p l)` |

**R39 · `rw [List.length_eq_countP_add_countP p]`** changes the **goal**: every item passes the test `p` or fails it.
Give the test, since it does not occur in the goal: `(· == x)` is the test "equals x". Placeholders: as in R38.

| Before | After |
|---|---|
| `⊢ P l.length` | `⊢ P (List.countP p l + List.countP (fun a => decide ¬p a = true) l)` |

**R40 · `rw [List.count]`** changes the **goal**: `count b` is by definition the count of the test "equals b".
Placeholders: `{α : Type} [DecidableEq α] (b : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.count b l)` | `⊢ P (List.countP (fun x => x == b) l)` |

**R41 · `rw [Nat.cast_add, add_sub_cancel_left]`** changes the **goal**: the cast moves inside `+`, and `↑m` cancels.
Placeholders: `(m n : ℕ)`.

| Before | After `rw [Nat.cast_add]` | After `rw [add_sub_cancel_left]` |
|---|---|---|
| `⊢ P (↑(m + n) - ↑m)` | `⊢ P (↑m + ↑n - ↑m)` | `⊢ P ↑n` |

**W5: a lemma with a condition, used by `rw`.** `expected_collisions` needs the list and a proof `hL` about its
items. Write `_` for an argument that `rw` can read off the goal, and `(by simp)` for the proof: `simp` knows that
every item of a filtered list passes the test. If you leave both out, `rw` adds the condition as a second goal.
Example, for `lem : ∀ l, (∀ a ∈ l, a < 10) → f l = c * l.length` with `(f : List ℕ → ℝ) (c : ℝ)`:

| Before | After `rw [lem _ (by simp)]` |
|---|---|
| `⊢ P (f (List.filter (fun x => decide (x < 10)) l))` | `⊢ P (c * ↑(List.filter (fun x => decide (x < 10)) l).length)` |

---

## Part 6 · `tail`

Statement: if `s` is not empty and `ε > 0`, the excess is at least `ε * s.length` with probability at most
`1 / (ε * w)`. This is Markov's inequality (milestone 4) with `t = ε * s.length`, and it needs `X h ≥ 0` and
`t > 0`. `positivity` proves goals such as `0 < ε * ↑s.length` when `0 < ε` and `0 < ↑s.length` are in the
context (R28).

### The excess is never negative

**R42 · `apply List.sum_nonneg`** changes the **goal**: a list sum is `≥ 0` if every item is. Placeholders:
`(l : List ℝ)`.

| Before | After |
|---|---|
| `⊢ 0 ≤ l.sum` | `⊢ ∀ x ∈ l, 0 ≤ x` |

**R43 · `obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha`** changes the **context and the goal**: an item `a` of `l.map f` is
`f b` for some item `b` of `l`, and `rfl` replaces `a` by `f b` everywhere. Placeholders:
`{β : Type} (f : β → ℝ) (l : List β) (a : ℝ)`.

| Before | After |
|---|---|
| `ha : a ∈ List.map f l ⊢ P a` | `b : β, hb : b ∈ l ⊢ P (f b)` |

**R44 · `split_ifs with hA`** changes the **goal list and the context**: one goal per branch of the `if`. When you do
not need the name, `split_ifs <;> norm_num` finishes numeric branches. Placeholders: `(A : Prop) [Decidable A]`.

| Before | After |
|---|---|
| `⊢ P (if A then 1 else 0)` | `hA : A ⊢ P 1`, `hA : ¬A ⊢ P 0` |

### Markov, applied to your function

**W6: a lemma about a function, used in R31.** `markov_finite` takes the function `X`, the proof `hX`, the number `t`
and a proof of `0 < t`. Write `_` for `X`: Lean reads the function off the type of `hX`. Example, for
`lem : ∀ X, (∀ n, 0 ≤ X n) → ∀ t, 0 < t → A X t ≤ B X / t` and `hX : ∀ n, 0 ≤ ↑n * a`, with
`(A : (ℕ → ℝ) → ℝ → ℝ) (B : (ℕ → ℝ) → ℝ)` and `0 < a`, `0 < b` in the context:

| Before | After `refine le_trans (lem _ hX (a * b) (by positivity)) ?_` |
|---|---|
| `⊢ A (fun n => ↑n * a) (a * b) ≤ c` | `⊢ (B fun n => ↑n * a) / (a * b) ≤ c` |

### The last inequality

**R45 · `rw [div_div]`** changes the **goal**: two divisions become one. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a / b / c)` | `⊢ P (a / (b * c))` |

**R46 · `rw [div_le_div_iff₀ hb hd]`** changes the **goal**: it cross-multiplies an inequality of fractions. Write
`(by positivity)` for `hb` and `hd`. Placeholders: `(a b c d : ℝ) (hb : 0 < b) (hd : 0 < d)`.

| Before | After |
|---|---|
| `⊢ a / b ≤ c / d` | `⊢ a * d ≤ c * b` |

**R47 · `have h : 0 ≤ a * b := by positivity`** changes the **context**: it adds a sign fact about a product.
`linarith` multiplies out both sides and treats each product as an unknown number, so it cannot find such a fact by
itself. Placeholders: `(n : ℕ) (a c : ℝ)`.

| Before | After |
|---|---|
| `ha : 0 < a ⊢ (c - ↑n) * a ≤ a * c` | `ha : 0 < a, h : 0 ≤ ↑n * a ⊢ (c - ↑n) * a ≤ a * c` |

**W7: fractions, then the missing product.** R45, R46, R47, then `linarith`, for positive `a b c : ℝ` and `n : ℕ`:

```lean-goal
⊢ (c - ↑n) / a / (b * c) ≤ 1 / (a * b)
⊢ (c - ↑n) / (a * (b * c)) ≤ 1 / (a * b)
⊢ (c - ↑n) * (a * b) ≤ 1 * (a * (b * c))
```

---

## Traps

- `rw [excess_eq]` in `expected_excess` fails with "Did not find an occurrence of the pattern". The excess sits
  under `fun h`, and `rw` cannot rewrite there. Use `simp only` (R20).
- With `hxy : y ≠ x`, `simp [hxy]` does not evaluate `Function.update … y … x`. In the goals of `collide` it does
  other work, keeps the `Function.update`, and warns "This simp argument is unused"; on a goal with nothing else to
  simplify it fails with "`simp` made no progress". The value is read at `x`, so `simp` needs `x ≠ y`: write
  `hxy.symm` (R14).
- In the third goal of R10 for `collide`, `simp [hxy.symm]` alone stops at
  `⊢ (p.1, Function.update p.2 y (…)) = p`. It does not use the membership, which says `p.2 y = p.2 x`. Get that
  fact with R12, and give it to `simp` right to left (`← hp'`). Left to right, `simp` stops at the same goal and
  reports `hp'` as unused.
- `Finset.univ ×ˢ …` without the type fails with "typeclass instance problem is stuck". Write
  `(Finset.univ : Finset (Fin w))` (W2).
- `simp [hy, hc]` closes the case without a collision. A `ring` after it fails with "No goals to be solved". The
  case with a collision does need `ring`.
- Before `congr 1` the terms `↑L.length / ↑w` must stand in the same position on both sides. Otherwise `congr 1`
  makes two goals that look plausible but are not provable (R25, R26).
- `gcongr` before R35 compares the wrong parts and leaves three goals. One of them, `⊢ t ≤ ↑(Fintype.card (U → Fin w))`,
  need not be true. Both sides must end in the same divisor.
- If you skip R40, `simp` stops at `⊢ List.countP (fun x_1 => x_1 == x) s = List.count x s`.
- Cross-multiplying `a / b / c ≤ …` before R45 leaves a fraction on the left side, and `linarith` fails with
  "linarith failed to find a contradiction". The same message appears if the product fact of R47 is missing.
- Without the fact `0 < ↑s.length`, `positivity` fails with "failed to prove strict positivity, but it would be
  possible to prove nonnegativity if desired".
- `s ≠ []` is needed: for `s = []` the event is `0 ≤ 0`, which holds for every `h`. Its probability is 1, which is
  more than `1 / (ε * w)` as soon as `ε * w > 1`.
- `E` and `Pr` are the definitions of this file, not Mathlib's expectation and probability. Open them with `unfold` or
  `simp only`; no library lemma mentions them.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a definition | `unfold counter` | R1 |
| induction on a list | `induction s with \| nil => … \| cons y s ih => …` | R2 |
| count over `y :: s` | `rw [List.countP_cons, List.count_cons]` | R3, R4 |
| two cases | `by_cases hy : y = x` | R5 |
| filter over `y :: s` | `rw [List.filter_cons_of_neg (by simp [hy])]` / `rw [List.filter_cons_of_pos (by simp [hy])]` | R6, R7 |
| first term of a list sum | `rw [List.map_cons, List.sum_cons]` | R8 |
| compute the `if`s | `simp [hy, hc]` | R9 |
| two sets of the same size | `refine Finset.card_nbij' i j ?_ ?_ ?_ ?_` | R10 |
| membership goal / hypothesis | `intro b hb; simp` / `have h' : T := by simpa using hm` | R11, R12 |
| evaluate `Function.update` | `simp [h.symm]` | R13–R15 |
| size of pairs / of a type / of `Fin n` | `rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1` | R16–R18 |
| facts about `a` and about `l` from `a :: l` | `hl a List.mem_cons_self`, `hl b (List.mem_cons_of_mem a hb)` | R19 |
| `univ` of a given type | `(Finset.univ : Finset (Fin n))` | W2 |
| rewrite under `fun` or `∑` | `simp only [e]` | R20 |
| linearity | `rw [Finset.sum_add_distrib, add_div]` | R21, R22 |
| sum of 1s and 0s → a count | `rw [Finset.sum_boole]` | R23 |
| length of `a :: l` in `ℝ` | `rw [List.length_cons, Nat.cast_add_one]` | R24 |
| drop a common term | `rw [add_comm]`, then `congr 1` | R25, R26 |
| use an `ℕ` fact in `ℝ` | `exact_mod_cast e` | R27 |
| `≠ 0` and `0 <` in `ℝ` | `Nat.cast_ne_zero.2 …` / `Nat.cast_pos.2 …` | R28 |
| cross-multiply `=` / `≤` | `rw [div_eq_div_iff hb hd]` / `rw [div_le_div_iff₀ hb hd]` | R29, R46 |
| `↑n * t → n • t` | `rw [← nsmul_eq_mul]` | R30 |
| chain two inequalities | `refine le_trans h1 ?_` | R31 |
| every term is at least `t` | `Finset.card_nsmul_le_sum _ f t fun a ha => …` | R32, R33 |
| sum over a subset | `Finset.sum_le_sum_of_subset_of_nonneg` | R34 |
| swap / merge divisions | `rw [div_right_comm]` / `rw [div_div]` | R35, R45 |
| same divisor on both sides | `gcongr` | R36 |
| move a divisor across `≤` | `rw [le_div_iff₀ hc]` | R37 |
| length of a filtered list | `rw [← List.countP_eq_length_filter, List.length_eq_countP_add_countP (· == x), List.count]` | R38–R40 |
| lemma with a condition, by `rw` | `rw [lem _ (by simp)]` | W5 |
| `↑(m + n) - ↑m → ↑n` | `rw [Nat.cast_add, add_sub_cancel_left]` | R41 |
| a list sum is `≥ 0` | `apply List.sum_nonneg` | R42 |
| an item of `l.map f` | `obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha` | R43 |
| lemma about a function, in a chain of `≤` | `refine le_trans (lem _ hX t (by positivity)) ?_` | W6 |
| one goal per branch | `split_ifs with hA` | R44 |
| sign of a product | `have h : 0 ≤ a * b := by positivity` | R47 |
| linear arithmetic | `linarith` | |
| see the state | infoview; or `trace_state` and `lake env lean <file>` in `lean/` (`./check` does not print it on a PASS) | |
