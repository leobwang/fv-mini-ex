# M241 · Bag join is commutative up to column order: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): inductive types, recursive functions, `funext`, `rw`, `simp only`.
E144 (tables with duplicates as `Multiset`s) is a good warm-up. M239 uses the same query language with sets.
**New here:** a product of tables as two nested loops over bags (`Multiset.bind`), rows built with `Fin.append`, and
Mathlib's column swap `finAddFlip`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

Two entries (R6, R11) and W4 use a toy language of number sources, defined at the top of the guide:

| Toy object | It is | In the exercise |
|---|---|---|
| `Src` | a source of numbers: `base A` (a stored bag), `drop k s` (the numbers `≥ k` of `s`), `s.both t` | a query `RA n` |
| `den s` | the bag of numbers that `s` produces | `evalBag D q` |

## Reading the goals

| You see | It means |
|---|---|
| `Tuple n` | a row: a function `Fin n → ℕ`, where `Fin n` is `{0, …, n - 1}`. `t i` is column `i` |
| `RA.sel p q`, `RA.proj f q` | how the infoview prints `.sel p q`, `.proj f q` |
| `q₁.prod q₂` | how it prints `.prod q₁ q₂` |
| `evalBag D q` | the bag of rows that query `q` returns on database `D` |
| `Multiset α` | a bag: order does not matter, the number of copies does |
| `Multiset.map f A` | `f` applied to every copy of every element of `A` (`A.map f`) |
| `Multiset.filter p A` | the elements of `A` that satisfy `p`, with all their copies (`A.filter p`) |
| `A.bind fun a => G a` | for each copy of each `a` in `A`, the bag `G a`; all put together. An outer loop over `A` |
| `Fin.append u v` | the row `u` followed by the row `v` |
| `Fin.castAdd n j` | for `j : Fin m`: column `j` of `Fin (m + n)`, in the first block |
| `Fin.natAdd m j` | for `j : Fin n`: column `m + j` of `Fin (m + n)`, in the last block |
| `⇑finAddFlip` | the column swap as a function `Fin (m + n) → Fin (n + m)`. `⇑` turns a bijection `≃` into its function |
| `t ∘ ⇑finAddFlip` | the row whose column `i` is column `finAddFlip i` of `t` |
| `θ t = true` | the row `t` satisfies the join condition `θ` |

---

## Part 1 · `bag_prod_comm`

Statement: the product with its inputs swapped, `q₂.prod q₁`, returns the same bag as `q₁.prod q₂` with its two
column blocks swapped. The helper `append_flip` handles one row (R1–R5). The rest rearranges two nested loops
(R6–R10).

### One row: functions on `Fin (m + n)`

**R1 · `funext i`** changes the **goal and the context**: two functions are equal when they agree on every
argument. Placeholders: `{α β : Type} (f g : α → β)`.

| Before | After |
|---|---|
| `⊢ f = g` | `i : α ⊢ f i = g i` |

**R2 · `induction i using Fin.addCases with | left j => … | right j => …`** changes the **goal list and the
context**: a column of a combined row lies in the first block or in the last block. `i` is replaced by
`Fin.castAdd n j` with `j : Fin m`, or by `Fin.natAdd m j` with `j : Fin n`. In spite of its name, it gives no
induction hypothesis here. In the guide the arms are `?_` so both goals stay open. Placeholders:
`{m n : ℕ} (P : Fin (m + n) → Prop) (i : Fin (m + n))`.

| Before | After |
|---|---|
| `i : Fin (m + n) ⊢ P i` | `j : Fin m ⊢ P (Fin.castAdd n j)`, `j : Fin n ⊢ P (Fin.natAdd m j)` |

**R3 · `Function.comp_apply`** changes the **goal**. The lemma is `(g ∘ f) x = g (f x)`. With an argument `x`, use
`rw`. In the function given to `Multiset.map`, or the condition of `Multiset.filter`, there is no argument: `rw`
fails, but `simp only [Function.comp_apply]` works and gives a `fun`. Placeholders:
`{α β γ : Type} (g : β → γ) (f : α → β) (x : α) (A : Multiset α)`.

| Before | After |
|---|---|
| `⊢ P ((g ∘ f) x)` | `⊢ P (g (f x))` by `rw [Function.comp_apply]` |
| `⊢ P (Multiset.map (g ∘ f) A)` | `⊢ P (Multiset.map (fun x => g (f x)) A)` by `simp only [Function.comp_apply]` |

**R4 · `rw [finAddFlip_apply_castAdd]`, `rw [finAddFlip_apply_natAdd]`** change the **goal**: they say where the
swap sends a column. The first block goes to the last block, and the last block goes to the first. Placeholders:
`{m n : ℕ}`, with `(j : Fin m)` in the first row and `(j : Fin n)` in the second.

| Before | After |
|---|---|
| `⊢ P (finAddFlip (Fin.castAdd n j))` | `⊢ P (Fin.natAdd n j)` |
| `⊢ P (finAddFlip (Fin.natAdd m j))` | `⊢ P (Fin.castAdd m j)` |

**R5 · `rw [Fin.append_left]`, `rw [Fin.append_right]`** change the **goal**: they read one entry of an appended
row. A column of the first block comes from the left row, a column of the last block from the right row.
Placeholders: `{α : Type} {m n : ℕ} (a : Fin m → α) (b : Fin n → α)`, with `(j : Fin m)`, then `(j : Fin n)`.

| Before | After |
|---|---|
| `⊢ P (Fin.append a b (Fin.castAdd n j))` | `⊢ P (a j)` |
| `⊢ P (Fin.append a b (Fin.natAdd m j))` | `⊢ P (b j)` |

### Bags: `map` and `bind`

**R6 · `simp only [f]`** changes the **goal**: it unfolds a recursive function `f` at every constructor it meets,
down to the variables. Compare R11. Placeholders: `(k : ℕ) (s t : Src)`, with `den` for `f`.

| Before | After |
|---|---|
| `⊢ P (den (Src.drop k (s.both t)))` | `⊢ P (Multiset.filter (fun x => k ≤ x) (den s + den t))` |

**R7 · `rw [Multiset.map_bind]`** changes the **goal**. The lemma is
`(A.bind F).map g = A.bind fun a => (F a).map g`: a `map` over the output of a loop can be done inside the loop.
Placeholders: `{α β γ : Type} (A : Multiset α) (F : α → Multiset β) (g : β → γ)`.

| Before | After |
|---|---|
| `⊢ P (Multiset.map g (A.bind F))` | `⊢ P (A.bind fun a => Multiset.map g (F a))` |

**R8 · `Multiset.map_map`** changes the **goal**. The lemma is `(A.map f).map g = A.map (g ∘ f)`. Inside a
`fun a => …` whose variable `a` occurs in the maps, use `simp only [Multiset.map_map]`; `rw` cannot rewrite there.
Placeholders: `{α β γ : Type} (g : β → γ) (f : α → β) (A : Multiset α)`; in the second row
`{δ : Type} (f : δ → α → β) (B : Multiset δ)`.

| Before | After |
|---|---|
| `⊢ P (Multiset.map g (Multiset.map f A))` | `⊢ P (Multiset.map (g ∘ f) A)` |
| `⊢ P (B.bind fun a => Multiset.map g (Multiset.map (f a) A))` | `⊢ P (B.bind fun a => Multiset.map (g ∘ f a) A)` |

**R9 · `simp only [L]`** with your own lemma `L : ∀ x, f x = g x` changes the **goal**: it rewrites under the `fun`,
where `x` is a bound variable. That is why `L` must hold for every `x`. Placeholders:
`{α β : Type} (f g : α → β) (L : ∀ x, f x = g x) (A : Multiset α)`.

| Before | After |
|---|---|
| `⊢ P (Multiset.map (fun x => f x) A)` | `⊢ P (Multiset.map (fun x => g x) A)` |

**R10 · `rw [Multiset.bind_map_comm]`** changes the **goal**: it swaps two nested loops over bags. The body
`f a b` stays the same, and neither bag may depend on the other loop's variable. Placeholders:
`{α β γ : Type} (A : Multiset α) (B : Multiset β) (f : α → β → γ)`.

| Before | After |
|---|---|
| `⊢ P (A.bind fun a => Multiset.map (fun b => f a b) B)` | `⊢ P (B.bind fun b => Multiset.map (fun a => f a b) A)` |

### Worked combinations (W1–W3, on objects that are not the exercise's)

**W1: one entry of an appended row.** `f ∘ Fin.append a b = Fin.append (f ∘ a) (f ∘ b)`: `funext i` (R1), the two
blocks (R2), then R3 and R5 in each. The goal after `funext i`:

```lean-goal
⊢ (f ∘ Fin.append a b) i = Fin.append (f ∘ a) (f ∘ b) i
```

**W2: a `map` after two nested loops.** Doubling all sums `a + b`. The left side after R7, then R8, then R3;
`simp only [Nat.mul_add]` (R9) then makes both sides the same:

| After | The goal is |
|---|---|
| (start) | `⊢ Multiset.map (fun x => 2 * x) (A.bind fun a => Multiset.map (fun b => a + b) B) = A.bind fun a => Multiset.map (fun b => 2 * a + 2 * b) B` |
| `rw [Multiset.map_bind]` | `⊢ (A.bind fun a => Multiset.map (fun x => 2 * x) (Multiset.map (fun b => a + b) B)) = A.bind fun a => Multiset.map (fun b => 2 * a + 2 * b) B` |
| `simp only [Multiset.map_map]` | `⊢ (A.bind fun a => Multiset.map ((fun x => 2 * x) ∘ fun b => a + b) B) = A.bind fun a => Multiset.map (fun b => 2 * a + 2 * b) B` |
| `simp only [Function.comp_apply]` | `⊢ (A.bind fun a => Multiset.map (fun x => 2 * (a + x)) B) = A.bind fun a => Multiset.map (fun b => 2 * a + 2 * b) B` |

**W3: two loops in opposite orders.** One `rw [Multiset.bind_map_comm]` (R10) closes this goal. The second
example runs a nested loop on `{1, 1}` and `{2, 3}`: `{12, 12, 13, 13}`, so copies multiply.

```lean-goal
⊢ (A.bind fun a => Multiset.map (fun b => 10 * a + b) B) = B.bind fun b => Multiset.map (fun a => 10 * a + b) A
```

---

## Part 2 · `bag_join_comm`

Statement: a join is a selection over a product. Joining `q₂` with `q₁` returns the same bag as joining `q₁` with
`q₂` and then swapping the two column blocks. The condition `θ` expects the columns of `q₁` first, so on the left it
is applied to `t ∘ ⇑finAddFlip`. The helper `flip_flip` (two swaps cancel) starts with R1 and R2, as in Part 1. Its
row `(t ∘ ⇑finAddFlip) ∘ ⇑finAddFlip` has two `∘`, so each block then needs R3 twice and R4 twice, with one lemma of
R4 per swap. The rest uses the first theorem as a rewrite rule, so the products must stay folded.

**R11 · `rw [f]`** changes the **goal**: it unfolds one node of a recursive function `f`, the first one that `rw`
meets, and leaves the subterm folded. A theorem about the subterm still applies afterwards. Repeat it to unfold
the next node. Placeholders: `(k : ℕ) (s t : Src)`, with `den` for `f`.

| Before | After |
|---|---|
| `⊢ P (den (Src.drop k (s.both t)))` | `⊢ P (Multiset.filter (fun x => k ≤ x) (den (s.both t)))` |

**R12 · `rw [Multiset.filter_map]`** changes the **goal**. The lemma is
`(A.map f).filter p = (A.filter (p ∘ f)).map f`: instead of mapping first, filter first, with the condition checked
on `f x`. Placeholders: `{α β : Type} (p : β → Prop) [DecidablePred p] (f : α → β) (A : Multiset α)`. The bracket
says that Lean can compute whether `p x` holds; conditions of the form `… = true` meet it.

| Before | After |
|---|---|
| `⊢ P (Multiset.filter p (Multiset.map f A))` | `⊢ P (Multiset.map f (Multiset.filter (p ∘ f) A))` |

### Worked combinations (W4–W5, on objects that are not the exercise's)

**W4: a theorem used below another node.** `den_both_comm : den (.both s t) = den (.both t s)`. To use it under a
`drop`, unfold only the `drop` (R11), then `rw [den_both_comm]`, then unfold the `drop` on the right:

| After | The goal is |
|---|---|
| (start) | `⊢ den (Src.drop k (s.both t)) = den (Src.drop k (t.both s))` |
| `rw [den]` | `⊢ Multiset.filter (fun x => k ≤ x) (den (s.both t)) = den (Src.drop k (t.both s))` |
| `rw [den_both_comm]` | `⊢ Multiset.filter (fun x => k ≤ x) (den (t.both s)) = den (Src.drop k (t.both s))` |
| `rw [den]` | closed |

**W5: a condition moves in front of a `map`.** `rw [Multiset.filter_map]` (R12) leaves a `∘` in the condition, and
`simp only [Function.comp_apply]` (R3) applies it, which closes the goal:

```lean-goal
⊢ Multiset.map (fun x => x + 1) (Multiset.filter ((fun y => y < 5) ∘ fun x => x + 1) A) = Multiset.map (fun x => x + 1) (Multiset.filter (fun x => x + 1 < 5) A)
```

---

## Traps

- **`simp only [evalBag]` in the join unfolds too much.** It also unfolds the products, and then
  `rw [bag_prod_comm]` reports "Did not find an occurrence of the pattern". Unfold one node with `rw [evalBag]`
  (R11).
- **`simp only [Multiset.bind_map_comm]` loops:** the swapped loops match the lemma again. Lean warns "Possibly
  looping simp theorem", then stops with "maximum recursion depth has been reached". Use `rw` (R10).
- **`rw` fails under a `fun`.** After `rw [Multiset.map_bind]`, both `rw [Multiset.map_map]` and later
  `rw [append_flip]` report "Did not find an occurrence of the pattern", because the term mentions the variable of
  the `fun`. Use `simp only` (R8, R9).
- **`append_flip` does nothing until the outer `∘` is applied.** While the goal shows
  `(fun t => t ∘ ⇑finAddFlip) ∘ fun v => Fin.append a v`, the text `Fin.append a v ∘ ⇑finAddFlip` is not there.
  Put `Function.comp_apply` in the `simp only` (R3).
- **`Function.comp_def` instead of `Function.comp_apply` goes too far.** It also unfolds `t ∘ ⇑finAddFlip` into
  `fun x => t (finAddFlip x)`, and then `append_flip` no longer matches.
- **In `flip_flip`, one `rw [Function.comp_apply]` is not enough.** It applies only the outer `∘`. After
  `rw [Function.comp_apply, finAddFlip_apply_castAdd]` the second swap is still inside `(t ∘ ⇑finAddFlip) (…)`, and
  `rw [finAddFlip_apply_natAdd]` reports "Did not find an occurrence of the pattern". Write `Function.comp_apply`
  twice (R3).
- `rfl` proves neither helper. `finAddFlip` and `Fin.append` look at the block of the column, so they are stuck on a
  variable `i`. Split first (R2).
- `rw [finAddFlip_apply_castAdd]` before the split fails too: the goal has `finAddFlip i`, not
  `finAddFlip (Fin.castAdd n j)`.
- In both helpers, write the types of `finAddFlip` in full, as in the SKELETON. The swap back has the type
  `Fin (n + m) ≃ Fin (m + n)`.
- The reordering is needed. For `q₁ q₂ : RA 1` the two products have the same type `RA (1 + 1)`, but with one row
  `0` in `q₁` and one row `1` in `q₂`, one product returns the row `(0, 1)` and the other `(1, 0)`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `f = g` for functions (rows) | `funext i` | R1 |
| first block or last block? | `induction i using Fin.addCases with \| left j => … \| right j => …` | R2 |
| `(g ∘ f) x → g (f x)` | `rw [Function.comp_apply]`; inside `Multiset.map`: `simp only [Function.comp_apply]` | R3 |
| where the swap sends a column | `rw [finAddFlip_apply_castAdd]` / `rw [finAddFlip_apply_natAdd]` | R4 |
| an entry of an appended row | `rw [Fin.append_left]` / `rw [Fin.append_right]` | R5 |
| unfold a query completely | `simp only [evalBag]` | R6 |
| `map` after `bind` → inside it | `rw [Multiset.map_bind]` | R7 |
| two `map`s → one | `simp only [Multiset.map_map]` | R8 |
| use my lemma under a `fun` | `simp only [my_lemma]` | R9 |
| swap two nested loops | `rw [Multiset.bind_map_comm]` | R10 |
| unfold one node of a query | `rw [evalBag]` | R11 |
| "map, then filter" → "filter, then map" | `rw [Multiset.filter_map]` | R12 |
| see the state | infoview | |
