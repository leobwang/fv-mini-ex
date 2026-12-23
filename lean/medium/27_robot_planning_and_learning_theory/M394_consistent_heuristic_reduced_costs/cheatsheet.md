# M394 · A* with a consistent heuristic is Dijkstra on reduced costs: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** a recursive function with three list cases, the last
element of a list, `linarith`, and these words from path planning:

- *Dijkstra's algorithm* finds shortest paths from a start vertex `s`. For each vertex it keeps the cost of the best
  path found so far. A vertex is *open* if such a path is known but the algorithm has not yet looked at the moves that
  leave the vertex. In each round it takes the open vertex with the smallest cost so far, looks at the moves that leave
  it, and the vertex is then no longer open. The algorithm is correct when no move has a negative cost.
- *A\** is the same loop with another choice: in each round it takes the open vertex `v` with the smallest
  `cost so far + h v`. The *heuristic* `h v` is a guess of the cost that remains, such as the straight-line distance.
- `h` is *admissible* if it never guesses too much. It is *consistent* if `h x ≤ c x y + h y` for every move.
- The *reduced cost* of a move is `c x y - h x + h y`.

Why this makes A* a Dijkstra run: by theorem 1, a path from `s` to `v` with cost `d` has reduced cost
`d - h s + h v`. That is the A* number `d + h v` minus the constant `h s`. So Dijkstra on the reduced costs and A* on
the old costs take the vertices in the same order, if both break ties in the same way. By theorem 2 the reduced costs
are `≥ 0`, as Dijkstra needs. By theorem 4 the order of two paths with the same ends does not change, so the shortest
paths are the same. The loop itself is not part of this exercise.

`c` gives a cost to every pair of vertices. A pair without a road gets a cost so large that no shortest path uses it.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P (…)` is "the rest of your goal". The step changes only the part inside `P (…)`, wherever it sits in a larger
  goal. `G : Prop` alone is a goal that the step leaves alone.
- Placeholders are written as Lean binders, such as `(a : α) (l : List α)`. `{α : Type}` is any type; in the
  exercise it is the type `V` of vertices.
- The guide has its own functions. `rise [a₁, a₂, …]` adds the steps `a₂ - a₁`, `a₃ - a₂`, … of a list of real
  numbers; it has the same three cases as `pathCost`. `gap f a b` is `f b - f a`. `Slow f` means
  `∀ a b, f b ≤ f a + 1`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `u :: rest` | the path that starts at `u` and then visits the vertices in `rest` |
| `[]`, `[u]` | no vertices; the path that stays at `u` |
| `pathCost c (u :: y :: rest)` | the cost of the path `u, y, …`: the move `c u y`, then the rest |
| `reduced c h` | a cost function again, so `pathCost (reduced c h) p` is the reduced cost of the path `p` |
| `(u :: rest).getLast ⋯` | the last vertex of the path. The `⋯` is a proof that the list is not empty |
| `List.cons_ne_nil u rest` | that proof: `u :: rest ≠ []` |
| `h x` | the heuristic at `x`, a real number. `h` is a function here, not a hypothesis |
| `A ↔ B` | `A` and `B` are equivalent: each one follows from the other |

---

## Part 1 · `pathCost_reduced`

Statement: the reduced cost of the path `u :: rest` is its old cost, minus `h u`, plus `h` at its last vertex.

**R1 · `induction l generalizing a with`** changes the **goal list**: one goal for `[]`, and one for `b :: l` with the
induction hypothesis `ih`. Because of `generalizing a`, `ih` holds for **every** first element, not only for the old
`a`. Write `| nil => …` and `| cons b l ih => …`. Placeholders:
`{α : Type} (P : α → List α → Prop) (a : α) (l : List α)`.

| Before | After, `nil` | After, `cons b l ih` |
|---|---|---|
| `⊢ P a l` | `⊢ P a []` | `ih : ∀ (a : α), P a l ⊢ P a (b :: l)` |

**R2 · `simp only [rise]`** changes the **goal**: a recursive function is replaced by its body for the shape of the
list. The shape must be visible: `[]`, `[a]` or `a :: b :: l`. It rewrites every copy, also with different first
arguments. Placeholders: `(a b : ℝ) (l : List ℝ)`.

| Before | After |
|---|---|
| `⊢ P (rise (a :: b :: l))` | `⊢ P (b - a + rise (b :: l))` |
| `⊢ P (rise [a])` | `⊢ P 0` |

**R3 · `simp only [List.getLast_singleton]`** changes the **goal**: the last element of a list with one element is
that element. You can put it in the same `simp only [ … ]` as R2. Placeholders: `{α : Type} (a : α)`.

| Before | After |
|---|---|
| `⊢ P ([a].getLast ⋯)` | `⊢ P a` |

**R4 · `rw [ih b]`** changes the **goal**: `ih : ∀ a, s a = t a` is used at the value `b` that you give.
Placeholders: `{α : Type} (s t : α → ℝ) (b : α)`.

| Before | After |
|---|---|
| `ih : ∀ (a : α), s a = t a ⊢ P (s b)` | `⊢ P (t b)` |

**R5 · `rw [List.getLast_cons (List.cons_ne_nil b l)]`** changes the **goal**. The lemma says that the last element
of `a :: as` is the last element of `as`, if `as ≠ []`. Here `as` is `b :: l`, and `List.cons_ne_nil b l` proves that
it is not empty. Placeholders: `{α : Type} (a b : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P ((a :: b :: l).getLast ⋯)` | `⊢ P ((b :: l).getLast ⋯)` |

**R6 · `simp only [gap]`** changes the **goal**: the name is replaced by the body, and the two arguments are put in.
Placeholders: `(f : ℕ → ℝ) (a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (gap f a b)` | `⊢ P (f b - f a)` |

**R7 · `ring`** **closes** an equation that follows from the rules for `+`, `-`, `*`. Terms such as `f a` are unknowns
to it, and equal unknowns cancel. Placeholders: `(f : ℕ → ℝ) (a b : ℕ) (t : ℝ)`.

| Before | After |
|---|---|
| `⊢ f b - f a + (t - f b) = t - f a` | no goals |

### Worked combination (W1, on objects that are not the exercise's)

**W1: steps along a list add up to "last minus first".** R1, then in the case `b :: l` the steps R2, R4, R5, R7:

```lean-goal
⊢ rise (a :: b :: l) = (a :: b :: l).getLast ⋯ - a
⊢ b - a + rise (b :: l) = (a :: b :: l).getLast ⋯ - a
⊢ b - a + ((b :: l).getLast ⋯ - b) = (a :: b :: l).getLast ⋯ - a
⊢ b - a + ((b :: l).getLast ⋯ - b) = (b :: l).getLast ⋯ - a
```

The middle value `b` cancels. A sum in which all middle values cancel is called a *telescoping* sum.

---

## Part 2 · `reduced_nonneg`

Statement: if `h` is consistent, then the reduced cost of every move is `≥ 0`, and so is that of every path. The fact
about one move uses R8, then R6, then R9.

**R8 · `have hab := hf a b`** changes the **context**. A hypothesis `hf : Slow f` hides a `∀`. Apply it to two values
like a function; no `unfold` is needed. You can leave out the type and write `have hab := hf a b`.
Placeholders: `(f : ℕ → ℝ) (a b : ℕ)`.

| Before | After `have hab : f b ≤ f a + 1 := hf a b` |
|---|---|
| `hf : Slow f ⊢ G` | `hab : f b ≤ f a + 1 ⊢ G` |

**R9 · `linarith`** **closes** an inequality that follows from the hypotheses by adding them and multiplying them by
numbers. It moves terms across `≤` by itself. Placeholders: `(f : ℕ → ℝ) (a b : ℕ)`.

| Before | After |
|---|---|
| `hab : f b ≤ f a + 1 ⊢ 0 ≤ 1 - f b + f a` | no goals |

**R10 · `refine ⟨hA, ?_⟩`** changes the **goal**: `hA` proves the first half of `A ∧ B`, and the second half remains.
`hA` stays in the context, so you can use it there. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `hA : A ⊢ A ∧ B` | `hA : A ⊢ B` |

**R11 · `cases l with`** changes the **goal list**: one goal for `[]` and one for `b :: l`. This is a case split
without a new `ih`; an older `ih` about `l` becomes a fact about `b :: l`. Placeholders:
`{α : Type} (P : List α → Prop) (a : α) (l : List α)`.

| Before | After, `nil` | After, `cons b l` |
|---|---|---|
| `⊢ P (a :: l)` | `⊢ P [a]` | `⊢ P (a :: b :: l)` |

**R12 · `exact le_refl 0`** **closes** `0 ≤ t` when `t` is `0` by definition. `le_refl 0` proves `0 ≤ 0`, and `exact`
opens the definition of `rise` when it compares. Placeholders: `(a : ℝ)`.

| Before | After |
|---|---|
| `⊢ 0 ≤ rise [a]` | no goals |

**R13 · `exact add_nonneg hs ht`** **closes** the goal. The lemma is `0 ≤ s → 0 ≤ t → 0 ≤ s + t`. Placeholders:
`(s t : ℝ)`.

| Before | After |
|---|---|
| `hs : 0 ≤ s, ht : 0 ≤ t ⊢ 0 ≤ s + t` | no goals |

---

## Part 3 · `consistent_admissible`

Statement: if `h` is consistent and `h g = 0`, then `h u` is at most the cost of any path from `u` to `g`. No induction
is needed: the reduced cost of the path is `≥ 0` (Part 2) and equals the old cost minus `h u` plus `h g` (Part 1).

**R14 · `have hb := hall.2 b`** changes the **context**. For `hall : A ∧ ∀ a, …`, `hall.2` is the second half, and
`hall.2 b` is that half at the value `b`. A theorem that you have proved is used in the same way: first its arguments
in parentheses, then `.2`, then the value.
Placeholders: `(A : Prop) (f : ℕ → ℝ) (b : ℕ)`.

| Before | After |
|---|---|
| `hall : A ∧ ∀ (a : ℕ), 0 ≤ f a ⊢ G` | `hb : 0 ≤ f b ⊢ G` |

**R15 · `rw [e₁, e₂] at hb`** changes the **context**: `hb` is rewritten with `e₁`, then the result with `e₂`. The goal
stays the same. A theorem `… = …` can stand in the list by its name alone; `rw` finds its arguments. Placeholders:
`(s t : ℕ → ℝ) (b d : ℕ)`. (`↑d` is the natural number `d` as a real number.)

| Before | After |
|---|---|
| `e₁ : ∀ (a : ℕ), s a = t a + ↑a, e₂ : b = d, hb : 0 ≤ s b ⊢ G` | `hb : 0 ≤ t d + ↑d ⊢ G` |

Without `at hb`, `rw` changes the **goal**. One use of `e : ∀ a, s a = …` finds one argument and rewrites only the
copies with that argument. For two arguments, write the name twice: `rw [e, e]`. Placeholders:
`(s t : ℕ → ℝ) (a b : ℕ) (P : ℝ → ℝ → Prop)`.

| Before | After `rw [e]` | After a second `rw [e]` |
|---|---|---|
| `e : ∀ (a : ℕ), s a = t a + 1 ⊢ P (s a) (s b)` | `⊢ P (t a + 1) (s b)` | `⊢ P (t a + 1) (t b + 1)` |

---

## Part 4 · `reduced_le_iff`

Statement: take two paths `u :: p` and `u :: q` that start at the same `u` and end at the same vertex. Then the first
one is at most as expensive as the second for the reduced costs exactly when it is for the old costs. This holds for
every `h`, consistent or not. The proof rewrites the goal with R15, uses R16, and closes both directions with R9.

**R16 · `constructor`** changes the **goal list**: an equivalence becomes its two directions. Start each one with
`intro hle` to get its left side as a hypothesis. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

### Worked combination (W2, on objects that are not the exercise's)

**W2: two values move by the same amount, so their order stays.** Here `e : ∀ a, s a = t a + w a` and
`hw : w a = w b`. The steps are R15, then R16 (the table shows the first direction), then R9:

| Before | After `rw [e, e, hw]` | After `constructor`, first goal |
|---|---|---|
| `⊢ s a ≤ s b ↔ t a ≤ t b` | `⊢ t a + w b ≤ t b + w b ↔ t a ≤ t b` | `⊢ t a + w b ≤ t b + w b → t a ≤ t b` |

`intro hle` moves the left side of `→` into the context, and `linarith` (R9) removes the `w b` on both sides.

---

## Traps

- Without `generalizing u`, `ih` is only about the old `u`, but the rest of the path starts at `y`. Then `rw [ih y]`
  fails with "Function expected at ih".
- `simp only [pathCost]` on `pathCost c (x :: p)` fails with "`simp` made no progress": Lean cannot see whether `p` is
  empty. Split `p` first (R11).
- `linarith` and `ring` do not open `reduced`. They treat `reduced c h x y` as one unknown and fail. Use R6 first.
- `rw [hlast]` as the first step of Part 4 fails with "Did not find an occurrence of the pattern": the last vertices
  appear in the goal only after `rw [pathCost_reduced]`. With one `pathCost_reduced` only, `q` keeps its reduced cost.
- `linarith` does not prove `↔`. Use `constructor` first (R16).
- `grind`, `try?`, `simp_all` and `aesop` are banned. After R1, `grind` and `simp_all` need only the names of the two
  definitions to do most or all of Part 1, and `try?` proves Part 4 with no help. `simp` with a list of names is
  allowed and can shorten some steps, but you must find the names. Write the steps out once to see `h y` cancel.
- `h` is a function. Do not reuse the name `h` for a hypothesis: `h x` would then mean something else.
- `h g = 0` is necessary in Part 3. If you add 100 to every `h x`, `h` stays consistent, but it guesses too much.
- Part 4 does not mean that Dijkstra is correct for every `h`. The order of the paths is always the same, but Dijkstra
  also needs costs `≥ 0`, and only a consistent `h` gives those (Part 2).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a claim about all lists, for every first element | `induction l generalizing a with`, then `\| nil => …` and `\| cons b l ih => …` | R1 |
| evaluate a recursive function on `[]`, `[a]`, `a :: b :: l` | `simp only [rise]` | R2 |
| last element of `[a]` | `simp only [List.getLast_singleton]` | R3 |
| use `ih` at `b` | `rw [ih b]` | R4 |
| last element of `a :: b :: l` | `rw [List.getLast_cons (List.cons_ne_nil b l)]` | R5 |
| open a function defined with `fun` | `simp only [gap]` | R6 |
| an equation where terms cancel | `ring` | R7 |
| use a `∀` hidden in a hypothesis | `have hab := hf a b` | R8 |
| a linear inequality from hypotheses | `linarith` | R9 |
| first half of `A ∧ B` is known | `refine ⟨hA, ?_⟩` | R10 |
| split a list again, no `ih` | `cases l with` | R11 |
| `0 ≤ t` with `t` equal to `0` by definition | `exact le_refl 0` | R12 |
| `0 ≤ s + t` | `exact add_nonneg hs ht` | R13 |
| one case of a second half | `have hb := hall.2 b` | R14 |
| rewrite a hypothesis | `rw [e₁, e₂] at hb` | R15 |
| rewrite the goal at two arguments | `rw [e, e]` | R15 |
| `A ↔ B` | `constructor`, then `intro hle` in each direction | R16 |
| see the state | infoview | |
