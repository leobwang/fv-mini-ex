# H228 · BFS layers decide reachability in a finite configuration space: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** finite sets (`Finset`) with their unions and element
counts, paths as a Mathlib relation, and the argument that breadth-first search is complete:

- A *configuration* is one complete state of the robot, for example the cell it stands in. `σ` is the finite type of
  all configurations. `nbr x` is the finite set of configurations that one move from `x` can lead to.
- *Reachable*: zero or more moves lead from `s0` to `s`. This is `Relation.ReflTransGen r s0 s`, the
  *reflexive-transitive closure* of the one-step relation `r`. It is an inductive type: a path is either empty
  (`refl`), or a path followed by one more step (`tail`).
- *Layer `k`*: what the search has found after `k` rounds. Layers are cumulative: layer `k + 1` contains layer `k`.
- A planner is *sound* when everything it finds is reachable, and *complete* when it finds everything reachable. The
  theorem says both, and that `Fintype.card σ` rounds suffice.

The model is a known, fixed map with exact moves. The theorem says nothing about the length of the path.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change or matter.
- `P (…)` is "the rest of your goal". The step changes only the part inside `P (…)`, wherever it sits in a larger
  goal.
- `G : Prop` is a goal that the step leaves alone.
- Placeholders are written as Lean binders. Unless an entry says otherwise, `α β : Type`, `A B C : Finset α`,
  `a b c x y : α`, `k j n : ℕ` and `Q : α → Prop`. `[Fintype α]` means that `α` has finitely many elements, and
  `[DecidableEq α]` that equality on `α` can be decided; `∪` and `biUnion` need the second. The exercise's `σ` has what
  it needs.
- `twos` is the examples' recursion on finite sets: `twos 0 = {1}`, and `twos (n + 1)` adds the double of every member.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Reach nbr s0 s` | zero or more moves lead from `s0` to `s` |
| `Relation.ReflTransGen (fun x y => y ∈ nbr x) s0 x` | the same statement for `x`, with `Reach` unfolded |
| `layer nbr s0 k` | the finite set found after `k` rounds |
| `A.biUnion f` | the union of the sets `f x` over all `x ∈ A` |
| `A ⊆ B`, `A ⊂ B` | subset; strict subset (`A ⊆ B` and `A ≠ B`) |
| `A.card`, `Fintype.card σ` | the number of elements of the set `A`; of the whole type `σ` |
| `∃ a ∈ A, Q a` | some member `a` of `A` satisfies `Q` |
| `m✝.succ`, `k.succ` | `m + 1`, `k + 1`. A name with `✝` was chosen by Lean, and you cannot type it |
| `(3, 3) ∉ A` | `¬ (3, 3) ∈ A` |

---

## Part 1 · `layer_mono` (milestone 1)

Statement: if `k ≤ j`, then layer `k` is a subset of layer `j`. To start a milestone, replace `sorry` with your
tactics.

**R2 · `induction h with`** for `h : k ≤ j` changes the **goal list**: one goal for `j = k`, and one that goes from `m`
to `m + 1`. The induction starts at `k`, not at 0. Its cases are written `| refl => …` and `| step _ ih => …`; write
`| @step m _ ih => …` if you want a name for `m`. Placeholders: `(Q : ℕ → Prop)`.

| Before | After, case `refl` | After, case `step` |
|---|---|---|
| `h : k ≤ j ⊢ Q j` | `⊢ Q k` | `ih : Q m ⊢ Q m.succ` |

**R3 · `rw [f]`** for a recursive function `f` changes the **goal**: it unfolds one step of the recursion. It works only
when the last argument is `0` or has the form `n + 1`. `rw [f] at h` does the same in a hypothesis `h`. In the exercise
`f` is `layer`. Placeholders: `(P : Finset ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (twos (n + 1))` | `⊢ P (twos n ∪ (twos n).biUnion fun x => {2 * x})` |

**R4 · `refine hAB.trans ?_`** changes the **goal**: with `hAB : A ⊆ B`, it is enough to show `B ⊆ C`. If you already
have `hBC : B ⊆ C`, then `exact hAB.trans hBC` closes the goal. `Finset.Subset.refl A` proves `A ⊆ A`.

| Before | After |
|---|---|
| `hAB : A ⊆ B ⊢ A ⊆ C` | `hAB : A ⊆ B ⊢ B ⊆ C` |

**R5 · `exact Finset.subset_union_left`** **closes** the goal: a set is a subset of its union with any other set.

| Before | After |
|---|---|
| `⊢ A ⊆ A ∪ B` | no goals |

## Part 2 · `layer_sound` (milestone 2)

Statement: every member of every layer is reachable. Uses R3 from Part 1. The induction is on the number of rounds.
Start it while the goal still says `∀ s`, or the induction hypothesis speaks about one fixed `s` only.

**R1 · `induction k with`** changes the **goal list**: one goal for `0`, one for `k + 1`. The second has the statement
for `k` as `ih`. Write the cases as `| zero => …` and `| succ k ih => …`. Placeholders: `(Q : ℕ → Prop)`.

| Before | After, case `zero` | After, case `succ` |
|---|---|---|
| `k : ℕ ⊢ Q k` | `⊢ Q 0` | `ih : Q k ⊢ Q (k + 1)` |

**R6 · `rw [Finset.mem_singleton] at h`**, then **`subst h`** change the **context**. The lemma is `x ∈ {a} ↔ x = a`.
Then `subst` replaces one variable by the other everywhere and removes the equation. For a **goal** `a ∈ {a}`, use
`exact Finset.mem_singleton_self a`.

| Before | After `rw` | After `subst` |
|---|---|---|
| `h : x ∈ {a} ⊢ Q a` | `h : x = a ⊢ Q a` | `⊢ Q x` |

**R7 · `rw [Finset.mem_union] at h`** changes the **context**: a member of a union is in one of the two sets.

| Before | After |
|---|---|
| `h : x ∈ A ∪ B ⊢ G` | `h : x ∈ A ∨ x ∈ B ⊢ G` |

**R8 · `rw [Finset.mem_biUnion]`** changes the **goal**, or with `at h` the **context**: `y` is in the union of the sets
`f a` exactly when some `a ∈ A` has `y ∈ f a`. It also works on the right side of an `∨` in `h`. Placeholders:
`(f : α → Finset β) (y : β)`.

| Before | After |
|---|---|
| `h : y ∈ A.biUnion f ⊢ G` | `h : ∃ a ∈ A, y ∈ f a ⊢ G` |
| `⊢ y ∈ A.biUnion f` | `⊢ ∃ a ∈ A, y ∈ f a` |

**R9 · `rcases h with h | ⟨x, hx, hy⟩`** changes the **goal list and the context**: one goal for each side of the `∨`. In
the second one the witness of the `∃` gets the name `x`, with `hx : x ∈ A` and `hy : Q x`. For a plain `A ∨ B` write
`rcases h with h | h`. Then start each goal with `·`. Placeholders: `(T G : Prop)`.

| Before | After, first goal | After, second goal |
|---|---|---|
| `h : T ∨ ∃ a ∈ A, Q a ⊢ G` | `h : T ⊢ G` | `x : α, hx : x ∈ A, hy : Q x ⊢ G` |

**R10 · `exact Relation.ReflTransGen.refl`** **closes** the goal: zero steps lead from `a` to `a`. It also closes
`Reach nbr a a`, because `exact` sees through the definition of `Reach`. Placeholders: `(r : α → α → Prop)`.

| Before | After |
|---|---|
| `⊢ Relation.ReflTransGen r a a` | no goals |

**R11 · `refine Relation.ReflTransGen.tail hab ?_`** changes the **goal**: after the path `hab` from `a` to `b`, only the
last step from `b` to `c` is left to show. If you have that step as `hbc`, then
`exact Relation.ReflTransGen.tail hab hbc` closes the goal. Both also work when `hab` and the goal say `Reach`. There
the step `r b c` is `c ∈ nbr b`. Placeholders: `(r : α → α → Prop)`.

| Before | After |
|---|---|
| `hab : Relation.ReflTransGen r a b ⊢ Relation.ReflTransGen r a c` | `hab : Relation.ReflTransGen r a b ⊢ r b c` |

**W1: a fact about every member of every set of a recursion** (R1, R3, R6–R9). Every member of every `twos n` is
positive. Its step case has the shape you need, with "positive" in the place of "reachable".

## Part 3 · `layer_grows` (milestone 3)

Statement: either round `k + 1` finds nothing new, or layer `k` has more than `k` elements. Uses R1 and R3.

**R12 · `left`** or **`right`** changes the **goal**: it chooses the side of the `∨` that you will prove. The other side is
lost, so choose after you know which one is true. Placeholders: `(A B : Prop)`.

| Before | After `left` | After `right` |
|---|---|---|
| `⊢ A ∨ B` | `⊢ A` | `⊢ B` |

**R13 · `rw [Finset.card_singleton]`** changes the **goal**: a set with one element has 1 element. In the exercise this
leaves `0 < 1`, which `omega` (R20) closes. Placeholders: `(P : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P {a}.card` | `⊢ P 1` |

**R14 · `by_cases h : T`** changes the **goal list and the context**: the same goal twice, once with `h : T` and once with
`h : ¬T`. Placeholders: `(T G : Prop)`.

| Before | After, first goal | After, second goal |
|---|---|---|
| `⊢ G` | `h : T ⊢ G` | `h : ¬T ⊢ G` |

**R15 · `have hB : B := h.resolve_left hA`** changes the **context**: from `h : A ∨ B` and `hA : ¬A` it gets `B`.
Placeholders: `(A B G : Prop)`.

| Before | After |
|---|---|
| `h : A ∨ B, hA : ¬A ⊢ G` | `h : A ∨ B, hA : ¬A, hB : B ⊢ G` |

**R16 · `rw [← f]`** for a recursive `f` changes the **goal**: it is R3 from right to left, and folds one step of the
recursion back into its name. The new argument is printed as `n.succ`, which is `n + 1`: `exact` accepts a fact about
`n + 1` there. Placeholders: `(P : Finset ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (twos n ∪ (twos n).biUnion fun x => {2 * x})` | `⊢ P (twos n.succ)` |

**R17 · `have hss : A ⊂ B := hAB.ssubset_of_ne hne`** changes the **context**: a subset that is not equal is a strict
subset. The direction of `hne : A ≠ B` matters. From `h : ¬B = A` write `Ne.symm h`. In the exercise `hAB` is
`layer_mono nbr s0 (Nat.le_succ k)`, where `Nat.le_succ k : k ≤ k + 1`. Write the type of `hss` with `k + 1`, as the
SKELETON does (see Traps).

| Before | After |
|---|---|
| `hAB : A ⊆ B, hne : A ≠ B ⊢ G` | `hAB : A ⊆ B, hne : A ≠ B, hss : A ⊂ B ⊢ G` |

**R18 · `have hcard : A.card < B.card := Finset.card_lt_card hss`** changes the **context**: a strict subset has fewer
elements.

| Before | After |
|---|---|
| `hss : A ⊂ B ⊢ G` | `hss : A ⊂ B, hcard : A.card < B.card ⊢ G` |

**R20 · `omega`** **closes** a goal of linear arithmetic over `ℕ` or `ℤ` from the hypotheses. It treats `A.card` as an
unknown number. When the hypotheses contradict each other, it closes any goal, also one that is not about numbers.

| Before | After |
|---|---|
| `h1 : k < A.card, h2 : A.card < B.card ⊢ k + 1 < B.card` | no goals |
| `h1 : n < A.card, h2 : A.card ≤ n ⊢ A = B` | no goals |

**W2: a set that really grew has room for one more** (R17, R18, R20). From `A ⊆ B`, `¬B = A` and `k < A.card`, get
`k + 1 < B.card`:

```lean-goal
⊢ k + 1 < B.card
```

## Part 4 · `layer_saturates` (milestone 4)

Statement: round `Fintype.card σ + 1` finds nothing new. Uses R9 and R20. `rcases` also accepts a milestone directly:
`rcases layer_grows nbr s0 (…) with h | h`.

**R19 · `have hle := Finset.card_le_univ A`** changes the **context**: a finite set has at most as many elements as its
type. Placeholders: `[Fintype α]`.

| Before | After |
|---|---|
| `⊢ G` | `hle : A.card ≤ Fintype.card α ⊢ G` |

## Part 5 · `bfs_complete`

Statement: `s` is reachable from `s0` exactly when `s` is in layer `Fintype.card σ`. Uses R3, R6 and R8.

**R21 · `constructor`** changes the **goal list**: `A ↔ B` becomes its two directions, left to right first. In the
exercise the first goal goes from path to layer, and the second from layer to path. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R22 · `induction h with`** for a path `h : Relation.ReflTransGen r a b` changes the **goal list**: one goal for the empty
path, and one that adds a last step from `x` to `y`. Write the cases as `| refl => …` and
`| @tail x y _ hxy ih => …`. The `@` lets you name the points `x` and `y`; the `_` is the path to `x`, which you do not
need. It also works for `h : Reach nbr s0 s`. Placeholders: `(r : α → α → Prop)`.

| Before | After, case `refl` | After, case `tail` |
|---|---|---|
| `h : Relation.ReflTransGen r a b ⊢ Q b` | `⊢ Q a` | `hxy : r x y, ih : Q x ⊢ Q y` |

**R23 · `apply hAB`** for `hAB : A ⊆ B` changes the **goal**: to be in `B`, it is enough to be in `A`. In the exercise
`hAB` is milestone 1 with a proof of `k ≤ j`; `Nat.zero_le _` proves `0 ≤ n` for every `n`.

| Before | After |
|---|---|
| `hAB : A ⊆ B ⊢ x ∈ B` | `hAB : A ⊆ B ⊢ x ∈ A` |

**R24 · `apply Finset.mem_union_right`** changes the **goal**: to be in a union, it is enough to be in its right part.

| Before | After |
|---|---|
| `⊢ x ∈ A ∪ B` | `⊢ x ∈ B` |

**R25 · `refine ⟨x, ?_, ?_⟩`** changes the **goal list**: `x` is the witness, and its two properties remain. If you have
both, `exact ⟨x, hx, h⟩` closes the goal.

| Before | After |
|---|---|
| `⊢ ∃ a ∈ A, Q a` | `⊢ x ∈ A`, `⊢ Q x` |

**W3: induction on a path** (R22). Steps of 2 that start at 4 reach only even numbers. "Even" is a property that holds at
the start and that no step can leave. In the exercise that property is membership in the last layer.

## Part 6 · `wall_blocks` and `door_opens`

Statements: with a full wall in column 2, `(3, 3)` is not reachable from `(0, 0)`; with a door at `(3, 2)` it is.

**R26 · `rw [e]`** for `e : A ↔ B` changes the **goal**: `A` is replaced by `B`, also under `¬`. Then **`decide`**
**closes** a goal that is a finite computation with concrete values. In the exercise `e` is the theorem you just proved.
Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `e : A ↔ B ⊢ ¬A` | `e : A ↔ B ⊢ ¬B` |
| `⊢ 8 ∈ twos 3` | no goals (by `decide`) |

**W4: an infinite question answered by a finite test** (R26). `∃ k, 7 = 2 * k` ranges over all numbers. An equivalence
that was proved once turns it into a remainder:

```lean-goal
⊢ ¬∃ k, 7 = 2 * k
⊢ ¬7 % 2 = 0
```

---

## Traps

- `decide` fails on `Reach …` directly: Lean has no procedure that decides it ("failed to synthesize `Decidable`"). That
  procedure is what `bfs_complete` provides, so rewrite first.
- `rw [layer]` needs a layer number `0` or `… + 1`. `layer nbr s0 (Fintype.card σ)` has neither form. Use milestone 4 from
  right to left first: `rw [← layer_saturates]`.
- In `layer_grows`, `rw [layer]` unfolds only layer `k + 1 + 1`. The other layer number is an instance of the same
  equation, but `rw` settles on the first match it finds.
- In `layer_sound`, `intro s hs` before `induction k` fixes `s`. The induction hypothesis is then about `s`, but you need
  it for the earlier configuration `x`.
- `by_cases` gives `¬layer nbr s0 (k + 1) = layer nbr s0 k`: the larger layer is on the left. R17 needs the smaller one on
  the left, so use `Ne.symm`.
- In `layer_grows`, `have hss := …` and `have hcard := …` without their types leave `(layer nbr s0 k.succ).card` in the
  context, while the goal has `(layer nbr s0 (k + 1)).card`. `omega` takes them for two different numbers and fails.
  Write the type of at least one of the two facts, with `k + 1`.
- A layer is not a frontier. It contains everything found so far, so `layer nbr s0 (k + 1) = layer nbr s0 k` means that
  the search has stopped.
- `try?` proves milestone 1 (`layer_mono`), and milestone 4 (`layer_saturates`) from milestone 3. It fails on milestones
  2 and 3 and on all three theorems. Those need the steps of the SKELETON.
- `Fintype.card σ` rounds are a safe bound, not the exact number: `Fintype.card σ - 1` would do too.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on the number of rounds | `induction k with`, cases `zero`, `succ k ih` | R1 |
| induction from `k` up to `j` | `induction h with`, cases `refl`, `step _ ih` | R2 |
| unfold / fold one round | `rw [layer]` / `rw [← layer]` | R3, R16 |
| go through a middle set | `exact hAB.trans hBC` | R4 |
| `A ⊆ A ∪ B` | `Finset.subset_union_left` | R5 |
| read `x ∈ {a}` | `rw [Finset.mem_singleton] at h`, `subst h` | R6 |
| prove `a ∈ {a}` | `exact Finset.mem_singleton_self a` | R6 |
| read `x ∈ A ∪ B`, `y ∈ A.biUnion f` | `rw [Finset.mem_union, Finset.mem_biUnion] at h` | R7, R8 |
| split `… ∨ ∃ a ∈ A, …` | `rcases h with h \| ⟨x, hx, hxs⟩` | R9 |
| empty path | `exact Relation.ReflTransGen.refl` | R10 |
| a path and one more move | `exact Relation.ReflTransGen.tail hab hbc` | R11 |
| choose a side of `∨` | `left` / `right` | R12 |
| `{a}.card → 1` | `rw [Finset.card_singleton]` | R13 |
| is `T` true or not? | `by_cases h : T` | R14 |
| drop the false side of `∨` | `h.resolve_left hA` | R15 |
| `⊆` and `≠` give `⊂` | `hAB.ssubset_of_ne hne`, with `Ne.symm` if needed | R17 |
| `⊂` gives `card <` | `Finset.card_lt_card hss` | R18 |
| at most `Fintype.card α` elements | `Finset.card_le_univ A` | R19 |
| linear arithmetic, contradictions | `omega` | R20 |
| split `↔` | `constructor` | R21 |
| induction on a path | `induction h with`, cases `refl`, `@tail x y _ hxy ih` | R22 |
| enlarge the set in the goal | `apply hAB` | R23 |
| right part of a union | `apply Finset.mem_union_right` | R24 |
| `∃ a ∈ A, …` | `exact ⟨x, hx, h⟩` | R25 |
| `0 ≤ n`, `k ≤ k + 1` | `Nat.zero_le _`, `Nat.le_succ k` | R17, R23 |
| run the planner on a map | `rw [bfs_complete]`, `decide` | R26 |
