# H237 · Heapsort on an array: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033: `intro`, `exact`, `apply`, `rw`, `simp`, `omega`, `induction`,
`termination_by`, `fun x => …`). No Mathlib: this is a core-Lean problem. H011 (Dutch national flag) uses the same
swap and induction tools on a simpler loop; it is not required.
**New here:** cells read with `a[k]!` (no bound proof), `Array.swapIfInBounds`, `Array.Perm`, induction along a
recursive function that contains a `let`, an invariant with an exception that moves, index arithmetic
with `/ 2`, strong induction up a tree, and `List.Pairwise`.

The guide never touches the exercise's functions. It works on `carry`, which moves one value to the right along a
line of cells, and `carryAll`, which calls `carry` for several positions.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`/`exact`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : Int → Prop`, for example). The step changes only the part inside `P (…)`.
- Placeholders are written as Lean binders.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `a[k]!` | the value in cell `k` of `a`, or `default` (for `Int`: `0`) when `k` is not a position of `a`. No bound proof is needed |
| `a[k]` | the value in cell `k`; Lean must know `k < a.size` |
| `(j - 1) / 2` | the parent of cell `j > 0`. On `Nat`, `/` rounds down and `0 - 1 = 0` |
| `a.swapIfInBounds i c` | `a` with cells `i` and `c` exchanged; `a` itself if `i` or `c` is not a position |
| `a.swap i c ⋯ ⋯` | the same, where the two bound proofs `⋯` are part of the term |
| `c : Nat := if … then … else …` | a `let` variable of the function: `c` is a name, and its value is shown after `:=` |
| `if h : p then x else y` | an `if` that names its condition. `fun_induction` prints the value of `c` this way; read it as a plain `if` |
| `xs.Perm ys` | `xs` and `ys` hold the same values, each as often |
| `a.toList` | the cells of `a` as a list |
| `List.Pairwise (fun x1 x2 => x1 ≤ x2) l` | `l.Pairwise (· ≤ ·)`: `x1 ≤ x2` for every `x1` that stands before `x2` in `l` |
| `case case1`, `case2`, `case3` | the goals of `fun_induction`: swap and recursive call, no child is bigger, no child |
| `a✝`, `ih1✝` | names that Lean made and you cannot type. Name them in the `with \| case1 …` line (R13) |

---

## Part 1 · `buildHeap_heap` (milestones `get_swap`, `sift_heap`)

Statement: `Heap (buildHeap a) a.size`: in the array that `buildHeap` returns, no cell is bigger than its parent.
`get_swap` says what a swapped array holds in each cell. `sift_heap` says what `siftDown` repairs: before the call,
the edges out of `i` may be wrong; after it, none is. In the proof, the wrong place moves from `i` to the child `c`.

### Cells of a swapped array

**R1 · `by_cases h : p`** changes the **goal list**: one goal with `h : p`, one with `h : ¬p`.
Placeholders: `(p G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : p ⊢ G`, `h : ¬p ⊢ G` |

**R2 · `getElem!_pos`, `getElem!_neg`** change the **goal**: `xs[k]!` becomes `xs[k]` when `hk : k < xs.size`, and
`default` when `hk : ¬k < xs.size`. Write `rw [getElem!_pos xs k hk]`, or `simp [hk]`, which uses both by
itself. Placeholders: `(xs : Array Int) (k : Nat)`.

| Before | After |
|---|---|
| `hk : k < xs.size ⊢ P xs[k]!` | `⊢ P xs[k]` |
| `hk : ¬k < xs.size ⊢ P xs[k]!` | `⊢ P default` |

**R3 · `simp [Array.swapIfInBounds, hi, hj]`** changes the **goal**: with both bounds known, the two bound tests go
away and `swap` is left. Placeholders: `(xs : Array Int) (i j : Nat)`.

| Before | After |
|---|---|
| `hi : i < xs.size, hj : j < xs.size ⊢ P (xs.swapIfInBounds i j)` | `⊢ P (xs.swap i j ⋯ ⋯)` |

**R4 · `Array.getElem_swap`** changes the **goal**: a cell of a swapped array becomes a nested `if`. Statement:
`(xs.swap i j hi hj)[k] = if k = i then xs[j] else if k = j then xs[i] else xs[k]`.
Placeholders: `(xs : Array Int) (i j k : Nat)` with the bounds `hi`, `hj` and `hk : k < (xs.swap i j hi hj).size`.

| Before | After |
|---|---|
| `⊢ P (xs.swap i j hi hj)[k]` | `⊢ P (if k = i then xs[j] else if k = j then xs[i] else xs[k])` |

**R5 · `rw [if_pos h]`, `rw [if_neg h]`** change the **goal**: an `if` becomes its `then` branch (`h` proves the
condition) or its `else` branch (`h` proves the negation). With `(by omega)` for `h`, the condition is read off
the first `if` in the goal, so list the steps from left to right. With a hypothesis `h` by name, `rw` looks for the
`if` with exactly that condition, also behind an `if` that is not decided yet.
Placeholders: `(i j k c p : Nat) (x y z : Int)`.

| Before | After `rw [if_neg h1]` | After `rw [if_pos h2]` |
|---|---|---|
| `h1 : ¬k = i, h2 : k = j ⊢ P (if k = i then x else if k = j then y else z)` | `⊢ P (if k = j then y else z)` | `⊢ P y` |

| Before | After `rw [if_neg h]` |
|---|---|
| `h : ¬p = c ⊢ P (if j = i then x else y) (if p = c then x else z)` | `⊢ P (if j = i then x else y) z` |

**R6 · `split`** changes the **goal list**: one goal per branch of the first `if`, with its condition as a new
hypothesis. Use it when you do not know which branch holds. Placeholders: `(c : Prop) [Decidable c] (x y : Int)`
(`[Decidable c]`: Lean can compute whether `c` holds, as it can for `k = i` on `Nat`).

| Before | After |
|---|---|
| `⊢ P (if c then x else y)` | `h✝ : c ⊢ P x`, `h✝ : ¬c ⊢ P y` |

**R7 · `have G := fun x => lemma … x …`** changes the **context**: `G` is the lemma with its fixed arguments and its
premises filled in, for every `x`. For milestone 1, `fun x => get_swap a i c x (by omega) (by omega)` proves the two
bounds once. Then `rw [G]` rewrites the first cell it finds, and every copy of that cell; `rw [G, G]` rewrites
two different cells; `rw [G k]` names the cell. Placeholders: `(f g : Nat → Int)` for "new cell" and "old cell", and
a lemma `cell : ∀ i j x, i < n → j < n → f x = g x`.

| Before | After the `have` | After `rw [G k]` | After `rw [G]` |
|---|---|---|---|
| `⊢ P (f k) (f m)` | `G : ∀ (x : Nat), f x = g x ⊢ P (f k) (f m)` | `⊢ P (g k) (f m)` | `⊢ P (g k) (g m)` |

**R8 · `unfold Array.swapIfInBounds`** changes the **goal**: the two bound tests become visible. For `swap_perm`,
which has no bounds among its premises: `split` (R6) then gives the case with a swap and the cases without.
Placeholders: `(xs : Array Int) (i j : Nat)`.

| Before | After |
|---|---|
| `⊢ P (xs.swapIfInBounds i j)` | `⊢ P (if h₁ : i < xs.size then if h₂ : j < xs.size then xs.swap i j h₁ h₂ else xs else xs)` |

**W1** (in the guide) is a read-after-swap lemma for cells 0 and 1. **W2** uses it on two neighbours:

```lean-goal
⊢ (a.swapIfInBounds 0 1)[j]! ≤ (a.swapIfInBounds 0 1)[j - 1]!
⊢ (if j = 0 then a[1]! else if j = 1 then a[0]! else a[j]!) ≤ if j - 1 = 0 then a[1]! else if j - 1 = 1 then a[0]! else a[j - 1]!
⊢ a[j]! ≤ if j - 1 = 1 then a[0]! else a[j - 1]!
```

### Permutations, and the sizes they give

**R9 · `Array.swap_perm`** **closes** the goal. Statement: `(xs.swap i j hi hj).Perm xs`. Write
`Array.swap_perm _ _`. Placeholders: `(xs : Array Int) (i j : Nat)` and the two bounds.

| Before | After |
|---|---|
| `⊢ (xs.swap i j hi hj).Perm xs` | closed |

**R10 · `Array.Perm.trans`** changes the **goal**. Statement: `xs.Perm ys → ys.Perm zs → xs.Perm zs`. The term
`ih.trans h` gives the whole proof at once. Placeholders: `(xs ys zs : Array Int)`.

| Before | After `apply Array.Perm.trans ih` |
|---|---|
| `ih : xs.Perm ys ⊢ xs.Perm zs` | `⊢ ys.Perm zs` |

**R11 · `Array.Perm.refl`** **closes** the goal. Statement: `Array.Perm.refl xs : xs.Perm xs`. Write `.refl _` when
the goal is known. Placeholders: `(xs : Array Int)`.

| Before | After |
|---|---|
| `⊢ xs.Perm xs` | closed |

**R12 · `Array.Perm.size_eq`** changes the **context**. Statement: `xs.Perm ys → xs.size = ys.size`; with
`hp : xs.Perm ys`, write `hp.size_eq`. Placeholders: `(xs ys : Array Int)`.

| Before | After `have hz : xs.size = ys.size := hp.size_eq` |
|---|---|
| `hp : xs.Perm ys ⊢ n ≤ xs.size` | `hz : xs.size = ys.size ⊢ n ≤ xs.size` |

### Induction along the recursion

**R13 · `fun_induction f x y z with | case1 … | case2 …`** changes the **goal list**: one goal per branch of `f`.
Each goal has the tests of its branch, the `let` variables, and an `ih` for each recursive call. A hypothesis about
the arguments that is in the context before the call becomes a premise of `ih`, stated for the **new** arguments.
Placeholders: `(a : Array Int) (n i : Nat)`, and `hn : n ≤ a.size` for the hypothesis.

| Before | After |
|---|---|
| `hn : n ≤ a.size ⊢ n ≤ (carry n a i).size` | case1: `c✝ : Nat := i✝ + 1, h✝ : a✝[c✝]! < a✝[i✝]!, ih1✝ : n ≤ (a✝.swapIfInBounds i✝ c✝).size → n ≤ (carry n (a✝.swapIfInBounds i✝ c✝) c✝).size, hn : n ≤ a✝.size ⊢ n ≤ (carry n (a✝.swapIfInBounds i✝ c✝) c✝).size` |
| | case2: `c✝ : Nat := i✝ + 1, h✝ : ¬a✝[c✝]! < a✝[i✝]!, hn : n ≤ a✝.size ⊢ n ≤ a✝.size` |
| | case3: `h✝ : ¬i✝ + 1 < n, hn : n ≤ a✝.size ⊢ n ≤ a✝.size` |

Name everything in this order: `| case1 a i hl c hlt ih`, `| case2 a i hl c hlt`, `| case3 a i hl`. The argument `n`
never changes, so it is not in the list.

**R14 · `apply ih`** changes the **goal list**: one goal per premise of `ih`. Placeholders:
`(A B Q : Prop) (ih : A → B → Q)`.

| Before | After |
|---|---|
| `ih : A → B → Q ⊢ Q` | `⊢ A`, `⊢ B` |

**R15 · `grind`** **closes** the goal. It looks up the value of a `let` variable, splits its `if`, and combines
order facts about cells with arithmetic. State the facts about `c` once, by `grind`; after that `omega` can use them.
Placeholders: `(n : Nat) (x y : Int)`; in the second row `(xs : Array Int) (j : Nat)`.

| Before | After |
|---|---|
| `hn : 2 < n, c : Nat := if x < y then 2 else 1 ⊢ (c = 1 ∨ c = 2) ∧ c < n` | closed |
| `hj : j = 1 ∨ j = 2, c : Nat := if xs[1]! < xs[2]! then 2 else 1 ⊢ xs[j]! ≤ xs[c]!` | closed |

**R16 · `omega`** **closes** a goal of linear arithmetic over `Nat` and `Int`. It knows that `/ 2` rounds down and
that `Nat` subtraction stops at 0. If the hypotheses contradict each other, it closes any goal.
It also closes a goal `∀ j, … → …` of this kind without `intro`. Placeholders: `(i j n : Nat)`.

| Before | After |
|---|---|
| `h0 : 0 < j, h : (j - 1) / 2 = i ⊢ j = 2 * i + 1 ∨ j = 2 * i + 2` | closed |
| `h0 : 0 < j, hj : j < n, h : n / 2 ≤ (j - 1) / 2 ⊢ G` | closed |

**R17 · `subst h`** changes the **context and the goal**: for `h : j = i` with two variables, `i` is replaced by `j`
everywhere, and `h` disappears. Placeholders: `(i j : Nat) (P : Nat → Prop)`.

| Before | After |
|---|---|
| `h : j = i, hp : P j ⊢ P i` | `hp : P j ⊢ P j` |

**R18 · `rw [hp] at h`** changes the **context**: it rewrites the hypothesis `h`. `rwa [hp] at h` does the same and
then closes the goal with `h`. Placeholders: `(p i : Nat) (x : Int) (f : Nat → Int)`.

| Before | After |
|---|---|
| `hp : p = i, h : x ≤ f p ⊢ x ≤ f i` | `h : x ≤ f i ⊢ x ≤ f i` |

**R20 · `refine f _ ?_ (by omega)`** changes the **goal list**: it applies `f`; the arguments you write are checked at
once, `_` is found by Lean, and each `?_` becomes a goal. Use it for a milestone with several premises of
which one is long. Placeholders: `(Q R : Prop) (f : ∀ k, k ≤ n → R → i < n → Q)`.

| Before | After `refine f 0 (by omega) ?_ hi` |
|---|---|
| `hi : i < n ⊢ Q` | `⊢ R` |

**R21 · `induction i generalizing a with`** changes the **goal list**: `zero` and `succ`. In `succ`, `ih` holds for
every array, and a hypothesis about `a` becomes a premise of `ih`. You need that when the recursive call gets another
array. Placeholders: `(Q : Array Int → Prop) (i : Nat) (a : Array Int) (h : Q a)`.

| Before | After |
|---|---|
| `h : Q a ⊢ Q (carryAll i a)` | zero: `h : Q a ⊢ Q (carryAll 0 a)` |
| | succ: `a✝ : ∀ (a : Array Int), Q a → Q (carryAll n✝ a), h : Q a ⊢ Q (carryAll (n✝ + 1) a)` |

Write `| succ i ih => …` to name the number and the induction hypothesis. `exact ih _ …` works although the goal says
`carryAll (i + 1) a`: Lean unfolds one step of the recursion by itself.

**R22 · `rw [← hz]`** changes the **goal**: with `hz : m = n`, `n` becomes `m`. Use it when `ih` speaks of the size
of the new array and the goal of the size of the old one. Placeholders: `(b a : Array Int)`.

| Before | After |
|---|---|
| `hz : b.size = a.size, ih : Q b b.size ⊢ Q b a.size` | `⊢ Q b b.size` |

**R23 · `Int.le_trans`, `Int.le_refl`, `Int.le_of_lt`** are the order facts on `Int`:
`x ≤ y → y ≤ z → x ≤ z`, `x ≤ x`, `x < y → x ≤ y`. The last two **close** the goal.
Placeholders: `(x y z : Int)`.

| Before | After |
|---|---|
| `h1 : x ≤ y ⊢ x ≤ z` | `⊢ y ≤ z` after `apply Int.le_trans h1` |
| `⊢ x ≤ x` | closed by `exact Int.le_refl x` |
| `h : x < y ⊢ x ≤ y` | closed by `exact Int.le_of_lt h` |

---

## Part 2 · `heapsort_perm`

Statement: `(heapsort a).Perm a`: sorting loses no value and invents none. It needs no new entry. Every step of the
algorithm is a swap or nothing, so chain permutations (R10) along the recursion of `buildFrom` and `popAll` (R21), with
`.refl _` (R11) at zero. **W3** (in the guide) does the same for the size through `carry` and `carryAll`:

```lean-goal
⊢ (carry n a i).size = a.size
⊢ (carryAll i a).size = a.size
```

---

## Part 3 · `heapsort_sorted` (milestones `sift_rest`, `root_max`, `popAll_sorted`)

Statement: `(heapsort a).toList.Pairwise (· ≤ ·)`: a value that stands earlier in the list is ≤ each later one.
`popAll_sorted` carries the invariant: a heap in front, and every cell ≤ every later cell of the final part.
`root_max` says why the root may go to the end, and `sift_rest` why sifting does not disturb the end.

**R19 · `obtain ⟨h1, h2⟩ := h`** changes the **context**: a conjunction becomes two hypotheses. It also takes a term:
`obtain ⟨h1, h2⟩ := ih (by …)`. Placeholders: `(A B G : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ⊢ G` | `h1 : A, h2 : B ⊢ G` |

**R24 · `induction j using Nat.strongRecOn with | ind j ih => …`** changes the **goal**: one goal, with an `ih` for
every smaller number. Use it when the step goes from `j` to `(j - 1) / 2` and not to `j - 1`.
Placeholders: `(P : Nat → Prop) (j : Nat)`.

| Before | After |
|---|---|
| `j : Nat ⊢ P j` | `a✝ : ∀ (m : Nat), m < n✝ → P m ⊢ P n✝` |

**W4** (in the guide) uses it with a step that halves:

```lean-goal
⊢ f j ≤ f 0
```

**R25 · `rw [List.pairwise_iff_getElem]`** changes the **goal**: `Pairwise` becomes a statement about two positions
`i < j`. Placeholders: `(l : List Int)`.

| Before | After |
|---|---|
| `⊢ List.Pairwise (fun x1 x2 => x1 ≤ x2) l` | `⊢ ∀ (i j : Nat) (_hi : i < l.length) (_hj : j < l.length), i < j → l[i] ≤ l[j]` |

**R26 · `Array.length_toList`** changes the **goal or a hypothesis**. Statement: `xs.toList.length = xs.size`.
Placeholders: `(xs : Array Int) (i : Nat)`.

| Before | After `rw [Array.length_toList] at hi` |
|---|---|
| `hi : i < xs.toList.length ⊢ G` | `hi : i < xs.size ⊢ G` |

**R27 · `change T at h`** changes the **context**: `h` is restated as `T`. Lean accepts it when both become the same
after unfolding definitions. Use it to put the name of a function back. Placeholders: `twice`, defined by
`def twice (a : Array Int) : Array Int := carry a.size (carry a.size a 0) 0`.

| Before | After `change P (twice a)[0]! at h` |
|---|---|
| `h : P (carry a.size (carry a.size a 0) 0)[0]! ⊢ P 7` | `h : P (twice a)[0]! ⊢ P 7` |

**R28 · `simpa [hi] using h`** **closes** the goal: it simplifies `h` and the goal in the same way and compares them.
Here `xs.toList[i]` and `xs[i]!` both become `xs[i]`. `by simpa using hn` also turns `n ≤ a.size` into the same bound
for a swapped array. Placeholders: `(xs : Array Int) (i : Nat)`.

| Before | After |
|---|---|
| `hi : i < xs.size, h : 0 ≤ xs[i]! ⊢ 0 ≤ xs.toList[i]` | closed |

---

## Traps

- `omega` reads the value of the `let` variable `c`, but that value is an `if … then … else …` over `Nat`, which
  counts as one unknown number. So `c = 2 * i + 1 ∨ c = 2 * i + 2` by `omega` fails, and by `grind` it works (R15).
- In `sift_heap`, `grind` alone does not prove that a child of `i` is ≤ `a[c]!`: with `h1`, `h2` and `ih` in the context
  it splits too many cases and fails. State `j = 2 * i + 1 ∨ j = 2 * i + 2` with `omega` first (R16); then `grind` works.
- In `sift_heap`, `rw [G, G, if_neg (by omega)]` fails at the goal `h1`: `(by omega)` must prove `¬j = i`, the condition
  of the first `if`, which is not known there. Give the hypothesis about the parent by name (R5).
- `fun_induction siftDown a n i <;> grind [get_swap]` does not prove `sift_heap`. Take the edges one by one.
- The hypotheses `hn`, `hk`, `h1`, `h2` must be in the context before `fun_induction`. Then `ih` asks for them at the new
  array and the new cell `c`. That is the point where you use that the exception moves.
- Without `generalizing a` (R21), `ih` speaks of the old array only. The error depends on how you use `ih`:
  - `exact (ih _).trans …` (the two permutation lemmas): "Function expected at `ih`".
  - `apply ih` (`buildFrom_heap`, `popAll_sorted`): "could not unify the conclusion of `ih`".
- `apply ih` gives that second error also when `rw [← hz]` (R22) is missing: the goal has `a.size`, but `ih` speaks of
  the size of the sifted array. To tell the two causes apart, read the line "The full type of `ih` is" in the error:
  - it does not start with `∀ (a : Array Int)`: `generalizing a` is missing (R21);
  - it starts with `∀ (a : Array Int)`, and the goal has `a.size`: `rw [← hz]` is missing (R22).
- Leave the two bounds out of `have G := …` (R7), and each `rw [G]` adds bound goals that you must prove
  at every use.
- Plain induction does not prove `root_max`: `ih` is about `j`, and the parent of `j + 1` is another cell (R24).
- In the last step, `simpa` does not see that `popAll a.size (buildHeap a)` is `heapsort a`. Use `change` first (R27).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| two cases on a fact | `by_cases h : p` | R1 |
| `a[k]!` in bounds, out of bounds | `simp [hk]` | R2 |
| `swapIfInBounds` → `swap`, bounds known | `simp [Array.swapIfInBounds, hi, hj, …]` | R3 |
| cell of a swapped array | `Array.getElem_swap` | R4 |
| choose a branch of the first `if` | `rw [if_pos (by omega)]`, `rw [if_neg (by omega)]` | R5 |
| choose a branch of a later `if` | `rw [if_neg h]`, with `h` by name | R5 |
| one goal per branch | `split` | R6 |
| a lemma for every cell, premises done | `have G := fun x => get_swap a i c x (by omega) (by omega)` | R7 |
| `swapIfInBounds`, bounds not known | `unfold Array.swapIfInBounds; split` | R8 |
| a swap is a permutation | `Array.swap_perm _ _` | R9 |
| chain permutations | `ih.trans h` | R10 |
| nothing changed | `.refl _` | R11 |
| size from a permutation | `hp.size_eq` | R12 |
| induction along a function | `fun_induction siftDown a n i with \| case1 a i hl c hlt ih => …` | R13 |
| use the induction hypothesis | `apply ih` | R14 |
| facts about a `let` variable | `grind` | R15 |
| index arithmetic with `/ 2` | `omega` | R16 |
| replace a variable | `subst h` | R17 |
| rewrite a hypothesis, then finish | `rwa [hp] at h` | R18 |
| split a conjunction | `obtain ⟨h1, h2⟩ := h` | R19 |
| apply a milestone, one premise left | `refine f _ ?_ (by omega)` | R20 |
| induction when the array changes | `induction i generalizing a with` | R21 |
| make sizes match | `rw [← hz]` | R22 |
| order on `Int` | `Int.le_trans`, `Int.le_refl`, `Int.le_of_lt` | R23 |
| induction up the tree | `induction j using Nat.strongRecOn with \| ind j ih => …` | R24 |
| sorted list → two cells | `rw [List.pairwise_iff_getElem]` | R25 |
| length of `toList` | `rw [Array.length_toList] at hi` | R26 |
| put a name back | `change … at h` | R27 |
| `a[i]!` against `a.toList[i]` | `simpa [hi, hj] using h` | R28 |
