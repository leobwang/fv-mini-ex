# H229 · Every path an RRT tree returns is collision-free: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): lists, `structure`, `inductive` relations, induction on ℕ.
**New here:** `Relation.ReflTransGen` (zero or more steps of a relation), an invariant that you write
yourself, a recursion that jumps to a smaller index (strong induction), `List.IsChain`, and the
`Option`-valued `head?`/`getLast?`.

**The model.** An RRT grows a tree of points that the robot can reach. The real planner draws a random
sample, finds the nearest node, moves a bounded distance towards the sample, checks the segment, and appends the
new point. Here a `Step` appends *any* point `q` under *any* existing node `i`, as long as the check
passes, so the theorems cover every sampler and every nearest-neighbour rule. The check `ok` is an
arbitrary function to `Bool`; what it guarantees is the hypothesis `hok` (soundness).

| Object | What it is |
|---|---|
| `Point` | `ℝ × ℝ`, a point of the plane |
| `lerp p q t` | the point a fraction `t` of the way from `p` to `q`; for `0 ≤ t ≤ 1` these are the points of the segment |
| `Node` | a point `pt` and the index `parent` of its parent |
| `ptOf T i`, `parOf T i` | the point and the parent index of node `i` of the tree `T` |
| `Step ok T T'` | `T'` is `T` with one checked node appended |
| `Built ok start T` | zero or more steps lead from the root alone to `T` |
| `pathTo T j` | the points from the root to node `j`, found by following parents |

An example. The tree with nodes 0 = `⟨s, 0⟩`, 1 = `⟨a, 0⟩`, 2 = `⟨b, 0⟩`, 3 = `⟨c, 1⟩` has the paths
`pathTo T 3 = [s, a, c]` and `pathTo T 2 = [s, b]`. The root's stored parent is 0. Since `0 < 0` is
false, `pathTo` stops there.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`, wherever it sits in a
  larger goal. When a step changes the context only, the goal is written `G`.
- Placeholders are written as Lean binders. `{α : Type}` is any type; in the exercise it is `Node` or
  `Point`.
- Some entries use the guide's own objects: `keyOf l i` is the key of record `i` of a list, `Grow` appends
  an even number to a list, and `heapPath n` is the path from 0 to `n` in a binary heap.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `{ pt := q, parent := i }` | the node `⟨q, i⟩`, as Lean prints it |
| `T ++ [x]` | the list `T` with `x` appended at the end, at index `T.length` |
| `l.getD i d` | entry `i` of `l`, counted from 0, or the default `d` if there is none |
| `l.head?`, `l.getLast?` | `some` of the first or last entry; `none` for `[]` |
| `o.or o'` | `o` if it is `some …`, otherwise `o'` |
| `x ∈ some a` | the option `some a` holds `x`, i.e. `a = x` |
| `List.IsChain R l` | `R x y` for any two neighbours `x, y` of `l`, in that order |
| `Relation.ReflTransGen r a b` | `b` is reached from `a` by zero or more steps `r x y` |
| `∀ m < j, …` | `∀ m, m < j → …` |
| `Set.Icc 0 1` | the closed interval from 0 to 1 |
| `T✝`, `a✝` | something you cannot name; give it a name in the pattern if you need it |

---

## Part 1 · `old_node` (milestone 1)

Statement: if `k < T.length`, node `k` of `T ++ [x]` has the same point and the same parent as node `k` of `T`.

**R1 · `unfold d`** changes the **goal**: the defined name becomes its body. In the exercise:
`unfold ptOf parOf`. Placeholders: `(l : List Rec) (i : ℕ)`, with `keyOf l i := (l.getD i ⟨0, 0⟩).key`.

| Before | After |
|---|---|
| `⊢ P (keyOf l i)` | `⊢ P (l.getD i { key := 0, tag := 0 }).key` |

**R2 · `rw [List.getD_append _ _ _ _ hn]`** changes the **goal**. The lemma: if `n < l.length`, then
`(l ++ l').getD n d = l.getD n d`. The four `_` are `l l' d n`, and `hn : n < l.length` fixes `n`.
`rw` replaces every copy of the entry at once. Placeholders: `{α : Type} (l l' : List α) (d : α) (n : ℕ)`.

| Before | After |
|---|---|
| `hn : n < l.length ⊢ P ((l ++ l').getD n d)` | `⊢ P (l.getD n d)` |

---

## Part 2 · `TreeInv` (milestone 2, a definition)

You choose the property that links `Built` to `pathTo`. It is a conjunction, and its two roles are in the
SKELETON. No tactic is involved, but there are two tests:

- **It is preserved.** From the property for `T` you must be able to prove it for `T ++ [⟨q, i⟩]`.
  If the proof lacks a fact about `T`, add that fact to the definition.
- **It is enough.** Knowing only the property and `j < T.length`, you must see why `pathTo T j` starts at
  the root and why its last edge was checked.

W1 below shows an invariant of a list that grows at the end, stated entry by entry.

---

## Part 3 · `inv_built` (milestone 3)

Statement: every built tree has the property `TreeInv`.

**R3 · `induction h with | refl => … | @tail x y _ hstep ih => …`** changes the **goal list and the
context**. For `h : Relation.ReflTransGen r a b`, a goal about the endpoint `b` becomes one goal for
the start `a` and one for a last step from `x` to `y`, with `ih` the statement at `x`. The `@` makes the two endpoints `x y`
nameable; the `_` is the run from `a` to `x`, which you do not need. `induction` works on
`hT : Built …` directly. Placeholders: `{α : Type} (r : α → α → Prop) (a b : α) (P : α → Prop)`.

| Before | After |
|---|---|
| `h : Relation.ReflTransGen r a b ⊢ P b` | `⊢ P a`, `x y : α, hstep : r x y, ih : P x ⊢ P y` |

**R4 · `cases hs with | push a ha => …`** changes the **context and the goal**. A step was made by
its constructor, so you get the constructor's fields, and the new list `l'` is replaced by its form.
Name only the fields that are not already known: `l` is known here, so `push` takes two names. In the exercise
`grow` takes four: `i q hi hq`. Placeholders: `(l l' : List ℕ)`, where `Grow.push` appends an even `a`.

| Before | After |
|---|---|
| `l l' : List ℕ, hs : Grow l l' ⊢ P l'` | `l : List ℕ, a : ℕ, ha : a % 2 = 0 ⊢ P (l ++ [a])` |

**R5 · `rw [List.length_append, List.length_singleton] at h`** changes the **context**: the length of an
append is the sum of the lengths, and `[a]` has length 1. For the singleton start use only the second lemma.
Placeholders: `{α : Type} (l : List α) (a : α) (j : ℕ)`.

| Before | After `List.length_append` | After `List.length_singleton` |
|---|---|---|
| `h : j < (l ++ [a]).length ⊢ G` | `h : j < l.length + [a].length ⊢ G` | `h : j < l.length + 1 ⊢ G` |

**R6 · `omega`** **closes** a goal that follows from linear facts about natural numbers in the context. If the
context is contradictory, it closes any goal. It treats `T.length` and `parOf T j` as unknown
numbers. Placeholders: `(j m : ℕ) (P : Prop)`.

| Before | After |
|---|---|
| `h0 : 0 < j, h : j < 1 ⊢ P` | no goals |
| `h : m < j ⊢ 0 < j` | no goals |

**R7 · `obtain ⟨h1, h2⟩ := h`** changes the **context**: a conjunction becomes its parts. Write
`⟨h1, h2, h3⟩` for three parts, and `_` for a part you do not need. `h` may be any proof term, such as `ih m hm hn`.
Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ⊢ G` | `h1 : A, h2 : B ⊢ G` |

**R8 · `rw [(h k hk).1]`** changes the **goal**: `h k hk` is a pair of equations, `.1` is the first and `.2` the
second. In the exercise the pair is `old_node T _ k hk`, and the `_` is the appended node. Placeholders:
`(f f' u u' : ℕ → ℕ)` and `h : ∀ k, k < n → f' k = f k ∧ u' k = u k`.

| Before | After `rw [(h k hk).1]` | After `rw [(h k hk).2]` |
|---|---|---|
| `⊢ P (f' k) (u' k)` | `⊢ P (f k) (u' k)` | `⊢ P (f k) (u k)` |

**R9 · `have hcase : j < n ∨ j = n := by omega`, then `rcases hcase with hlt | rfl`** changes the
**context**, then the **goal list**: an old index and the new index. The pattern `rfl` uses the
equation at once and replaces one side by the other. Here `n` disappears; in the exercise `n` is
`T.length`, which is not a variable, so `j` disappears and you see `T.length` instead.
Placeholders: `(P : ℕ → Prop) (n j : ℕ)`.

| Before | After `have` | After `rcases` |
|---|---|---|
| `hj : j < n + 1 ⊢ P j` | `hcase : j < n ∨ j = n ⊢ P j` | `hlt : j < n ⊢ P j`, `hnew : P j ⊢ P j` |

**R10 · `rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]`** changes the **goal**: an entry past
the end of `l` is an entry of `l'`, with the index moved down by `l.length`. The lemma needs `l.length ≤ n`; for
`n = l.length` that is `le_rfl`. If `l'` is `[x]`, `rfl` then evaluates entry 0. Placeholders:
`{α : Type} (l l' : List α) (d : α)`.

| Before | After `List.getD_append_right` | After `Nat.sub_self` |
|---|---|---|
| `⊢ P ((l ++ l').getD l.length d)` | `⊢ P (l'.getD (l.length - l.length) d)` | `⊢ P (l'.getD 0 d)` |

**W1: an invariant of a growing log.** Start from `[0]` and append even numbers. Every entry stays even:

```lean-goal
⊢ ∀ j < l.length, l.getD j 0 % 2 = 0
```

The proof is R3, then R4, R5, R9 in the `tail` case. The old entries use R2 and `ih`; the new entry
uses R10 and the guard of the step.

---

## Part 4 · `path_head_last` (milestone 4)

Statement: with `TreeInv`, the path to node `j` starts at `start` and ends at the point of node `j`.

**R11 · `induction j using Nat.strong_induction_on with | _ j ih => …`** changes the **context**: `ih` is
the statement for every `m < j`, not only for `j - 1`. A hypothesis about `j`, such as `hj : j < n`,
becomes a condition inside `ih`. Placeholders: `(P : ℕ → Prop) (n j : ℕ)`.

| Before | After |
|---|---|
| `hj : j < n ⊢ P j` | `ih : ∀ m < j, m < n → P m, hj : j < n ⊢ P j` |

**R12 · `rw [f]`**, for a recursive `f`, changes the **goal**: a call becomes the function's body. The
recursive call in the body stays folded. Here `f` is the guide's `heapPath`; in the exercise, `pathTo`.
Placeholders: `(n : ℕ) (P : List ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (heapPath n)` | `⊢ P (if n / 2 < n then heapPath (n / 2) ++ [n] else [n])` |

**R13 · `split_ifs with hp`** changes the **goal list and the context**: one goal per branch, with `hp` the
condition or its negation. All `if`s with the same condition are split together.
Placeholders: `{α : Type} (c : Prop) [Decidable c] (x y : α)`; the bracket says that `c` can be decided, which holds for `<` on ℕ.

| Before | After |
|---|---|
| `⊢ P (if c then x else y)` | `hp : c ⊢ P x`, `hp : ¬c ⊢ P y` |

**R14 · `rw [List.head?_append]`** changes the **goal**: the head of `l ++ l'` is the head of `l` if there is one,
otherwise the head of `l'`. Placeholders: `{α : Type} (l l' : List α)`.

| Before | After |
|---|---|
| `⊢ P (l ++ l').head?` | `⊢ P (l.head?.or l'.head?)` |

**R15 · `rw [List.getLast?_append]`** changes the **goal**: the last entry of `l ++ l'` is the last entry of
`l'` if there is one, otherwise the last entry of `l`. Placeholders: `{α : Type} (l l' : List α)`.

| Before | After |
|---|---|
| `⊢ P (l ++ l').getLast?` | `⊢ P (l'.getLast?.or l.getLast?)` |

Once the first option is `some a`, `.or` returns it, and `rfl` closes `(some a).or o = some a`. So
`rfl` also closes `[a].getLast?.or o = some a`.

**R16 · `by_contra hne`** changes the **goal and the context**: the negated goal is a new hypothesis, and the
goal is `False`. To close it, apply a negation to a proof of what it denies: `hp (…)`. From `hne : ¬j = 0`,
`Nat.pos_of_ne_zero hne` is `0 < j`. Placeholders: `(j : ℕ)`.

| Before | After |
|---|---|
| `⊢ j = 0` | `hne : ¬j = 0 ⊢ False` |

**R17 · `subst h`** changes the **context and the goal**: for `h : j = 0` or `h : a = x` with `j` or `x` a
variable, the variable is replaced everywhere and `h` is used up. Placeholders: `(P : ℕ → Prop) (j : ℕ)`.

| Before | After |
|---|---|
| `j : ℕ, h : j = 0 ⊢ P j` | `⊢ P 0` |

**W2: a property of a jumping recursion.** Every entry of `heapPath n` is at most `n`:

```lean-goal
⊢ ∀ x ∈ heapPath n, x ≤ n
```

The proof is R11, R12, R13. In the first branch, `ih (n / 2) hp` is the statement for the parent.

---

## Part 5 · `path_chain_ok` (milestone 5)

Statement: with `TreeInv`, `ok` is true on every edge of the path to node `j`.

**R18 · `rw [List.isChain_append]`** changes the **goal**: `l ++ l'` is a chain when both parts are, and the last
entry of `l` is related to the first entry of `l'`. Placeholders: `{α : Type} (R : α → α → Prop) (l l' : List α)`.

| Before | After |
|---|---|
| `⊢ List.IsChain R (l ++ l')` | `⊢ List.IsChain R l ∧ List.IsChain R l' ∧ ∀ x ∈ l.getLast?, ∀ y ∈ l'.head?, R x y` |

**R19 · `exact List.isChain_singleton a`** **closes** the goal: a one-entry list has no neighbours.
Placeholders: `{α : Type} (R : α → α → Prop) (a : α)`.

| Before | After |
|---|---|
| `⊢ List.IsChain R [a]` | no goals |

**R20 · `rw [e] at hx`** changes the **context**. With `e : l.getLast? = some a`, the hypothesis `hx` says
which entry `x` is. In the exercise, `e` is the second half of milestone 4 at the parent.
Placeholders: `{α : Type} (l : List α) (a x : α)`.

| Before | After |
|---|---|
| `hx : x ∈ l.getLast? ⊢ G` | `hx : x ∈ some a ⊢ G` |

**R21 · `rw [List.head?_cons] at hy`** changes the **context**: the head of `[a]` is `some a`.
Placeholders: `{α : Type} (a y : α)`.

| Before | After |
|---|---|
| `hy : y ∈ [a].head? ⊢ G` | `hy : y ∈ some a ⊢ G` |

**R22 · `rw [Option.mem_some_iff] at hx`** changes the **context**: membership in `some a` is an equation, with
`a` on the left. Then `subst hx` (R17) removes `x`. Placeholders: `{α : Type} (a x : α)`.

| Before | After |
|---|---|
| `hx : x ∈ some a ⊢ G` | `hx : a = x ⊢ G` |

**W3: gluing one entry onto a chain.** `l` is increasing and ends in 3, so `l ++ [7]` is increasing. After
R18, R19 and `intro x hx y hy`, the steps R20, R21, R22, R17 turn the joint into a fact about two numbers:

```lean-goal
⊢ x < y
⊢ 3 < 7
```

---

## Part 6 · `rrt_path_safe`

Statement: for every built tree and every node `j` of it, the path starts at `start` and ends at node `j`,
every two neighbours on it passed the check `ok`, and every segment between neighbours lies in `free`.
Milestones 3, 4 and 5 do the work: milestone 5 is the third conjunct, and R23 turns it into the last one.

**R23 · `exact h.imp hRS`** **closes** the goal. `List.IsChain.imp`: if `R a b` implies `S a b`, a chain for
`R` is a chain for `S`. In the exercise `R` is "the check passed", `S` is "the segment is free", and `hok`
is the implication. Placeholders: `{α : Type} (R S : α → α → Prop) (l : List α)`.

| Before | After |
|---|---|
| `hRS : ∀ (a b : α), R a b → S a b, h : List.IsChain R l ⊢ List.IsChain S l` | no goals |

---

## Part 7 · `rrt_vertices_free`

Statement: if `start` is free, every point of every returned path is free. Part 6 does not give this. The tree
`[⟨start, 0⟩]` has the path `[start]`, which has no segment, so the two chains of Part 6 hold even
when `start` is inside an obstacle. That is why the hypothesis `hstart : free start` is needed, and only here.

Follow the path as in Part 5: strong induction (R11), one call of `pathTo` (R12), split the `if` (R13). A point of the
longer path is on the parent's path, where `ih` holds, or it is the last point. The last point is the end of
a checked edge, so soundness at `t = 1` says that it is free.

**R24 · `rw [List.mem_append, List.mem_singleton] at h`** changes the **context**: an entry of `l ++ [a]` is an
entry of `l` or it is `a`. Then split the `∨` with `rcases h with hold | rfl` (R9). On the one-point path use only
`List.mem_singleton`. Placeholders: `{α : Type} (l : List α) (a x : α)`.

| Before | After `List.mem_append` | After `List.mem_singleton` |
|---|---|---|
| `h : x ∈ l ++ [a] ⊢ G` | `h : x ∈ l ∨ x ∈ [a] ⊢ G` | `h : x ∈ l ∨ x = a ⊢ G` |

**R25 · `have h1 := h 1 ⟨zero_le_one, le_rfl⟩`** changes the **context**: `h` holds for every `t` in the interval,
and this is `h` at `t = 1`. Membership in `Set.Icc 0 1` is the pair `0 ≤ t ∧ t ≤ 1`, so its proof is a
pair. Placeholders: `(P : ℝ → Prop) (a b : ℝ)`, with `mix a b t := (1 - t) * a + t * b`.

| Before | After |
|---|---|
| `h : ∀ t ∈ Set.Icc 0 1, P (mix a b t) ⊢ G` | `h1 : P (mix a b 1) ⊢ G` |

**R26 · `simp [f] at h`** changes the **context**: `simp` unfolds `f` in `h` and computes. In the exercise:
`simp [lerp] at h1`, which turns `lerp p q 1` into `q`. Placeholders: as in R25.

| Before | After |
|---|---|
| `h : P (mix a b 1) ⊢ G` | `h : P b ⊢ G` |

---

## Traps

- `simp [pathTo]` and `simp only [pathTo]` loop (*maximum recursion depth has been reached*): the body
  contains another call, and `simp` unfolds that one too. Use `rw [pathTo]` (R12).
- Ordinary induction on `j` gives `ih` at `j` while `pathTo T (j + 1)` calls itself at
  `parOf T (j + 1)`, which can be any smaller index. Use strong induction (R11).
- `rw [List.getD_append …]` on a goal with `ptOf` says *Did not find an occurrence of the pattern*. The
  `getD` is inside the definition: unfold first (R1).
- `TreeInv` does not need the conjunct `0 < T.length`. No step starts from the empty list: the guard
  `hi : i < T.length` gives `0 < T.length` by `omega` (R6), which `old_node` at 0 needs. If you add the
  conjunct anyway, it is preserved too, and you prove it once more in each case of `inv_built`.
- The root's parent does not need its own conjunct. `pathTo T 0` stops whatever the root's parent is, because
  `parOf T 0 < 0` is false.
- In the old-node case, rewrite the parent of `j` before the point of the parent. `old_node` at the parent needs
  its index in the form `parOf T j`, not `parOf (T ++ [x]) j`.
- `cases hstep with | grow T i q hi hq` fails with *Too many variable names provided*: the old tree is already
  known, so the constructor gives only `i q hi hq` (R4).
- In `| tail _ hstep ih` without `@`, the two trees are printed as `b✝` and `c✝`, and you cannot pass them
  to `old_node`. Write `| @tail T T' _ hstep ih` (R3).
- `hok` is used only in the last two theorems. The milestones speak about `ok`, not about `free`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| see `getD` behind the names | `unfold ptOf parOf` | R1 |
| an old entry of `T ++ [x]` | `rw [List.getD_append _ _ _ _ hk]` | R2 |
| induction on the steps | `induction hT with \| refl => … \| @tail T T' _ hstep ih => …` | R3 |
| open a step | `cases hstep with \| grow i q hi hq => …` | R4 |
| length of the longer list | `rw [List.length_append, List.length_singleton] at hj` | R5 |
| index arithmetic, impossible index | `omega`, e.g. `have hpos : 0 < T.length := by omega` from `hi` | R6 |
| split a conjunction | `obtain ⟨h1, h2⟩ := h` | R7 |
| point / parent of an old node | `rw [(old_node T _ k hk).1]` / `rw [(old_node T _ k hk).2]` | R8 |
| old node or new node | `have hcase : j < T.length ∨ j = T.length := by omega`, `rcases hcase with hlt \| rfl` | R9 |
| the entry just appended | `rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]` | R10 |
| `ih` at any smaller index | `induction j using Nat.strong_induction_on with \| _ j ih => …` | R11 |
| one call of `pathTo` | `rw [pathTo]` | R12 |
| split the `if` | `split_ifs with hp` | R13 |
| the parent is a node of the tree | `hp.trans hj : parOf T j < T.length` | |
| head / last entry of an append | `rw [List.head?_append, List.getLast?_append]` | R14, R15 |
| only the root stops the walk | `by_contra hne`, with `Nat.pos_of_ne_zero hne : 0 < j` | R16 |
| replace a variable | `subst h0` | R17 |
| chain on an append | `rw [List.isChain_append]` | R18 |
| chain on one point | `exact List.isChain_singleton _` | R19 |
| last entry in `hx` | `rw [(path_head_last hT (parOf T j) (hp.trans hj)).2] at hx` | R20 |
| `y ∈ [a].head?` → `a = y` | `rw [List.head?_cons] at hy; rw [Option.mem_some_iff] at hy` | R21, R22 |
| from `ok` to `free` | `hchain.imp hok`, with `hchain := path_chain_ok hinv j hj` | R23 |
| a point of `l ++ [a]` | `rw [List.mem_append, List.mem_singleton] at hmem` | R24 |
| the end of a free segment is free | `have h1 := hok _ _ hedge_ok 1 ⟨zero_le_one, le_rfl⟩`, `simp [lerp] at h1` | R25, R26 |
| see the state | infoview | |
