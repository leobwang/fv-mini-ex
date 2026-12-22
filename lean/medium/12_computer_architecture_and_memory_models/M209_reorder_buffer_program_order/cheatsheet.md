# M209 · A reorder buffer commits in program order: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `structure`, `{ s with … }`, `inductive` and
`induction … with`. **New here:** a processor buffer as a step relation, induction over a run
(`Relation.ReflTransGen`), and the list lemmas for `map` and `range`. E134 builds a run of another machine in
the same way as Part 3.

**The model.** The *reorder buffer* (ROB) holds the instructions that have been issued and are not final yet.
Its entries are `(tag, done)`, the oldest first.

| Step | Guard | What it changes |
|---|---|---|
| `issue` | none | puts `(s.issued, false)` at the back of `rob`, adds 1 to `issued` |
| `complete t` | `(t, false) ∈ s.rob` | marks the entry with tag `t` done, wherever it is |
| `commit t rest` | `s.rob = (t, true) :: rest` | takes the head off `rob`, puts `t` at the end of `committed` |

For example, after issue, issue, `complete 1`, the buffer is `[(0, false), (1, true)]`. Instruction 1 is done,
but it cannot commit, because the head is instruction 0, which is not done.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`.
- "closes" means the tactic leaves no goal.
- Entries that need a machine use the guide's toy, a printer: `Printer` has `added` (jobs ever added),
  `printed` (jobs printed) and `jobs : List Nat` (the page counts of the waiting jobs). A `Print` step is
  `add n`, `blank` (applies `pad` to every waiting job) or `take n more` (prints the first job). `start` is
  the empty printer, and `pad n = if n < 5 then n + 2 else n`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `b✝`, `a✝`, `h✝` | names Lean made up; you cannot type them. `b✝` is the state before the last step |
| `{ issued := …, rob := …, … }.rob` | field `rob` of a written-out state, not evaluated yet (R3) |
| `e.fst` | the same as `e.1`: the tag of the entry `e` |
| `List.map f xs` | the same as `xs.map f`: `f` applied to every element |
| `List.map Prod.fst rob` | the tags in the buffer, in order |
| `Prod.fst ∘ finish t` | the function "first `finish t`, then take the tag" |
| `List.range n` | the list `0, 1, …, n - 1` |
| `List.range' s n` | the list of `n` numbers `s, s + 1, …` |
| `xs ++ ys ++ zs` | `(xs ++ ys) ++ zs`: `++` groups to the left |
| `Relation.ReflTransGen RStep init s` | zero or more steps lead from `init` to `s` |

---

## Part 1 · `rob_order`

Statement: in every state that can be reached, the committed tags followed by the tags in the buffer are
`0, 1, …, issued - 1`. This is an *invariant*: it holds at the start and every step keeps it.

The order comes from the queue alone: `issue` adds at the back and `commit` takes from the front. The `done` flag
only controls *when* the head may leave. If the head could commit before it is done, all three theorems would
still hold, with essentially the same proofs.

### Induction over the run

**R1 · `induction h with | refl => … | tail _ hs ih => …`** changes the **goal list**: one goal per rule of
`Relation.ReflTransGen r a c`. `refl` is the run of zero steps, so its goal is about the start `a`. `tail` is
a run to some `b✝` and then one step `hs : r b✝ c✝`. Its goal is about `c✝`, and `ih` is the same statement
for `b✝`. The `_` skips the run to `b✝`, which you do not need. Placeholders:
`{α : Type} (r : α → α → Prop) (P : α → Prop) (a c : α)`.

| Before | After |
|---|---|
| `h : Relation.ReflTransGen r a c ⊢ P c` | `⊢ P a` (case `refl`) |
| | `hs : r b✝ c✝, ih : P b✝ ⊢ P c✝` (case `tail`) |

In the exercise the `refl` goal holds by computation: `rfl`.

**R2 · `cases hs with | add n => … | …`** changes the **goal list**: one goal per rule of the step relation.
The new state is replaced by the state that the rule builds, and a guard `h` enters the context. Name only the
rule's own arguments. In the exercise the cases are `issue`, `complete t h` and `commit t rest h`.
Placeholders: `(P : Printer → Prop) (d d' : Printer)`.

| Before | After |
|---|---|
| `hs : Print d d' ⊢ P d'` | `n : Nat ⊢ P { added := d.added + 1, printed := d.printed, jobs := d.jobs ++ [n] }` |
| | `h : 0 < d.added ⊢ P { added := d.added, printed := d.printed, jobs := List.map pad d.jobs }` |
| | `h : d.jobs = n :: more ⊢ P { added := d.added, printed := d.printed + 1, jobs := more }` |

**R3 · `dsimp only`** changes the **goal**: it evaluates each field of a written-out state. With a name,
`dsimp only [d]` also unfolds the definition `d`. Placeholders: `(a b : Nat) (l : List Nat)`.

| Before | After |
|---|---|
| `⊢ P { added := a, printed := b, jobs := l }.jobs` | `⊢ P l` |
| `⊢ P start.jobs` | `⊢ P []` (with `[start]`) |

### Case `issue`: one more tag at the back

**R4 · `rw [List.map_append]`** changes the **goal**. The lemma is
`List.map f (xs ++ ys) = List.map f xs ++ List.map f ys`. Placeholders:
`{α β : Type} (f : α → β) (xs ys : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.map f (xs ++ ys))` | `⊢ P (List.map f xs ++ List.map f ys)` |

**R5 · `rw [List.map_cons]`, then `rw [List.map_nil]`** change the **goal**. The lemmas are
`List.map f (a :: xs) = f a :: List.map f xs` and `List.map f [] = []`. A list `[a]` is `a :: []`, so it needs
both. Placeholders: `{α β : Type} (f : α → β) (a : α)`.

| Before | After `rw [List.map_cons]` | After `rw [List.map_nil]` |
|---|---|---|
| `⊢ P (List.map f [a])` | `⊢ P (f a :: List.map f [])` | `⊢ P [f a]` |

**R6 · `rw [List.append_assoc]`** changes the **goal**. The lemma is `xs ++ ys ++ zs = xs ++ (ys ++ zs)`. With
`←` it goes the other way and brings `xs ++ ys` together, which is what `rw [ih]` needs in `issue`. In
`commit` you need it left to right. Placeholders: `{α : Type} (xs ys zs : List α)`.

| Before | After |
|---|---|
| `⊢ P (xs ++ ys ++ zs)` | `⊢ P (xs ++ (ys ++ zs))` (`rw [List.append_assoc]`) |
| `⊢ P (xs ++ (ys ++ zs))` | `⊢ P (xs ++ ys ++ zs)` (`rw [← List.append_assoc]`) |

**R7 · `rw [List.range_succ]`** changes the **goal**: it splits the last number off a range. The lemma is
`List.range (n + 1) = List.range n ++ [n]`. Placeholders: `(n : Nat)`.

| Before | After |
|---|---|
| `⊢ P (List.range (n + 1))` | `⊢ P (List.range n ++ [n])` |

In the exercise this is the last step of `issue`: `rw` tries `rfl` at the end, and that closes the goal.

### Case `complete`: marking an entry changes no tag

The goal has `List.map Prod.fst (List.map (finish t) …)`. You cannot look at a single entry there. Instead,
join the two `map`s into one, and prove that the combined function is just `Prod.fst`.

**R8 · `rw [List.map_map]`** changes the **goal**. The lemma is
`List.map k (List.map f xs) = List.map (k ∘ f) xs`, where `k ∘ f` means "first `f`, then `k`". Placeholders:
`{α β γ : Type} (f : α → β) (k : β → γ) (xs : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.map k (List.map f xs))` | `⊢ P (List.map (k ∘ f) xs)` |

**R9 · `funext x`** changes the **goal and the context**: two functions are equal if they agree on every `x`.
Placeholders: `{α β : Type} (f k : α → β)`.

| Before | After |
|---|---|
| `⊢ f = k` | `x : α ⊢ f x = k x` |

**R10 · `rw [Function.comp_apply]`** changes the **goal**. The lemma is `(k ∘ f) x = k (f x)`. Placeholders:
`{α β γ : Type} (f : α → β) (k : β → γ) (x : α)`.

| Before | After |
|---|---|
| `⊢ P ((k ∘ f) x)` | `⊢ P (k (f x))` |

**R11 · `unfold f`, then `split`** changes the **goal**, then the **goal list**: the definition is replaced by
its `if`, and there is one goal per branch, with the branch's condition in the context. Placeholders:
`(n : Nat)`, with `pad` from the toy.

| Before | After `unfold pad` | After `split` |
|---|---|---|
| `⊢ P (pad n)` | `⊢ P (if n < 5 then n + 2 else n)` | `h✝ : n < 5 ⊢ P (n + 2)` |
| | | `h✝ : ¬n < 5 ⊢ P n` |

In the exercise both branches are equal by computation: `(e.fst, true).fst` is `e.fst`. Close each with `rfl`.

### Case `commit`: one tag moves from the buffer to the end of `committed`

**R12 · `rw [h] at ih`** changes the **context**: the left side of `h` is replaced inside `ih`. The goal stays.
Placeholders: `{α : Type} (xs ys : List α)`.

| Before | After |
|---|---|
| `h : xs = ys, ih : P xs ⊢ G` | `h : xs = ys, ih : P ys ⊢ G` |

Here `ih` talks about the buffer *before* the step and the goal about the buffer *after* it. The guard `h`
describes the one before, so it belongs in `ih`. `rw [h, List.map_cons] at ih` also evaluates the `map` (R5).
That part is optional: it makes `ih` easier to read, and the proof works without it.

**R13 (optional) · `rw [List.singleton_append]`** changes the **goal**. The lemma is `[a] ++ xs = a :: xs`. Placeholders:
`{α : Type} (a : α) (xs : List α)`.

| Before | After |
|---|---|
| `⊢ P ([a] ++ xs)` | `⊢ P (a :: xs)` |

This step only makes the goal look like `ih`. After R6, `exact ih` already closes the goal, with or without R13:
`[t] ++ xs` and `t :: xs` are equal by computation, and so are `(t, true).fst` in `ih` and `t` in the goal.

### Worked combinations (W1 and W2, not the exercise's buffer)

**W1** proves an invariant of the printer, `printed + jobs.length = added`: R1, R2, then R3 in each case.
In `add`, the goal is regrouped until the left side of `ih` appears. With `x`, `l`, `m` for the three fields and
`ih : x + l.length = m`:

```lean-goal
⊢ x + (l ++ [n]).length = m + 1
⊢ x + (l.length + [n].length) = m + 1
⊢ x + l.length + [n].length = m + 1
⊢ m + [n].length = m + 1
```

In `take`, the guard is used in `ih` (R12).

**W2** proves that padding does not change which jobs have an even page count. `rem2 n` is `n % 2`. First the
fact about the functions, `hr : rem2 ∘ pad = rem2`, by R9, R10, R11:

```lean-goal
⊢ rem2 ∘ pad = rem2
⊢ (rem2 ∘ pad) n = rem2 n
⊢ rem2 (pad n) = rem2 n
⊢ rem2 (if n < 5 then n + 2 else n) = rem2 n
```

- Branch `n < 5` is left with `rem2 (n + 2) = rem2 n`, a fact about `%`.
- Branch `¬n < 5` is left with `rem2 n = rem2 n`, which `rfl` closes.

Then R8 and `rw [hr]` turn the goal about lists into an equation with equal sides:

```lean-goal
⊢ List.map rem2 (List.map pad xs) = List.map rem2 xs
⊢ List.map (rem2 ∘ pad) xs = List.map rem2 xs
```

---

## Part 2 · `committed_in_order`

Statement: `committed` is `0, 1, 2, …`, as many numbers as it has elements. No tag is missing, doubled or out of
place. It follows from Part 1 without another induction: `committed` is the front part of a range, and the front
part of a range is a range.

**R14 · `rw [List.range_eq_range']`** changes the **goal** (or a hypothesis, with `at`). The lemma is
`List.range n = List.range' 0 n`. You need it because R15 is stated only for `List.range'`. You use it twice:
at `ho`, and in the goal at the end. Placeholders: `(n : Nat)`.

| Before | After |
|---|---|
| `⊢ P (List.range n)` | `⊢ P (List.range' 0 n)` |

**R15 · `obtain ⟨k, hk, h1, h2⟩ := List.range'_eq_append_iff.mp h`** changes the **context**: if a range is
`xs ++ ys`, then `xs` is its first `k` numbers and `ys` is the rest. The lemma is an `↔`, and `.mp` uses it left
to right. The range must be on the **left** of `h`; if it is on the right, write `h.symm`. Placeholders:
`(s n : Nat) (xs ys : List Nat)`.

| Before | After |
|---|---|
| `h : List.range' s n = xs ++ ys ⊢ G` | `hk : k ≤ n, h1 : xs = List.range' s k, h2 : ys = List.range' (s + k * 1) (n - k) ⊢ G` |

The `* 1` is the step of the range: `List.range'` can also count in twos or threes.

**R16 · `rw [List.length_range']`** changes the **goal**. The lemma is `(List.range' s n).length = n`.
Placeholders: `(s n : Nat)`.

| Before | After |
|---|---|
| `⊢ P (List.range' s n).length` | `⊢ P n` |

**W3** uses R15 and R16 to prove that the front part `xs` of `5, 6, 7, …` is not longer than the whole range. Its
goals at the start, after `rw [h1]`, and after R16:

```lean-goal
⊢ xs.length ≤ n
⊢ (List.range' 5 k).length ≤ n
⊢ k ≤ n
```

---

## Part 3 · `ooo_possible`

Statement: some state that can be reached has instruction 1 done and instruction 0 not done. So the model does
allow instructions to finish out of order. Nothing has been committed in that state: the theorem is about
finishing, not about committing. Decide on the run before you write any Lean.

**R17 · `refine ⟨w, ?_, by simp, by simp⟩`** changes the **goal**: `w` is the witness for the `∃`, each `by simp`
finds an element in a written-out list, and `?_` leaves the remaining part as the goal. Placeholders:
`(R : Printer → Prop)`, with `w = { added := 3, printed := 1, jobs := [8, 6] }`.

| Before | After |
|---|---|
| `⊢ ∃ d, R d ∧ 6 ∈ d.jobs ∧ 8 ∈ d.jobs` | `⊢ R { added := 3, printed := 1, jobs := [8, 6] }` |

**R18 · `refine .head h ?_`** changes the **goal**: it takes the first step of the run, and the goal becomes the
rest of the run. The lemma is
`Relation.ReflTransGen.head : r a b → Relation.ReflTransGen r b c → Relation.ReflTransGen r a c`; Lean knows from
the goal that `.head` is short for it. Placeholders: `{α : Type} (r : α → α → Prop) (a b c : α)`.

| Before | After |
|---|---|
| `h : r a b ⊢ Relation.ReflTransGen r a c` | `⊢ Relation.ReflTransGen r b c` |

**R19 · `refine .blank ?_`** changes the **goal**: a step is proved by the rule you choose, and its guard is left.
In one go the step is `.blank (by simp)`, and that is what goes in place of `h` in R18. A rule's other arguments
come first: `.complete 1 (by simp)`. A rule without a guard needs no proof: `.issue`. Placeholders:
`(l : List Nat)`.

| Before | After |
|---|---|
| `⊢ Print { added := 1, printed := 0, jobs := l } { added := 1, printed := 0, jobs := List.map pad l }` | `⊢ 0 < { added := 1, printed := 0, jobs := l }.added` |

After each step, R3 makes the new state readable: `dsimp only [init]` after the first step and plain `dsimp only`
after the others. It does not add or append, so you will see `0 + 1` and `[] ++ [(0, false)]`.

**R20 · `exact .refl`** **closes** a run from a state to itself: zero steps. The two states only have to be equal by
computation, so `0 + 1 + 1` against `2` is fine. Placeholders: `{α : Type} (r : α → α → Prop) (a : α)`.

| Before | After |
|---|---|
| `⊢ Relation.ReflTransGen r a a` | closed |

**W4** proves that some run of the printer leaves a padded job of 5 pages waiting: R17, then `add 3` and `blank`.
Its goals after R17, and after each step with R3:

```lean-goal
⊢ Relation.ReflTransGen Print start { added := 1, printed := 0, jobs := [5] }
⊢ Relation.ReflTransGen Print { added := 0 + 1, printed := 0, jobs := [] ++ [3] } { added := 1, printed := 0, jobs := [5] }
⊢ Relation.ReflTransGen Print { added := 0 + 1, printed := 0, jobs := List.map pad ([] ++ [3]) } { added := 1, printed := 0, jobs := [5] }
```

## Traps

- In `issue`, `rw [List.map_append, ih]` fails with "Did not find an occurrence of the pattern": the goal has
  `committed ++ (… ++ …)`, and the left side of `ih` is not a part of that. Regroup first with
  `← List.append_assoc` (R6).
- In `commit`, `rw [h]` fails with "Did not find an occurrence of the pattern `b✝.rob`": the new state no longer
  mentions the old buffer. Write `rw [h] at ih` (R12).
- In `commit`, `exact ih` without R6 is a "Type mismatch". `committed ++ [t] ++ …` and `committed ++ t :: …` are
  equal, but not by computation, because `committed` is unknown.
- In `complete`, `rw [finish]` in the main goal fails with "Failed to rewrite using equation theorems for
  `finish`": `finish t` has no entry to act on yet. `unfold finish` does work there, but then the `if` is inside
  `fun e => …`, and `split` fails with "Could not split an `if` or `match` expression in the goal". Prove `hf`
  first (R9–R11).
- `hf` is not `rfl`: Lean cannot compute the `if` for an unknown entry. Without R10, `split` fails too.
- `grind` closes `issue` and `commit` when you give it the definitions and `List.range_succ`, but not `complete`.
- `issue` has no arguments. `| issue h =>` fails with "Too many variable names provided at alternative `issue`:
  1 provided, but 0 expected". The old state is a parameter of `RStep`, so it gets no name in `complete` and
  `commit` either.
- `List.range'_eq_append_iff.mp ho.symm` before R14 is an "Application type mismatch": Lean expects
  `List.range'` and finds `List.range`. Without `.symm` you get the same error, because the range is on the wrong
  side.
- In `ooo_possible`, `complete 1` cannot come first. Its guard is then `(1, false) ∈ init.rob`, and the buffer is
  empty: `simp` "made no progress".
- Without R3 between the steps, `by simp` cannot prove the guard of `complete`, because it does not unfold `init`.
  Use R3, or write `by simp [init]`.
- A wrong field in the witness fails only at the last line: `exact .refl` reports "Type mismatch" and prints both
  states. Compare them field by field, `issued` included.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an invariant of every run | `induction hrun with \| refl => … \| tail _ hs ih => …` | R1 |
| one goal per kind of step | `cases hs with \| issue => … \| complete t h => … \| commit t rest h => …` | R2 |
| read the fields of the new state | `dsimp only`, `dsimp only [init]` | R3 |
| `map` over `++` | `rw [List.map_append]` | R4 |
| `map` of a written-out list | `rw [List.map_cons, List.map_nil]` | R5 |
| regroup `++` | `rw [List.append_assoc]`, `rw [← List.append_assoc]` | R6 |
| `List.range (n + 1)` | `rw [List.range_succ]` | R7 |
| two `map`s in a row | `rw [List.map_map]` | R8 |
| two functions are equal | `funext x; rw [Function.comp_apply]` | R9, R10 |
| a definition by `if` | `unfold f; split` | R11 |
| use a guard in the induction hypothesis | `rw [h] at ih` | R12 |
| `[a] ++ xs` (optional) | `rw [List.singleton_append]` | R13 |
| `List.range` as `List.range'` | `rw [List.range_eq_range']` | R14 |
| the front part of a range is a range | `obtain ⟨k, hk, h1, h2⟩ := List.range'_eq_append_iff.mp h` | R15 |
| the length of a range | `rw [List.length_range']` | R16 |
| give the final state | `refine ⟨{ issued := …, rob := …, committed := … }, ?_, by simp, by simp⟩` | R17 |
| take one step | `refine .head .issue ?_`, `refine .head (.complete 1 (by simp)) ?_` | R18, R19 |
| end the run | `exact .refl` | R20 |
| see the state | infoview | |
