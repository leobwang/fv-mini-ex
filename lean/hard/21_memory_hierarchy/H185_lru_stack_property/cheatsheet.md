# H185 · LRU is a stack algorithm: no Belady anomaly: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033) and E168 (cache simulators as recursive functions; its
guide's W2 defines the same `lruStep`/`lruMisses` and measures LRU on Belady's sequence: 10 misses with
3 frames, 8 with 4). M317 (LRU on a loop, inducting from the state the loop returns to) helps but is
not needed. **New here:** `List.take`/`List.erase` lemmas, induction on a list with `generalizing`, a
simulation invariant between two cache sizes, and comparing two `if`-costs with `by_cases`, `split_ifs`
and `omega`.

**The model (topic 21's paging).** Pages are values of a type `α` with decidable equality. A request list `σ`
is served head first; a miss costs 1 and a hit 0. LRU keeps a recency list, most recent first, of at
most `k` pages. Every list starts from `[]` in the two spec theorems.

| Object | What it is |
|---|---|
| `lruStep k c x` | the list `c` after request `x`: `(x :: c.erase x).take k`, i.e. `x` to the front, keep the first `k` |
| `lruMisses k c σ` | LRU's misses on `σ` from the list `c`; request `x` costs `if x ∈ c then 0 else 1` |
| `lruState k c σ` | the list LRU ends with after serving `σ` from `c` |
| `l.take k` | the first `k` entries of `l` (all of `l` if it is shorter); printed `List.take k l` |
| `l.erase x` | `l` without its first copy of `x` (`l` itself if `x ∉ l`) |

A **stack algorithm** is a policy whose cache with `k` frames always holds a subset of its cache with
`k + 1` frames, on every request list. For LRU it is stronger: the `k`-frame list is the first `k`
entries of the `(k + 1)`-frame list (the inclusion property). Then every hit with `k` frames is a hit
with `k + 1` frames, so more frames never cost more misses. FIFO is not a stack algorithm (E168).

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : List α → Prop`, or `P : ℕ → Prop` for a count). The step changes
  only the part inside `P (…)`, wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type; `[DecidableEq α]` says that
  `x = y` can be decided for `x y : α`, which `List.erase` and `if x ∈ l` need (`ℕ`, `Fin n` qualify).
- R1 and R2 unfold the guide's own functions, not LRU: E166's `capped c x = min c (x + 1)`, restated over `ℕ` (E166 has it over `ℝ`), and E168's
  unbounded cache `coldMisses seen σ` (a request costs `if x ∈ seen then 0 else 1`, then `x` joins
  `seen`). W2 uses `coldMisses` too.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `List.take k l` | `l.take k`: the first `k` entries of `l` |
| `l.erase x` | `l` without its first copy of `x` |
| `x :: l` | the list with head `x` (the most recent page) and tail `l` |
| `[1, 4, 3]` | a recency list: page 1 requested last, page 3 longest ago |
| `if x ∈ c then 0 else 1` | the cost of request `x` on the list `c`: 0 for a hit, 1 for a miss |
| `min k (k + 1)` | the smaller of the two numbers, left by `List.take_take` |
| `case nil`, `case cons` | the `[]` and `y :: l` goals after `induction` on a list |
| `case zero`, `case succ` | the `0` and `k + 1` goals after `cases k` |
| `case pos`, `case neg` | the goals where the condition holds, and where it fails (`by_cases`, `split_ifs`) |
| `ih : ∀ (d : List α), …` | the induction hypothesis, for every start `d` (from `generalizing d`) |
| `h✝` | a hypothesis with no name you can type (from `split_ifs`); `omega` still uses it |
| `0 + lruMisses …` | the cost `0` of a hit, before arithmetic tidies it away |

---

## Part 1 · `take_lruStep_succ` (milestone 1)

Statement: `(lruStep (k + 1) d x).take k = (x :: d.erase x).take k`. Cutting the `(k + 1)`-frame step to
`k` entries is the same as cutting the uncut list `x :: d.erase x` to `k` entries.

**R1 · `rw [d]`** (a definition with no pattern matching) changes the **goal**: the name becomes its
body. In the exercise: `rw [lruStep]`. Placeholders: `(c x : ℕ)`, with `capped c x := min c (x + 1)`.

| Before | After |
|---|---|
| `⊢ P (capped c x)` | `⊢ P (min c (x + 1))` |

**R3 · `List.take_take`** changes the **goal**: `(l.take j).take i = l.take (min i j)`, two cuts are one
cut at the smaller length. Placeholders: `{α : Type} (i j : ℕ) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.take i (List.take j l))` | `⊢ P (List.take (min i j) l)` |

**R4 · `Nat.min_eq_left (Nat.le_succ k)`** changes the **goal**. `Nat.min_eq_left : a ≤ b → min a b = a`,
and `Nat.le_succ k : k ≤ k + 1` proves its hypothesis. Placeholders: `(k : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (min k (k + 1))` | `⊢ P k` |

---

## Part 2 · `take_erase_take` (milestone 2)

Statement: `((d.take (k + 1)).erase x).take k = (d.erase x).take k`. Erasing `x` from the first `k + 1`
entries and cutting to `k` gives the same list as erasing from all of `d`. This is the heart of the
problem. It needs no "no duplicates" hypothesis: if the first `x` lies past the cut, the cut hides it.
Its `nil` case closes with `rfl`: `List.take (k + 1) []` and `[].erase x` reduce to `[]`, so both sides
are `List.take k []`. That term does not reduce further while `k` is a variable (see Traps), but the two
sides are the same term, which is all `rfl` needs.

**R6 · `induction l generalizing k with | nil => ?_ | cons y l ih => ?_`** changes the **goal list and
the context**: a goal about `l` becomes one for `[]` and one for `y :: l`, and the second has `ih`, the
statement for `l`. `generalizing k` puts `∀ k` in front of `ih`, so it can be used at another `k` than
the goal's. Without it, `ih` is about the goal's `k` only. Placeholders: `{α : Type}
(P : List α → ℕ → Prop) (l : List α) (k : ℕ)`.

| Before | After |
|---|---|
| `l : List α, k : ℕ ⊢ P l k` | `k : ℕ ⊢ P [] k`, `y : α, l : List α, ih : ∀ (k : ℕ), P l k, k : ℕ ⊢ P (y :: l) k` |

**R7 · `List.take_succ_cons`** changes the **goal**: `(a :: as).take (i + 1) = a :: as.take i`. The
length must have the form `i + 1`: on `(y :: d).take k` it finds nothing until R12 splits `k`.
Placeholders: `{α : Type} (a : α) (as : List α) (i : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (List.take (i + 1) (a :: as))` | `⊢ P (a :: List.take i as)` |

**R8 · `by_cases h : y = x`** changes the **goal list and the context**: two goals, one with `h : y = x`
and one with `h : ¬y = x`. Placeholders: `{α : Type} (x y : α) (P : Prop)`.

| Before | After |
|---|---|
| `⊢ P` | `h : y = x ⊢ P`, `h : ¬y = x ⊢ P` |

**R9 · `subst h`** changes the **context and the goal**: `h : y = x` is used up, and the variable `x` is
replaced by `y` everywhere. Placeholders: `{α : Type} (x y : α) (P : α → α → Prop)`.

| Before | After |
|---|---|
| `h : y = x ⊢ P x y` | `y : α ⊢ P y y` |

**R10 · `List.erase_cons_head`** changes the **goal**: `(a :: l).erase a = l`. Placeholders: `{α : Type}
[DecidableEq α] (a : α) (l : List α)`. In the exercise both sides have this form after R9, so `rw` it
twice; what is left is `List.take k (List.take k d) = List.take k d`, closed by R3 and R5.

| Before | After |
|---|---|
| `⊢ P ((a :: l).erase a)` | `⊢ P l` |

**R5 · `Nat.min_self`** changes the **goal**: `min a a = a`. Placeholders: `(a : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (min a a)` | `⊢ P a` |

**R11 · `List.erase_cons_tail (by simpa using hy)`** changes the **goal**: `(b :: l).erase a = b :: l.erase a`
when the head is not the erased page. Its hypothesis is written with Boolean equality,
`¬(b == a) = true`; `simpa using hy` turns `hy : ¬b = a` into it. Placeholders: `{α : Type}
[DecidableEq α] (a b : α) (l : List α) (hy : ¬b = a)`. One `rw` rewrites one side only (the first match
fixes `l`), so the exercise needs it twice.

| Before | After |
|---|---|
| `hy : ¬b = a ⊢ P ((b :: l).erase a)` | `⊢ P (b :: l.erase a)` |

**R12 · `cases k with | zero => ?_ | succ k => ?_`** changes the **goal list**: a goal about `k : ℕ`
becomes one for `0` and one for `k + 1`, with no hypothesis (unlike R6). Use it to make R7 apply.
Placeholders: `(P : ℕ → Prop) (k : ℕ)`.

| Before | After |
|---|---|
| `k : ℕ ⊢ P k` | `⊢ P 0`, `k : ℕ ⊢ P (k + 1)` |

### Worked combination (W1, on an object that is not the exercise's)

**W1.** The same shape with `List.map f` in place of `erase x`:
`((d.take (k + 1)).map f).take k = (d.map f).take k`. R6 generalizing `k`, `rfl` for `nil`; then R7 and
R2 on `List.map` (twice, once per side); R12, `rfl` for `zero`; R7 twice and `rw [ih]` for `succ`:

```lean-goal
⊢ List.take k (List.map f (List.take (k + 1) (y :: d))) = List.take k (List.map f (y :: d))
⊢ List.take k (f y :: List.map f (List.take k d)) = List.take k (f y :: List.map f d)
⊢ List.take (k + 1) (f y :: List.map f (List.take (k + 1) d)) = List.take (k + 1) (f y :: List.map f d)
```

The exercise adds R8: when the head `y` is the erased page, it disappears on both sides (R9, R10);
otherwise it stays (R11) and the rest is W1's `succ` step.

---

## Part 3 · `lruStep_take` (milestone 3)

Statement: `lruStep k (d.take k) x = (lruStep (k + 1) d x).take k`. One request keeps the inclusion: the
`k`-frame step from the cut list is the cut of the `(k + 1)`-frame step. No new entries: `rw` with
milestone 1, R1 on the left, R12; `rfl` for `zero`; for `succ`, R7 twice and `rw` with milestone 2. The
two `x` heads in the `succ` goal are equal, and the tails are milestone 2 at `k`.

---

## Part 4 · `lruState_take` (milestone 4)

Statement: `lruState k (d.take k) σ = (lruState (k + 1) d σ).take k`, for every start `d`. The induction
is on `σ`, generalizing `d` (R6): after the first request the start is `lruStep (k + 1) d x`, not `d`.
The `nil` case is plain `rfl`, with no unfolding first: `lruState` on `[]` returns its start, so both
sides reduce to `List.take k d` (`rw [lruState, lruState]` closes it too).

**R2 · `rw [d]`** (a definition by pattern matching) changes the **goal**: a call on `x :: σ` (or on
`[]`) becomes the right-hand side of that case. One `rw [d]` unfolds the calls that match the first one
it finds; the call on the other side has other arguments, so the exercise writes `rw [lruState,
lruState]`. Placeholders: `(seen σ : List ℕ) (x : ℕ)`, with E168's `coldMisses`.

| Before | After |
|---|---|
| `⊢ P (coldMisses seen (x :: σ))` | `⊢ P ((if x ∈ seen then 0 else 1) + coldMisses (x :: seen) σ)` |

Then `rw [lruStep_take]` turns the left start into the cut of the right start, and `rw [ih]` closes it.

---

## Part 5 · `lruMisses_take` (milestone 5)

Statement: `lruMisses (k + 1) d σ ≤ lruMisses k (d.take k) σ`, for every start `d`. The induction is as in
Part 4. After `rw [lruMisses, lruMisses, lruStep_take]` the goal has two `if`-costs and two remaining
miss counts; the counts are compared by `ih`, the costs by a case split.

**R13 · `have h := ih t`** changes the **context**: a `∀` hypothesis (or a proved lemma, such as a
milestone) used at one value. Placeholders: `{α : Type} (Q : List α → Prop) (ih : ∀ d, Q d) (t : List α)`.

| Before | After |
|---|---|
| `ih : ∀ (d : List α), Q d ⊢ G` | `h : Q t ⊢ G` |

**R14 · `rw [if_pos hx]`, `rw [if_neg hx]`** change the **goal**: an `if` whose condition is `hx` (or
whose negation is `hx`) becomes its branch. Placeholders: `{α : Type} [DecidableEq α] (x : α)
(l : List α)`.

| Before | After |
|---|---|
| `hx : x ∈ l ⊢ P (if x ∈ l then 0 else 1)` | `⊢ P 0` |
| `hx : x ∉ l ⊢ P (if x ∈ l then 0 else 1)` | `⊢ P 1` |

**R15 · `List.mem_of_mem_take`** proves a **fact**: `a ∈ l.take i → a ∈ l`. A page in the first `i`
entries is in the list. In the exercise it is the argument of the second `if_pos`:
`if_pos (List.mem_of_mem_take hx)`. Placeholders: `{α : Type} (a : α) (i : ℕ) (l : List α)`.

| Before | After |
|---|---|
| `hx : a ∈ List.take i l ⊢ a ∈ l` | no goals (`exact List.mem_of_mem_take hx`) |

**R16 · `split_ifs`** changes the **goal list and the context**: one goal per branch of the `if`s in the
goal, with the condition (or its negation) as an unnamed hypothesis `h✝`. Placeholders: `{α : Type}
[DecidableEq α] (x : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (if x ∈ l then 0 else 1)` | `h✝ : x ∈ l ⊢ P 0`, `h✝ : x ∉ l ⊢ P 1` |

**R17 · `omega`** **closes** linear arithmetic over `ℕ`. A term it does not understand, such as
`f a` or `lruMisses k c σ`, is an atom: one unknown number, the same each time it is written the same
way. So `h1` must mention the same two `lruMisses` terms as the goal (that is what `rw [lruStep_take]`
arranges). Placeholders: `(f : ℕ → ℕ) (a b : ℕ)`.

| Before | After |
|---|---|
| `h1 : f a ≤ f b ⊢ 0 + f a ≤ 1 + f b` | no goals |

### Worked combination (W2, on an object that is not the exercise's)

**W2.** Cutting the unbounded cache never makes it miss less: `coldMisses c σ ≤ coldMisses (c.take k) σ`,
by induction on `σ` generalizing `c` and `k` (R6); R2 twice; R13 at `x :: c` and `k + 1`, then
`rw [List.take_succ_cons] at h1` (R7 inside `h1`, as R18 does) gives
`h1 : coldMisses (x :: c) σ ≤ coldMisses (x :: List.take k c) σ`; R8 on `x ∈ c.take k`; R14 with R15,
then R17 (the hit goal is `0 + coldMisses (x :: c) σ ≤ 0 + coldMisses (x :: List.take k c) σ`); or
R14, R16 and R17 on both goals. The goal R2 starts from:

```lean-goal
⊢ coldMisses c (x :: σ) ≤ coldMisses (List.take k c) (x :: σ)
```

---

## Part 6 · `lru_inclusion`

Statement: `lruState k [] σ = (lruState (k + 1) [] σ).take k`. From the empty list, the `k`-frame state is
the first `k` entries of the `(k + 1)`-frame state, on every request list. Milestone 4 at `d = []` (R13),
then R18 and `exact h`.

**R18 · `rw [List.take_nil] at h`** changes the **context**: `List.take_nil : [].take i = []`, used inside
`h` instead of the goal. Placeholders: `{α : Type} (i : ℕ) (Q : List α → Prop)`.

| Before | After |
|---|---|
| `h : Q (List.take i []) ⊢ Q []` | `h : Q [] ⊢ Q []` |

---

## Part 7 · `lru_no_belady_anomaly`

Statement: `lruMisses (k + 1) [] σ ≤ lruMisses k [] σ`. From the empty list, `k + 1` frames never miss
more often than `k` frames. Milestone 5 at `d = []` (R13), then R18 and `exact h`, as in Part 6.

---

## Traps

- Induction on `σ` straight from `[]` fails. Its `ih` is about the start `[]`, but after one request the
  start is `lruStep k [] x`: `rw [ih]` says *Did not find an occurrence of the pattern*. In
  `lru_inclusion` even the `nil` case fails: `rfl` cannot show `[] = List.take k []` while `k` is a
  variable (in `lru_no_belady_anomaly` the `nil` case is `0 ≤ 0` and closes). Prove milestones 4 and 5
  from every `d`, then put `d = []` (R18).
- Forgetting `generalizing d` (or `generalizing k` in milestone 2) gives the same *Did not find an
  occurrence* error at `rw [ih]`: `ih` is then about the goal's `d` (or `k`) only (R6).
- `rw [List.take_succ_cons]` on `(y :: d).take k` with a variable `k` finds nothing. Split `k` first
  (R12), so the length reads `k + 1` (R7).
- `List.erase_cons_tail hy` with `hy : ¬y = x` is an *Application type mismatch*: the lemma wants the
  Boolean form `¬(y == x) = true`. Pass `(by simpa using hy)` (R11). One `rw` with it rewrites one side;
  write it twice.
- No `Nodup` hypothesis is needed anywhere, and the spec has none. Milestone 2 holds for lists with
  repeats, because `erase` removes only the first copy.
- In milestone 5, `omega` before `rw [lruStep_take]` fails: the goal's `lruMisses k (lruStep k
  (List.take k d) x) σ` and `h1`'s `lruMisses k (List.take k (lruStep (k + 1) d x)) σ` are different atoms
  (R17).
- `decide` cannot help: `k`, `σ` and `d` are variables (*Expected type must not contain free
  variables*). It only checks fixed instances, as in E168.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold `lruStep` | `rw [lruStep]` | R1 |
| unfold one request of `lruMisses`/`lruState`, both sides | `rw [lruMisses, lruMisses]` | R2 |
| two cuts → one | `rw [List.take_take]` | R3 |
| `min k (k + 1)` → `k` | `rw [Nat.min_eq_left (Nat.le_succ k)]` | R4 |
| `min k k` → `k` | `rw [Nat.min_self]` | R5 |
| induction with `ih` for every `k` | `induction d generalizing k with \| nil => ?_ \| cons y d ih => ?_` | R6 |
| cut a cons at `k + 1` | `rw [List.take_succ_cons]` | R7 |
| is the head the erased page? | `by_cases hy : y = x` | R8 |
| replace `x` by `y` | `subst hy` | R9 |
| erase the head | `rw [List.erase_cons_head]` | R10 |
| erase past the head, both sides | `rw [List.erase_cons_tail (by simpa using hy), List.erase_cons_tail (by simpa using hy)]` | R11 |
| `0` or `k + 1` | `cases k with \| zero => ?_ \| succ k => ?_` | R12 |
| `ih` (or a milestone) at one value | `have h1 := ih (lruStep (k + 1) d x)` | R13 |
| evaluate an `if` | `rw [if_pos hx]`, `rw [if_neg hx]` | R14 |
| a hit in the prefix is a hit | `List.mem_of_mem_take hx` | R15 |
| split the remaining `if` | `split_ifs` | R16 |
| finish the counts | `omega` (or `split_ifs <;> omega`) | R17 |
| `[].take k` → `[]` in `h` | `rw [List.take_nil] at h` | R18 |
| goal is exactly `h` | `exact h` | TACTIC_STATES |
| see the state | infoview | |
