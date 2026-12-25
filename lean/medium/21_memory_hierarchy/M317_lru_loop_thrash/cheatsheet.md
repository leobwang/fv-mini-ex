# M317 · LRU thrashes on a loop one page too big: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), E167 (the demand-paging relation `Run`, built by applying
its constructors with `(by decide)` side conditions and a named victim `(v := …)`), and E168 (running a
cache simulator with `decide`; its guide's W2 defines the same `lruStep`/`lruMisses`). **New here:**
running a simulator on a list whose tail is unknown, choosing the state to induct from, block lemmas for
a relation that names no final state, and `convert` to hand a goal over to a hypothesis.

**The model (topic 21's paging).** A page is any type with decidable equality (here `ℕ`). A request list
is served head first; a miss costs 1 and a hit 0. The cache holds `k = 3` pages, and the loop `cyc n`
makes `n` passes over the four pages `0, 1, 2, 3`, one page more than fits.

| Object | What it is |
|---|---|
| `lruStep k r x` | LRU's recency list `r` (most recent first) after request `x`: `x` to the front, keep the first `k` (the spec calls the list `c`) |
| `lruMisses k r σ` | LRU's misses on `σ` from the list `r`; request `x` costs `if x ∈ r then 0 else 1` |
| `Run k C σ c` | from the cache contents `C : Finset`, `σ` can be served with `c` misses, `c` a count (E167): `nil`, `hit` (`x ∈ C`), `load` (`x ∉ C`, `C.card < k`, cache `insert x C`), `evict` (`x ∉ C`, `v ∈ C`, `C.card = k`, cache `insert x (C.erase v)`) |
| `cyc n` | `(List.replicate n [0, 1, 2, 3]).flatten`: `n` copies of `[0, 1, 2, 3]`, joined |

`lruMisses` is one fixed online policy, computed. `Run` is offline: the victim of each `evict` is your
choice, and a proof may look at the whole request list. The topic assumes, and does not prove, that
demand paging loses nothing against prefetching (loading a page before it is requested). This problem
does not depend on it: a `Run` is one offline schedule, so its count is an upper bound on the optimum
whether or not prefetching could do better.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : List α → Prop`, or `P : ℕ → Prop` for a count). The step changes
  only the part inside `P (…)`, wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type.
- R3 and the W1–W2 examples use the guide's own cache `slotMisses s σ`, which holds only the page
  requested last, on the guide's loop `zigzag n` (`n` passes over `5, 7`). R8, R15 and W3–W4 use E167's
  `Route E a b n` (from town `a` to town `b` over `n` roads of `E`), built like `Run`. Neither is the
  exercise's object.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `[3, 2, 1]` | an LRU recency list: page 3 was requested last, page 1 longest ago |
| `List.replicate n l` | the list of `n` copies of `l` |
| `L.flatten` | the lists in `L` joined into one list |
| `0 :: 1 :: σ` | the requests 0, then 1, then the unknown rest `σ` |
| `1 + (1 + (… + lruMisses 3 c τ))` | one `1` per miss served so far, then the misses still to come on `τ` |
| `insert 2 ((insert 1 ∅).erase 1)` | a `Finset` cache, printed as the inserts and erases that built it |
| `{1, 2, 3}` | the `Finset` with elements 1, 2, 3 (`insert 1 (insert 2 {3})` underneath) |
| `case zero`, `case succ` | the `0` and `n + 1` goals after `induction` or `rcases` |
| `ih` | the induction hypothesis: the statement for `n`, in the goal for `n + 1` |

---

## Part 1 · `lru_from_321`, `lru_misses_every_request`

Statements: `lruMisses 3 [3, 2, 1] (cyc n) = 4 * n` and `lruMisses 3 [] (cyc n) = 4 * n`. LRU with 3 frames misses
every one of the `4 * n` requests, from both start lists. On paper (step 1 of the first SKELETON), every pass
from `[]` or from `[3, 2, 1]` ends at `[3, 2, 1]` after 4 misses. So the first theorem is an induction from `[3, 2, 1]`,
the list every pass returns to. The second one handles the first pass from `[]` on its own and then uses the first.

### Unrolling the loop

**R1 · `List.replicate_succ`** changes the **goal**: `List.replicate (n + 1) a = a :: List.replicate n a`.
Placeholders: `{α : Type} (a : α) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (List.replicate (n + 1) a)` | `⊢ P (a :: List.replicate n a)` |

**R2 · `List.flatten_cons`** changes the **goal**: `(l :: L).flatten = l ++ L.flatten`. Placeholders:
`{α : Type} (l : List α) (L : List (List α))`. R1 then R2 peel one pass off `cyc (n + 1)`:
`simp only [cyc, List.replicate_succ, List.flatten_cons]` proves `cyc (n + 1) = [0, 1, 2, 3] ++ cyc n`.

| Before | After |
|---|---|
| `⊢ P (l :: L).flatten` | `⊢ P (l ++ L.flatten)` |

### Running a simulator on an unknown tail

**R3 · `simp [slotMisses]`** changes the **goal**: the simulator serves the requests the list starts with
(`5`, `7`, or the `[0, 1, 2, 3] ++ …` of a peeled pass), one `if` per request, and decides each `x ∈ c`
on the concrete cache, leaving `1` or `0`. It stops at the unknown tail, where no equation of the
simulator applies. Name every function the simulator calls: for LRU that is `simp [lruMisses, lruStep]`.
`decide` cannot do this step, because the tail is a variable.

| Before | After |
|---|---|
| `⊢ P (slotMisses [7] (5 :: 7 :: τ))` | `⊢ P (1 + (1 + slotMisses [7] τ))` |

### Induction and case splits

**R4 · `induction n with | zero => ?_ | succ n ih => ?_`** changes the **goal list and the context**: the
goal for `n` becomes a goal for `0` and a goal for `n + 1`, which has the hypothesis `ih` (the statement
for `n`). Close the `zero` goal with `· tac`, then work on `succ`. Placeholders: `(P : ℕ → Prop) (n : ℕ)`.

| Before | After |
|---|---|
| `n : ℕ ⊢ P n` | `⊢ P 0`, `n : ℕ, ih : P n ⊢ P (n + 1)` |

The `ih` is only as useful as the statement you induct on. Inducting on `lruMisses 3 [] (cyc n) = 4 * n`
gives `ih : lruMisses 3 [] (cyc n) = 4 * n`, but after one pass the goal is about `lruMisses 3 [3, 2, 1]`,
so `rw [ih]` finds nothing. Induct on the statement from `[3, 2, 1]` (W1).

**R5 · `rcases n with _ | n`** changes the **goal list and the context**: a case split with no induction
hypothesis, for a first step that differs from the rest. Placeholders: `(P : ℕ → Prop) (n : ℕ)`.

| Before | After |
|---|---|
| `n : ℕ ⊢ P n` | `⊢ P 0`, `n : ℕ ⊢ P (n + 1)` |

**R6 · `omega`** **closes** linear arithmetic over `ℕ`: the `1 + (1 + …)` that R3 leaves, once `rw [ih]`
has replaced the remaining misses by a number, against `4 * (n + 1)`.

| Before | After |
|---|---|
| `⊢ 1 + (1 + 2 * n) = 2 * (n + 1)` | no goals |

### Worked combinations (W1–W2, on objects that are not the exercise's)

**W1.** The one-page cache on `zigzag`, from `[7]`: request 5 misses (cache `[5]`), request 7 misses
(cache `[7]`), and the pass ends where it started. A helper `zigzag_succ` (R1, R2) peels one pass, then
R4, R3, `rw [ih]`, R6:

```lean-goal
⊢ slotMisses [7] ([5, 7] ++ zigzag n) = 2 * (n + 1)
⊢ 1 + (1 + slotMisses [7] (zigzag n)) = 2 * (n + 1)
⊢ 1 + (1 + 2 * n) = 2 * (n + 1)
```

**W2.** From the empty cache, R5 instead of R4. The first pass from `[]` also ends at `[7]`, so after R3
W1 takes over with `rw [slot_from_seven]`:

```lean-goal
⊢ slotMisses [] ([5, 7] ++ zigzag n) = 2 * (n + 1)
⊢ 1 + (1 + slotMisses [7] (zigzag n)) = 2 * (n + 1)
```

---

## Part 2 · `offline_run_on_loop`

Statement: `Run 3 {1, 2, 3} (cyc (3 * m)) (4 * m)`. From the cache `{1, 2, 3}` (what LRU holds after every
pass), some offline run serves `3 * m` passes with `4 * m` misses, against LRU's `12 * m` from the same state
(`lru_from_321` at `n = 3 * m`). One run bounds the optimum from above only; that no run does better is not part of the exercise.
The run follows Belady's rule (SKELETON step 1): every 3 passes it returns to the cache `{1, 2, 3}`. `Run` names no final cache, so the proof is
built from **block lemmas**: "these 12 requests, in front of any run `h` from `{1, 2, 3}`, give a run with 4
more misses". Blocks are then stacked by induction.

### One block, one constructor per request

**R7 · `simp [zigzag]`** changes the **goal**: a loop with a numeral count, joined to a tail, becomes the
explicit requests, so that each constructor (`x :: σ`) matches the goal. In the exercise: `simp [cyc]` on
`cyc 3 ++ σ` gives `0 :: 1 :: 2 :: 3 :: … :: σ` (12 requests).

| Before | After |
|---|---|
| `⊢ P (zigzag 2 ++ τ)` | `⊢ P (5 :: 7 :: 5 :: 7 :: τ)` |

**R8 · `apply Route.via (m := 1) (by decide)`** changes the **goal list** (E167 R2, R4): the constructor's
premises become goals, the argument the goal does not fix is named, and `(by decide)` proves a premise in
place, so only `rest` is left. The count in the goal is matched against `n + 1`, so the rest has one fewer.
In the exercise: `apply Run.hit (by decide)` and
`apply Run.evict (v := 3) (by decide) (by decide) (by decide)`; from `c + 4`, four `evict`s leave `c`.

| Before | After |
|---|---|
| `⊢ Route {(0, 1), (1, 2)} 0 2 (n + 1)` | `⊢ Route {(0, 1), (1, 2)} 1 2 n` |

**R9 · `decide` on `∈`, `∉` and `card`** **closes** them for a `Finset` built by `insert`, `erase` and `∅`
(E167 R5, R6): the side conditions `hx`, `hv`, `hfull`.

| Before | After |
|---|---|
| `⊢ 3 ∉ insert 2 ((insert 1 (insert 4 ∅)).erase 4) ∧ (insert 2 ((insert 1 (insert 4 ∅)).erase 4)).card = 2` | no goals |

### Handing over to the rest of the run

**R10 · `convert h using 1`** changes the **goal**: the goal is `h` except for one argument written
differently, and `convert` leaves the equation between the two. `using 1` stops at the arguments of the
outermost application; without it, `convert` goes deeper and leaves a smaller, odder equation (on
`insert 1 X = {1, 2, 3}` it leaves `X = {2, 3}`). Placeholders:
`(Q : Finset ℕ → List ℕ → ℕ → Prop) (σ : List ℕ) (c : ℕ) (h : Q {1, 2} σ c)`.

| Before | After |
|---|---|
| `h : Q {1, 2} σ c ⊢ Q (insert 2 ({1, 3}.erase 3)) σ c` | `⊢ insert 2 ({1, 3}.erase 3) = {1, 2}` |

**R11 · `decide` on `=` between `Finset`s** **closes** an equation between two concrete finite sets: Lean
evaluates both and compares them as sets (order and repeats do not matter).

| Before | After |
|---|---|
| `⊢ insert 2 ({1, 3}.erase 3) = {1, 2}` | no goals |

### Stacking blocks

**R12 · `List.replicate_add`** changes the **goal**:
`List.replicate (a + b) x = List.replicate a x ++ List.replicate b x`. Placeholders:
`{α : Type} (x : α) (a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (List.replicate (a + b) x)` | `⊢ P (List.replicate a x ++ List.replicate b x)` |

**R13 · `List.flatten_append`** changes the **goal**: `(L₁ ++ L₂).flatten = L₁.flatten ++ L₂.flatten`.
Placeholders: `{α : Type} (L₁ L₂ : List (List α))`. R12 then R13 prove `cyc (a + b) = cyc a ++ cyc b`.

| Before | After |
|---|---|
| `⊢ P (L₁ ++ L₂).flatten` | `⊢ P (L₁.flatten ++ L₂.flatten)` |

**R14 · `rw [show a = b by omega]`** changes the **goal**: it proves an arithmetic fact on the spot and
rewrites with it. Use it to put the count in the form a lemma expects: `3 * (m + 1)` must become
`3 + 3 * m` so that `cyc_add` puts the block `cyc 3` **in front**.

| Before | After |
|---|---|
| `⊢ P (2 * (m + 1))` | `⊢ P (2 + 2 * m)` |

**R15 · `exact Route.arrive _`** **closes** the base case (E167 R7). In the exercise `exact Run.nil _`
closes `Run 3 {1, 2, 3} (cyc (3 * 0)) (4 * 0)`: Lean computes `cyc (3 * 0)` to `[]` and `4 * 0` to `0`.

| Before | After |
|---|---|
| `⊢ Route E a a 0` | no goals |

### Worked combinations (W3–W4, on objects that are not the exercise's)

**W3.** A block lemma for `Route` on the roads `{(0, 1), (1, 0)}`: two roads from town 0 back to town 0,
in front of any route `h` from town 0 (R8 twice, then `exact h`):

```lean-goal
⊢ Route {(0, 1), (1, 0)} 0 b (n + 2)
⊢ Route {(0, 1), (1, 0)} 1 b (n + 1)
⊢ Route {(0, 1), (1, 0)} 0 b n
```

**W4.** Blocks stacked by induction (R4, R15 for `zero`, R14, then W3 applied to `ih`):

```lean-goal
⊢ Route {(0, 1), (1, 0)} 0 0 (2 * (m + 1))
⊢ Route {(0, 1), (1, 0)} 0 0 (2 * m + 2)
```

---

## Traps

- Inducting straight on `lruMisses 3 [] (cyc n) = 4 * n` gives an `ih` about `[]` that the goal never
  mentions after one pass (R4). Find the state the loop returns to on paper first.
- `simp [lruMisses]` without `lruStep` stops at goals such as `if 1 ∈ lruStep 3 [] 0 then 0 else 1`. Give
  `simp` both names (R3).
- `decide` on the whole Part 1 goal fails: `n` is a variable (*Expected type must not contain free
  variables*). It works only on concrete side conditions.
- The victim matters. A wrong `(v := …)` is accepted at its own step and fails a few requests later, when a
  `hit` side condition is false and `decide` says *proved that the proposition … is false*. Follow the
  table in step 1 of its SKELETON; without `(v := …)`, `?v` appears and `decide` fails (E167 R3).
- After the last request of a block the cache is `{1, 2, 3}` only after evaluation. `exact h` happens to
  work here, because Lean evaluates both sets to the same list `[1, 2, 3]`, but it depends on that order:
  with `h : Run 3 {3, 2, 1} σ c` it fails with *Type mismatch*. `convert h using 1`, then `decide`, compares
  them as sets and works in every order (R10, R11).
- `Run` has no final cache, so a block lemma puts its requests in front: `cyc 3 ++ σ`. `Nat.mul_succ` gives
  `3 * m + 3` and `cyc_add` would then put the block at the end. Rewrite to `3 + 3 * m` (R14).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| peel one pass off `cyc (n + 1)` | `simp only [cyc, List.replicate_succ, List.flatten_cons]` | R1, R2 |
| serve the known requests, keep the unknown tail | `simp [lruMisses, lruStep]` | R3 |
| induction with a hypothesis for `n` | `induction n with \| zero => ?_ \| succ n ih => ?_` | R4 |
| a different first step, no hypothesis | `rcases n with _ \| n` | R5 |
| linear arithmetic on the counts | `omega` | R6 |
| a numeral-count loop → explicit requests | `simp [cyc]` | R7 |
| one request of a run | `apply Run.evict (v := 3) (by decide) (by decide) (by decide)` | R8 |
| side conditions on a concrete `Finset` | `decide` | R9 |
| goal is `h` with the cache written differently | `convert h using 1`, then `decide` | R10, R11 |
| split a loop into two | `simp only [cyc, List.replicate_add, List.flatten_append]` | R12, R13 |
| put the block count in front | `rw [show 3 * (m + 1) = 3 + 3 * m by omega]` | R14 |
| no requests left | `exact Run.nil _` | R15 |
| see the state | infoview | |
