# M315 · Any window with k new pages forces a miss: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), and E167: the demand-paging relation `Run` and how a
proof of it is built from its constructors. **New here:** *using* a proof of an inductive relation by
induction on it (`induction h`), the fixed-index trap and `generalize`, `List.toFinset`, and counting
with `Finset.erase` and `Finset.card`.

**The model (topic 21's demand paging, as in E167).** A page is any type `α` with decidable equality.
The cache holds at most `k` pages, and its contents `C` are a `Finset α`. A request list `σ : List α` is
served head first. A miss costs 1 and a hit 0. `Run k C σ c` holds when `σ` can be served from `C` with
`c` misses, by these moves only:

| Constructor | When | Cache afterwards | Misses |
|---|---|---|---|
| `nil C` | no requests left | `C` | `0` |
| `hit` | `x ∈ C` | `C` | `c` (as the rest) |
| `load` | `x ∉ C` and `C.card < k` | `insert x C` | `c + 1` |
| `evict` (victim `v`) | `x ∉ C`, `v ∈ C` and `C.card = k` | `insert x (C.erase v)` | `c + 1` |

The victim is a free choice, so `Run` covers every algorithm, offline ones (OPT) included: a fact proved
for *every* run holds for every paging algorithm. That demand paging loses nothing against prefetching
is a standard fact that this topic assumes and never proves. `Run` has no final state: it says how many
misses, not where the cache ends up.

**Why the theorem matters.** Part 2 is the lower-bound step of paging theory. The page `p` just served is in
the cache (a demand pager has loaded it). If the next window asks for `k` distinct pages other than `p`,
every algorithm, OPT included, misses inside that window. Cutting a sequence into such windows counts
misses OPT cannot avoid; the LRU competitive-ratio hard (H188) uses this as a milestone.

## How to read an entry

Each entry is one tactic step or one lemma. It says what changes (**goal**, **context**, or **goal
list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : Finset α → Prop`, `P : ℕ → Prop`). The step changes only the part
  inside `P (…)`, wherever it sits in a larger goal.
- `G` with `g : T → G` is an arbitrary goal: those entries add a fact to the context and leave the goal
  alone.
- R1–R2 use the guide's relation `Trip F T a c n`: a trip from town `a` to town `c` over the free roads
  `F` and the toll roads `T` that pays `n` tolls. Its constructors are `stop` (pay 0), `free` (one free
  road, the count stays) and `toll` (one toll road, the count is `n + 1`). It is used exactly like `Run`:
  `free` is the cost-0 step, as `hit` is, and `toll` the cost-1 step, as `load` and `evict` are.
- Placeholders are written as Lean binders. `{α : Type}` is any type, and `[DecidableEq α]` asks that
  equality on `α` can be decided (`ℕ` qualifies; `erase`, `insert` and `toFinset` need it).
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Run k C σ c` | from cache `C`, with room for `k` pages, the requests `σ` can be served with `c` misses |
| `σ.toFinset` | the set of pages `σ` requests (repeats count once): `[4, 7, 4].toFinset = {4, 7}` |
| `s.erase p` | `s` with `p` removed (nothing happens if `p ∉ s`) |
| `s.card` | the number of elements of `s` (`Finset.card`) |
| `insert x s` | `s` with `x` added |
| `s ⊆ t` | every element of `s` is in `t` |
| `x :: σ` | the request list with first request `x` and the rest `σ` |
| `x✝`, `C✝`, `rest_ih✝` | names Lean made up and you cannot type; name them with `induction h with` (Traps) |
| `rest_ih✝`, `ih` | the induction hypothesis: the statement for the shorter run `rest` |
| `hc : 0 = c✝ + 1` | an impossible equation: this case cannot happen (R3) |
| `case nil`, `case hit`, `case load`, `case evict` | the goal for that constructor after `induction h` |
| `case zero`, `case succ` | the `0` and `c + 1` goals after `rcases c with _ \| c` |

---

## Part 1 · `zero_miss_run_cached`

Statement: `Run k C σ 0 → σ.toFinset ⊆ C`. A run with no misses requests only pages that are already in the
cache. On paper: with 0 misses every request is a `hit`, which leaves the cache as it is, and `load` and
`evict` would cost a miss. In Lean this is an induction on the run `h`: one case per constructor, with an
induction hypothesis for the rest of the run. The catch is that `h`'s miss count is the fixed number `0`.

### Induction on an inductive relation

**R1 · `generalize hc : 0 = n at h`** changes the **context**: the number `0` in `h` becomes a new variable
`n`, and `hc : 0 = n` records what it was. `induction h` needs every index of `h` (here the towns and the
toll count) to be a variable; on `h : Trip F T a b 0` it stops with *Index in target's type is not a
variable*. Write `at h`: without it, `generalize` looks for `0` in the goal only. Placeholders:
`(F T : Finset (ℕ × ℕ)) (a b : ℕ)`.

| Before | After |
|---|---|
| `h : Trip F T a b 0 ⊢ G` | `n : ℕ, hc : 0 = n, h : Trip F T a b n ⊢ G` |

**R2 · `induction h`** changes the **goal list**: one goal per constructor, with the constructor's arguments
in the context. The recursive premise `rest` gets an induction hypothesis `rest_ih✝`. Because `hc`
mentions the index, `induction` carries it into every case and puts it in front of the IH: the IH is
`0 = n✝ → …`, so it is usable only in a case where you can prove `0 = n✝`. Placeholders: as R1, with
`hF : ∀ a b, (a, b) ∈ F → a ≤ b` (free roads go uphill) and the goal `a ≤ b`.

| Before | After |
|---|---|
| `hc : 0 = n, h : Trip F T a b n ⊢ a ≤ b` | `hc : 0 = 0 ⊢ a✝ ≤ a✝` (case `stop`) |
| | `rest_ih✝ : 0 = n✝ → b✝ ≤ c✝, hc : 0 = n✝ ⊢ a✝ ≤ c✝` (case `free`) |
| | `hc : 0 = n✝ + 1 ⊢ a✝ ≤ c✝` (case `toll`) |

In the exercise the cases are `nil`, `hit`, `load` and `evict`: `hit` is the `free` case (the count stays
`c✝`, so `hc : 0 = c✝`), and `load`, `evict` are the `toll` case (`hc : 0 = c✝ + 1`). Write
`induction h with | nil C => … | hit hx rest ih => … | load => … | evict => …` to name the arguments.

**R3 · `omega`** **closes** the goal, whatever it is, when the hypotheses contradict each other over `ℕ`.
It reads `+`, `-`, `≤`, `<`, `=` and numerals, and treats any other term (`s.card`, `f x`) as an unknown
number. On an arithmetic goal it also uses the goal. Placeholders: `(n x y z k : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `hc : 0 = n + 1 ⊢ G` | no goals |
| `h1 : k ≤ x, h2 : x ≤ y, h3 : y < z, h4 : z ≤ k ⊢ 1 ≤ 0` | no goals |

**R4 · `ih hc`** applies the induction hypothesis to `hc` and gives its conclusion; `have h := ih hc` puts it
in the **context**, or pass `ih hc` straight to a lemma. Placeholders: `(A B G : Prop)`.

| Before | After `have h := ih hc` |
|---|---|
| `hc : A, ih : A → B ⊢ G` | `h : B ⊢ G` |

### The pages a list requests

**R5 · `simp`** **closes** `[].toFinset ⊆ s`: the empty list requests nothing (`List.toFinset_nil`, then
`Finset.empty_subset`). Placeholders: `{α : Type} [DecidableEq α] (s : Finset α)`.

| Before | After |
|---|---|
| `⊢ [].toFinset ⊆ s` | no goals |

**R6 · `rw [List.toFinset_cons]`** changes the **goal**: `(a :: l).toFinset = insert a l.toFinset`, so the
head request comes out as one page. Placeholders: `{α : Type} [DecidableEq α] (a : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (a :: l).toFinset` | `⊢ P (insert a l.toFinset)` |

**R7 · `Finset.insert_subset`** is `a ∈ t → s ⊆ t → insert a s ⊆ t`. With `apply` it changes the **goal
list**: one goal per premise. Or give both at once: `exact Finset.insert_subset ha hs`. Placeholders:
`{α : Type} [DecidableEq α] (a : α) (s t : Finset α)`.

| Before | After `apply Finset.insert_subset` |
|---|---|
| `⊢ insert a s ⊆ t` | `⊢ a ∈ t`, `⊢ s ⊆ t` |

### Worked combination (W1, on objects that are not the exercise's)

**W1: a trip that pays no toll ends no lower than it starts.** Free roads go uphill (`hF`). R1, then
R2 (`induction h`), then one `case` block per constructor: `stop` is `le_refl`, `free` uses `hF` on its
road and R4 on the rest, and `toll` is R3. The guide names the arguments with `case free hab rest ih =>`;
`induction h with | stop a => … | free hab rest ih => … | toll => omega` is the same proof in one tactic.

| Step | State |
|---|---|
| start | `h : Trip F T a b 0 ⊢ a ≤ b` |
| R1 `generalize hc : 0 = n at h` | `hc : 0 = n, h : Trip F T a b n ⊢ a ≤ b` |
| R2 `induction h` | `hc : 0 = 0 ⊢ a✝ ≤ a✝` (case `stop`) |
| | `rest_ih✝ : 0 = n✝ → b✝ ≤ c✝, hc : 0 = n✝ ⊢ a✝ ≤ c✝` (case `free`) |
| | `hc : 0 = n✝ + 1 ⊢ a✝ ≤ c✝` (case `toll`) |
| `case stop a => exact le_refl a` | `stop` closed; `free` and `toll` remain |
| `case free hab rest ih =>` `have h1 := hF _ _ hab` (`h1 : a✝ ≤ b✝`), `have h2 := ih hc` (R4, `h2 : b✝ ≤ c✝`), `omega` (R3) | `free` closed; `hc : 0 = n✝ + 1 ⊢ a✝ ≤ c✝` (case `toll`) remains |
| `case toll => omega` (R3: `hc : 0 = n✝ + 1` is impossible) | no goals |

---

## Part 2 · `full_window_forces_miss`

Statement: if `Run k D w c`, the cache `D` holds `p` and at most `k` pages, and the window `w` requests at
least `k` distinct pages other than `p` (`k ≤ (w.toFinset.erase p).card`), then `1 ≤ c`. On paper: if
`c = 0`, Part 1 puts all of `w`'s pages in `D`, so `w`'s pages other than `p` are among `D`'s pages other
than `p`. There are fewer of those than `D.card ≤ k`, since `p` itself is in `D`. That contradicts `hw`.
No new induction: Part 1 did it.

### Splitting the count and counting

**R8 · `rcases n with _ | n`** changes the **goal list and the context**: `n : ℕ` is replaced by `0` in one
goal and by `n + 1` (with a new `n`) in the other. In the exercise, split the miss count `c`; the `0` goal
then has `h : Run k D w 0`, which is Part 1's hypothesis. Placeholders: `(n : ℕ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `n : ℕ ⊢ P n` | `⊢ P 0`, `n : ℕ ⊢ P (n + 1)` |

**R9 · `Finset.erase_subset_erase`** is `s ⊆ t → s.erase a ⊆ t.erase a`: removing the same element on both
sides keeps the inclusion. The element `a` is the first, explicit argument:
`Finset.erase_subset_erase a hst`. Placeholders: `{α : Type} [DecidableEq α] (a : α) (s t : Finset α)`.

| Before | After `have h := Finset.erase_subset_erase a hst` |
|---|---|
| `hst : s ⊆ t ⊢ G` | `h : s.erase a ⊆ t.erase a ⊢ G` |

**R10 · `Finset.card_le_card`** is `s ⊆ t → s.card ≤ t.card`: a subset is no bigger. Placeholders:
`{α : Type} (s t : Finset α)`.

| Before | After `have h := Finset.card_le_card hst` |
|---|---|
| `hst : s ⊆ t ⊢ G` | `h : s.card ≤ t.card ⊢ G` |

**R11 · `Finset.card_erase_lt_of_mem`** is `a ∈ s → (s.erase a).card < s.card`: removing an element that is
there makes the set strictly smaller. Placeholders: `{α : Type} [DecidableEq α] (a : α) (s : Finset α)`.

| Before | After `have h := Finset.card_erase_lt_of_mem ha` |
|---|---|
| `ha : a ∈ s ⊢ G` | `h : (s.erase a).card < s.card ⊢ G` |

Then R3 finishes: `omega` treats each `.card` as an unknown number and finds the chain impossible.

### Worked combinations (W2–W3, on objects that are not the exercise's)

**W2: erase, compare, count.** For `s ⊆ t`, `5 ∈ t` and `t.card ≤ 3`, the goal `(s.erase 5).card ≤ 2`
follows from R9 and R10 in one line, then R11, then R3:

| Step | State |
|---|---|
| R9 inside R10 | `h1 : (s.erase 5).card ≤ (t.erase 5).card ⊢ (s.erase 5).card ≤ 2` |
| R11 | `h2 : (t.erase 5).card < t.card ⊢ (s.erase 5).card ≤ 2` |
| R3 | no goals |

**W3: `toFinset` and `erase` on a concrete list.** `decide` evaluates them:

```lean-goal
⊢ [4, 7, 4].toFinset.erase 4 = {7}
```

---

## Traps

- `induction h` on `h : Run k C σ 0` fails with *Invalid target: Index in target's type is not a variable
  (consider using the `cases` tactic instead) 0*. Generalize first, and write `at h` (R1): plain
  `generalize hc : 0 = c` finds no `0` in the goal, so `h` keeps its `0` and `induction` fails again.
- `cases h`, which the message suggests, does accept the `0`, and it even removes `load` and `evict` for
  you. But its `hit` case has `rest✝ : Run k C σ✝ 0` and no induction hypothesis, so you are stuck one
  request later. Part 1 needs `induction`.
- `generalize` writes `hc : 0 = c`, and the IH asks for `0 = c✝`. Pass `hc` as it is; `hc.symm` has the
  type `c✝ = 0` and is rejected.
- After `induction h`, the constructor arguments are inaccessible (`x✝`, `rest_ih✝`). Name them in the
  `with` form: `| hit hx rest ih => …` names the explicit ones; `| @hit C x σ c hx rest ih => …` names
  the implicit `C x σ c` too. Old variables of the same name then print as `C✝`.
- ℕ subtraction: `Finset.card_erase_of_mem hp` gives `(D.erase p).card = D.card - 1`. With only `hD`, `hw`
  and the inclusion, `omega` then fails: `D.card = 0` would make `D.card - 1 = 0` and the chain possible.
  You would also need `0 < D.card` (`Finset.card_pos.mpr ⟨p, hp⟩`). R11 states the strict inequality and
  avoids the subtraction.
- `p ∈ D` matters. Without it, a cache of `k` pages and a window that requests exactly those `k` pages is
  served with 0 misses (all hits), and the window's pages other than `p` are still `k` many.
- `Finset.erase_subset_erase` takes the element first: `Finset.erase_subset_erase p hsub`, not
  `Finset.erase_subset_erase hsub p`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induct on `h` whose index is a fixed number | `generalize hc : 0 = c at h` | R1 |
| one goal per constructor, with IH | `induction h with \| nil C => … \| hit hx rest ih => …` | R2 |
| case with `hc : 0 = c + 1`; a chain of `≤`/`<` that is impossible | `omega` | R3 |
| use the IH | `ih hc` | R4 |
| `[].toFinset ⊆ s` | `simp` | R5 |
| `(a :: l).toFinset` → `insert a l.toFinset` | `rw [List.toFinset_cons]` | R6 |
| `insert a s ⊆ t` | `Finset.insert_subset ha hs` | R7 |
| case `c = 0` / `c = n + 1` | `rcases c with _ \| c` | R8 |
| `s ⊆ t` → `s.erase a ⊆ t.erase a` | `Finset.erase_subset_erase a h` | R9 |
| `s ⊆ t` → `s.card ≤ t.card` | `Finset.card_le_card h` | R10 |
| `a ∈ s` → `(s.erase a).card < s.card` | `Finset.card_erase_lt_of_mem ha` | R11 |
| see the state | infoview | |
