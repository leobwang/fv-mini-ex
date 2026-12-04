# M316 · Cold-start misses: every new page costs a miss: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), and E167 (the `Run` relation, built by its
constructors). **New here:** *rule induction*, that is induction on a proof of an inductive relation
(`induction h`), naming the arguments of each case, Mathlib's set difference `s \ t` with `insert` and
`erase`, `List.toFinset`, proving `s ⊆ t` one element at a time with `tauto`, and counting with
`Finset.card_le_card` and `Finset.card_insert_le`.

**The model (topic 21's demand paging).** A page is any type `α` with decidable equality. The cache
holds at most `k` pages, and its contents `C` are a `Finset α`. A request list `σ : List α` is served
head first; a miss costs 1 and a hit 0. `Run k C σ c` holds when `σ` can be served from `C` with `c`
misses, by these moves only:

| Constructor | When | Cache afterwards | Misses |
|---|---|---|---|
| `nil C` | no requests left | `C` | `0` |
| `hit` | `x ∈ C` | `C` | `c` (as the rest) |
| `load` | `x ∉ C` and `C.card < k` | `insert x C` | `c + 1` |
| `evict` (victim `v`) | `x ∉ C`, `v ∈ C` and `C.card = k` | `insert x (C.erase v)` | `c + 1` |

The victim is a free choice, so `Run` covers every algorithm, offline ones such as Belady's included.
A page enters only on its own miss (demand paging); that demand paging loses nothing against
prefetching is a standard fact this topic assumes and never proves. The theorem here is the
*compulsory-miss* (cold-start) bound: from an empty cache, each distinct page costs at least one miss,
whatever the capacity `k` and whatever the algorithm.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`/`have`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : Finset α → Prop`, or `P : Prop → Prop` when the part that
  changes is a statement). The step changes only the part inside `P (…)`, wherever it sits in a larger
  goal.
- `G` with `g : T → G` is an arbitrary goal: those entries add a fact `h : T` to the context and leave
  the goal alone.
- R1 and R2 use the guide's relation `Route E a b n` from E167 (a route from town `a` to town `b` over
  `n` roads of the road set `E : Finset (ℕ × ℕ)`, constructors `arrive`, `road` and `via`). Induction on
  it works exactly as on `Run`: `via` has a recursive premise `rest`, as `hit`, `load` and `evict` do.
- Placeholders are written as Lean binders. `{α : Type}` is any type, and `[DecidableEq α]` asks that
  equality on `α` can be decided (true for `ℕ`, `Fin n` and the pages of every paging problem); `insert`,
  `\` and `erase` on `Finset α` need it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Run k C σ c` | from the cache `C`, with room for `k` pages, the requests `σ` can be served with `c` misses |
| `σ.toFinset` | the set of distinct pages in the list `σ` (`List.toFinset`) |
| `s \ C` | the elements of `s` not in `C` (set difference, typed `\\`): here the pages still to come that the cache does not hold |
| `insert x s` | the set `s` with `x` added |
| `C.erase v` | the set `C` with `v` removed |
| `s.card` | the number of elements of `s` (`Finset.card`) |
| `∅` | the empty `Finset`: a cold cache |
| `y ∉ C`, `y ≠ v` | `¬ (y ∈ C)`, `¬ (y = v)` |
| `s ⊆ t` | every element of `s` is in `t` |
| `∀ y ∈ s, P y` | `∀ y, y ∈ s → P y` |
| `case nil`, `case hit`, `case load`, `case evict` | the goal for that constructor after `induction h` |
| `x✝`, `C✝`, `rest_ih✝` | inaccessible names: Lean made them up and you cannot type them; name them (R2) |
| `C✝ σ✝ c✝` above your own `C x σ c` | the signature's `C σ c`, hidden behind the names you gave the case (R1): unused, and they keep their `✝` even when `@` naming worked |
| `rest_ih✝`, `ih` | the induction hypothesis: the statement, for the run `rest` after the first request |

---

## Part 1 · `new_pages_cost_misses`

Statement: if `Run k C σ c`, then `(σ.toFinset \ C).card ≤ c`: every page of `σ` that the cache `C` does
not already hold costs at least one miss. The proof is rule induction on the run; in each case the goal
is about `x :: σ` from `C`, while the induction hypothesis is about `σ` from the cache *after* the first
request. On paper:

| Case | New pages of `x :: σ` | Compared with `ih` | Goal |
|---|---|---|---|
| `nil` | none | | `0 ≤ 0` |
| `hit`, `x ∈ C` | the new pages of `σ` against `C` | the same set | `≤ c` |
| `load` | `x`, or a page of `σ` not in `insert x C` | one more element at most | `≤ c + 1` |
| `evict` | `x`, or a page of `σ` not in `insert x (C.erase v)` | one more element at most | `≤ c + 1` |

### Rule induction

**R1 · `induction h`** for `h : Route E a b n` changes the **goal list**: one goal per constructor. Each
goal has the constructor's arguments, with inaccessible names (`a✝ m✝ ham✝`), and for a premise of the
relation's own type (`rest`) an induction hypothesis `rest_ih✝`: the goal for that shorter route. The
indices `a b n` of the goal are replaced by the constructor's own; the old `a b n` stay in the context
but no longer occur in any goal. In the exercise: four goals, `nil`, `hit`, `load`, `evict`, and the old
`C σ c` from the signature stay in the context, unused. Once the alternatives name the case's own
`C x σ c` (R2), the old ones print as `C✝ σ✝ c✝`: they are shadowed, not the case's variables. Placeholders: `(E : Finset (ℕ × ℕ)) (a b n : ℕ)`.

| Before | After |
|---|---|
| `h : Route E a b n ⊢ a = b ∨ 0 < n` | `⊢ a✝ = a✝ ∨ 0 < 0`, `hab✝ : (a✝, b✝) ∈ E ⊢ a✝ = b✝ ∨ 0 < 1`, `ham✝ : (a✝, m✝) ∈ E, rest✝ : Route E m✝ b✝ n✝, rest_ih✝ : m✝ = b✝ ∨ 0 < n✝ ⊢ a✝ = b✝ ∨ 0 < n✝ + 1` |

**R2 · `rename_i a m b n ham rest ih`** changes the **context**: the inaccessible names of the current
goal get real names, in order. In the exercise write the induction with named alternatives instead,
which does the same for every case at once (W1):

```
induction h with
| nil C => …
| @hit C x σ c hx rest ih => …
| @load C x σ c hx hroom rest ih => …
| @evict C x v σ c hx hv hfull rest ih => …
```

`@` lets you name the implicit arguments `{C x σ c}` too (in the constructor's order: `evict` has `x v`
before `σ`); then come the explicit premises, then the induction hypothesis. Without `@`, `| hit hx rest
ih =>` names only `hx rest ih`, and the page and cache stay `x✝ C✝`.

| Before | After |
|---|---|
| `ham✝ : (a✝, m✝) ∈ E, rest_ih✝ : m✝ + n✝ ≤ b✝ ⊢ a✝ + (n✝ + 1) ≤ b✝` | `ham : (a, m) ∈ E, rest : Route E m b n, ih : m + n ≤ b ⊢ a + (n + 1) ≤ b` |

### The pages of `x :: σ`, minus the cache

**R3 · `List.toFinset_cons`** changes the **goal**: `(x :: l).toFinset = insert x l.toFinset`.
Placeholders: `{α : Type} [DecidableEq α] (x : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (x :: l).toFinset` | `⊢ P (insert x l.toFinset)` |

**R4 · `Finset.insert_sdiff_of_mem`** changes the **goal**: `x ∈ t → insert x s \ t = s \ t`. Write it
`rw [Finset.insert_sdiff_of_mem _ hx]`: `_` is the set `s`, read off the goal. This is the `hit` case:
`x` is in the cache, so it is not a new page. Placeholders: `{α : Type} [DecidableEq α] (x : α) (s t :
Finset α)`.

| Before | After |
|---|---|
| `hx : x ∈ t ⊢ P (insert x s \ t)` | `⊢ P (s \ t)` |

### `s ⊆ t`, one element at a time

**R5 · `intro y hy`** on `s ⊆ t` changes the **goal and the context**: `s ⊆ t` means `∀ y, y ∈ s → y ∈
t`, so `intro` takes the element and its membership. Placeholders: `{α : Type} (s t : Finset α)`.

| Before | After |
|---|---|
| `⊢ s ⊆ t` | `y : α, hy : y ∈ s ⊢ y ∈ t` |

**R6 · `Finset.mem_sdiff`** changes the **goal** (or, with `at hy`, a hypothesis): `y ∈ s \ t ↔ y ∈ s ∧
y ∉ t`. Use it with `simp only [R6, R7, …] at hy ⊢`, which rewrites `hy` and the goal at once.
Placeholders: `{α : Type} [DecidableEq α] (y : α) (s t : Finset α)`.

| Before | After |
|---|---|
| `⊢ P (y ∈ s \ t)` | `⊢ P (y ∈ s ∧ y ∉ t)` |

**R7 · `Finset.mem_insert`** changes the **goal**: `y ∈ insert x s ↔ y = x ∨ y ∈ s`. Placeholders:
`{α : Type} [DecidableEq α] (x y : α) (s : Finset α)`.

| Before | After |
|---|---|
| `⊢ P (y ∈ insert x s)` | `⊢ P (y = x ∨ y ∈ s)` |

**R8 · `Finset.mem_erase`** changes the **goal**: `y ∈ s.erase v ↔ y ≠ v ∧ y ∈ s`. Needed in the `evict`
case only. Placeholders: `{α : Type} [DecidableEq α] (v y : α) (s : Finset α)`.

| Before | After |
|---|---|
| `⊢ P (y ∈ s.erase v)` | `⊢ P (y ≠ v ∧ y ∈ s)` |

**R9 · `tauto`** **closes** a goal that follows from the hypotheses by `∧`, `∨`, `¬` and `→` alone. It
treats `y = x`, `y ∈ s` and `y ∈ t` as unknown statements and checks every case. After R6–R8 the subset
goals of the exercise are of this kind. It fails if a membership is still unexpanded (`y ∈ C.erase v`
without R8), because then it cannot see that `y ∉ C` rules it out.

| Before | After |
|---|---|
| `hy : (y = x ∨ y ∈ s) ∧ y ∉ t ⊢ y = x ∨ y ∈ s ∧ y ∉ t` | no goals |

### Counting

**R10 · `Finset.card_le_card`** is `s ⊆ t → s.card ≤ t.card`. Use it as `have h1 :=
Finset.card_le_card hsub`. Placeholders: `{α : Type} (s t : Finset α)`.

| Before | After |
|---|---|
| `hst : s ⊆ t ⊢ G` | `h1 : s.card ≤ t.card ⊢ G` |

**R11 · `Finset.card_insert_le`** is `(insert x s).card ≤ s.card + 1`: adding one element adds at most
one. Its two arguments are explicit, element first: `have h2 := Finset.card_insert_le x s`.
Placeholders: `{α : Type} [DecidableEq α] (x : α) (s : Finset α)`.

| Before | After |
|---|---|
| `⊢ G` | `h2 : (insert x s).card ≤ s.card + 1 ⊢ G` |

**R12 · `omega`** **closes** linear arithmetic over `ℕ`. Each `s.card` is one unknown number to it, so
two `.card` terms are the same unknown only when their sets print the same. It chains `h1`, `h2` and
`ih` once they are in the context.

| Before | After |
|---|---|
| `h1 : s.card ≤ t.card, h2 : t.card ≤ u.card + 1, ih : u.card ≤ c ⊢ s.card ≤ c + 1` | no goals |

**R13 · `simp`** on the empty list **closes** the `nil` case: `simp` knows `[].toFinset = ∅`,
`∅ \ s = ∅` and `(∅ : Finset α).card = 0`, and `0 ≤ n` holds for every `n`.

| Before | After |
|---|---|
| `⊢ ([].toFinset \ s).card ≤ n` | no goals |

### Worked combinations (W1–W2, on objects that are not the exercise's)

**W1: induction with named alternatives.** Roads only go up (`hE : ∀ x y, (x, y) ∈ E → x < y`), so a
route over `n` roads climbs at least `n`. `induction h with | arrive a => … | @road a b hab => … | @via
a m b n ham rest ih => …` (R1 with R2's names); in each case a `have` from `hE` and R12. In the `via`
case, `ih : m + n ≤ b` is about the rest of the route, from `m`. The goal before the induction:

```lean-goal
⊢ a + n ≤ b
```

**W2: a count bounded through a superset.** `(insert x s \ t).card ≤ (s \ t.erase x).card + 1`. First
`hsub : insert x s \ t ⊆ insert x (s \ t.erase x)` by R5, `simp only [R6, R7, R8] at hy ⊢` and R9;
then R10 on `hsub`, R11 on `x` and `s \ t.erase x`, and R12. The goal stays the same while the context
grows:

```lean-goal
⊢ (insert x s \ t).card ≤ (s \ t.erase x).card + 1
```

In the exercise the set on the right of `⊆` is fixed by `ih`: it is `σ.toFinset` minus the cache
*after* the step, so that R11 produces exactly the `.card` that `ih` bounds.

---

## Part 2 · `cold_start_misses`

Statement: if `Run k ∅ σ c`, then `σ.toFinset.card ≤ c`: from a cold cache, every run pays at least one
miss per distinct page. This is Part 1 with `C = ∅`: Part 1 is a theorem about every start cache, so
applying it to `h` (the same move as `hgen ∅` in W3) gives a hypothesis about `σ.toFinset \ ∅`, and it
only remains to remove `\ ∅`.

**R14 · `rw [Finset.sdiff_empty] at h`** changes the **context**: `Finset.sdiff_empty` is `s \ ∅ = s`,
and `at h` rewrites the hypothesis `h` instead of the goal. Placeholders: `{α : Type} [DecidableEq α]
(s : Finset α) (n : ℕ)`.

| Before | After |
|---|---|
| `h : (s \ ∅).card ≤ n ⊢ s.card ≤ n` | `h : s.card ≤ n ⊢ s.card ≤ n` |

### Worked combination (W3)

**W3: a general bound used at `∅`.** From `hgen : ∀ t : Finset α, (s \ t).card ≤ n`, `have h1 := hgen
∅`, R14 at `h1`, then `exact h1`. The goal throughout:

```lean-goal
⊢ s.card ≤ n
```

---

## Traps

- `induction h` on `h : Run k ∅ σ c` fails at once: *Index in target's type is not a variable*. The
  cache changes at every step (`insert x C`, `insert x (C.erase v)`), so the statement to induct on must
  hold for every start cache `C`, with the pages already cached subtracted. That is Part 1, and Part 2
  only instantiates it.
- After `induction h`, the signature's `C σ c` are still in the context but are NOT the case's cache and
  requests (R1). Without `@` in the alternative (`| load hx hroom rest ih =>`), the case's own are
  `C✝ x✝ σ✝`, and the first `have` that writes the page fails: *Unknown identifier `x`* (`x` is not in
  the signature). Use `| @load C x σ c hx hroom rest ih =>`. The `C✝ σ✝ c✝` that remain after that are
  the signature's, shadowed, and do no harm.
- In the miss cases, `ih` is about the cache after the step, `insert x C` or `insert x (C.erase v)`. The
  superset `insert x (σ.toFinset \ C)` is also true, but `ih` says nothing about its size; use the cache
  that `ih` mentions.
- `hroom`, `hfull` and `hv` are not used: the bound does not depend on the capacity `k` or on the
  victim, which is why it holds for every paging algorithm.
- `simp only […] at hy ⊢` must expand every membership before `tauto`; in the `evict` case that includes
  `Finset.mem_erase` (R8).
- `have h2 := Finset.card_insert_le _ _` fails: nothing fixes the two `_`. Give both, the element first.
- `rw [Finset.sdiff_empty]` without `at h1` tries to rewrite the goal, which has no `\ ∅`, and fails.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one goal per constructor of the run | `induction h with \| nil C => … \| @hit C x σ c hx rest ih => …` | R1, R2 |
| name the `✝` arguments of a case | `@` in the alternative, or `rename_i …` | R2 |
| `(x :: σ).toFinset` → `insert x σ.toFinset` | `rw [List.toFinset_cons]` | R3 |
| drop a cached page: `insert x s \ C` with `x ∈ C` | `rw [Finset.insert_sdiff_of_mem _ hx]` | R4 |
| `s ⊆ t` → one element | `intro y hy` | R5 |
| memberships → logic, in `hy` and in the goal | `simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hy` followed by ⊢, so the goal is rewritten too | R6–R8 |
| finish by propositional logic | `tauto` | R9 |
| subset → card bound | `have h1 := Finset.card_le_card hsub` | R10 |
| one inserted element | `have h2 := Finset.card_insert_le x s` | R11 |
| chain the bounds | `omega` | R12 |
| the empty list | `simp` | R13 |
| `s \ ∅` → `s` in a hypothesis | `rw [Finset.sdiff_empty] at h` | R14 |
| a theorem for every cache, used at `∅` | `have h1 := hgen ∅` (W3: apply the general fact) | W3 |
| see the state | infoview | |
