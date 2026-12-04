# E167 · A paging run by hand: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `inductive` definitions and `apply`/`exact`.
**New here:** proving an inductive *relation* by applying its constructors, naming an implicit argument
(`(v := 2)`), `decide` on Mathlib's `Finset` (`insert`, `erase`, `card`, `∈`), and the demand-paging model
`Run` that the memory-hierarchy topic (21) uses in all its paging problems.

**The model.** A page is any type `α` with decidable equality (here `ℕ`). The cache holds at most `k`
pages, and its contents `C` are a `Finset α`. A request list `σ : List α` is served head first. A miss
costs 1 and a hit 0. `Run k C σ c` holds when `σ` can be served from `C` with `c` misses, by these moves
only:

| Constructor | When | Cache afterwards | Misses |
|---|---|---|---|
| `nil C` | no requests left | `C` | `0` |
| `hit` | `x ∈ C` | `C` | `c` (as the rest) |
| `load` | `x ∉ C` and `C.card < k` | `insert x C` | `c + 1` |
| `evict` (victim `v`) | `x ∉ C`, `v ∈ C` and `C.card = k` | `insert x (C.erase v)` | `c + 1` |

This is *demand paging*: a page enters only on its own miss, a miss with room must load, and a full cache
evicts exactly one page per miss. The victim is a free choice, which makes `Run` an offline model: a proof
of `Run` may look at the whole request list. That demand paging loses nothing against prefetching is a
standard fact that this topic assumes and never proves.

## How to read an entry

Each entry is one tactic step. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- R1–R4 and R7 use the guide's relation `Route E a b n` (a route from town `a` to town `b` over `n` roads
  of the road set `E : Finset (ℕ × ℕ)`), with constructors `arrive`, `road` and `via`. It is built and
  used exactly like `Run`: `via` is the constructor with an argument the goal does not mention, as
  `evict` has its victim.
- Placeholders are written as Lean binders: `(a b c : ℕ)` are any natural numbers, and a hypothesis such
  as `(h₁ : (a, c) ∈ E)` is a fact the example uses.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Run 2 ∅ [1, 2, 1, 3, 1] 3` | from the empty cache, with room for 2 pages, the requests 1, 2, 1, 3, 1 cost 3 misses |
| `∅` | the empty `Finset` (empty cache) |
| `insert 2 (insert 1 ∅)` | the set `{1, 2}`: Lean prints the cache as the inserts that built it |
| `s.erase v` | `s` with `v` removed (nothing happens if `v ∉ s`) |
| `s.card` | the number of elements of `s` (`Finset.card`) |
| `x :: σ` | the request list with first request `x` and the rest `σ` |
| `case hx`, `case hroom`, `case rest` | the goal for the constructor premise of that name |
| `?v`, `?m` | a hole Lean has not filled yet: an implicit argument that nothing has fixed (R3) |
| a goal `ℕ` under `case v` | "give a value for `v`": left over when `v` was not named (R3) |

---

## Part 1 · `paging_run_three_misses`

Statement: `Run 2 (∅ : Finset ℕ) [1, 2, 1, 3, 1] 3`. Serving 1, 2, 1, 3, 1 from an empty 2-page cache
can cost exactly 3 misses. Each request is one constructor; the trace on paper is

| Request | Cache before | Move | Misses still to pay |
|---|---|---|---|
| 1 | `∅` | `load` | 3 |
| 2 | `{1}` | `load` | 2 |
| 1 | `{1, 2}` | `hit` | 1 |
| 3 | `{1, 2}` | `evict`, a victim of your choice | 1 |
| 1 | `{1, 3}` or `{2, 3}` | `hit` (only one of the two caches allows it) | 0 |
| — | | `nil` | 0 |

### Building a proof of an inductive relation

**R1 · `apply Route.road`** changes the **goal list**: the goal is matched against the constructor's
conclusion, the implicit arguments are read off the goal, and each explicit premise becomes a goal, named
after it (`case hab`). In the exercise: `apply Run.load` gives the goals `case hx`, `case hroom`,
`case rest`. Placeholders: `(E : Finset (ℕ × ℕ)) (a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ Route E a b 1` | `⊢ (a, b) ∈ E` |

**R2 · `apply Route.via (m := c)`** changes the **goal list**. `m` appears only in the premises, so the goal
cannot fix it; `(m := c)` names the implicit argument and gives it. The number in the goal is matched
against the conclusion's `n + 1`, so `3` leaves `2` for the rest. In the exercise the victim is named the
same way: `apply Run.evict (v := …)`. Placeholders: `(E : Finset (ℕ × ℕ)) (a c b : ℕ)`.

| Before | After |
|---|---|
| `⊢ Route E a b 3` | `⊢ (a, c) ∈ E`, `⊢ Route E c b 2` |

**R3 · `apply Route.via` without naming `m`** changes the **goal list**: the unknown town is the hole `?m`,
and a goal `case m ⊢ ℕ` asks for its value. A hypothesis such as `h₁ : (a, c) ∈ E` fills it by
unification; `decide` cannot, and stops with *Expected type must not contain metavariables*. This is what
happens in the exercise if `evict` is applied without `(v := …)`.

| Before | After |
|---|---|
| `⊢ Route E a b 3` | `⊢ (a, ?m) ∈ E`, `⊢ Route E ?m b 2`, `⊢ ℕ` |
| `⊢ (a, ?m) ∈ E` (after `exact h₁`) | `⊢ Route E c b 2` |

**R4 · `apply Route.via (m := 1) (by decide)`** changes the **goal list**: explicit arguments written after
the constructor are proofs of its premises, in order, so only the goals you leave out remain. Here
`(by decide)` proves `(0, 1) ∈ {(0, 1), (1, 2), (0, 2)}` and only `rest` is left. In the exercise:
`apply Run.load (by decide) (by decide)` leaves only the `rest` run.

| Before | After |
|---|---|
| `⊢ Route {(0, 1), (1, 2), (0, 2)} 0 2 2` | `⊢ Route {(0, 1), (1, 2), (0, 2)} 1 2 1` |

### Side conditions on a concrete `Finset`

**R5 · `decide` on `∈` and `∉`** **closes** a membership goal for a set written with `insert`, `erase`
and `∅`: Lean evaluates the set and checks. The exercise's side conditions `hx` (`x ∈ C` or `x ∉ C`) and
`hv` (`v ∈ C`) are of this kind.

| Before | After |
|---|---|
| `⊢ 3 ∉ insert 5 (insert 4 ∅)` | no goals |
| `⊢ 4 ∈ insert 6 ((insert 5 (insert 4 ∅)).erase 5)` | no goals |

**R6 · `decide` on `Finset.card`** **closes** `s.card = n` and `s.card < n` for a concrete `s`. The
exercise's `hroom` (`C.card < 2`) and `hfull` (`C.card = 2`) are of this kind.

| Before | After |
|---|---|
| `⊢ (insert 5 (insert 4 ∅)).card = 2` | no goals |
| `⊢ (insert 4 ∅).card < 3` | no goals |

### Finishing

**R7 · `exact Route.arrive _`** **closes** the base case: the explicit argument is read off the goal through
`_`. The exercise ends the same way, with `nil` when no requests and 0 misses are left. If the count is not
`0` when the list is empty, too few misses were spent earlier.

| Before | After |
|---|---|
| `⊢ Route E a a 0` | no goals |

### Worked combinations (W1–W2, on objects that are not the exercise's)

**W1.** A route of three roads, one constructor per road. From town 0 there are roads to 1 and to 3; only the
one through 1 reaches 4, so `m := 1`, then `m := 2`, then the last road (R4, R4, R1 with R5):

```lean-goal
⊢ Route {(0, 1), (0, 3), (1, 2), (2, 4)} 0 4 3
⊢ Route {(0, 1), (0, 3), (1, 2), (2, 4)} 1 4 2
⊢ Route {(0, 1), (0, 3), (1, 2), (2, 4)} 2 4 1
```

**W2.** The same route, ending with `arrive` (R7) after a third `via`; the count reaches `0` exactly when the
route reaches town 4:

```lean-goal
⊢ Route {(0, 1), (0, 3), (1, 2), (2, 4)} 4 4 0
```

---

## Traps

- The victim matters. `Run` asks for *some* way to serve the list with that many misses, so a wrong choice
  of `v` is not an error at the `evict` step: it shows up one request later, when the page you need is gone
  and `decide` reports *proved that the proposition … is false* on a `hit` side condition.
- Without `(v := …)`, `apply Run.evict` leaves `?v` in the goals and a goal `⊢ ℕ`, and every `decide`
  that mentions `?v` fails with *Expected type must not contain metavariables* (R3).
- `decide` proves only true closed statements. On a false one (`1 ∈ {2, 3}`) it does not leave a goal; it
  fails and says the proposition is false. That message means the move is wrong, not the tactic.
- The miss count is part of the goal. `apply Run.load` on `Run 2 C σ 0` fails: `0` does not match
  `c + 1`, because a run with no misses left cannot take a miss.
- `repeat constructor` does not work here: it tries `hit` first everywhere and gets stuck on false goals
  such as `1 ∈ ∅`. Choose each constructor yourself.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a constructor's premises as goals | `apply Run.load` | R1 |
| give an implicit argument the goal does not fix | `apply C (v := 2)` | R2 |
| a stray `?v` and a `⊢ ℕ` goal | name the argument (R2) | R3 |
| prove side conditions inline | `apply C (by decide) (by decide)` | R4 |
| `x ∈ s`, `x ∉ s` on a concrete `Finset` | `decide` | R5 |
| `s.card = n`, `s.card < n` on a concrete `Finset` | `decide` | R6 |
| end of the request list | `exact Run.nil _` | R7 |
| see the state | infoview | |
