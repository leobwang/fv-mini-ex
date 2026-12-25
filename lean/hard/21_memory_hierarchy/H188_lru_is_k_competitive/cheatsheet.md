# H188 · Sleator-Tarjan: LRU is k-competitive: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033); E167 (the `Run` relation, built from its
constructors); and E168 (cache simulators; its guide's W2 defines the same `lruStep`/`lruMisses` and
measures LRU on Belady's sequence: 10 misses with 3 frames, 8 with 4). Milestones 3 and 4 are
M315's two theorems: if you did M315, paste your proofs; if not, Parts 3 and 4 below have every
entry they need (R22–R29), so M315 is not required.
H185 and H186 (LRU as a stack and as a marking algorithm) help but are not needed. **New here:**
competitive analysis by phases, an induction that carries a phase along, inverting a relation
hypothesis with `cases` (and naming its implicit arguments), cutting a `Run` at an append, and the
`List.erase`/`List.take`/`List.Nodup` facts that keep a phase's pages at the front of LRU's list.

**The model (topic 21's paging).** A page is any type `α` with decidable equality. A request list
`σ` is served head first; a miss costs 1 and a hit 0. That demand paging loses nothing against
prefetching is assumed, not proved: every offline algorithm, OPT included, is a `Run`.

| Object | What it is |
|---|---|
| `Run k C σ c` | from the cache contents `C` (a `Finset`, at most `k` pages), `σ` can be served with `c` misses; moves `nil`, `hit`, `load` (miss with room), `evict` (miss with `C.card = k`, any victim `v ∈ C`) |
| `lruStep k c x` | LRU's recency list after request `x`: `(x :: c.erase x).take k`, i.e. `x` to the front, keep the first `k` |
| `lruMisses k c σ` | LRU's misses on `σ` from the list `c`; request `x` costs `if x ∈ c then 0 else 1` |
| `l.erase x` | `l` without its first copy of `x` (`l` itself if `x ∉ l`) |
| `l.take k` | the first `k` entries of `l` (all of `l` if it is shorter); printed `List.take k l` |
| `l.Nodup` | no page occurs twice in `l` |
| `l.toFinset` | the set of pages `l` requests; `s.card` is its size, `s.erase p` is `s` without `p` |

**k-competitive** means: on every request list, LRU's misses are at most `k` times those of any
algorithm, the optimal offline one included. Here both start from an empty cache, so there is no
additive constant. The ratio is tight in small cases: for `k = 3`, M317 shows a loop on which LRU
misses every request while an offline run from the same cache misses one in three (`12m` against `4m`), and
for `k = 2`, H189 shows that no deterministic online policy beats ratio 2.

**The proof by phases.** Cut the requests into phases: a phase starts at a page `p` and runs until
the request that would make `k + 1` distinct pages, `p` included. Within a phase LRU misses at most
once per new page, because the phase's pages are always the most recent ones and fit in `k` frames:
at most `k` misses per phase. Each window "phase, then the next request" asks for `k` pages other
than `p` while OPT holds `p`, so OPT misses at least once there (M315). Milestone 5 does this as one
induction on the remaining requests, carrying the phase so far.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`have`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : List α → Prop`, or `P : ℕ → Prop` for a count). The step changes
  only the part inside `P (…)`, wherever it sits in a larger goal. `Q` plays the same role inside a
  hypothesis. `G` with `g : … → G` is any goal: those entries change only the context.
- Placeholders are written as Lean binders. `{α : Type}` is any type; `[DecidableEq α]` says that
  `x = y` can be decided for `x y : α`, which `List.erase`, `insert` and `if x ∈ l` need (`ℕ`, `Fin n`
  qualify).
- The guide does not use `Run` or LRU. R1 and R2 unfold E166's `capped c x = min c (x + 1)` and E168's
  unbounded cache `coldMisses seen σ` (a request costs `if x ∈ seen then 0 else 1`, then `x` joins
  `seen`). R13–R17 and W1 use `Spend b σ n`: a wallet with `b` coins pays the prices `σ` head first
  and tops up `n` times; `pay` needs `x ≤ b`, `topup` needs `b < x` and adds an implicit amount `t`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `x :: A.erase x ++ R'` | `(x :: A.erase x) ++ R'`: the list `x :: A.erase x`, then `R'` |
| `[] ++ (A ++ R)` | the list `A ++ R`; `rw [List.nil_append]` removes the `[] ++` |
| `w.append (x :: σ)` | `w ++ x :: σ`, printed this way in `rest` after `cases h` |
| `List.take k l` | `l.take k`: the first `k` entries of `l` |
| `if x ∈ A ++ R then 0 else 1` | the cost of request `x` on LRU's list `A ++ R` |
| `∅.card` | the size of the empty cache, `0` after `rw [Finset.card_empty]` |
| `insert p ∅` | the cache `{p}` after the first `load` |
| `k * r + k` | `k * (r + 1)` multiplied out; `omega` reads `k * r` as one unknown |
| `c✝`, `v✝`, `h✝` | names Lean made up and you cannot type; `omega` still uses them; `@` names them (R14) |
| `case cons.load` | the `load` goal inside the `cons` goal |
| `case pos`, `case neg` | the goals where the condition holds, and where it fails (`by_cases`, `split_ifs`) |
| `ih : ∀ {A R φ : List α} …` | the induction hypothesis for every phase state (from `generalizing`) |

---

## Part 1 · `lruStep_prefix` (milestone 1)

Statement: if `(A.erase x).length < k`, then `lruStep k (A ++ R) x = (x :: A.erase x) ++ R'` for some
`R'`. One LRU step keeps `x :: A.erase x` at the front of the list: the pages of `A` survive.

**R1 · `rw [d]`** (a definition with no pattern matching) changes the **goal**: the name becomes its
body. In the exercise: `rw [lruStep]`. Placeholders: `(c x : ℕ)`, with `capped c x := min c (x + 1)`.

| Before | After |
|---|---|
| `⊢ P (capped c x)` | `⊢ P (min c (x + 1))` |

**R2 · `rw [d]`** (a definition by pattern matching) changes the **goal**: a call on `x :: σ` (or on
`[]`) becomes that case's right-hand side. In the exercise: `rw [lruMisses]`. Placeholders:
`(seen σ : List ℕ) (x : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (coldMisses seen (x :: σ))` | `⊢ P ((if x ∈ seen then 0 else 1) + coldMisses (x :: seen) σ)` |

**R3 · `obtain ⟨w, hw⟩ : ∃ w, Q w := proof`** changes the **context**: it states an existential,
proves it (often with a `by` block and a case split), and puts the witness and its fact in the
context. Placeholders: `{α : Type} (Q : α → Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `w : α, hw : Q w ⊢ G` |

**R4 · `by_cases hb : Q`** changes the **goal list**: one goal with `hb : Q`, one with `hb : ¬Q`. `Q`
may be compound; in the first goal `obtain ⟨h1, h2⟩ := hb` splits an `∧`. Placeholders:
`{α : Type} (x : α) (l : List α) (k : ℕ)`.

| Before | After |
|---|---|
| `⊢ P` | `hb : x ∉ l ∧ k ≤ l.length ⊢ P`, `hb : ¬(x ∉ l ∧ k ≤ l.length) ⊢ P` |

**R5 · `List.erase_append_left l₂ ha`, `List.erase_append_right l₂ ha`** change the **goal**:
`a ∈ l₁ → (l₁ ++ l₂).erase a = l₁.erase a ++ l₂` (the first copy is in `l₁`), and
`a ∉ l₁ → (l₁ ++ l₂).erase a = l₁ ++ l₂.erase a`. Both take `l₂` first. Placeholders:
`{α : Type} [DecidableEq α] (a : α) (l₁ l₂ : List α)`.

| Before | After |
|---|---|
| `ha : a ∈ l₁ ⊢ P ((l₁ ++ l₂).erase a)` | `⊢ P (l₁.erase a ++ l₂)` |
| `ha : a ∉ l₁ ⊢ P ((l₁ ++ l₂).erase a)` | `⊢ P (l₁ ++ l₂.erase a)` |

**R6 · `List.erase_of_not_mem ha`** changes the **goal**: `a ∉ l → l.erase a = l`. Placeholders:
`{α : Type} [DecidableEq α] (a : α) (l : List α)`.

| Before | After |
|---|---|
| `ha : a ∉ l ⊢ P (l.erase a)` | `⊢ P l` |

**R7 · `cases k with | zero => ?_ | succ k => ?_`** changes the **goal list**: one goal for `0`, one
for `k + 1`; hypotheses about `k` change with it. Placeholders: `(m k : ℕ)`.

| Before | After |
|---|---|
| `hk : m < k ⊢ P k` | `hk : m < 0 ⊢ P 0`, `hk : m < k + 1 ⊢ P (k + 1)` |

**R8 · `omega`** **closes** linear arithmetic over `ℕ`, or any goal when the context is contradictory
(`hk : m < 0`). A term it does not understand (`l.length`, `s.card`, `lruMisses …`, `k * r`) is an atom:
one unknown number, the same every time it appears. `k * (r + 1)` and `k * r` are unrelated atoms
(R44). Example: `h1 : f a + 1 ≤ k * r + k, h2 : b ≤ k ⊢ b + f a ≤ k * r + 2 * k` closes.

**R9 · `List.take_succ_cons`** changes the **goal**: `(a :: as).take (i + 1) = a :: as.take i`. The
length must be written `i + 1` (split `k` with R7 first). Placeholders: `{α : Type} (a : α) (as : List α) (i : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (List.take (i + 1) (a :: as))` | `⊢ P (a :: List.take i as)` |

**R10 · `List.take_append`** changes the **goal**: `(l₁ ++ l₂).take i = l₁.take i ++ l₂.take (i - l₁.length)`.
Placeholders: `{α : Type} (i : ℕ) (l₁ l₂ : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.take i (l₁ ++ l₂))` | `⊢ P (List.take i l₁ ++ List.take (i - l₁.length) l₂)` |

**R11 · `List.take_of_length_le (by omega)`** changes the **goal**: `l.length ≤ i → l.take i = l`,
a cut that keeps everything. `(by omega)` proves the length condition from the context.
Placeholders: `{α : Type} (i : ℕ) (l : List α)`.

| Before | After |
|---|---|
| `hl : l.length < i ⊢ P (List.take i l)` | `⊢ P l` |

---

## Part 2 · `run_split` (milestone 2)

Statement: a run over `w ++ x :: σ` from `C` (with `C.card ≤ k`) splits into a run over the window
`w ++ [x]` from `C` and a run over `σ` from a cache `D` that holds `x` and at most `k` pages, with
the misses adding up. A `Run` has no final state, so the cut is found by walking along `w`.

**R12 · `induction w generalizing b n with | nil => ?_ | cons y w ih => ?_`** changes the **goal list
and the context**: one goal for `[]`, one for `y :: w` with `ih`. `generalizing b n` makes `ih` hold for
every `b` and `n` (hypotheses that mention them come along). The binders keep their kind: implicit
`{C r}` give `ih rest`, explicit ones `ih _ _ rest` (W1). Placeholders:
`(P : List ℕ → ℕ → ℕ → Prop) (w : List ℕ) (b n : ℕ)`.

| Before | After |
|---|---|
| `w : List ℕ, b n : ℕ ⊢ P w b n` | `⊢ P [] b n`, `ih : ∀ (b n : ℕ), P w b n ⊢ P (y :: w) b n` |

**R13 · `cases h`** for a relation hypothesis changes the **goal list and the context**: one goal per
constructor whose conclusion can match the index `x :: σ` (`done` cannot: its list is `[]`). The
constructor's premises enter the context, and the other indices are replaced by the constructor's
(`n✝ + 1` for `topup`). Name the premises with `cases h with | pay hx rest => … | topup hx ht rest => …`.
Placeholders: `(b x n : ℕ) (σ : List ℕ)`, `h : Spend b (x :: σ) n`.

| Before | After |
|---|---|
| `h : Spend b (x :: σ) n ⊢ x ≤ b ∨ 0 < n` | `hx✝ : x ≤ b, rest✝ : Spend (b - x) σ n ⊢ x ≤ b ∨ 0 < n`, `t✝ n✝ : ℕ, ht✝ : x ≤ b + t✝ ⊢ x ≤ b ∨ 0 < n✝ + 1` |

In the exercise `[] ++ x :: σ` computes to `x :: σ`, so `cases h` works on it directly, and with the
index `∅` it leaves `hx : p ∈ ∅` in the impossible cases (R53).

**R14 · `| @topup _ _ t _ _ hx ht rest => …`** changes the **context** of one alternative: with `@`,
every argument gets a name or `_`, the implicit ones first (`{b x t σ n}`), then `hx ht rest`. Without
`@` the implicit victim arrives as `t✝` and cannot be typed. In the exercise:
`| @evict _ _ v _ _ hx hv hfull rest` (for `{C x v σ c}`). Inside the alternative the context has
`t : ℕ` and `ht : x ≤ b + t`.

**R15 · `.pay hx (.done _)`** builds a proof of the relation from constructors, as a term. The
expected type tells Lean which `.pay` is meant; the implicits are read off it. In the exercise:
`.hit hx (.nil C)`, `.load hx hroom (.nil _)`, and `.hit hy h1` to put a move in front of a run.

| Before | After |
|---|---|
| `hx : x ≤ b ⊢ Spend b [x] 0` | closed by `exact .pay hx (.done _)` |

**R16 · `refine ⟨a, m, h1, ?_⟩`** changes the **goal**: nested `∃ … ∧ …` take ONE flat tuple, the
witnesses first, then the proofs in order. `_` is a witness Lean reads off a later proof, `?_` a
part you prove next, and `by omega` proves an arithmetic part inline (`exact ⟨…, by omega, …⟩`).

| Before | After `refine ⟨b, _, h, ?_⟩` |
|---|---|
| `⊢ ∃ b' n', Spend b' σ n' ∧ n = n' + 0` | `⊢ n = n + 0` |

**R17 · `obtain ⟨a, m, h1, h2, hn⟩ := h`** changes the **context**: a `∃ … ∧ …` fact becomes its
witnesses and parts. `h` may be a lemma or `ih` applied to arguments (`ih rest hC`).

| Before | After |
|---|---|
| `h : ∃ a m, Q a ∧ R m ∧ n = a + m ⊢ G` | `a m : ℕ, h1 : Q a, h2 : R m, hn : n = a + m ⊢ G` |

**R18 · `Finset.mem_insert_self a s`** is the term `a ∈ insert a s`. Placeholders:
`{α : Type} [DecidableEq α] (a : α) (s : Finset α)`.

**R19 · `have h := Finset.card_insert_of_notMem ha`** changes the **context**:
`a ∉ s → (insert a s).card = s.card + 1`.

| Before | After |
|---|---|
| `ha : a ∉ s ⊢ G` | `h : (insert a s).card = s.card + 1 ⊢ G` |

**R20 · `have h := Finset.card_insert_le a s`** changes the **context**: `(insert a s).card ≤ s.card + 1`,
with no condition. The element comes first, then the set.

| Before | After |
|---|---|
| `⊢ G` | `h : (insert a s).card ≤ s.card + 1 ⊢ G` |

**R21 · `have h := Finset.card_erase_lt_of_mem ha`** changes the **context**:
`a ∈ s → (s.erase a).card < s.card`. It avoids `s.card - 1`, which needs `0 < s.card` on `ℕ`.

| Before | After |
|---|---|
| `ha : a ∈ s ⊢ G` | `h : (s.erase a).card < s.card ⊢ G` |

---

## Part 3 · `zero_miss_run_cached` (milestone 3)

Statement: a run with 0 misses requests only pages already in the cache. With 0 misses every move
is a `hit`, which leaves the cache as it is. M315 proves the same theorem.

**R22 · `generalize hc : 0 = n at h`** changes the **context**: the fixed index `0` of `h` becomes a
variable `n`, and `hc : 0 = n` remembers what it was. `induction h` needs every index of `h` to be a
variable. In the exercise: `generalize hc : 0 = c at h`. Placeholders: `(b : ℕ) (σ : List ℕ)`,
`h : Spend b σ 0`.

| Before | After |
|---|---|
| `h : Spend b σ 0 ⊢ G` | `n : ℕ, hc : 0 = n, h : Spend b σ n ⊢ G` |

**R23 · `induction h with | done b => … | pay hx rest ih => … | topup => omega`** changes the
**goal list**: one goal per constructor of the relation, with `hc` in each. The recursive premise
`rest` gets an induction hypothesis `ih`, which needs `hc` too (`ih hc`). The implicit arguments of
a case arrive as `b✝ x✝ σ✝ n✝`. In `topup` the index is `n✝ + 1`, so `hc : 0 = n✝ + 1` and `omega`
closes it (R8). In the exercise: `| nil C => … | hit hx rest ih => … | load => omega | evict => omega`.
The example: a wallet with no top-up pays at most `b` in all.

| Before | After, case `pay` |
|---|---|
| `hc : 0 = n, h : Spend b σ n ⊢ σ.sum ≤ b` | `ih : 0 = n✝ → σ✝.sum ≤ b✝ - x✝, hc : 0 = n✝ ⊢ (x✝ :: σ✝).sum ≤ b✝` |

**R24 · `simp`** **closes** `[].toFinset ⊆ s`: the empty list requests nothing (the `nil` case).

**R25 · `rw [List.toFinset_cons]`** changes the **goal**: `(a :: l).toFinset` becomes
`insert a l.toFinset`. Placeholders: `{α : Type} [DecidableEq α] (a : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (a :: l).toFinset` | `⊢ P (insert a l.toFinset)` |

**R26 · `Finset.insert_subset ha hs`** is the term `insert a s ⊆ t` from `ha : a ∈ t` and
`hs : s ⊆ t`. In the exercise: `exact Finset.insert_subset hx (ih hc)`.

| Before | After |
|---|---|
| `ha : a ∈ t, hs : s ⊆ t ⊢ insert a s ⊆ t` | closed by `exact Finset.insert_subset ha hs` |

## Part 4 · `full_window_forces_miss` (milestone 4)

Statement: if the cache `D` holds `p` and at most `k` pages, and the window `w` requests at least `k`
pages other than `p`, every run over `w` misses at least once. With 0 misses, milestone 3 puts the
window's pages in `D`; after erasing `p`, fewer than `k` remain, against `hw`. M315 proves the same
theorem.

**R27 · `rcases c with _ | c`** changes the **goal list**: one goal for `0`, one for `c + 1`.

| Before | After |
|---|---|
| `⊢ P n` | `⊢ P 0`, `n : ℕ ⊢ P (n + 1)` |

**R28 · `have h := Finset.erase_subset_erase a hst`** changes the **context**:
`s ⊆ t → s.erase a ⊆ t.erase a`. The element comes first. In the exercise it goes inside R29:
`Finset.card_le_card (Finset.erase_subset_erase p hsub)`.

| Before | After |
|---|---|
| `hst : s ⊆ t ⊢ G` | `h : s.erase a ⊆ t.erase a ⊢ G` |

**R29 · `have h := Finset.card_le_card hst`** changes the **context**: `s ⊆ t → s.card ≤ t.card`.
Part 5 uses it too.

| Before | After |
|---|---|
| `hst : s ⊆ t ⊢ G` | `h : s.card ≤ t.card ⊢ G` |

---

## Part 5 · `lru_phase_bound` (milestone 5)

Statement: a phase starts at a page `p` that OPT's cache `D` holds (`D.card ≤ k`); `φ` is what the
phase has served so far, and LRU's list is `A ++ R`, where `A` has no repeats, at most `k` pages, each
`p` or requested in `φ`. If OPT serves `φ ++ τ` from `D` with `r` misses, then
`A.length + lruMisses k (A ++ R) τ ≤ k * r + k`. The `A.length` on the left is what the phase has
already spent.

Two cases per request `x`. **Inside the phase** (`x ∈ A`, or `A` has room): LRU keeps `x :: A.erase x`
in front (milestone 1), and the phase grows by `x` (`φ ++ [x]`); a miss is paid by the growth of `A`.
**At a boundary** (`x ∉ A` and `A.length = k`): the window `φ ++ [x]` requests `x` and all of `A`,
so `k` pages other than `p`; milestone 2 cuts OPT's run there and milestone 4 makes it pay 1; the
new phase starts at `x` with `A = [x]`.

### Counting the window's pages

**R30 · `rw [List.toFinset_card_of_nodup hl]`** changes the **goal**: `l.Nodup → l.toFinset.card = l.length`.
Placeholders: `{α : Type} [DecidableEq α] (l : List α)`.

| Before | After |
|---|---|
| `hl : l.Nodup ⊢ P l.toFinset.card` | `⊢ P l.length` |

**R31 · `List.nodup_cons.mpr ⟨ha, hl⟩`** is the term `(a :: l).Nodup` from `ha : a ∉ l` and
`hl : l.Nodup`; the lemma is `(a :: l).Nodup ↔ a ∉ l ∧ l.Nodup`.

| Before | After |
|---|---|
| `ha : a ∉ l, hl : l.Nodup ⊢ (a :: l).Nodup` | closed by `exact List.nodup_cons.mpr ⟨ha, hl⟩` |

**R32 · `intro y hy`, then `simp only [List.mem_toFinset, List.mem_cons] at hy`** change the **goal
and the context**: `s ⊆ t` becomes `y ∈ t` for a `y ∈ s`, then membership in a list's `toFinset`
becomes plain list membership, split at the head.

| Before | After `intro y hy` | After `simp only […] at hy` |
|---|---|---|
| `⊢ (a :: l).toFinset ⊆ t` | `y : α, hy : y ∈ (a :: l).toFinset ⊢ y ∈ t` | `hy : y = a ∨ y ∈ l ⊢ y ∈ t` |

To close `y ∈ insert p (φ ++ [x]).toFinset` once `y` is known, `simp` (with the fact `y ∈ φ` when
that is the reason: `simp [hy']`) does it.

**R33 · `rcases hy with rfl | hy`** changes the **goal list**: one goal per side of the `∨`; `rfl`
uses the equation `y = a` to replace `a` by `y` everywhere.

| Before | After |
|---|---|
| `hy : y = a ∨ y ∈ l ⊢ P y` | `ha : P y ⊢ P y`, `hy : y ∈ l ⊢ P y` |

**R34 · `have h := Finset.card_erase_add_one ha`** changes the **context**:
`a ∈ s → (s.erase a).card + 1 = s.card`. With `ha := Finset.mem_insert_self p S` (R18) it counts
`insert p S`.

| Before | After |
|---|---|
| `ha : a ∈ s ⊢ G` | `h : (s.erase a).card + 1 = s.card ⊢ G` |

**R35 · `rw [Finset.erase_insert_eq_erase] at h`** changes the **context**:
`(insert a s).erase a = s.erase a`.

| Before | After |
|---|---|
| `h : Q ((insert a s).erase a)` | `h : Q (s.erase a)` |

**W3: the window bound in one go.** From `h : k + 1 ≤ (insert a s).card`, R34 on R18, then R35, then R8:

```lean-goal
⊢ k ≤ (s.erase a).card
```

with `e : ((insert a s).erase a).card + 1 = (insert a s).card` before R35 and
`e : (s.erase a).card + 1 = (insert a s).card` after it, and `omega` closes it.

**R36 · `have h := Finset.card_pos.mpr ⟨a, ha⟩`** changes the **context**: one element gives `0 < s.card`
(the lemma is `0 < s.card ↔ s.Nonempty`). It gives `0 < k` from `hp : p ∈ D` and `hD`.

| Before | After |
|---|---|
| `ha : a ∈ s ⊢ G` | `h : 0 < s.card ⊢ G` |

### Using the induction hypothesis at the next state

**R37 · `rw [List.nil_append] at h`** changes the **context**: `[] ++ l` becomes `l`. Milestone 1
used with `A := []` speaks about `[] ++ (A ++ R)`.

| Before | After |
|---|---|
| `h : Q ([] ++ l) ⊢ Q l` | `h : Q l ⊢ Q l` |

**R38 · `have h := ih (l := t) (m := 1) (by simp)`** changes the **context**: a hypothesis
`∀ {l m}, … → …` used at chosen values, named, followed by its premises in order. In the exercise:
`ih (A := [x]) (R := R') (φ := []) (p := x) …` at a boundary, `ih (A := x :: A.erase x) …` inside.

| Before | After |
|---|---|
| `ih : ∀ {l : List ℕ} {m : ℕ}, l.length ≤ m → Q l m ⊢ G` | `h : Q [7] 1 ⊢ G` |

**R39 · `(by simpa using h)`** proves a premise that is `h` up to `simp`'s normal form. Its main
use here: the same list with its appends grouped differently. `simp` rewrites `w ++ [x] ++ σ` to
`w ++ x :: σ` and `[] ++ σ` to `σ` (`List.append_assoc`, `List.singleton_append`, `List.nil_append`),
in the goal and in `h`, then `h` closes it. In the exercise: the IH inside a phase wants
`Run k D (φ ++ [x] ++ τ) r` and `hrun` is `Run k D (φ ++ x :: τ) r`, so pass `(by simpa using hrun)`;
at a boundary `(by simpa using h2)` for `[] ++ τ`; in the main theorem `(by simpa using rest)`.

| Before | After |
|---|---|
| `h : Spend b (w ++ x :: σ) n ⊢ Spend b (w ++ [x] ++ σ) n` | closed by `simpa using h` |
| `h : Spend b σ n ⊢ Spend b ([] ++ σ) n` | closed by `simpa using h` |

**R40 · `(by simp; omega)`** proves a length or card premise: `simp` computes the length of a cons,
of a singleton or of `[].erase a`, and the card of `insert a ∅`; `omega` finishes from the
context. If `simp` alone closes the goal, `; omega` fails with "no goals": drop it. In the exercise:
`([].erase x).length < k`, `[x].length ≤ k`, `(x :: A.erase x).length ≤ k`, `(insert p ∅).card ≤ k`.

| Before | After `simp` |
|---|---|
| `hk : l.length < k ⊢ (a :: l).length ≤ k` | `⊢ l.length < k` |
| `hk : 0 < k ⊢ (insert a ∅).card ≤ k` | `⊢ 1 ≤ k` |

**R41 · `List.nodup_singleton a`** is the term `[a].Nodup`.

**R42 · `simp only [List.erase_nil, List.length_singleton, List.singleton_append] at h ⊢`** changes the
**context and the goal**: `[].erase a` → `[]`, `[a].length` → `1`, `[a] ++ l` → `a :: l`.

| Before | After |
|---|---|
| `h : [a].length + f ([a] ++ l) ≤ n ⊢ f (a :: [].erase a ++ l) + 1 ≤ n` | `h : 1 + f (a :: l) ≤ n ⊢ f (a :: l) + 1 ≤ n` |

When the rest of the list is empty, as in `[p] ++ []` in the main theorem, use `List.append_nil`
(`l ++ [] = l`) instead of `List.singleton_append`:
`simp only [List.length_singleton, List.append_nil] at h`.

| Before | After |
|---|---|
| `h : [a].length + f ([a] ++ []) ≤ n ⊢ 1 + f [a] ≤ n` | `h : 1 + f [a] ≤ n ⊢ 1 + f [a] ≤ n` |

**R43 · `have hm := Nat.mul_le_mul_left k h`** changes the **context**: `n ≤ m → k * n ≤ k * m`. The
factor `k` comes first.

| Before | After |
|---|---|
| `h : n ≤ m ⊢ G` | `hm : k * n ≤ k * m ⊢ G` |

**R44 · `rw [Nat.mul_add, Nat.mul_one] at hm`** changes the **context**: `k * (r + 1)` becomes
`k * r + k`, which `omega` can relate to `k * r`.

| Before | After |
|---|---|
| `hm : Q (k * (r + 1)) ⊢ Q (k * r + k)` | `hm : Q (k * r + k) ⊢ Q (k * r + k)` |

**R45 · `split_ifs`** changes the **goal list**: one goal per branch of the `if`, with the condition
(or its negation) as an unnamed `h✝`. `split_ifs <;> omega` closes both when a hit or a miss both fit.

| Before | After |
|---|---|
| `⊢ P (if x ∈ l then 0 else 1)` | `h✝ : x ∈ l ⊢ P 0`, `h✝ : x ∉ l ⊢ P 1` |

**R46 · `by_contra hc`** changes the **goal and the context**: the goal becomes `False` with its
negation `hc`. Then `exact hb ⟨hxA, by omega⟩` refutes the negated boundary `hb`.

| Before | After |
|---|---|
| `hb : ¬k ≤ a ⊢ a < k` | `hc : ¬a < k ⊢ False` |

### Inside the phase: lengths, `Nodup` and membership after an erase

**R47 · `List.length_erase_of_mem ha`, `List.length_pos_of_mem ha`**: for `ha : a ∈ l`,
`(l.erase a).length = l.length - 1` (a **goal** rewrite) and `0 < l.length` (a **context** fact).
Keep the second next to the first: `omega` needs it to read the `ℕ` subtraction.

| Before | After |
|---|---|
| `ha : a ∈ l ⊢ P (l.erase a).length` | `⊢ P (l.length - 1)` |
| `ha : a ∈ l ⊢ G` | `h : 0 < l.length ⊢ G` |

**R48 · `hA.not_mem_erase`, `hA.erase a`**: for `hA : l.Nodup`, the terms `a ∉ l.erase a` (the only
copy is gone) and `(l.erase a).Nodup`. With R31: `List.nodup_cons.mpr ⟨hA.not_mem_erase, hA.erase a⟩`.

| Before | After |
|---|---|
| `hA : l.Nodup ⊢ (a :: l.erase a).Nodup` | closed by that term |

**R49 · `rcases List.mem_cons.mp hy with rfl | hy`, then `List.mem_of_mem_erase hy`**: `y ∈ a :: l`
splits into `y = a` or `y ∈ l`, and `y ∈ l.erase a → y ∈ l`.

| Before | After |
|---|---|
| `hy : y ∈ a :: l.erase a ⊢ P y` | `ha : P y, hy : y ∈ y :: l.erase y ⊢ P y`, `hy : y ∈ l.erase a ⊢ P y` |

**R50 · `rw [if_pos (List.mem_append_left l₂ hx)]`, `rw [if_neg List.not_mem_nil]`** change the
**goal**: an `if` whose condition is proved on the spot becomes its branch.
`List.mem_append_left l₂ : a ∈ l₁ → a ∈ l₁ ++ l₂`; `List.not_mem_nil : a ∉ []`.

| Before | After |
|---|---|
| `hx : a ∈ l₁ ⊢ P (if a ∈ l₁ ++ l₂ then 0 else 1)` | `⊢ P 0` |
| `⊢ P (if a ∈ [] then 0 else 1)` | `⊢ P 1` |

**R51 · `rw [List.length_cons] at h`** changes the **context**: `(a :: l).length` becomes `l.length + 1`.

| Before | After |
|---|---|
| `h : Q (a :: l).length` | `h : Q (l.length + 1)` |

**W2: induction generalizing the start state, with the IH at a named value.** `coldMisses seen σ ≤ σ.length`
by R12, R2, R38 (`ih (seen := x :: seen)`), R45 and R8:

```lean-goal
⊢ coldMisses seen σ ≤ σ.length
```

---

## Part 6 · `lru_is_k_competitive`

Statement: `Run k ∅ σ c → lruMisses k [] σ ≤ k * c`. The first request misses for everybody (the
cache is empty), so the run starts with `load`; then milestone 5 runs from the phase `A = [p]`.

**R52 · `cases σ with | nil => ?_ | cons p τ => ?_`** changes the **goal list**: one goal for `[]`,
one for `p :: τ`, with no induction hypothesis.

| Before | After |
|---|---|
| `σ : List ℕ ⊢ P σ` | `⊢ P []`, `p : ℕ, τ : List ℕ ⊢ P (p :: τ)` |

**R53 · `simp at hx`** **closes** the goal when `hx : a ∈ ∅`: `simp` turns `hx` into `False`.

| Before | After |
|---|---|
| `hx : a ∈ ∅ ⊢ G` | closed |

**R54 · `rw [Finset.card_empty] at h`** changes the **context**: `∅.card` becomes `0`.

| Before | After |
|---|---|
| `h : ∅.card < k ⊢ 0 < k` | `h : 0 < k ⊢ 0 < k` |

### Worked combination (W1, on `Spend`)

**W1: cutting a relation at an append.** `Spend b (w ++ σ) n` splits into a run over `w` and a run
over `σ`: R12 on `w`, `nil` by the tuple `⟨b, 0, n, .done b, h, by omega⟩` (R15, R16); `cons` by
R13 with named alternatives, R17 on `ih _ _ rest`, and the tuple with `.pay hy h1` or
`.topup hy ht h1` in front (R15, R16, R8). Milestone 2 is the same walk, but its `nil` case must
also look at the request `x` (R13), and it carries the card bound.

```lean-goal
⊢ ∃ b' n₁ n₂, Spend b w n₁ ∧ Spend b' σ n₂ ∧ n = n₁ + n₂
```

---

## Traps

- **Generalize everything that changes.** At a phase boundary the IH is used at a new `A`, `R`, `φ`,
  `p`, `D` and `r`. `induction τ` without `generalizing A R φ p D r` leaves an IH about the old phase,
  which is useless. Likewise milestone 2 needs `generalizing C r`.
- **Inaccessible names.** `| evict hx hv hfull rest` leaves the victim as `v✝`, which you cannot write
  in `Finset.card_insert_le x (C.erase v✝)`. Use `| @evict _ _ v _ _ hx hv hfull rest` (R14).
- **`rest` prints as `w.append (x :: σ)`** after `cases h` in milestone 2. It is `w ++ x :: σ`, and
  `ih rest` accepts it as it is.
- **Appends grouped differently.** Inside a phase the IH (at `φ := φ ++ [x]`) wants a run over
  `φ ++ [x] ++ τ`, but `hrun` is over `φ ++ x :: τ`. They are equal, not syntactically the same:
  pass `(by simpa using hrun)` (R39). Same for `[] ++ τ` at a boundary and in the main theorem.
- **Prove the subset premise first.** The IH's `∀ y ∈ x :: A.erase x, y = p ∨ y ∈ φ ++ [x]` is a
  four-line proof; as its own `have hsub' : … := by …` it is easier to read and to debug than as a
  `(by …)` argument in the middle of `ih …`.
- **`x :: A.erase x ++ R'`** is `(x :: A.erase x) ++ R'`. That is the form `ih (A := x :: A.erase x)`
  expects, so `rw [hR']` and the IH meet without any rewriting.
- **`omega` and products.** `k * r`, `k * r₂` and `k * (r₂ + 1)` are three unrelated atoms. Get
  `k * (r₂ + 1) ≤ k * r` from R43 and multiply it out (R44) before `omega`.
- **`ℕ` subtraction.** `List.length_erase_of_mem` gives `A.length - 1`; add `0 < A.length` (R47) to
  the context, or `omega` cannot add the `1` back.
- **A metavariable `?k`.** In the main theorem, `lru_phase_bound τ (A := [p]) …` without `(k := k)`
  leaves `k` unknown until the end, and `(by simp; omega)` for `[p].length ≤ ?k` fails. Name it.
- **The boundary condition.** Split on `x ∉ A ∧ k ≤ A.length`. In the other case `hb` is a negated
  `∧`; get `(A.erase x).length < k` by a split on `x ∈ A` and, when `x ∉ A`, by contradiction (R46).
- **Demand paging is assumed.** `Run` allows no prefetch and no eviction on a hit; that this loses
  nothing (any algorithm can be made a demand algorithm without more misses) is a standard fact this
  topic does not prove.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold `lruStep` / one request of `lruMisses` | `rw [lruStep]` / `rw [lruMisses]` | R1, R2 |
| state and prove an `∃` first | `obtain ⟨R₂, hR₂⟩ : ∃ R₂, … := by …` | R3 |
| split on a condition | `by_cases hb : x ∉ A ∧ k ≤ A.length` | R4 |
| erase from an append | `List.erase_append_left R hx` / `List.erase_append_right R hx` | R5 |
| erase a page that is not there | `rw [List.erase_of_not_mem hx]` | R6 |
| split `k` | `cases k with \| zero => ?_ \| succ k => ?_` | R7 |
| linear `ℕ` arithmetic, contradictions | `omega` | R8 |
| cut a cons / an append / a short list | `List.take_succ_cons`, `List.take_append`, `List.take_of_length_le (by omega)` | R9–R11 |
| induction with a changing state | `induction w generalizing C r with \| nil => … \| cons y w ih => …` | R12 |
| take a run apart by its first move | `cases h with \| hit hx rest => … \| load … \| @evict _ _ v _ _ hx hv hfull rest => …` | R13, R14 |
| build a run | `.hit hx (.nil C)`, `.load hy hroom h1` | R15 |
| prove / use `∃ … ∧ …` | `exact ⟨D, 0, _, …, by omega, …⟩` / `obtain ⟨D, r₁, r₂, h1, …⟩ := ih rest hC` | R16, R17 |
| cache sizes | `Finset.card_insert_of_notMem`, `Finset.card_insert_le`, `Finset.card_erase_lt_of_mem` | R19–R21 |
| a run with a fixed miss count: induction | `generalize hc : 0 = c at h`, then `induction h with \| nil C => simp \| hit hx rest ih => … \| load => omega \| evict => omega` | R22–R24 |
| `toFinset` of a cons, insert ⊆ | `rw [List.toFinset_cons]`, `Finset.insert_subset hx (ih hc)` | R25, R26 |
| split a count, erase on both sides | `rcases c with _ \| c`, `Finset.erase_subset_erase p hsub` | R27, R28 |
| subset → card | `Finset.card_le_card` | R29 |
| distinct pages of a list | `List.toFinset_card_of_nodup`, `List.nodup_cons.mpr ⟨_, _⟩` | R30, R31 |
| prove `⊆` by elements | `intro y hy; simp only [List.mem_toFinset, List.mem_cons] at hy; rcases hy with rfl \| hy` | R32, R33 |
| card after erasing `p` from `insert p S` | `Finset.card_erase_add_one (Finset.mem_insert_self p S)`, `rw [Finset.erase_insert_eq_erase] at e` | R34, R35 |
| `0 < s.card` | `Finset.card_pos.mpr ⟨p, hp⟩` | R36 |
| IH at a new phase | `have hih := ih (A := [x]) (R := R') (φ := []) (p := x) …` | R38 |
| a premise that is a hypothesis with appends regrouped | `(by simpa using hrun)` | R39 |
| a length / card premise | `(by simp; omega)` | R40 |
| tidy singletons in `hih` and in the goal | `simp only [List.erase_nil, List.length_singleton, List.singleton_append]` at both; `List.append_nil` for `[p] ++ []` | R42 |
| `k * (r₂ + 1) ≤ k * r` | `Nat.mul_le_mul_left k (by omega)`, then `rw [Nat.mul_add, Nat.mul_one] at hm` | R43, R44 |
| hit or miss | `split_ifs <;> omega` / `rw [if_pos (List.mem_append_left R hx)]` | R45, R50 |
| `Nodup` after an erase | `List.nodup_cons.mpr ⟨hA.not_mem_erase, hA.erase x⟩` | R48 |
| members after an erase | `List.mem_cons.mp`, `List.mem_of_mem_erase` | R49 |
| impossible first move | `simp at hx` (with `hx : p ∈ ∅`) | R53 |
| see the state | infoview | |
