# H190 · Cache-oblivious transpose needs only compulsory misses: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), E167 (the `Run` relation, built by its constructors),
M313 (an address `x` lies in line `x / B`) and M316 (counting the new pages of a request list with
`toFinset`, `\` and `card`). **New here:** the ideal-cache model of cache-oblivious algorithms, a
block-local offline eviction rule found by a pigeonhole count, induction on a list of blocks, a
recursive address trace split into aligned blocks, and line counting with `Finset.image` and
divisibility.

**The model (topic 21's ideal cache).** Addresses are word addresses in `ℕ`. A line holds
`B = 2 ^ β` words, and word `x` lies in line `x / B`. The cache holds `M` lines and is fully
associative. `Run M C σ c` (frozen, the same text as in E167 and M316) says the line requests `σ`
can be served from the cache contents `C` with `c` misses by demand paging: a line enters only on its
own miss, a load needs room (`C.card < M`), an eviction a full cache (`C.card = M`). That demand
paging loses nothing against prefetching is a standard fact this topic assumes and does not prove.
The ideal cache (Frigo, Leiserson, Prokop and Ramachandran) evicts optimally knowing the whole trace,
so "the ideal cache incurs at most `c` misses" is the existence of a `Run` with `c` misses. The tall
cache assumption `2 * B ≤ M` counts in lines: the cache holds `M * B ≥ 2 * B²` words, the usual
`M = Ω(B²)` of Frigo et al. It is needed because an aligned `B × B` block touches `B` lines of A (one
per row) and `B` lines of Aᵀ, and all `2 * B` of them must fit at once for the block to cost only its
own cold misses.

Three letters are reused: the column `c` of `trace n j r c` is not the miss count `c` of the
theorem's `∃ c`; the level `j` of `trace` is not a column index (the GOAL writes entry `(i, l)`);
and the `k` in `Run`'s frozen comment is its frame count (here `M`), while the theorem's `k` is
`log₂ n`.

| Object | What it is |
|---|---|
| `n * n`, `i * n + l` | the matrix A is `n × n`, row-major from address 0: entry `(i, l)` at `i * n + l` |
| `n * n + l * n + i` | Aᵀ is row-major from address `n * n`: its entry `(l, i)`, which receives A's entry `(i, l)` |
| `trace n j r c` | the word addresses the recursive transpose touches on the `2 ^ j × 2 ^ j` block at `(r, c)` |
| `trace n 0 r c` | `[r * n + c, n * n + c * n + r]`: read A(r, c), write Aᵀ(c, r) |
| `trace n (j + 1) r c` | the four level-`j` quadrants at `(r, c)`, `(r, c + 2 ^ j)`, `(r + 2 ^ j, c)`, `(r + 2 ^ j, c + 2 ^ j)`, joined by `++` |
| `l.map (· / 2 ^ β)` | for a list `l` of word addresses (a trace): the same list as line requests |
| `l.toFinset` | for a list `l`: the set of its distinct entries |

The trace never mentions `B` or `M`: the algorithm is **cache-oblivious**. The proof cuts the trace
at level `β`, where blocks are `B × B`. Each row of such a block, in A and in Aᵀ, is one line, so a
block touches at most `2 * B ≤ M` lines and fits in the cache. The ideal cache serves each block for
its own lines and never evicts a line the rest of the block still needs. There are `4 ^ (k - β)`
blocks, so at most `4 ^ (k - β) * 2 * B` misses, and `that * B = 2 * 4 ^ k = 2 * n²`.

**Every miss is compulsory.** The trace touches all `2 * n² / B` lines of A and Aᵀ. From an empty
cache each distinct line costs at least one miss, whatever the eviction rule (M316's
`cold_start_misses`), so the bound proved here is also the least possible. For `n = 4`, `B = 2`:
`((trace 4 2 0 0).map (· / 2)).toFinset.card = 16 = 2 * 16 / 2`, checked by `decide`. This lower
bound is not part of the spec.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`, `simp only` or as a term. It says what changes
(**goal**, **context**, or **goal list**), lists the placeholders with their types, then shows the proof
state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℕ → Prop`, `P : Finset α → Prop`, …). The step changes only
  the part inside `P (…)`, wherever it sits in a larger goal. `G` is a goal the step does not touch,
  and a hypothesis `g : … → G` only finishes the example.
- Placeholders are written as Lean binders. `{α : Type}` is any type; `[DecidableEq α]` says that
  `x = y` can be decided for `x y : α`, which `insert`, `erase`, `\` and `toFinset` need (`ℕ`
  qualifies).
- R8 builds the guide's relation `Route E a b n` (routes along the roads `E`, from E167), and R23,
  R24, R41 unfold the guide's list `halves j a` (`[a, a + 1]` at level 0, two halves at level
  `j + 1`). Neither is the exercise's `Run` or `trace`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Run M C σ c` | the line requests `σ` can be served from cache `C` with `c` misses, `M` lines |
| `x :: b ++ σ` | `(x :: b) ++ σ`: the block `x :: b`, then the rest `σ` (`++` binds looser than `::`) |
| `insert x C` | the cache `C` with the line `x` added |
| `C.erase v` | the cache `C` without the victim `v` |
| `s \ C` | the elements of `s` not in `C`; `(b.toFinset \ C).card` counts the lines of `b` not cached |
| `List.map (fun x => x / 2 ^ β) l` | `l.map (· / 2 ^ β)`: each word replaced by its line |
| `bs.flatten` | the lists of `bs` joined in order: the blocks one after another |
| `∃ i < N, P i` | `∃ i, i < N ∧ P i` |
| `Finset.image f (Finset.range N)` | `{f 0, f 1, …, f (N - 1)}` |
| `B ∣ a` | `B` divides `a` (the symbol `∣`, typed `\mid`, not the keyboard bar) |
| `tail_ih✝`, `head✝` | names Lean made up; write `induction … with \| cons x b ih => …` to choose them |
| `case pos`, `case neg` | the goals with `h : p` and with `h : ¬p` after `by_cases` |
| `case zero`, `case succ` | the `j = 0` and `j + 1` goals after `induction j` |
| `case nil`, `case cons` | the `[]` and `x :: l` goals after `induction` on a list |

---

## Part 1 · `run_block` (milestone 1)

Statement: if every start `D` with `D.card ≤ M` can serve the rest `σ` with at most `K` misses, and the
block `b` has at most `M` distinct lines, then from any `C` with `C.card ≤ M` the requests `b ++ σ` can be
served with at most `(b.toFinset \ C).card + K` misses: one per line of the block not already cached.

### Induction with the cache free

**R1 · `induction l generalizing s`** changes the **goal list**: a `nil` goal and a `cons` goal, and
the induction hypothesis holds for every `s`, not only the one in the statement. A hypothesis that
mentions `l` (here `h`) moves into the goal first, so the induction hypothesis takes it as an argument.
Placeholders: `(l : List ℕ) (s : ℕ) (h : ∀ y ∈ l, y ≤ 1)`. In the exercise, `C` plays `s`: after a
load or an eviction, the rest of the block starts from a different cache. Write
`induction b generalizing C with | nil => … | cons x b ih => …` to name the parts.

| Before | After |
|---|---|
| `h : ∀ y ∈ l, y ≤ 1, s : ℕ ⊢ List.foldl (fun x1 x2 => x1 + x2) s l ≤ s + l.length` | `h : ∀ y ∈ [], y ≤ 1 ⊢ List.foldl (fun x1 x2 => x1 + x2) s [] ≤ s + [].length` |
| | `tail_ih✝ : (∀ y ∈ tail✝, y ≤ 1) → ∀ (s : ℕ), List.foldl (fun x1 x2 => x1 + x2) s tail✝ ≤ s + tail✝.length ⊢ List.foldl (fun x1 x2 => x1 + x2) s (head✝ :: tail✝) ≤ s + (head✝ :: tail✝).length` |

**R2 · `simpa using h`** **closes** the goal when `simp` brings the goal and `h` to the same form. Here
`simp` drops `[] ++` and turns `([] : List α).toFinset \ C` into `∅`, whose card is `0`.
Placeholders: `(Q : List α → ℕ → Prop) (σ : List α) (C : Finset α) (K : ℕ)`.

| Before | After |
|---|---|
| `h : ∃ c, Q σ c ∧ c ≤ K ⊢ ∃ c, Q ([] ++ σ) c ∧ c ≤ ([].toFinset \ C).card + K` | closed |

**R3 · `rw [List.toFinset_cons] at hb ⊢`** changes the **context and the goal**: `(x :: l).toFinset`
becomes `insert x l.toFinset` in `hb` and in the goal. Placeholders: `(x : α) (l : List α)`.

| Before | After |
|---|---|
| `hb : (x :: l).toFinset.card ≤ M ⊢ P (x :: l).toFinset` | `hb : (insert x l.toFinset).card ≤ M ⊢ P (insert x l.toFinset)` |

**R4 · `Finset.subset_insert`** is the term `Finset.subset_insert x s : s ⊆ insert x s` (explicit:
the element, then the set). Pass it to R5. Placeholders: `(x : α) (s : Finset α)`.

| Before | After `have h0 := Finset.subset_insert x s` |
|---|---|
| `⊢ G` | `h0 : s ⊆ insert x s ⊢ G` |

**R5 · `Finset.card_le_card`** changes the **context**: `Finset.card_le_card : s ⊆ t → s.card ≤ t.card`.
Placeholders: `(s t : Finset α) (hst : s ⊆ t)`.

| Before | After `have h1 := Finset.card_le_card hst` |
|---|---|
| `hst : s ⊆ t ⊢ G` | `h1 : s.card ≤ t.card ⊢ G` |

### Hit, load or evict

**R6 · `by_cases hx : x ∈ C`** changes the **goal list**: two copies of the goal, one with
`hx : x ∈ C` (`case pos`) and one with `hx : x ∉ C` (`case neg`). Placeholders: `(x : α) (C : Finset α)`.

| Before | After |
|---|---|
| `⊢ G` | `hx : x ∈ C ⊢ G`, `hx : x ∉ C ⊢ G` |

**R7 · `obtain ⟨c, h1, h2⟩ := h`** changes the **context**: `h : ∃ c, A c ∧ B c` is replaced by the
witness `c` and the two facts. Use it on `ih …` and on milestone results. Placeholders:
`(A B : ℕ → Prop)`.

| Before | After |
|---|---|
| `h : ∃ c, A c ∧ B c ⊢ G` | `c : ℕ, h1 : A c, h2 : B c ⊢ G` |

**R8 · `refine ⟨w, Route.via ham rest, ?_⟩`** changes the **goal**: for `∃ k, R k ∧ B k`, it gives the
count `w` and builds `R w` by a constructor applied to its premises, leaving `B w`. The count must be
the one the constructor produces (`n + 1` for `via`; `c` for `Run.hit`, `c + 1` for `Run.load` and
`Run.evict`, `0` for `Run.nil C`). Placeholders: `(E : Finset (ℕ × ℕ)) (ham : (a, m) ∈ E)
(rest : Route E m b n)`.

| Before | After |
|---|---|
| `rest : Route E m b n ⊢ ∃ k, Route E a b k ∧ k ≤ K + 1` | `rest : Route E m b n ⊢ n + 1 ≤ K + 1` |

**R9 · `Finset.insert_sdiff_of_mem`** changes the **goal**: `x ∈ t → insert x s \ t = s \ t`. Write
`rw [Finset.insert_sdiff_of_mem _ hx]`. Placeholders: `(x : α) (s t : Finset α) (hx : x ∈ t)`.

| Before | After |
|---|---|
| `⊢ P (insert x s \ t)` | `⊢ P (s \ t)` |

**R10 · `Finset.card_insert_le`** changes the **context**: `(insert x s).card ≤ s.card + 1`. Explicit
arguments: the element, then the set. Placeholders: `(x : α) (s : Finset α)`.

| Before | After `have h1 := Finset.card_insert_le x s` |
|---|---|
| `⊢ G` | `h1 : (insert x s).card ≤ s.card + 1 ⊢ G` |

**R11 · `simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hy ⊢`** changes the
**context and the goal**: membership in `\`, `insert` and `erase` becomes `∧`, `∨`, `=` and `≠`. Leave
out the lemmas a goal does not need (the load case has no `erase`). Placeholders:
`(x y v : α) (s t : Finset α)`.

| Before | After |
|---|---|
| `hy : y ∈ insert x (s \ t.erase v) ⊢ P (y ∈ insert x s \ t)` | `hy : y = x ∨ y ∈ s ∧ ¬(y ≠ v ∧ y ∈ t) ⊢ P ((y = x ∨ y ∈ s) ∧ y ∉ t)` |

**R12 · `grind`** **closes** a goal of `∧`, `∨`, `¬` that also needs an equation `y = x` to substitute
(here: `y = x` and `x ∉ t` give `y ∉ t`). `tauto` (R17) treats `y = x` as an unknown statement and
fails on it. Placeholders: `(x y : α) (s t : Finset α)`.

| Before | After |
|---|---|
| `hx : x ∉ t, hy : y = x ∨ y ∈ s ∧ y ∉ t ⊢ y ∉ t` | closed |

**R13 · `simp`** **closes** `x ∉ s \ insert x t`: `x ∈ insert x t`, so `x` is not in the difference.

| Before | After |
|---|---|
| `⊢ x ∉ s \ insert x t` | closed |

**R14 · `Finset.card_insert_of_notMem`** changes the **context** (with `at`) or the goal:
`x ∉ s → (insert x s).card = s.card + 1`. Placeholders: `(x : α) (s : Finset α) (hx : x ∉ s)`.

| Before | After `rw [Finset.card_insert_of_notMem hx] at h1` |
|---|---|
| `h1 : (insert x s).card ≤ n ⊢ s.card + 1 ≤ n` | `h1 : s.card + 1 ≤ n ⊢ s.card + 1 ≤ n` |

### A victim outside the block

**R15 · `Finset.exists_mem_notMem_of_card_lt_card`** changes the **context**:
`s.card < t.card → ∃ e ∈ t, e ∉ s` (pigeonhole: a bigger set has an element the smaller one lacks).
Use it with `obtain`. Placeholders: `(s t : Finset α) (hlt : s.card < t.card)`. In the exercise,
`s = insert x b.toFinset` (the rest of the block, at most `M` lines) and `t = insert x C` (`M + 1`
lines on a miss with a full cache).

| Before | After `obtain ⟨e, het, hes⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt` |
|---|---|
| `hlt : s.card < t.card ⊢ G` | `e : α, het : e ∈ t, hes : e ∉ s ⊢ G` |

**R16 · `simp only [Finset.mem_insert, not_or] at hvb`** changes the **context**: `v ∉ insert x s`
becomes `¬v = x ∧ v ∉ s` (`not_or : ¬(a ∨ b) ↔ ¬a ∧ ¬b`). Placeholders: `(x v : α) (s : Finset α)`.

| Before | After |
|---|---|
| `hvb : v ∉ insert x s ⊢ G` | `hvb : ¬v = x ∧ v ∉ s ⊢ G` |

**R17 · `tauto`** **closes** a goal that follows from the hypotheses by `∧`, `∨`, `¬`, `→` alone; it
treats `v = x` and `v ∈ C` as unknown statements. From `v = x ∨ v ∈ C` and `¬v = x`, it gets `v ∈ C`.

| Before | After |
|---|---|
| `hvC : v = x ∨ v ∈ C, hne : ¬v = x ⊢ v ∈ C` | closed |

**R18 · `Finset.card_erase_add_one`** changes the **context**: `v ∈ s → (s.erase v).card + 1 = s.card`.
Placeholders: `(v : α) (s : Finset α) (hv : v ∈ s)`.

| Before | After `have h2 := Finset.card_erase_add_one hv` |
|---|---|
| `hv : v ∈ s ⊢ G` | `h2 : (s.erase v).card + 1 = s.card ⊢ G` |

**R19 · `omega` with `.card` terms** **closes** linear arithmetic over `ℕ`; each `s.card` is one
unknown. It does not combine `h1` and `hc` unless both are in the context.

| Before | After |
|---|---|
| `h1 : s.card + 1 ≤ t.card, hc : c ≤ s.card + K ⊢ c + 1 ≤ t.card + K` | closed |

### Worked combination (W1, not the exercise's objects)

**W1: the victim, by counting (R15, R16, R17).** With `x ∉ C` and `(insert x S).card <
(insert x C).card`, some `v ∈ C` lies outside `S`. After R15 and R16 on both hypotheses:

```lean-goal
⊢ ∃ v ∈ C, v ∉ S
```

with `hvC : v = x ∨ v ∈ C` and `hvb : ¬v = x ∧ v ∉ S`; `tauto` gives `v ∈ C`, and `hvb.2` is `v ∉ S`.

---

## Part 2 · `run_blocks` (milestone 2)

Statement: if every block of `bs` has at most `m ≤ M` distinct lines, then from any `C` with
`C.card ≤ M` the joined blocks `bs.flatten` can be served with at most `bs.length * m` misses. The
induction on `bs` (R1, with `C` free) hands milestone 1 the induction hypothesis as its `hσ`.

**R20 · `Finset.sdiff_subset (s := a) (t := b)`** is the term `a \ b ⊆ a`. Its arguments are implicit,
so name them; pass it to R5. Placeholders: `(a b : Finset α)`.

| Before | After `have h1 := Finset.card_le_card (Finset.sdiff_subset (s := a) (t := b))` |
|---|---|
| `⊢ G` | `h1 : (a \ b).card ≤ a.card ⊢ G` |

**R21 · `List.flatten_cons`** changes the **goal**: `(l :: L).flatten = l ++ L.flatten`.
Placeholders: `(l : List α) (L : List (List α))`.

| Before | After |
|---|---|
| `⊢ P (l :: L).flatten` | `⊢ P (l ++ L.flatten)` |

**R22 · `List.length_cons`, then `Nat.add_one_mul`** change the **goal**: the length of `l :: L` is
`L.length + 1`, and `(a + 1) * b = a * b + b`. `omega` cannot multiply `L.length + 1` by `m` itself.
Placeholders: `(l : List α) (L : List (List α)) (m : ℕ)`.

| Before | After `rw [List.length_cons]` | After `rw [Nat.add_one_mul]` |
|---|---|---|
| `⊢ P ((l :: L).length * m)` | `⊢ P ((L.length + 1) * m)` | `⊢ P (L.length * m + m)` |

---

## Part 3 · `trace_mem` (milestone 3)

Statement: every word `x` of `trace n j r c` is `(r + i) * n + (c + l)` (A's entry `(r + i, c + l)`) or
`n * n + (c + l) * n + (r + i)` (Aᵀ's entry `(c + l, r + i)`) for some `i, l < 2 ^ j`. Induction on
`j` with `r c` free (R1).

**R23 · `simp only [halves, List.mem_cons, List.not_mem_nil, or_false] at h`** changes the
**context**: membership in the level-0 list becomes one equation per entry. Placeholders: the
guide's `halves 0 a = [a, a + 1]`.

| Before | After |
|---|---|
| `h : x ∈ halves 0 a ⊢ G` | `h : x = a ∨ x = a + 1 ⊢ G` |

**R24 · `simp only [halves, List.mem_append] at h`** changes the **context**: membership in level
`j + 1` becomes `∨` of the parts. `++` groups to the left, so the exercise's four parts give
`((A ∨ B) ∨ C) ∨ D`. Placeholders: `halves (j + 1) a = halves j a ++ halves j (a + 2 ^ (j + 1))`.

| Before | After |
|---|---|
| `h : x ∈ halves (j + 1) a ⊢ G` | `h : x ∈ halves j a ∨ x ∈ halves j (a + 2 ^ (j + 1)) ⊢ G` |

**R25 · `rcases h with ((h | h) | h) | h`** changes the **goal list**: one goal per part, in order. The
pattern copies the grouping. Close the four with `exacts [e₁, e₂, e₃, e₄]`. Placeholders:
`(A B C D G : Prop)`.

| Before | After |
|---|---|
| `h : ((A ∨ B) ∨ C) ∨ D ⊢ G` | `h : A ⊢ G`, `h : B ⊢ G`, `h : C ⊢ G`, `h : D ⊢ G` |

**R26 · `pow_succ`** changes the **goal**: `a ^ (n + 1) = a ^ n * a`. Use it so that `omega` sees
`2 ^ (j + 1)` as `2 ^ j * 2` (it treats `2 ^ j` as one unknown). Placeholders: `(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (2 ^ (n + 1))` | `⊢ P (2 ^ n * 2)` |

**R27 · `exact ⟨i, by omega, l, by omega, h⟩`** **closes** `∃ i < N, ∃ l < N, Q i l`: the witness,
the proof of its bound, the next witness, its bound, then the rest. Placeholders:
`(Q : ℕ → ℕ → Prop) (i l N : ℕ)`.

| Before | After `exact ⟨N + i, by omega, l, by omega, h⟩` |
|---|---|
| `hi : i < N, hl : l < N, h : Q (N + i) l ⊢ ∃ i < 2 * N, ∃ l < 2 * N, Q i l` | closed |

**R28 · `simpa only [add_assoc] using h`** **closes** the goal when it differs from `h` only in how `+`
groups. `add_assoc : a + b + c = a + (b + c)` regroups to the right everywhere, in `h` and in the goal.
In the exercise: ih at the shifted corner gives `c + 2 ^ j + l`, the witness `2 ^ j + l` gives
`c + (2 ^ j + l)`. Placeholders: `(x r i c t n : ℕ)`.

| Before | After |
|---|---|
| `h : x = (r + t + i) * n + c ⊢ x = (r + (t + i)) * n + c` | closed |

### Worked combination (W2, not the exercise's objects)

**W2: a level-`j + 1` list from its halves.** `halves j a` lies in `[a, a + 2 ^ (j + 1))`. R24, then
`pow_succ` on the bound, then `rcases` (R25 with two parts) and `ih` at each half's start:

```lean-goal
⊢ a ≤ x ∧ x < a + 2 ^ (j + 1) * 2
```

---

## Part 4 · `block_lines` (milestone 4)

Statement: with `B = 2 ^ β` dividing `n`, `r` and `c`, the `B × B` block at `(r, c)` touches at most
`2 * B` lines. Row `r + i` of the block lies in the one line `((r + i) * n + c) / B` of A, and column
`c + l` in the one line `(n * n + (c + l) * n + r) / B` of Aᵀ: a row of `B` words that starts on a line
boundary is one line.

**R29 · `simp only [List.mem_toFinset, List.mem_map] at hy`** changes the **context**: `y` in the set of
lines becomes "some word of the list has line `y`". Placeholders: `(l : List ℕ) (B y : ℕ)`.

| Before | After |
|---|---|
| `hy : y ∈ (List.map (fun x => x / B) l).toFinset ⊢ G` | `hy : ∃ a ∈ l, a / B = y ⊢ G` |

**R30 · `obtain ⟨x, hx, rfl⟩ := hy`** changes the **context and the goal**: the `∃` is taken apart, and
`rfl` replaces `y` by `x / B` everywhere. Placeholders: `(l : List ℕ) (B y : ℕ)`.

| Before | After |
|---|---|
| `hy : ∃ a ∈ l, a / B = y ⊢ P y` | `hx : x ∈ l ⊢ P (x / B)` |

**R31 · `simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]`** changes the **goal**:
membership in a union of two images of `Finset.range N` becomes `(∃ a < N, f a = y) ∨ ∃ a < N, g a = y`.
Placeholders: `(f g : ℕ → ℕ) (N y : ℕ)`.

| Before | After |
|---|---|
| `⊢ y ∈ Finset.image f (Finset.range N) ∪ Finset.image g (Finset.range N)` | `⊢ (∃ a < N, f a = y) ∨ ∃ a < N, g a = y` |

**R32 · `left` / `right`** changes the **goal**: `A ∨ B` becomes `A` (with `left`) or `B` (with
`right`). Placeholders: `(A B : Prop)`.

| Before | After `right` |
|---|---|
| `⊢ A ∨ B` | `⊢ B` |

**R33 · `Dvd.dvd.mul_left`, `Dvd.dvd.add`** are terms: `Dvd.dvd.mul_left hn r : d ∣ r * n` from
`hn : d ∣ n`, and `Dvd.dvd.add h₁ h₂ : d ∣ b + c` from `h₁ : d ∣ b`, `h₂ : d ∣ c`. Nest them to follow
the sum: `n * n + (c + l) * n + r` is `(n * n + (c + l) * n) + r`, so it needs `Dvd.dvd.add` twice.
Placeholders: `(d n r c : ℕ)`.

| Before | After `exact Dvd.dvd.add (Dvd.dvd.mul_left hn r) hc` |
|---|---|
| `hn : d ∣ n, hc : d ∣ c ⊢ d ∣ r * n + c` | closed |

**R34 · `Nat.add_div_of_dvd_right`** changes the **goal**: `B ∣ a → (a + b) / B = a / B + b / B`.
Write `rw [Nat.add_div_of_dvd_right hd]`. Placeholders: `(a b B : ℕ) (hd : B ∣ a)`.

| Before | After |
|---|---|
| `hd : B ∣ a ⊢ P ((a + b) / B)` | `hd : B ∣ a ⊢ P (a / B + b / B)` |

**R35 · `Nat.div_eq_of_lt`** changes the **goal**: `b < B → b / B = 0`. Placeholders:
`(b B : ℕ) (hb : b < B)`.

| Before | After |
|---|---|
| `hb : b < B ⊢ P (b / B)` | `hb : b < B ⊢ P 0` |

**R36 · `Finset.card_union_le`** changes the **context**: `(s ∪ t).card ≤ s.card + t.card`. Placeholders:
`(s t : Finset ℕ)`.

| Before | After `have h2 := Finset.card_union_le s t` |
|---|---|
| `⊢ G` | `h2 : (s ∪ t).card ≤ s.card + t.card ⊢ G` |

**R37 · `Finset.card_image_le (s := …) (f := …)`** changes the **context**: `(s.image f).card ≤ s.card`.
Its arguments are implicit; name them, or Lean cannot tell which image you mean. Placeholders:
`(N : ℕ) (f : ℕ → ℕ)`.

| Before | After `have h3 := Finset.card_image_le (s := Finset.range N) (f := f)` |
|---|---|
| `⊢ G` | `h3 : (Finset.image f (Finset.range N)).card ≤ (Finset.range N).card ⊢ G` |

**R38 · `rw [Finset.card_range] at h3`** changes the **context**: `(Finset.range N).card` becomes `N`.

| Before | After |
|---|---|
| `h3 : (Finset.image f (Finset.range N)).card ≤ (Finset.range N).card ⊢ (Finset.image f (Finset.range N)).card ≤ N` | `h3 : (Finset.image f (Finset.range N)).card ≤ N ⊢ (Finset.image f (Finset.range N)).card ≤ N` |

### Worked combinations (W3, W4, not the exercise's objects)

**W3: a row on a line boundary is one line (R33, R34, R35).** With `B ∣ n`, `B ∣ c` and `l < B`, first
`hd : B ∣ r * n + c` by R33, then `rw [← add_assoc]`, R34 with `hd`, R35 with `hl` and `Nat.add_zero`:

```lean-goal
⊢ (r * n + (c + l)) / B = (r * n + c) / B
```

**W4: count through a union of two images (R5, R36, R37, R38, R19).** From
`hsub : S ⊆ Finset.image f (Finset.range N) ∪ Finset.image g (Finset.range N)`, the four facts and
`omega` give:

```lean-goal
⊢ S.card ≤ 2 * N
```

---

## Part 5 · `trace_blocks` (milestone 5)

Statement: with `B = 2 ^ β` dividing `n`, `r` and `c`, the line trace of level `β + j` at `(r, c)` is
`bs.flatten` for a list `bs` of `4 ^ j` blocks, each with at most `2 * B` distinct lines. Induction on
`j` with `r c` free (R1). The four corners of level `β + j + 1` are shifted by `2 ^ (β + j)`, which `B`
divides (R40), so they stay aligned (R33).

**R39 · `rw [List.mem_singleton] at hb`** changes the **context**: `b ∈ [a]` becomes `b = a`; then
`rw [hb]`. Placeholders: `(a b : List ℕ)`.

| Before | After |
|---|---|
| `hb : b ∈ [a] ⊢ P b` | `hb : b = a ⊢ P b` |

**R40 · `pow_dvd_pow 2 (Nat.le_add_right β j)`** is the term `2 ^ β ∣ 2 ^ (β + j)`:
`pow_dvd_pow a : m ≤ n → a ^ m ∣ a ^ n`, and `Nat.le_add_right β j : β ≤ β + j`. In the main theorem,
`pow_dvd_pow 2 hβ` with `hβ : β ≤ β + j` does the same. Placeholders: `(β j : ℕ)`.

| Before | After |
|---|---|
| `⊢ 2 ^ β ∣ 2 ^ (β + j)` | closed |

**R41 · `rw [← Nat.add_assoc, halves]`** changes the **goal**: it unfolds one level of a recursive
definition at `β + (j + 1)`. The definition's equation needs the level written as `_ + 1`;
`β + (j + 1)` is not, so `← Nat.add_assoc` first makes it `β + j + 1`. Placeholders: the guide's
`halves`.

| Before | After |
|---|---|
| `⊢ P (halves (β + (j + 1)) a)` | `⊢ P (halves (β + j) a ++ halves (β + j) (a + 2 ^ (β + j + 1)))` |

**R42 · `simp only [List.map_append, List.flatten_append, e1, e2]`** **closes** (or changes) the
**goal**: `map` goes through `++` (`List.map f (l₁ ++ l₂) = List.map f l₁ ++ List.map f l₂`), so does
`flatten` (`(L₁ ++ L₂).flatten = L₁.flatten ++ L₂.flatten`), and each part is replaced by its equation.
Placeholders: `(f : ℕ → ℕ) (u v : List ℕ) (b1 b2 : List (List ℕ))`.

| Before | After |
|---|---|
| `e1 : List.map f u = b1.flatten, e2 : List.map f v = b2.flatten ⊢ List.map f (u ++ v) = (b1 ++ b2).flatten` | closed |

**R43 · `simp only [List.length_append, l1, l2]`** changes the **goal**: the length of `++` becomes a
sum of lengths, then each length its value. Placeholders: `(b1 b2 : List (List ℕ)) (j : ℕ)`.

| Before | After |
|---|---|
| `l1 : b1.length = 4 ^ j, l2 : b2.length = 4 ^ j ⊢ (b1 ++ b2).length = 2 * 4 ^ j` | `⊢ 4 ^ j + 4 ^ j = 2 * 4 ^ j` |

---

## Part 6 · `transpose_compulsory`

Statement: for `β ≤ k` and `2 * 2 ^ β ≤ M`, some run of the ideal cache with `M` lines serves the line
trace of the `2 ^ k × 2 ^ k` transpose from the empty cache with `c` misses, `c * 2 ^ β ≤ 2 * 4 ^ k`.
Milestone 5 at `(0, 0)` with `j = k - β` gives the blocks, milestone 2 at `∅` the run.

**R44 · `obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h`** changes the **context and the goal**:
`Nat.exists_eq_add_of_le : m ≤ n → ∃ k, n = m + k`, and `rfl` replaces `k` by `β + j` everywhere. No
`k - β` (ℕ subtraction) appears. Placeholders: `(β k : ℕ) (h : β ≤ k)`.

| Before | After |
|---|---|
| `h : β ≤ k ⊢ P k` | `h : β ≤ β + j ⊢ P (β + j)` |

**R45 · `dvd_zero`** is the term `dvd_zero a : a ∣ 0`. Placeholders: `(a : ℕ)`.

| Before | After |
|---|---|
| `⊢ a ∣ 0` | closed |

**R46 · `Nat.mul_le_mul_right k h`** changes the **context**: from `h : a ≤ b`, `a * k ≤ b * k`. The
factor `k` comes first. Placeholders: `(a b k : ℕ) (h : a ≤ b)`.

| Before | After `have h1 := Nat.mul_le_mul_right k h` |
|---|---|
| `h : a ≤ b ⊢ G` | `h1 : a * k ≤ b * k ⊢ G` |

**R47 · `rw [← mul_pow]`** changes the **goal**: `mul_pow : (a * b) ^ n = a ^ n * b ^ n`, used right to
left; then `norm_num` sees `2 * 2 = 4`. Placeholders: `(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ 4 ^ n = 2 ^ n * 2 ^ n` | `⊢ 4 ^ n = (2 * 2) ^ n` |

**R48 · `rw [pow_add, h2]`** changes the **goal**: `pow_add : a ^ (m + n) = a ^ m * a ^ n`, then `h2`
replaces `4 ^ m`. Placeholders: `(m n : ℕ) (h2 : 4 ^ m = 2 ^ m * 2 ^ m)`.

| Before | After |
|---|---|
| `⊢ P (4 ^ (m + n))` | `⊢ P (2 ^ m * 2 ^ m * 4 ^ n)` |

**R49 · `linarith` with products** **closes** a goal that follows linearly from the hypotheses after
both sides are multiplied out, so `x * (2 * y) * y` and `2 * (y * y * x)` count as the same term.
`omega` cannot: it sees two different products. Placeholders: `(c x y : ℕ)`.

| Before | After |
|---|---|
| `h1 : c * y ≤ x * (2 * y) * y ⊢ c * y ≤ 2 * (y * y * x)` | closed |

---

## Traps

- `induction b` without `generalizing C` gives an `ih` about the starting cache only; after the first
  load the cache is `insert x C`, and the `ih` no longer applies (R1).
- In the load and evict cases, `hc` counts the lines of `b` missing from the NEW cache. The subset
  for R5 must use the new cache: `insert x (b.toFinset \ insert x C) ⊆ insert x b.toFinset \ C`.
- The victim must not be a line the rest of the block still requests. Any `v ∈ C` builds a `Run`, but
  then a later request of the block may miss again and the count breaks. Take it from R15 on
  `(insert x b.toFinset).card < (insert x C).card`.
- For the size of `insert x (C.erase v)`, use R18's `(C.erase v).card + 1 = C.card`. It has no
  subtraction; `Finset.card_erase_of_mem` gives `C.card - 1`, and then `omega` also needs `0 < C.card`.
- The goal shows `x :: b ++ σ`, which is `(x :: b) ++ σ`, while `Run.hit hx hrun` has type
  `Run M C (x :: (b ++ σ)) c`. `refine` accepts it: `++` on a `::` computes to that form.
- `++` groups to the left: four quadrants give `((A ∨ B) ∨ C) ∨ D` after R24, and the `rcases` pattern
  must be `((h | h) | h) | h` (R25).
- `omega` treats `2 ^ j`, `x / B` and every product as an unknown. Rewrite `2 ^ (j + 1)` with
  `pow_succ` first (R26), and scale an inequality by `2 ^ β` with R46, not with `omega`.
- `rw [trace]` at the level `β + (j + 1)` fails: the equation wants `_ + 1` (R41).
- Line arithmetic needs divisibility, not bounds: `(a + l) / B = a / B` holds when `B ∣ a` and `l < B`
  (R34, R35). That is why the blocks must start at multiples of `B` (`B ∣ r`, `B ∣ c`, `B ∣ n`).
- `Finset.card_image_le` and `Finset.sdiff_subset` have implicit arguments: name them (R20, R37), or
  the `have` gets metavariables.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction with the cache free | `induction b generalizing C with \| nil => … \| cons x b ih => …` | R1 |
| close after simp on both sides | `simpa using h` | R2 |
| pages of `x :: b` | `rw [List.toFinset_cons] at hb`, also on the goal (add the goal sign after `hb`) | R3 |
| `s.card ≤ (insert x s).card` | `Finset.card_le_card (Finset.subset_insert x s)` | R4, R5 |
| hit or miss | `by_cases hx : x ∈ C` | R6 |
| open `∃ c, A ∧ B` | `obtain ⟨c, h1, h2⟩ := h` | R7 |
| give a run | `refine ⟨c + 1, Run.load hx hroom hrun, ?_⟩` | R8 |
| cached `x` adds no new page | `rw [Finset.insert_sdiff_of_mem _ hx]` | R9 |
| card of `insert` (upper / exact) | `Finset.card_insert_le x s` / `Finset.card_insert_of_notMem hx` | R10, R14 |
| subset of `\`, `insert`, `erase` | `intro y hy`, then `simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hy` also on the goal, then `grind` | R11, R12 |
| `x ∉ s \ insert x t` | `simp` | R13 |
| a victim outside the block | `obtain ⟨v, hvC, hvb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt` | R15 |
| `v ∉ insert x s` → two facts | `simp only [Finset.mem_insert, not_or] at hvb` | R16 |
| propositional logic | `tauto` | R17 |
| card of `erase` | `Finset.card_erase_add_one hv` | R18 |
| linear counting | `omega` | R19 |
| `(a \ b).card ≤ a.card` | `Finset.card_le_card (Finset.sdiff_subset (s := a) (t := b))` | R20 |
| `(b :: bs).flatten`, its length | `rw [List.flatten_cons]`, `rw [List.length_cons, Nat.add_one_mul]` | R21, R22 |
| unfold a level-0 / level-`j + 1` membership | `simp only [f, List.mem_cons, List.not_mem_nil, or_false] at h` / `simp only [f, List.mem_append] at h` | R23, R24 |
| four parts | `rcases h with ((h \| h) \| h) \| h` | R25 |
| `2 ^ (j + 1)` → `2 ^ j * 2` | `rw [pow_succ]` | R26 |
| bounded witnesses | `exact ⟨i, by omega, l, by omega, h⟩` | R27 |
| regroup `+` | `simpa only [add_assoc] using h` | R28 |
| a line of the block | `simp only [List.mem_toFinset, List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy` | R29, R30 |
| a union of images of `range` | `simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]`, `left` / `right` | R31, R32 |
| divisibility of a sum | `Dvd.dvd.add (Dvd.dvd.mul_left hn _) hc` | R33 |
| same line | `rw [h, ← add_assoc, Nat.add_div_of_dvd_right hd, Nat.div_eq_of_lt hl, Nat.add_zero]` | R34, R35 |
| count a union of images | `Finset.card_union_le`, `Finset.card_image_le (s := …) (f := …)`, `rw [Finset.card_range] at h3 h4` | R36–R38 |
| `b ∈ [a]` | `rw [List.mem_singleton] at hb` | R39 |
| `2 ^ β ∣ 2 ^ (β + j)` | `pow_dvd_pow 2 (Nat.le_add_right β j)` | R40 |
| unfold `trace` at `β + (j + 1)` | `rw [← Nat.add_assoc, trace]` | R41 |
| map/flatten/length of `++` | `simp only [List.map_append, List.flatten_append, …]`, `simp only [List.length_append, …]` | R42, R43 |
| `k = β + j` | `obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hβ` | R44 |
| `a ∣ 0` | `dvd_zero _` | R45 |
| scale an inequality | `Nat.mul_le_mul_right (2 ^ β) hc` | R46 |
| `4 ^ β = 2 ^ β * 2 ^ β`, `4 ^ (β + j)` | `rw [← mul_pow]; norm_num`, `rw [pow_add, h2]` | R47, R48 |
| linear after multiplying out | `linarith` | R49 |
| see the state | infoview | |
