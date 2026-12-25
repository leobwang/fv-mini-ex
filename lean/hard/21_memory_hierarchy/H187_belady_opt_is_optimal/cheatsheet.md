# H187 · Belady's farthest-in-future is optimal: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033); E167 (the `Run` relation, built by its constructors);
M315 and M316 (induction on a `Run`, named alternatives `| @evict … =>`, `Finset.mem_insert`,
`Finset.mem_erase`, `omega` on `.card`). **New here:** a *coupling* proof (copy another run's moves
from a cache that differs in one page), the *exchange argument* behind Belady's algorithm, `cases` on
a hypothesis to see which constructor built it, induction on the request list *generalizing* the
caches, `rcases … with rfl | h`, set equations proved by `grind`, `List.idxOf`, and
`Finset.exists_max_image`.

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

The victim is a free choice, so `Run` covers every algorithm, the offline optimum (OPT) included. A
page enters only on its own miss (demand paging); that demand paging loses nothing against
prefetching is a standard fact this topic assumes and never proves.

`nextUse σ p := σ.idxOf p` is the position (from 0) of the first `p` in `σ`, and `σ.length` when `p`
never comes. `FFRun` has the same four constructors as `Run`, but its `evict` also asks
`hfar : ∀ u ∈ C, nextUse σ u ≤ nextUse σ v`, where `σ` is the requests *after* the current one: the
victim is a cached page whose next use is the farthest in the future (Belady's rule, FF). Ties are
allowed, and a page never used again has the largest value. Both theorems start from a full cache,
`C.card = k`; a full cache stays full (milestone 1), so `load` never fires and every miss evicts.

**Why FF is optimal (the exchange argument).** Run FF and any run R side by side. As long as they
choose the same victims nothing differs. At the first miss where FF evicts `w` and R evicts `v ≠ w`,
the two caches differ in one page: R now holds `w` where FF holds `v`, and by FF's rule `v` is needed
no later than `w`. Milestone 4 (exchange) says that holding the page needed sooner never costs more,
so R's rest can be replaced by a run from FF's cache with at most as many misses; induction finishes.
Milestone 4 is itself proved by copying R's moves (a *coupling*), and in one case it needs milestone
3 (swap): holding *any* other page costs at most one extra miss.

## How to read an entry

Each entry is one tactic step or one lemma. It says what changes (**goal**, **context**, or **goal
list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℕ → Prop`, `P : Finset α → Prop`). The step changes only the
  part inside `P (…)`, wherever it sits in a larger goal.
- `G` with `g : T → G` is an arbitrary goal: those entries add a fact to the context and leave the
  goal alone.
- R8, R9, R14, R17 and W1, W3, W4 use the guide's relation `Collect s l n`: owning the stamps
  `s : Finset ℕ`, a collector meets the stamps `l` in order, keeps each one, and buys every stamp not
  yet owned, `n` purchases in all. Constructors: `done s` (no stamps left, 0), `owned` (`x ∈ s`,
  the count stays) and `buy` (`x ∉ s`, the set becomes `insert x s`, the count is `n + 1`). It is
  used exactly like `Run`: `owned` is the cost-0 step, as `hit` is; `buy` the cost-1 step that
  changes the set, as `evict` is.
- R4 uses the guide's `def firstAt (l : List ℕ) (p : ℕ) : ℕ := l.idxOf p`, a stand-in for a defined
  name with a body.
- Placeholders are written as Lean binders. `{α : Type}` is any type, and `[DecidableEq α]` asks that
  equality on `α` can be decided (`ℕ`, `Fin n` and every page type here qualify); `insert`, `erase`
  and `List.idxOf` need it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Run k C σ c` | from cache `C`, with room for `k` pages, the requests `σ` can be served with `c` misses |
| `FFRun k C σ c` | the same, with every victim chosen by Belady's farthest-in-future rule |
| `nextUse σ p`, `List.idxOf p σ` | the position of the first `p` in `σ`, or `σ.length` if there is none |
| `insert x s`, `s.erase v` | `s` with `x` added; `s` with `v` removed |
| `insert b X` and `insert a X` | two caches that share `X` and differ in one page (`a, b ∉ X`) |
| `s.card` | the number of elements of `s` (`Finset.card`) |
| `x :: σ` | the request list with first request `x` and the rest `σ` |
| `∃ c' ≤ c + 1, Run …` | Lean's print of `∃ c', c' ≤ c + 1 ∧ Run …` |
| `if y = p then 0 else n` | `0` when `y = p`, else `n` |
| `s.Nonempty` | `s` has an element |
| `case pos`, `case neg` | the goals after `by_cases h : …` where `h` holds, where it does not |
| `case inl`, `case inr` | the left and right alternatives of an `∨`, after `rcases` |
| `case hit`, `case evict`, `case evict.evict` | the goal for that constructor after `cases h`; two names: `induction` case, then `cases` case |
| `x✝`, `n✝`, `rest_ih✝`, `tail_ih✝` | names Lean made up and you cannot type; name them in the alternative (`\| @evict C x w σ c … =>`) |
| `hfull✝ : C.card = k` | a second copy of a fact, from the second run; it can stay unnamed (`_`) |

---

## Part 1 · `card_insert_erase` (milestone)

Statement: `x ∉ C → v ∈ C → (insert x (C.erase v)).card = C.card`. After an `evict` a full cache is
still full; every later step relies on it.

**R1 · `rw [Finset.card_insert_of_notMem h]`** changes the **goal**: the lemma is
`x ∉ s → (insert x s).card = s.card + 1`. Write the fact `x ∉ s` as the argument, or as `(by grind)`
when it still has to be proved. Placeholders: `{α : Type} [DecidableEq α] (x : α) (s : Finset α)`.

| Before | After |
|---|---|
| `⊢ P (insert x s).card` | `⊢ P (s.card + 1)` |

**R2 · `grind`** **closes** a goal about `∈`, `∉`, `=` and `≠` on sets built by `insert` and `erase`,
using the hypotheses in the context. In this problem it proves every side fact such as
`x ∉ insert a X`, `x ∈ insert a X` or `x ≠ a`, written in place as `(by grind)`. It fails when a needed
fact is not in the context (for example `x ≠ b` when nothing says so). Placeholders: `{α : Type}
[DecidableEq α] (x a v : α) (s : Finset α)`.

| Before | After |
|---|---|
| `hx : x ∉ s, hxa : x ≠ a ⊢ x ∉ insert a (s.erase v)` | no goals |

**R3 · `Finset.card_erase_add_one`** changes the **goal**: `v ∈ s → (s.erase v).card + 1 = s.card`.
Placeholders: `{α : Type} [DecidableEq α] (v : α) (s : Finset α)`. In the milestone the goal becomes
`C.card = C.card`, which `rw` closes by itself.

| Before | After |
|---|---|
| `⊢ P ((s.erase v).card + 1)` | `⊢ P s.card` |

---

## Part 2 · `nextUse_cons` (milestone)

Statement: `nextUse (y :: σ) p = if y = p then 0 else nextUse σ p + 1`: one step of the search for `p`.

**R4 · `unfold firstAt`** changes the **goal**: a defined name is replaced by its body. Placeholders:
`firstAt` as in *How to read an entry*. In the exercise, `unfold nextUse` shows `List.idxOf`.

| Before | After |
|---|---|
| `⊢ P (firstAt l p)` | `⊢ P (List.idxOf p l)` |

**R5 · `by_cases h : y = p`** changes the **goal list**: two goals, one with `h : y = p`, one with
`h : ¬y = p`. Placeholders: `(y p : ℕ) (P : Prop)`; any statement can stand after `h :`.

| Before | After |
|---|---|
| `⊢ P` | `h : y = p ⊢ P`, `h : ¬y = p ⊢ P` |

**R6 · `subst h`** changes the **context** and the **goal**: `h : y = p` is used up, and the variable
`p` is replaced by `y` everywhere. The name on the **left** of `=` survives and the one on the right
is removed: in the exercise, `subst hab` (`a = b`) keeps `a`, `subst hxa` (`x = a`) keeps `x`, and
`subst hvw` (`v = w`) keeps `v`; write the rest of the case with the survivor. Placeholders:
`(y p : ℕ) (P : ℕ → ℕ → Prop)`.

| Before | After |
|---|---|
| `h : y = p, hy : P y y ⊢ P y p` | `hy : P y y ⊢ P y y` |

**R7 · `simp [h]` on `List.idxOf`** changes the **goal**: it takes the first step of the search. With
`h : ¬y = p` the head is skipped and `1` is added; when the head is `p` itself, plain `simp` gives `0`.
Placeholders: `{α : Type} [DecidableEq α] (l : List α) (y p : α)`.

| Before | After |
|---|---|
| `h : ¬y = p ⊢ P (List.idxOf p (y :: l))` | `⊢ P (List.idxOf p l + 1)` |
| `⊢ P (List.idxOf p (p :: l))` | `⊢ P 0` |

---

## Part 3 · `swap_costs_one` (milestone)

Statement: `a ∉ X → b ∉ X → (insert b X).card = k → Run k (insert b X) σ c →
∃ c', c' ≤ c + 1 ∧ Run k (insert a X) σ c'`. If a run R serves `σ` from a cache holding `b`, the
cache holding `a` instead can serve `σ` with at most one more miss. On paper, copy R:

| R does at `x` | We do | Afterwards |
|---|---|---|
| hit, `x = b` | miss, evict `a` | both caches are `insert x X`: copy R, one extra miss |
| hit, `x ∈ X` | hit | same `a, b, X` |
| evict `b`, `x = a` | hit | both caches are `insert a X`: we saved a miss |
| evict `b`, `x ≠ a` | miss, evict `a` | both caches are `insert x X` |
| evict `v ∈ X`, `x = a` | hit | new pair `v, b` over `insert a (X.erase v)`; R paid 1, so the IH's `+ 1` fits |
| evict `v ∈ X`, `x ≠ a` | miss, evict `v` | same `a, b` over `insert x (X.erase v)` |
| load | impossible | R's cache is full |

### Induction on the list, cases on the run

**R8 · `induction l generalizing s n`** changes the **goal list**: `nil` and `cons`. The IH of `cons`
starts with `∀ s n`, so it can be applied to a *new* set and count: exactly what the changing caches
`insert b X'` need. Written `induction l generalizing s n with | nil => … | cons x l ih => …` it
names the head, the tail and the IH at once. Placeholders: `(l : List ℕ) (s : Finset ℕ) (n : ℕ)
(h : Collect s l n)`. Every hypothesis that mentions `s` or `n` (here `h`) moves into the IH too.

| Before | After |
|---|---|
| `h : Collect s l n ⊢ n ≤ l.length` | `h : Collect s [] n ⊢ n ≤ [].length`, `tail_ih✝ : ∀ (s : Finset ℕ) (n : ℕ), Collect s tail✝ n → n ≤ tail✝.length, h : Collect s (head✝ :: tail✝) n ⊢ n ≤ (head✝ :: tail✝).length` |

**R9 · `cases h`** for `h : Collect s (x :: l) n` changes the **goal list** and the **context**: one
goal per constructor that can have built `h`, with its premises in the context. `done` is gone, since
its list is `[]`; in `buy` the count `n` becomes `n✝ + 1`. Name the premises with `cases h with
| owned hx rest => … | buy hx rest => …`; `@` names the implicit arguments too, in the constructor's
order, `_` skipping those already in the context: in the exercise `| @evict _ _ v _ c hx hv hfull rest`
names the victim `v` and the rest's count `c` (W3). Placeholders: `(s : Finset ℕ) (x : ℕ) (l : List ℕ)
(n : ℕ)`.

| Before | After |
|---|---|
| `h : Collect s (x :: l) n ⊢ x ∈ s ∨ 0 < n` | `hx✝ : x ∈ s, rest✝ : Collect s l n ⊢ x ∈ s ∨ 0 < n`, `hx✝ : x ∉ s, rest✝ : Collect (insert x s) l n✝ ⊢ x ∈ s ∨ 0 < n✝ + 1` |

**R10 · `rcases Finset.mem_insert.1 h with rfl | h'`** changes the **goal list**: `Finset.mem_insert.1`
turns `y ∈ insert b s` into `y = b ∨ y ∈ s`, and `rcases` splits it. With `rfl` the equation is used
up: `b` disappears and `y` takes its place everywhere (in the exercise: after `x = b`, the page is
called `x`; after `v = b`, it is called `v`). Placeholders: `{α : Type} [DecidableEq α] (y b : α)
(s : Finset α)`.

| Before | After |
|---|---|
| `h : y ∈ insert b s ⊢ P y (insert b s)` | `h : y ∈ insert y s ⊢ P y (insert y s)`, `h' : y ∈ s ⊢ P y (insert b s)` |

### Rewriting the caches

**R11 · `Finset.erase_insert`** changes the **goal** (or, with `at h`, a hypothesis):
`b ∉ s → (insert b s).erase b = s`. It is the cache after `a` or `b` is evicted. Placeholders:
`{α : Type} [DecidableEq α] (b : α) (s : Finset α)`.

| Before | After |
|---|---|
| `h : P ((insert b s).erase b) ⊢ P s` | `h : P s ⊢ P s` |

**R12 · `rw [show A = B by grind] at h₁ h₂`** changes the **context** (or, without `at`, the goal):
`show A = B by grind` proves the set equation on the spot (R2 knows `insert`/`erase`, and uses facts
such as `v ≠ b` from the context), and `rw` puts `B` for `A` in every listed hypothesis. Rewrite the
run and its card fact together, so that both have the shape `insert b X'` that the IH asks for.
Placeholders: `{α : Type} [DecidableEq α] (x b v : α) (s : Finset α)`.

| Before | After |
|---|---|
| `h₁ : P (insert x ((insert b s).erase v)), h₂ : (insert x ((insert b s).erase v)).card = 4 ⊢ P (insert b (insert x (s.erase v))) ∧ (insert b (insert x (s.erase v))).card = 4` | `h₁ : P (insert b (insert x (s.erase v))), h₂ : (insert b (insert x (s.erase v))).card = 4 ⊢ P (insert b (insert x (s.erase v))) ∧ (insert b (insert x (s.erase v))).card = 4` |

### Taking and giving a witness

**R13 · `obtain ⟨m, hle, r⟩ := e`** changes the **context**: `e : ∃ m, m ≤ n ∧ Q m` (printed
`∃ m ≤ n, Q m`) gives the witness `m` and its two facts. `e` may be an application such as
`ih X a b c ha hb hk rest`. Placeholders: `(n : ℕ) (Q : ℕ → Prop)`.

| Before | After |
|---|---|
| `e : ∃ m ≤ n, Q m ⊢ G` | `m : ℕ, hle : m ≤ n, r : Q m ⊢ G` |

**R14 · `refine ⟨m, hle, Collect.buy (by grind) ?_⟩`** changes the **goal**: the witness, the bound and
the constructor go in as one term; each `(by grind)` closes a side fact, and the `?_` is the premise
left to prove. With nothing left, write `exact ⟨m, hle, …⟩`. For the bound, `le_rfl` proves `n ≤ n`
and `by omega` anything else, such as `0 ≤ 0 + 1` in the `nil` case of milestone 3. Name an implicit argument that the goal does not fix, such as the
victim: `Run.evict (v := a) …` (E167). Placeholders: `(s : Finset ℕ) (x : ℕ) (l : List ℕ) (n : ℕ)`.

| Before | After |
|---|---|
| `hx : x ∉ s, r : Collect (insert x s) l n ⊢ ∃ m ≤ n + 1, Collect s (x :: l) m` | `⊢ Collect (insert x s) l n` |

**R15 · `omega`** **closes** any goal when the hypotheses contradict each other arithmetically. It sees
`s.card` as one number, so `s.card < k` and `s.card = k` clash. This is every `load` case: the cache
is full. Placeholders: `{α : Type} (s : Finset α) (k : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `hroom : s.card < k, hk : s.card = k ⊢ G` | no goals |

---

## Part 4 · `exchange_no_worse` (milestone)

Statement: as Part 3, plus `nextUse σ a ≤ nextUse σ b`, with the conclusion `c' ≤ c`: holding the page
needed sooner never costs more. The proof is Part 3's with three changes: R hitting `b` is impossible
(`b` is requested now, so only `a = b` could be needed as soon); in the cases that call the IH (R hits
`x ∈ X`, or R evicts `v ∈ X` at `x ≠ a`) the request is neither `a` nor `b`, so the next uses keep
their order past `x`, which gives `hsoon` for the tail; and where R evicts `v ∈ X` at `x = a`,
milestone 3 replaces the IH, since nothing relates `v` to `b`, but R has just paid the miss that
milestone 3's `+ 1` needs.

**R16 · `simp [l₁, h₁] at h`** changes the **context**: it simplifies the hypothesis `h` with the
lemmas and facts listed. If `h` becomes `False`, the goal is closed at once. In the exercise:
`simp [nextUse_cons, Ne.symm hab] at hsoon` (`Ne.symm hab : b ≠ a`) closes the hit-on-`b` case, and
`simp [nextUse_cons, hxa, hxb] at hsoon` turns `hsoon` into `nextUse σ a ≤ nextUse σ b`. Placeholders:
`(a b : ℕ) (P : Prop)`.

| Before | After |
|---|---|
| `hab : ¬a = b, h : (if b = a then 0 else a + 1) ≤ if b = b then 0 else b + 1 ⊢ P` | no goals |

---

## Part 5 · `belady_is_optimal`

Statement: `C.card = k → FFRun k C σ c → Run k C σ c' → c ≤ c'`. Walk FF and the other run R side by
side; they see the same cache and the same request, so both hit or both miss:

| FF \ R | hit | load | evict `v` |
|---|---|---|---|
| hit | IH | impossible (`x ∈ C`) | impossible (`x ∈ C`) |
| load | impossible: `C` is full | | |
| evict `w` | impossible | impossible: `C` is full | `v = w`: IH; `v ≠ w`: exchange, then IH |

For `v ≠ w`, put `Y = insert x ((C.erase w).erase v)`. R's cache is `insert x (C.erase v) = insert w Y`,
FF's is `insert x (C.erase w) = insert v Y`, and `hfar v hv : nextUse σ v ≤ nextUse σ w`.

**R17 · `induction h generalizing m`** for `h : Collect s l n` changes the **goal list**: one goal per
constructor, each with an IH for the shorter run `rest`. The second run `h2` mentions `h`'s set and
list, so Lean carries it into every goal and into the IH; `generalizing m` also frees its count, so
the IH takes a second run of *any* count, `∀ {m}` (braces, because `m` is implicit in the statement).
Without it, the IH is stuck at the old count. Placeholders: `(s : Finset ℕ) (l : List ℕ) {n m : ℕ}`.

| Before | After |
|---|---|
| `h : Collect s l n, h2 : Collect s l m ⊢ n ≤ n + m` | `h2 : Collect s✝ [] m ⊢ 0 ≤ 0 + m`, `rest_ih✝ : ∀ {m : ℕ}, Collect s✝ l✝ m → n✝ ≤ n✝ + m, h2 : Collect s✝ (x✝ :: l✝) m ⊢ n✝ ≤ n✝ + m`, `rest_ih✝ : ∀ {m : ℕ}, Collect (insert x✝ s✝) l✝ m → n✝ ≤ n✝ + m, h2 : Collect s✝ (x✝ :: l✝) m ⊢ n✝ + 1 ≤ n✝ + 1 + m` |

**R18 · `exact absurd h h'`** **closes** any goal from `h : A` and `h' : ¬A`. In the exercise the
mixed cases (FF hits, R evicts) carry `hx : x ∈ C` and `hx' : x ∉ C`. Placeholders: `(A G : Prop)`.

| Before | After |
|---|---|
| `h : A, h' : ¬A ⊢ G` | no goals |

### Worked combinations (W1–W3, on objects that are not the exercise's)

**W1: more stamps never cost more.** `s ⊆ t → Collect s l n → ∃ m, m ≤ n ∧ Collect t l m`: R8 with
`generalizing s t n`, R9 with named alternatives, R13 on the IH at the sets after the step, R14 to
rebuild with `owned` or `buy`, R2 for the subset side facts. The shape of milestones 3 and 4.

```lean-goal
⊢ ∃ m ≤ n, Collect t l m
```

**W2: rename a set so the IH fits.** R10 on `hv : v ∈ insert b s`; for `v = b`, R11; for `v ∈ s`, R12
rewrites `insert x ((insert b s).erase v)` to `insert b (insert x (s.erase v))`, the shape the IH
takes. After `rfl`, `b` is called `v`:

```lean-goal
⊢ P (insert x ((insert b s).erase v))
⊢ P (insert x ((insert v s).erase v))
```

**W3: collecting is deterministic.** `Collect s l n → Collect s l m → n = m`: R17 with named
alternatives (`| @owned s x l n hx rest ih =>`), R9 on the second run, R18 for the mixed cases, and
`omega` after `have := ih r`. The shape of the main proof.

```lean-goal
⊢ n = m
```

---

## Part 6 · `belady_run_exists`

Statement: `0 < k → C.card = k → ∃ c, FFRun k C σ c`. Serve the requests one by one; on a miss the full
cache is nonempty, so a page with the farthest next use exists; evict it, and the cache stays full.

**R19 · `Finset.card_pos`** is `0 < s.card ↔ s.Nonempty`; `.1` reads it left to right. In the
exercise the fact `0 < C.card` comes from `hk` and `hC` by `(by omega)`. Placeholders:
`{α : Type} (s : Finset α)`.

| Before | After `have hne := Finset.card_pos.1 hs` |
|---|---|
| `hs : 0 < s.card ⊢ G` | `hne : s.Nonempty ⊢ G` |

**R20 · `obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image s f hne`** changes the **context**: for a
nonempty `s` and `f : α → ℕ` it gives `w ∈ s` with the largest `f`. With `f = nextUse σ`, `hmax` is
exactly `FFRun.evict`'s `hfar`. Placeholders: `{α : Type} (s : Finset α) (f : α → ℕ)`.

| Before | After |
|---|---|
| `hne : s.Nonempty ⊢ G` | `w : α, hw : w ∈ s, hmax : ∀ x' ∈ s, f x' ≤ f w ⊢ G` |

### Worked combination (W4)

**W4: a collector always has some count.** `∃ n, Collect s l n`: R8 generalizing `s`, R5 on `x ∈ s`,
R13 on the IH, R14 with `owned` or `buy`.

```lean-goal
⊢ ∃ n, Collect s l n
```

---

## Traps

- `induction h` on `h : Run k (insert b X) σ c` fails at once (*Index in target's type is not a
  variable*). Induct on the list `σ` instead (R8), and take the run apart with `cases h` (R9): `cases`
  accepts an index such as `insert b X` and `x :: σ`.
- Generalize everything the step changes: `X a b c` in milestones 3 and 4, `C` in the existence proof,
  the other run's count `c'` in the main proof. Without it the IH is about the old cache or count and
  does not apply.
- After `rcases … with rfl | …` one of the two names is gone: after `x = b` the page is `x` (`hb : x ∉ X`),
  after `v = b` it is `v` (`hb : v ∉ X`). Write the rest of the case with the surviving name.
  `subst` (R6) works the same way and keeps the left name: after `by_cases hxa : x = a` and
  `subst hxa` the page is `x` (`ha : x ∉ X`), after `subst hvw` (`v = w`) it is `v`.
- The `nil` bound in milestone 3 is `0 ≤ 0 + 1`: `le_rfl` fails (*Application type mismatch*); use
  `by omega`.
- The IH wants R's new cache in the form `insert b X'`. `rest` arrives as
  `insert x ((insert b X).erase v)`; rewrite it AND its card fact `hk'` with one
  `rw [show … by grind] at rest hk'` (R12), or the card fact no longer matches the IH.
- `grind` only uses what is in the context. In the exercise, `x ≠ a` must be there (from `by_cases`)
  before `x ∉ insert a X` can be proved, and `a ≠ b` (from the first `by_cases`) before `b ∉ insert a …`.
- In the evict case of `cases h`, the rest's count is a new variable: name it (`@evict _ _ v _ c …`).
  The goal then reads `c + 1 + 1` in milestone 3 and `c' + 1` in the main proof; `omega` handles the
  bound.
- Milestone 4 at `x = a` with `v ∈ X`: the IH does not apply (no order between `v` and `b` is known).
  Use milestone 3; its `+ 1` is paid by R's miss at this request.
- `simp [nextUse_cons] at hsoon` needs the facts `x ≠ a`, `x ≠ b` in the list; otherwise the `if`s
  stay.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| count an insert | `rw [Finset.card_insert_of_notMem (by grind)]` | R1, R2 |
| a membership side fact | `(by grind)` | R2 |
| count an erase | `rw [Finset.card_erase_add_one hv]` | R3 |
| full stays full | `card_insert_erase hx hv` (milestone 1) | Part 1 |
| see the body of `nextUse` | `unfold nextUse` | R4 |
| split on a fact | `by_cases h : y = p` | R5 |
| use up `h : y = p` | `subst h` | R6 |
| one step of `List.idxOf` | `simp [h]` | R7 |
| induction on the list, IH for new sets | `induction l generalizing s n with \| nil => … \| cons x l ih => …` | R8 |
| which constructor built `h` | `cases h with \| hit hx rest => … \| @evict _ _ v _ c hx hv hfull rest => …` | R9 |
| `x ∈ insert b X` → `x = b` or `x ∈ X` | `rcases Finset.mem_insert.1 hx with rfl \| hxX` | R10 |
| `(insert b X).erase b` → `X` | `rw [Finset.erase_insert hb]` | R11 |
| reshape a cache | `rw [show A = B by grind] at rest hk'` | R12 |
| unpack `∃ m, m ≤ n ∧ …` | `obtain ⟨m, hle, r⟩ := e` | R13 |
| build `∃ m, m ≤ n ∧ …` | `refine ⟨m, hle, Ctor (v := …) (by grind) ?_⟩` | R14 |
| the impossible `load` | `omega` | R15 |
| simplify a hypothesis | `simp [l₁, h₁] at h` | R16 |
| rule induction against a second run | `induction h generalizing m with …` | R17 |
| `x ∈ C` and `x ∉ C` | `exact absurd hx hx'` | R18 |
| a nonempty cache | `Finset.card_pos.1 (by omega)` | R19 |
| the farthest page | `obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image s f hne` | R20 |
| see the state | infoview | |
