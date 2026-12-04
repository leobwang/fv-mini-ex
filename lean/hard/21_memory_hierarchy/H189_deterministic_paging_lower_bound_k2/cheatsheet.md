# H189 · No deterministic paging policy beats ratio k (k = 2): cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033); E167 (the demand-paging relation `Run` and how to build a
`Run` from its constructors: `Run.hit hx rest`, `Run.evict hx hv hfull rest`, `Run.nil C`); `decide` on a
concrete `Finset` (E167 R5, R6); `rcases n with _ | n` (M315 R8, repeated here as R11).
**New here:** a deterministic *online* policy as a `structure`, its cost `onlineMisses`, and the
*adversary argument*: a request list built by simulating the policy so that it misses every time. On the
Lean side: a definition by recursion on fuel, induction on a goal that still starts with `∀`, a theorem
proved by pattern matching with a two-step recursion, `List.IsChain`, `if_neg`, and `decide` over every
`Finset (Fin 3)`.

**The model.** Pages are `Fin 3 = {0, 1, 2}`; the cache holds `k = 2` of them and starts as `{0, 1}`.

| Object | What it is |
|---|---|
| `Run 2 C σ c` | an **offline** way to serve `σ` from `C` with `c` misses: the victims of `evict` may depend on all of `σ` (E167) |
| `Policy (Fin 3)` | a deterministic **online** policy: `P.victim h C x` is its victim, computed from the history `h` (requests served so far, most recent first), the cache `C` and the request `x` only |
| `P.victim_mem h C x hne` | the victim is cached: `P.victim h C x ∈ C`, given `hne : C.Nonempty` |
| `onlineMisses 2 P h C σ` | the misses of `P` on `σ`: hit `+0` (cache unchanged); miss `+1`, then load `x` if `C.card < 2`, else evict `P.victim h C x` and load `x`; `x` joins the history |

The theorem says: whatever `P` is, some list of `n` requests makes `P` miss `n` times, while an offline run
on the same list misses at most about `n / 2` times (`2 * c ≤ n + 1`). A policy has *competitive ratio*
`α` if there is a constant `b` such that on every request list `σ` its misses are at most `α * OPT + b`,
where `OPT` is the fewest misses of any offline `Run` on `σ` (so `OPT ≤ c`). On the lists above that
reads `n ≤ α * (n + 1) / 2 + b` for every `n`, which fails for large `n` unless `α ≥ 2`. So no
deterministic policy has ratio below 2 = k; the theorem proves the two counts, not this limit. (For general k the same argument runs on k + 1 pages and
needs Belady's farthest-in-future rule offline; that is not part of this problem.) That demand paging
loses nothing against prefetching is a standard fact this topic assumes and does not prove.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`have`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` in an entry is "the rest of your goal" (`P : α → Prop`), **not** the exercise's policy `P`. The step
  changes only the part inside `P (…)`. `G` is a goal that the step leaves alone.
- The entries use the guide's own objects: `countUp s m` (the `m` numbers `s, s + 1, …`; `m` is the
  fuel), `firstIn C` (an `if` chain on `Fin 3`), `Picker` (a structure with a data field `pick` and a
  proof field `pick_mem`, as `Policy` has `victim` and `victim_mem`) and E168's `coldMisses` (misses of
  an unbounded cache).
- Placeholders are written as Lean binders: `{α : Type}` is any type, `[DecidableEq α]` asks that equality
  on `α` can be decided (true for `ℕ` and `Fin 3`).
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin 3` | the pages `0, 1, 2` |
| `{0, 1}` | the `Finset` with pages 0 and 1 (Lean builds it as `insert 0 {1}`) |
| `insert x (C.erase v)` | the cache after evicting `v` and loading `x` |
| `C.Nonempty` | `C` has an element: `∃ v, v ∈ C` |
| `P.victim h C x` | the policy's victim on a miss for `x`, with history `h` and cache `C` |
| `onlineMisses 2 P h C σ` | the online policy's misses on `σ` from `h` and `C` |
| `adv P h C m` | your adversary's `m` requests against `P` from `h` and `C` (milestone 1) |
| `outside C` | your helper: the page of `Fin 3` not in `C` (milestone 1) |
| `List.IsChain (fun x1 x2 => x1 ≠ x2) l` | `l.IsChain (· ≠ ·)`: no two neighbours of `l` are equal |
| `(x :: y :: τ).length` | the length of a list with first two requests `x`, `y`; `omega` sees it as one unknown until R7 |
| `if c then a else b` | the branch of `onlineMisses`: `a` if `c` holds, else `b` |
| `n✝`, `a✝` | names Lean made up after `induction` (use `with` or `case` to name them) |
| `case pos`, `case neg` | the two goals of `by_cases`: the fact holds, or it does not |

---

## Part 1 · `adv` (milestone 1)

Statement: write `adv P h C m : List (Fin 3)`, the adversary's next `m` requests when the online policy `P`
has history `h` and cache `C`. Each request is the page outside `C`; then the cache is updated as `P`
updates it. On paper, against the policy "evict the smallest cached page":

| Step | Online cache `C` | Request `outside C` | `P` evicts | Online | Offline (keep the next request) |
|---|---|---|---|---|---|
| 1 | `{0, 1}` | 2 | 0 | miss | miss: next is 0, evict 1 → `{0, 2}` |
| 2 | `{1, 2}` | 0 | 1 | miss | hit |
| 3 | `{0, 2}` | 1 | 0 | miss | miss: next is 0, evict 2 → `{0, 1}` |
| 4 | `{1, 2}` | 0 | 1 | miss | hit |

Four online misses, two offline: `2 * 2 ≤ 4 + 1`.

**R1 · `rw [countUp]`** changes the **goal**: one step of a definition by recursion unfolds. A definition
on fuel is written with one line per pattern:

```lean
def countUp : ℕ → ℕ → List ℕ
  | _, 0 => []
  | s, m + 1 => s :: countUp (s + 1) m
```

`rw [countUp]` picks the line whose pattern matches the argument: fuel `m + 1` gives the second line,
fuel `0` the first. `rw [countUp] at h ⊢` unfolds in `h` and in the goal at once. Each `rw [countUp]`
unfolds the outermost call only; a second `rw` reaches the next one. Placeholders:
`(P : List ℕ → Prop) (s m : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (countUp s (m + 1))` | `⊢ P (s :: countUp (s + 1) m)` |
| `⊢ P (countUp s 0)` | `⊢ P []` |

**R2 · `decide` on every `Finset (Fin 3)`** **closes** a statement whose names are all bound by `∀` (or
concrete): `Fin 3` has 3 elements and `Finset (Fin 3)` has 8, so Lean checks every case. Use it for the
helper about `outside`, for milestone 4, and for `({0, 1} : Finset (Fin 3)).card = 2`. A goal that
mentions a name from the context (say `C`, with `C : Finset (Fin 3)` above the goal, as in `⊢ C.Nonempty`)
stops it with *Expected type must not contain free variables*; a hypothesis such as `hC : C.card = 2` that
the goal does not mention does no harm. State the fact as a separate lemma with `∀` and apply it.

| Before | After |
|---|---|
| `⊢ ∀ (C : Finset (Fin 3)), C.Nonempty → firstIn C ∈ C` | no goals |
| `⊢ ∀ (C : Finset (Fin 3)) (x : Fin 3), C.card = 2 → ∃ v ∈ C, v ≠ x` | no goals |

---

## Part 2 · `adv_online` (milestone 2)

Statement: if `C.card = 2`, then `adv P h C m` has length `m` and `P` misses all of it:
`onlineMisses 2 P h C (adv P h C m) = m`. One request `x = outside C` is not in `C`, and `C.card < 2` is
false, so `onlineMisses` takes its last branch: `1 +` the misses from the cache the adversary moved to.

**R3 · `induction m`** on a goal that starts with `∀ s` changes the **goal list**: a `zero` goal and a
`succ` goal whose IH `a✝` still starts with `∀ s`, so it can be used at any `s`: in the exercise, at the new
history and cache. `induction m with | zero => … | succ m ih => …` names `n✝` and `a✝` as `m` and `ih`.
Placeholders: `(P : ℕ → ℕ → Prop) (m : ℕ)`.

| Before | After |
|---|---|
| `m : ℕ ⊢ ∀ (s : ℕ), P s m` | `⊢ ∀ (s : ℕ), P s 0` (case `zero`) |
| | `n✝ : ℕ, a✝ : ∀ (s : ℕ), P s n✝ ⊢ ∀ (s : ℕ), P s (n✝ + 1)` (case `succ`) |

**R4 · `Finset.card_pos`** is `0 < s.card ↔ s.Nonempty`; `.mp` reads it left to right, and `(by omega)`
proves `0 < C.card` from `hC`. Changes the **context**. Placeholders: `{α : Type} (C : Finset α)`.

| Before | After `have hne : C.Nonempty := Finset.card_pos.mp (by omega)` |
|---|---|
| `hC : C.card = 2 ⊢ G` | `hne : C.Nonempty ⊢ G` |

**R5 · a proof field of a structure** is a lemma about that value: `Q.pick_mem` is
`∀ C, C.Nonempty → Q.pick C ∈ C`. Changes the **context**. In the exercise: `P.victim_mem h C x hne`.
Placeholders: `{α : Type} (Q : Picker α) (C : Finset α)`.

| Before | After `have hv := Q.pick_mem C hne` |
|---|---|
| `hne : C.Nonempty ⊢ G` | `hv : Q.pick C ∈ C ⊢ G` |

**R6 · `obtain ⟨…⟩ := h`** changes the **context**: a hypothesis `A ∧ B` or `∃ v ∈ S, Q v` is replaced by
its parts. `obtain ⟨ih1, ih2⟩ := ih (f a) _ hT` applies a `∀` hypothesis and splits it in one line.
Write out every argument that the later ones do not fix: `hT : T.card = 2` fixes `C := T`, but nothing
fixes `y`, so `ih _ _ hT` fails with "don't know how to synthesize placeholder for argument `y`" (as
`have`: also "failed to infer `have` declaration type"). In the exercise the IH's first argument is the
history, so write it out: `ih (outside C :: h) _ hD`, in adv_online and in adv_chain.
Placeholders: `(A B G : Prop)`, `{α : Type} (Q : α → Prop) (S : Finset α)`, and for the third row
`(f : α → α) (A B : α → Finset α → Prop) (a : α) (T : Finset α)`.

| Before | After |
|---|---|
| `h : A ∧ B ⊢ G` | `ha : A, hb : B ⊢ G` |
| `h : ∃ v ∈ S, Q v ⊢ G` | `v : α, hv : v ∈ S, hq : Q v ⊢ G` |
| `ih : ∀ (y : α) (C : Finset α), C.card = 2 → A y C ∧ B y C, hT : T.card = 2 ⊢ G` | `ih1 : A (f a) T, ih2 : B (f a) T ⊢ G` |

**R7 · `List.length_cons`** is `(a :: l).length = l.length + 1`. Changes the **goal** (with `rw`), or
hypotheses and goal (with `simp only [List.length_cons] at hc ⊢`, which unfolds every `::`).
Placeholders: `{α : Type} (a b : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (a :: l).length` | `⊢ P (l.length + 1)` |
| `hc : c ≤ (b :: l).length ⊢ c ≤ (a :: b :: l).length` | `hc : c ≤ l.length + 1 ⊢ c ≤ l.length + 1 + 1` |

**R8 · `if_neg`** is `¬c → (if c then a else b) = b`: `rw [if_neg hc]` takes the `else` branch (`if_pos`
takes the `then` branch). Changes the **goal**. The proof of `¬c` can be inline:
`rw [if_neg (by omega)]`. Placeholders: `{α : Type} (c : Prop) [Decidable c] (hc : ¬c) (a b : α)`.

| Before | After |
|---|---|
| `⊢ P (if c then a else b)` | `⊢ P b` |

**R9 · `omega`** **closes** a goal of linear arithmetic over `ℕ` (`+`, `*` by a numeral, `≤`, `<`, `=`),
also a conjunction of such facts, using the hypotheses of the same kind. It treats `l.length` and
`(a :: l).length` as two unrelated numbers: unfold with R7 first.

| Before | After |
|---|---|
| `⊢ m + 2 = 2 + m ∧ 2 * (m + 1) ≤ 2 * m + 3` | no goals |
| `hc : 3 * c ≤ t ⊢ 3 * (c + 1) ≤ t + 3` | no goals |

**W2: one step of a miss counter, the `if` decided by a hypothesis (R1, R7, R8, R9).** With
`hx : x ∉ seen` and `h : coldMisses (x :: seen) σ = 3`, after `rw [List.length_cons, coldMisses]` and then
`rw [if_neg hx, h]`:

```lean-goal
⊢ (x :: σ).length = σ.length + 1 ∧ coldMisses seen (x :: σ) = 4
⊢ σ.length + 1 = σ.length + 1 ∧ (if x ∈ seen then 0 else 1) + coldMisses (x :: seen) σ = 4
⊢ σ.length + 1 = σ.length + 1 ∧ 1 + 3 = 4
```

and `omega` closes it.

---

## Part 3 · `adv_chain` (milestone 3)

Statement: if `C.card = 2`, no two neighbours of `adv P h C m` are equal. Two requests in a row are
`outside C` and `outside D`, with `D` the cache after the first; `outside C ∈ D` (just loaded) and
`outside D ∉ D`, so they differ.

**R10 · `List.IsChain.nil`, `List.IsChain.singleton`** **close** a chain goal on `[]` and on `[a]`: with no
two neighbours there is nothing to check. `List.IsChain R l` says every two neighbours `a, b` of `l`, in
this order, satisfy `R a b`. Placeholders: `{α : Type} (R : α → α → Prop) (a : α)`.

| Before | After |
|---|---|
| `⊢ List.IsChain R []` | no goals |
| `⊢ List.IsChain R [a]` | no goals |

**R11 · `rcases n with _ | n`** changes the **goal list and the context**: one goal with `0` for `n`, one
with `n + 1` (a new `n`). In the exercise, split the fuel left after the first request: `0` (a one-request
list) or `m + 1` (at least two requests, so the first two can be compared).
Placeholders: `(n : ℕ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `n : ℕ ⊢ P n` | `⊢ P 0`, `n : ℕ ⊢ P (n + 1)` |

**R12 · `List.IsChain.cons_cons`** is `R a b → IsChain R (b :: l) → IsChain R (a :: b :: l)`. Changes the
**goal**: `refine List.IsChain.cons_cons ?_ ih` uses `ih` for the tail and leaves the first pair. With
`R = (· ≠ ·)` the goal left is `a ≠ b`. Placeholders: `{α : Type} (R : α → α → Prop) (a b : α) (l : List α)`.

| Before | After |
|---|---|
| `ih : List.IsChain R (b :: l) ⊢ List.IsChain R (a :: b :: l)` | `⊢ R a b` |

**R13 · `intro heq`** on `a ≠ b` changes the **goal and the context**: `a ≠ b` means `a = b → False`.
Placeholders: `{α : Type} (a b : α)`.

| Before | After |
|---|---|
| `⊢ a ≠ b` | `heq : a = b ⊢ False` |

**R14 · `apply hn`** with `hn : ¬p` changes the **goal**: `¬p` means `p → False`, so to prove `False` it is
enough to prove `p`. In the exercise `hn` is `(outside_spec _ hD).1 : outside D ∉ D`.
Placeholders: `(p : Prop) (hn : ¬p)`.

| Before | After |
|---|---|
| `⊢ False` | `⊢ p` |

**R15 · `Finset.mem_insert_self`** is `a ∈ insert a s`: it **closes** the goal. After `rw [← heq]` the goal
asks whether the page just loaded is in the new cache. Placeholders:
`{α : Type} [DecidableEq α] (a : α) (s : Finset α)`.

| Before | After |
|---|---|
| `⊢ a ∈ insert a s` | no goals |

**W1: `countUp` never repeats a number twice in a row (R3, R1, R10, R11, R12, R13, R9).** The same shape
as milestone 3: induction on the fuel with `∀ s` in the goal; in `succ`, take the IH at `s + 1`, split the
remaining fuel, unfold twice, then `refine List.IsChain.cons_cons ?_ ihs`, `intro heq` and `omega`
(`heq : s = s + 1`). The goal at the start:

```lean-goal
⊢ ∀ (s : ℕ), List.IsChain (fun x1 x2 => x1 ≠ x2) (countUp s m)
```

---

## Part 4 · `keep_next` (milestone 4)

Statement: if `C.card = 2`, `x ∉ C` and `y ≠ x`, some `v ∈ C` can be evicted so that the new cache
`insert x (C.erase v)` still holds `y` and has two pages. This is the offline rule "keep the page requested
next": `C` is exactly the two pages other than `x`, `y` is one of them, and `v` is the other. All names
are bound by `∀`, so R2 proves it.

---

## Part 5 · `offline_half` (milestone 5)

Statement: from a cache `C` with two pages, a request list `σ` with no two equal neighbours can be served
offline with `c` misses, `2 * c ≤ σ.length + 1`. Two requests at a time:

| First request `x` | Move | Then | Misses |
|---|---|---|---|
| `x ∈ C` | `Run.hit` | recurse on `y :: τ`, same `C` | `+0` |
| `x ∉ C` | `Run.evict` with `v` from milestone 4, then `Run.hit` on `y` | recurse on `τ` from `insert x (C.erase v)` | `+1` |

**R16 · a theorem proved by pattern matching** with recursive calls. The statement starts with `∀`, there
is no `:= by`, and each line proves one shape of list; a call of the theorem itself on a part of the
pattern is an induction hypothesis (here on `y :: t` and on `t`, a two-step recursion). Lean checks that
every call is on a smaller list. A line may switch to tactics with `=> by`. No proof states: the shape is
the point.

```lean
theorem two_step (P : List ℕ → Prop) (h0 : P []) (h1 : ∀ x, P [x])
    (h2 : ∀ x y t, P (y :: t) → P t → P (x :: y :: t)) : ∀ l, P l
  | [] => h0
  | [x] => h1 x
  | x :: y :: t => h2 x y t (two_step P h0 h1 h2 (y :: t)) (two_step P h0 h1 h2 t)
```

**R17 · `by_cases hp : p`** changes the **goal list**: two goals, one with `hp : p` (case `pos`), one with
`hp : ¬p` (case `neg`). Placeholders: `(p G : Prop) [Decidable p]`.

| Before | After |
|---|---|
| `⊢ G` | `hp : p ⊢ G`, `hp : ¬p ⊢ G` |

**R18 · `obtain ⟨v, hv⟩ : C.Nonempty := …`** changes the **context**: `C.Nonempty` is `∃ v, v ∈ C`, so
`obtain` splits it into a cached page and its membership. The `: C.Nonempty` tells Lean what the proof
after `:=` proves (here R4's `Finset.card_pos.mp (by omega)`). Placeholders: `{α : Type} (C : Finset α)`.

| Before | After |
|---|---|
| `hC : C.card = 2 ⊢ G` | `v : α, hv : v ∈ C ⊢ G` |

**R19 · `List.isChain_cons_cons`** is `IsChain R (a :: b :: l) ↔ R a b ∧ IsChain R (b :: l)`. Changes the
**context** with `rw [List.isChain_cons_cons] at h`. Then `h.1 : R a b` and `h.2` is the tail's chain.
Placeholders: `{α : Type} (R : α → α → Prop) (a b : α) (l : List α)`.

| Before | After |
|---|---|
| `h : List.IsChain R (a :: b :: l) ⊢ G` | `h : R a b ∧ List.IsChain R (b :: l) ⊢ G` |

**R20 · `Ne.symm`** is `a ≠ b → b ≠ a`. Changes the **context** (or is passed as an argument: milestone 4
wants `y ≠ x`, and the chain gives `x ≠ y`). Placeholders: `{α : Type} (a b : α)`.

| Before | After `have h' := Ne.symm h` |
|---|---|
| `h : a ≠ b ⊢ G` | `h' : b ≠ a ⊢ G` |

**R21 · `List.IsChain.tail`** is `IsChain R l → IsChain R l.tail`. Changes the **context**. `h.tail` has
type `IsChain R (b :: l).tail`, which Lean accepts wherever `IsChain R l` is asked for, since
`(b :: l).tail` computes to `l`. In the exercise: `hσ.2.tail` for `τ`. Placeholders:
`{α : Type} (R : α → α → Prop) (b : α) (l : List α)`.

| Before | After `have ht : List.IsChain R l := h.tail` |
|---|---|
| `h : List.IsChain R (b :: l) ⊢ G` | `ht : List.IsChain R l ⊢ G` |

**W3: a two-step recursion on booleans (R16, R19, R21).** `half_true` in the guide: in a list of booleans
with no two equal neighbours, `2 * (number of true) ≤ length + 1`. The `x :: y :: t` line rewrites the chain
fact (R19), recurses on `t` with `h.2.tail` (R21) and finishes by cases on `x` and `y`.

---

## Part 6 · `det_lower_bound_k2`

Statement: for every policy `P` and every `n`, some `σ` of length `n` has `onlineMisses 2 P [] {0, 1} σ = n`
and an offline run with `2 * c ≤ n + 1`. The witness is `adv P [] {0, 1} n`; milestone 2 gives the first
two facts and milestones 3 and 5 the run. `({0, 1} : Finset (Fin 3)).card = 2` is R2 on a concrete set.
Milestone 5 bounds `2 * c` by `(adv P [] {0, 1} n).length + 1`; `rw [hlen] at hc` turns that into `n + 1`.

---

## Traps

- `decide` fails with *Expected type must not contain free variables* when the goal mentions a name from
  the context. State the `Fin 3` facts (`outside_spec`, milestone 4) as separate lemmas whose names are all
  bound by `∀`, and apply them.
- Write `adv`'s cache update with exactly the text of `onlineMisses`:
  `insert x (C.erase (P.victim h C x))` with `x := outside C`. A different but equal expression makes
  `rw [ih2]` fail to find its left side.
- Do not `intro h C hC` before `induction m`: the IH would then be about that one `h` and `C`, and the
  adversary's next step needs it at the new history and cache. The milestones keep `∀ h C` in the goal.
- Apply the IH with the history written out: `ih (outside C :: h) _ hD`. `hD` fixes only the cache, so
  `ih _ _ hD` fails with *don't know how to synthesize placeholder for argument `h`* (as `have`, also
  *failed to infer `have` declaration type*). Inside `obtain` it can happen to elaborate when a later
  `rw` fills the hole in; do not rely on it (R6).
- One `rw [adv]` unfolds the outermost `adv` only. To compare the first two requests, unfold once in the IH
  and twice in the goal.
- `omega` sees `(x :: y :: τ).length` and `(y :: τ).length` as unrelated numbers. Unfold them with
  `simp only [List.length_cons] at hc ⊢` first (R7).
- In a recursive theorem (R16), every call must be on a smaller list: `y :: τ`, `τ`, or even a list you
  build such as `x :: τ` (Lean then proves termination by list size). A call on the matched list itself,
  `x :: y :: τ`, fails with *fail to show termination*.
- If `./check lean H189` prints `FAIL` followed only by a long fully elaborated listing of the spec
  (`@Insert.insert … @H189.onlineMisses._f …`), the error lines were cut off above it: rerun with
  `./check -v lean H189` (or read the error in the infoview). In that listing, the numerals of
  `{0, 1} : Finset (Fin 3)` appear as `SimplexCategory.instOfNatToTypeOrderHomFinHAddNatLenOfNat`: that is
  the instance full Mathlib happens to pick for `0 1 : Fin 3`. It is the ordinary numeral
  (`(0 : Fin 3) = ⟨0, _⟩` is `rfl`) and changes nothing in the proofs.
- The online `load` branch never fires: the online cache always has two pages. The `if C.card < 2` branch
  is taken away with `if_neg (by omega)` (R8).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold one step of a recursive def | `rw [adv]`; in a hypothesis too: `rw [adv] at h` | R1 |
| a fact about every `Finset (Fin 3)` | lemma `∀ C : Finset (Fin 3), …` `:= by decide` | R2 |
| IH at any history and cache | `induction m with \| zero => … \| succ m ih => …` on a `∀ h C` goal | R3 |
| `C.Nonempty` from `hC : C.card = 2` | `Finset.card_pos.mp (by omega)` | R4 |
| the victim is cached | `P.victim_mem h C x hne` | R5 |
| split `∧` / `∃` in a hypothesis | `obtain ⟨a, b⟩ := h` | R6 |
| IH at the new history and cache | `obtain ⟨ih1, ih2⟩ := ih (outside C :: h) _ hD` (history written out) | R6 |
| `(a :: l).length` | `rw [List.length_cons]`; everywhere: `simp only [List.length_cons] at *` | R7 |
| take the `else` branch | `rw [if_neg h]`, `rw [if_neg (by omega)]` | R8 |
| linear arithmetic over `ℕ` | `omega` | R9 |
| chain on `[]` / `[a]` | `List.IsChain.nil`, `List.IsChain.singleton _` | R10 |
| split the fuel | `rcases m with _ \| m` | R11 |
| chain on `a :: b :: l` | `refine List.IsChain.cons_cons ?_ ih` | R12 |
| prove `a ≠ b` | `intro heq` | R13 |
| use `hn : ¬p` on `False` | `apply hn` | R14 |
| `a ∈ insert a s` | `Finset.mem_insert_self _ _` | R15 |
| two-step recursion on a list | `theorem t : ∀ σ …` with `\| [] => … \| [x] => … \| x :: y :: τ => …` | R16 |
| split on `x ∈ C` | `by_cases hx : x ∈ C` | R17 |
| a cached page | `obtain ⟨v, hv⟩ : C.Nonempty := …` | R18 |
| chain → first pair and tail | `rw [List.isChain_cons_cons] at hσ` | R19 |
| `x ≠ y` → `y ≠ x` | `Ne.symm h` | R20 |
| chain of the tail | `h.tail` | R21 |
| build an offline run | `Run.evict hx hv hC (Run.hit hyD hr)` | E167 |
| see the state | infoview | |
