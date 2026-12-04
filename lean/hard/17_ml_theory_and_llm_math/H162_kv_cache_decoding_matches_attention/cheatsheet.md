# H162 · KV-cache and sliding-window decoding equal causal attention: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `constructor` and `h.1` of an `∧` (E005),
`omega` (E011), induction on ℕ (E014), `funext` (E022); pairs `.1`, `.2` (E052); `Finset.sum` and
`Finset.range` (E042); vectors and `*ᵥ` (E074). **New here:** a decoder written as a state machine
over `List`s; its one-step equations by `rfl`; the bridge from a mapped `List.range n` to a `Finset`
sum; windows of a list with `List.drop` (`List.drop_append`, `List.drop_drop`, `List.drop_range'`);
`Finset.Ico` and `Finset.sum_Ico_eq_sum_range`; output lists with `List.ofFn` and
`List.ofFn_succ_last`; `congr 2` to reduce list equations to index arithmetic.

Why it matters: an LLM decodes one token at a time. It does not recompute attention over the whole
prefix: it keeps the keys and values of past tokens in a cache, appends the new token's pair, and
attends over the cache. Sliding-window models also evict everything but the last W pairs (a rolling
buffer). Part 5 (`decode_eq_windowed`) proves that this cached decoder outputs exactly window-W
attention at every step and that its cache never holds more than `min T W` pairs. Part 6
(`decode_eq_full`) proves that a cache large enough to never evict gives exact causal attention. It is
a refinement proof: the decoder's state (a list) stands for an abstract value (a set of positions).

The objects, all over ℝ. One attention head `A` holds three `d×d` matrices `Wq Wk Wv`; the token
stream is `x : ℕ → Fin d → ℝ`. Token `t` has query `q A x t = Wq *ᵥ x t` and key/value pair
`kv A x t = (Wk *ᵥ x t, Wv *ᵥ x t)`. Attention of query `t` over a finite set `s` of positions is
`attnOn A x s t = (∑ j ∈ s, e j)⁻¹ • ∑ j ∈ s, e j • (kv A x j).2` with weights
`e j = exp (q A x t ⬝ᵥ (kv A x j).1)`. Causal attention `full A x t` takes `s = range (t + 1)`, the
positions `0, …, t`; window-W attention `windowed A x W t` takes `s = Ico (t + 1 - W) (t + 1)`, the last
`W` of them (ℕ subtraction, so the window starts at 0 while `t + 1 ≤ W`). The decoder's cache is a list
of (key, value) pairs; `evict W c = c.drop (c.length - W)` keeps its last `W` entries, and
`attendCache qv c` is the same attention formula with list sums over `c`. `step` appends `kv A x t`,
evicts and attends; `decode A x W T` runs steps `0, …, T - 1` and returns the cache and the outputs.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`, `simp only`, `have` or `exact`. It says what
changes (**goal**, **context**, or **goal list**), lists the placeholders with their types, then shows
the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : β → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal. `G : Prop` is any goal; an entry that only adds a hypothesis shows
  the new hypothesis and leaves `⊢ G` alone.
- "no goals" means the tactic closed the goal.
- Placeholders are written as Lean binders. `{α β : Type}` are any types. `{M : Type} [AddCommMonoid M]`
  is any type with `+` and `0` where `+` is commutative: both `ℝ` and the vectors `Fin d → ℝ` qualify,
  so one lemma covers the scalar sum of weights and the vector sum of weighted values.
- Guide objects and the roles they play:
  - `f`, `F : ℕ → M` stand for the term at position `j`: `exp (q A x t ⬝ᵥ (kv A x j).1)` or that times
    `(kv A x j).2`.
  - `l`, `l₁ l₂` stand for the key/value list `(List.range T).map (kv A x)`; `a` and `y` for the new
    pair `kv A x T`.
  - `m` stands for the window size `W` (R14, R21, R24, R29).
  - `runSum g n` (R12, W3) is a state machine written with a pattern `let`, like `decode`. It never
    evicts.
  - `lastTwo l` (R13) has the shape of `evict 2 l`.
  - `avgTwice` and `avgPair` (R22) are names to open, like `attendCache`, `windowed`, `attnOn`.
  - `hab` (R27) is a theorem whose statement is an `∧`, like `decode_eq_windowed`.
  - W4's fixed window 2 replaces `W`; W5's `t + 2` and `m` replace `t + 1` and `W`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin d → ℝ` | a real vector with coordinates `v 0, …, v (d - 1)` |
| `A.Wq *ᵥ x t` | matrix `Wq` times the vector `x t` (needs `open Matrix`) |
| `u ⬝ᵥ v` | the dot product `∑ i, u i * v i` |
| `c • v` | the scalar `c` times every coordinate of `v` |
| `rexp z` | `Real.exp z`, the real exponential |
| `(kv A x j).1`, `(kv A x j).2` | the key and the value of token `j` |
| `List.range n` | the list `[0, 1, …, n - 1]` |
| `List.range' s n` | the list `[s, s + 1, …, s + n - 1]` (R6) |
| `List.map f l` | `f` applied to every entry of `l`; Lean prints `l.map f` this way |
| `(List.map f l).sum` | the sum of the entries of the list |
| `List.drop k l` | `l` without its first `k` entries (all of them if `k ≥ l.length`) |
| `l ++ [a]` | `l` with `a` appended at the end |
| `range n`, `Ico a b` | the finite sets `{0, …, n - 1}` and `{a, …, b - 1}` (`Finset`, with `open Finset`) |
| `∑ j ∈ s, f j` | the sum of `f j` over the finite set `s` |
| `T + 1 - W` | ℕ subtraction: `0` when `W ≥ T + 1` |
| `List.ofFn fun t => g ↑t` | the list `[g 0, …, g (T - 1)]` built from `g : Fin T → α` |
| `↑t` | the index `t : Fin T` read as a natural number |
| `↑i.castSucc`, `↑(Fin.last n)` | `i : Fin n` seen in `Fin (n + 1)`, and the last index `n` of `Fin (n + 1)` (R26) |
| `(decode A x W T).1`, `.2` | the cache and the list of outputs after `T` steps |
| `Cache d` | `List ((Fin d → ℝ) × (Fin d → ℝ))`, a list of (key, value) pairs |
| `case e_a.e_n` | a goal left by `congr`: one count of a `drop` (R20) |

---

## Part 1 · `list_sum_map_range` (milestone 1)

Statement: `((List.range n).map F).sum = ∑ j ∈ range n, F j`. The list sum of `F 0, …, F (n - 1)` is
the `Finset` sum of the same values. This is the only bridge between the decoder's lists and the
specification's sums; everything else reduces to it.

**R1 · `induction n with | zero => ?_ | succ n ih => ?_`** changes the **goal list and the context**:
one goal per case, and the `succ` goal gets the induction hypothesis `ih` for `n`. Prove each `?_` with
its own `·` block. Placeholders: `(P : ℕ → Prop) (n : ℕ)`.

| Before | After |
|---|---|
| `n : ℕ ⊢ P n` | `⊢ P 0` and `n : ℕ, ih : P n ⊢ P (n + 1)` |

**R2 · `rfl`** **closes** the base case: `List.range 0` is `[]`, mapping and summing `[]` give `0`, and
the `Finset` sum over `range 0` is `0`, all by computation. It closes the whole milestone too, for a
variable `n`: `∑ j ∈ range n, f j` is defined as the sum of the multiset `range n` mapped by `f`, and
that multiset is the list `List.range n`, so both sides are the same list sum by definition (W1 shows
this for a product). The induction (R1, R3, R4) is the proof that does not rely on how `Finset.sum`
is built. Placeholders: `{M : Type} [AddCommMonoid M] (f : ℕ → M)`.

| Before | After |
|---|---|
| `⊢ (List.map f (List.range 0)).sum = ∑ j ∈ range 0, f j` | no goals |

**R3 · `rw [List.sum_range_succ]`** changes the **goal**. The lemma is
`(List.map f (List.range (n + 1))).sum = (List.map f (List.range n)).sum + f n`. Placeholders:
`{M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (List.map f (List.range (n + 1))).sum` | `⊢ P ((List.map f (List.range n)).sum + f n)` |

**R4 · `rw [Finset.sum_range_succ]`** changes the **goal**: the same split for a `Finset` sum,
`∑ x ∈ range (n + 1), f x = ∑ x ∈ range n, f x + f n`. With `open Finset` the short name
`sum_range_succ` is this one. Same placeholders.

| Before | After |
|---|---|
| `⊢ P (∑ j ∈ range (n + 1), f j)` | `⊢ P (∑ x ∈ range n, f x + f n)` |

**W1** runs R1–R4 for a product (`List.prod_range_succ`, `Finset.prod_range_succ`), then proves the
same statement by `rfl` alone (R2).

---

## Part 2 · `list_sum_drop_range` (milestone 2)

Statement: `(((List.range n).map F).drop k).sum = ∑ j ∈ Ico k n, F j`. Dropping the first `k` values
leaves the sum over positions `k, …, n - 1`. Plan: move the `drop` onto `List.range n`, see that
`(List.range n).drop k` is `List.range (n - k)` shifted by `k` (W2), then apply milestone 1 and shift
the `Ico` sum the same way.

**R5 · `rw [List.map_drop]`** changes the **goal**. The lemma is
`List.map f (List.drop i l) = List.drop i (List.map f l)`: the `drop` moves outside the `map`. Written
`rw [← List.map_drop]` it moves the `drop` inside, which milestone 2 needs; milestone 4 uses it
forward. Placeholders: `{α β : Type} (f : α → β) (l : List α) (i : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (List.map f (List.drop i l))` | `⊢ P (List.drop i (List.map f l))` |
| `⊢ P (List.drop i (List.map f l))` | `⊢ P (List.map f (List.drop i l))` (with `←`) |

**R6 · `rw [List.range_eq_range']`** changes the **goal**: `List.range n` becomes `List.range' 0 n`,
the list `[0, …, n - 1]` written with an explicit start, which `drop` lemmas understand.
Placeholders: `(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (List.range n)` | `⊢ P (List.range' 0 n)` |

**R7 · `rw [List.drop_range']`** changes the **goal**: dropping `k` entries from `[s, …, s + n - 1]`
starts the range at `s + k * 1` (the `* 1` is the step) and leaves `n - k` entries. Placeholders:
`(s n k : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (List.drop k (List.range' s n))` | `⊢ P (List.range' (s + k * 1) (n - k))` |

**R8 · `rw [List.range'_eq_map_range]`** changes the **goal**: a range starting at `s` is
`List.range n` shifted by `s`. Placeholders: `(s n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (List.range' s n)` | `⊢ P (List.map (fun x => s + x) (List.range n))` |

**R9 · `rw [List.map_map]`** changes the **goal**: two maps become one map of the composition
`g ∘ f` (`(g ∘ f) a = g (f a)`). Placeholders: `{α β γ : Type} (f : α → β) (g : β → γ) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.map g (List.map f l))` | `⊢ P (List.map (g ∘ f) l)` |

**R10 · `rw [Finset.sum_Ico_eq_sum_range]`** changes the **goal**: a sum over `Ico m n` becomes a sum
over `range (n - m)` of the values shifted by `m`. Placeholders: `{M : Type} [AddCommMonoid M]
(f : ℕ → M) (m n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (∑ j ∈ Ico m n, f j)` | `⊢ P (∑ k ∈ range (n - m), f (m + k))` |

**R11 · `simp only [Function.comp_apply, zero_add, mul_one]`** changes the **goal**, under the `∑`
binder too: `(f ∘ g) j` becomes `f (g j)`, `0 + a` becomes `a`, `a * 1` becomes `a`. When both sides
then agree, it **closes** the goal. Placeholders: `{M : Type} [AddCommMonoid M] (f : ℕ → M) (k n : ℕ)`.

| Before | After |
|---|---|
| `⊢ ∑ j ∈ range n, (f ∘ fun x => 0 + k * 1 + x) j = ∑ j ∈ range n, f (k + j)` | no goals |

**W2: the shifted range, step by step** (R6, R7, R8, R11 on `(List.range n).drop k`):

```lean-goal
⊢ List.drop k (List.range n) = List.map (fun x => k + x) (List.range (n - k))
⊢ List.drop k (List.range' 0 n) = List.map (fun x => k + x) (List.range (n - k))
⊢ List.range' (0 + k * 1) (n - k) = List.map (fun x => k + x) (List.range (n - k))
⊢ List.map (fun x => 0 + k * 1 + x) (List.range (n - k)) = List.map (fun x => k + x) (List.range (n - k))
```

---

## Part 3 · `cache_eq` (milestone 3)

Statement: `(decode A x W T).1 = ((List.range T).map (kv A x)).drop (T - W)`. After `T` steps the cache
is the list of key/value pairs of tokens `0, …, T - 1` without its first `T - W` entries: the last
`min T W` pairs, in order. This is the refinement invariant: it says which abstract value the
concrete cache stands for.

### The decoder's step equations

**R12 · `have h : (runSum g (n + 1)).1 = (runSum g n).1 ++ [g n] := rfl`** changes the **context**: it
adds the one-step equation of a state machine. `decode` is written with pattern `let`s,
`let (c, outs) := decode A x W T`. That `let` takes the pair apart, and by definition a pair is
`(p.1, p.2)`, so `rfl` proves the step equation written with `.1` and `.2`. Placeholders:
`(g : ℕ → ℤ) (n : ℕ)` and the guide's `runSum`.

| Before | After |
|---|---|
| `⊢ G` | `h : (runSum g (n + 1)).1 = (runSum g n).1 ++ [g n] ⊢ G` |

For the cache, write `hs` with `evict W ((decode A x W T).1 ++ [kv A x T])` on the right. That is
`step`'s new cache, with `step` already opened.

**R13 · `rw [D]`** changes the **goal**: a definition whose arguments all sit before `:=` (such as
`evict`) is replaced by its body. Placeholders: `{α : Type} (l : List α)` and the guide's `lastTwo`.

| Before | After |
|---|---|
| `⊢ P (lastTwo l)` | `⊢ P (List.drop (l.length - 2) l)` |

**R14 · `rw [List.range_zero, List.map_nil, List.drop_nil]`** changes the **goal**: `List.range 0` is
`[]`, mapping `[]` gives `[]`, and dropping from `[]` gives `[]`. Plain `rfl` fails on the base case
`(decode A x W 0).1 = List.drop (0 - W) (List.map (kv A x) (List.range 0))`. `List.drop` must first
know whether its count is `0`, and `0 - W` does not compute while `W` is a variable. After these
three rewrites `rfl` closes it. Placeholders: `{α : Type} (f : ℕ → α) (m : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (List.drop (0 - m) (List.map f (List.range 0)))` | `⊢ P []` |

### Appending one entry, then dropping

**R15 · `rw [List.range_succ]`** changes the **goal**: `List.range (n + 1) = List.range n ++ [n]`.
Placeholders: `(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (List.range (n + 1))` | `⊢ P (List.range n ++ [n])` |

**R16 · `rw [List.map_append]`** changes the **goal**: `map` over `++` maps each piece.
Placeholders: `{α β : Type} (f : α → β) (l l' : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.map f (l ++ l'))` | `⊢ P (List.map f l ++ List.map f l')` |

**R17 · `rw [List.drop_append]`** changes the **goal**. The lemma is
`List.drop i (l₁ ++ l₂) = List.drop i l₁ ++ List.drop (i - l₁.length) l₂`: drop from the first piece,
and whatever is left of the count from the second. It holds with no side condition, which is why the
proof is "rewrite, then do arithmetic". Placeholders: `{α : Type} (l₁ l₂ : List α) (i : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (List.drop i (l₁ ++ l₂))` | `⊢ P (List.drop i l₁ ++ List.drop (i - l₁.length) l₂)` |

**R18 · `rw [List.drop_drop]`** changes the **goal**: two drops in a row add their counts,
`List.drop i (List.drop j l) = List.drop (j + i) l`. Placeholders: `{α : Type} (l : List α) (i j : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (List.drop i (List.drop j l))` | `⊢ P (List.drop (j + i) l)` |

**R19 · `simp only [List.length_append, List.length_drop, List.length_map, List.length_range,
List.length_singleton]`** changes the **goal**: every `length` becomes arithmetic (`length (l ++ l') =
length l + length l'`, `length (List.drop i l) = length l - i`, and so on). Placeholders:
`{α : Type} (f : ℕ → α) (n i : ℕ) (a : α)`.

| Before | After |
|---|---|
| `⊢ P (List.drop i (List.map f (List.range n)) ++ [a]).length` | `⊢ P (n - i + 1)` |

**R20 · `congr 2`** changes the **goal list**: an equation `l.drop a ++ [f y].drop b = l.drop a' ++ ([y].map f).drop b'`
whose two sides differ only in the counts becomes the count equations. Pieces that are equal by
computation are closed on the spot: `l = l`, and also `[f y] = List.map f [y]`, which is exactly the
`[kv A x T] = List.map (kv A x) [T]` left in milestone 3. `congr 1` stops one level up, at `List.drop a l = List.drop a' l`, which `omega` cannot
read. `congr` also closes a goal that a hypothesis proves directly, so the guide's example states its
hypotheses backwards to keep the goals visible. Placeholders:
`{α β : Type} (l : List β) (f : α → β) (y : α) (a a' b b' : ℕ)`.

| Before | After |
|---|---|
| `⊢ List.drop a l ++ List.drop b [f y] = List.drop a' l ++ List.drop b' (List.map f [y])` | `⊢ a = a'`, `⊢ b = b'` |

**R21 · `omega`** **closes** goals in ℕ (and ℤ) built from `+`, `-` (truncated at `0`), `min`, `max`,
constants and hypotheses of the same kind. It handles the case split that ℕ subtraction hides.
Placeholders: `(n m : ℕ)`.

| Before | After |
|---|---|
| `⊢ n - (n - m) = min n m` | no goals |

**W4: a fixed window of 2.** R17, R18, R17, then `simp only [List.length_drop, hl]`, which uses the
hypothesis `hl : l.length = n` like a lemma; then `congr 2 <;> omega`:

```lean-goal
⊢ List.drop 1 (List.drop (n - 2) l ++ [y]) = List.drop (n - 1) (l ++ [y])
⊢ List.drop 1 (List.drop (n - 2) l) ++ List.drop (1 - (List.drop (n - 2) l).length) [y] = List.drop (n - 1) (l ++ [y])
⊢ List.drop (n - 2 + 1) l ++ List.drop (1 - (List.drop (n - 2) l).length) [y] = List.drop (n - 1) (l ++ [y])
⊢ List.drop (n - 2 + 1) l ++ List.drop (1 - (List.drop (n - 2) l).length) [y] = List.drop (n - 1) l ++ List.drop (n - 1 - l.length) [y]
⊢ List.drop (n - 2 + 1) l ++ List.drop (1 - (n - (n - 2))) [y] = List.drop (n - 1) l ++ List.drop (n - 1 - n) [y]
```

In the exercise the window is `W` and the counts involve `T - W`, but the shape is the same. The first
`drop_append` rewrites the left side; the second, after `drop_drop`, rewrites the right side.

---

## Part 4 · `output_eq` (milestone 4)

Statement: `attendCache (q A x t) (((List.range (t + 1)).map (kv A x)).drop (t + 1 - W)) =
windowed A x W t`. Attending over the cache list that milestone 3 describes (at `T = t + 1`) gives
window-W attention. Both sides have the form `(sum of weights)⁻¹ • (sum of weighted values)`, one with
list sums and one with `Finset` sums, so milestone 2 does the work twice.

**R22 · `unfold D₁ D₂ D₃`** changes the **goal**: every listed name becomes its body, in one step,
including names that appear only after another is opened (`windowed` → `attnOn`). Placeholders:
`(f : ℕ → ℝ) (a : ℕ)` and the guide's `avgTwice`, `avgPair`.

| Before | After |
|---|---|
| `⊢ P (avgTwice f a)` | `⊢ P ((f a + f a) / 2)` |

After `unfold attendCache windowed attnOn`, each list sum has the form
`(List.map φ (List.drop (t + 1 - W) (List.map (kv A x) (List.range (t + 1))))).sum`. One `rw` with R5
(forward) per sum moves the `drop` outside, one R9 per sum merges the maps, and milestone 2 per sum
gives a `Finset` sum over `Ico (t + 1 - W) (t + 1)`.

**R23 · `rfl`** **closes** an equation whose sides differ only by `∘` and function application: by
definition `((fun e => h e) ∘ g) j` is `h (g j)`, and `rfl` sees this under `∑` too. Placeholders:
`{β : Type} (s : Finset ℕ) (g : ℕ → β) (h : β → ℝ)`.

| Before | After |
|---|---|
| `⊢ ∑ j ∈ s, ((fun e => h e) ∘ g) j = ∑ j ∈ s, h (g j)` | no goals |

---

## Part 5 · `decode_eq_windowed`

Statement: `(decode A x W T).2 = List.ofFn (fun t : Fin T => windowed A x W t) ∧
(decode A x W T).1.length = min T W`. The `T` outputs are window-W attention at positions
`0, …, T - 1`, and the cache holds `min T W` pairs. It holds for every `W`, including `W = 0`: then the
window `Ico (t + 1) (t + 1)` and the evicted cache are both empty, and attention over nothing is
`0⁻¹ • 0`, the zero vector, on both sides (in Lean `(0 : ℝ)⁻¹ = 0`). Induct on `T` (R1). In the step, the new output is
`attendCache (q A x T)` of the new cache. Milestone 3 says what that cache is, milestone 4 what
attending over it gives, and `List.ofFn_succ_last` splits the last output off the specification's list.

**R24 · `exact ⟨rfl, rfl⟩`** **closes** the base case: `List.ofFn` over `Fin 0` is `[]` and
`min 0 m` computes to `0`, so both halves hold by computation. Placeholders: `{α : Type} (g : ℕ → α)
(m : ℕ)`.

| Before | After |
|---|---|
| `⊢ ([] = List.ofFn fun i => g ↑i) ∧ [].length = min 0 m` | no goals |

**R25 · `rw [List.ofFn_succ_last]`** changes the **goal**: a list built over `Fin (n + 1)` is the list
over `Fin n` followed by the last value. Placeholders: `{α : Type} (g : ℕ → α) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (List.ofFn fun i => g ↑i)` | `⊢ P ((List.ofFn fun i => g ↑i.castSucc) ++ [g ↑(Fin.last n)])` |

**R26 · `simp only [Fin.val_castSucc, Fin.val_last]`** changes the **goal**: `↑i.castSucc` (the index
`i : Fin n` seen in `Fin (n + 1)`) is `↑i`, and `↑(Fin.last n)` is `n`. In the exercise this makes both
sides identical and closes the goal. Placeholders: `{α : Type} (g : ℕ → α) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P ((List.ofFn fun i => g ↑i.castSucc) ++ [g ↑(Fin.last n)])` | `⊢ P ((List.ofFn fun i => g ↑i) ++ [g n])` |

The output list's step equation is again R12:
`hs : (decode A x W (T + 1)).2 = (decode A x W T).2 ++ [attendCache (q A x T) (decode A x W (T + 1)).1]`.
After `rw [hs, ih.1]`, milestone 3 rewrites the cache `(decode A x W (T + 1)).1` (at `T + 1`) and
milestone 4 rewrites its output. The length half needs no `ih`: milestone 3, then R19's lengths, then
R21 on `T + 1 - (T + 1 - W) = min (T + 1) W`.

**W3: a state machine that never evicts.** `runSum g n` keeps every value. Its list is
`(List.range n).map g` (R1, R12, R15, R16) and also `List.ofFn` of `g` (R1, R24's `rfl`, R12, R25, R26), the same
two moves as milestone 3 and part (a) without the `drop`.

```lean-goal
⊢ (runSum g n).1 = List.map g (List.range n)
⊢ (runSum g n).1 = List.ofFn fun i => g ↑i
```

---

## Part 6 · `decode_eq_full`

Statement: `T ≤ W → (decode A x W T).2 = List.ofFn (fun t : Fin T => full A x t)`. If the cache can hold
every token, the outputs are exact causal attention. Use part (a): for `t < T ≤ W` the window
`Ico (t + 1 - W) (t + 1)` is `Ico 0 (t + 1) = range (t + 1)`.

**R27 · `rw [(hab x).1]`** changes the **goal**: rewrite with the first half of an `∧` theorem applied to
its arguments. Placeholders: `(f g k : ℕ → ℕ) (hab : ∀ x, f x = g x ∧ g x = k x) (x : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (f x)` | `⊢ P (g x)` |

**R28 · `congr 1`, then `funext i`** change the **goal**: two lists built by `List.ofFn` are equal when
the functions are, and the functions are equal when they agree at every index. Placeholders:
`{α : Type} (n : ℕ) (f g : Fin n → α)`.

| Before | After `congr 1` | After `funext i` |
|---|---|---|
| `⊢ List.ofFn f = List.ofFn g` | `⊢ f = g` | `i : Fin n ⊢ f i = g i` |

**R29 · `rw [show a = b by omega]`** changes the **goal**: it proves an arithmetic fact on the spot and
rewrites with it. For an index `i : Fin n`, `omega` knows `↑i < n` by itself; no hypothesis needed.
Placeholders: `(n m : ℕ) (i : Fin n) (hn : n ≤ m)`.

| Before | After |
|---|---|
| `i : Fin n, hn : n ≤ m ⊢ P (↑i + 1 - m)` | `⊢ P 0` |

**R30 · `rw [← Finset.range_eq_Ico]`** changes the **goal**. The lemma is `range n = Ico 0 n`; right to
left it turns `Ico 0 n` into `range n`. Placeholders: `(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (Ico 0 n)` | `⊢ P (range n)` |

**W5: a window that reaches back to 0** (R29, R30, with `t + 2 ≤ m`):

```lean-goal
⊢ ∑ j ∈ Ico (t + 2 - m) (t + 2), f j = ∑ j ∈ range (t + 2), f j
⊢ ∑ j ∈ Ico 0 (t + 2), f j = ∑ j ∈ range (t + 2), f j
```

---

## Traps

- `open Finset` makes `range` mean `Finset.range`. Write `List.range` in full for lists, and read the
  infoview carefully: `List.range n` is a list, `range n` a finite set.
- The infoview prints `l.map f` as `List.map f l`, `l.drop k` as `List.drop k l`, and `Real.exp` as
  `rexp`. A `rw` pattern can use either spelling.
- Plain `simp` makes no progress on the statements about `decode`, and `grind`, `aesop`, `simp_all`
  fail on them. The step equations of `decode` are `rfl` (R12): state them with `have … := rfl`, then
  `rw` with them.
- Milestone 1 needs no induction: `rfl` closes it for every `n` (R2, W1). The induction is still the
  proof to know, since it does not depend on how `Finset.sum` is defined. Milestone 2 is not `rfl`.
- `W = 0` is not excluded. Attention over an empty window is `0⁻¹ • 0 = 0` in Lean, and the
  proof needs no special case for it.
- Plain `rfl` fails on the base case of milestone 3: `List.drop (0 - W) …` is stuck on `0 - W` (R14).
- `List.map_drop` points the "wrong" way for milestone 2: write `rw [← List.map_drop]` there (R5).
- `congr 1` on `List.drop a l ++ List.drop b m = …` stops at list equations that `omega` cannot read;
  use `congr 2` (R20).
- Inducting on part (a) directly, with no cache invariant, is hard: `ih` says nothing about the cache's
  contents, only its length. Prove milestone 3 first.
- After `rw [List.map_map]` the sums contain `((fun e => …) ∘ kv A x) j`. That is the specification's
  term by definition, so `rfl` closes the goal (R23); no `simp` needed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction with named cases | `induction n with \| zero => ?_ \| succ n ih => ?_` | R1 |
| list sum of `range` → `Finset` sum | `rfl`, or by induction, step: `rw [List.sum_range_succ, ih, Finset.sum_range_succ]` | R2, R3, R4 |
| move `drop` inside / outside a `map` | `rw [← List.map_drop]` / `rw [List.map_drop]` | R5 |
| `(List.range n).drop k` → shifted `range` | `rw [List.range_eq_range', List.drop_range', List.range'_eq_map_range]` | R6–R8 |
| two `map`s → one | `rw [List.map_map]` | R9 |
| `Ico` sum → shifted `range` sum | `rw [Finset.sum_Ico_eq_sum_range]` | R10 |
| tidy `∘`, `0 + k * 1` under `∑` | `simp only [Function.comp_apply, zero_add, mul_one]` | R11 |
| one-step equation of a pattern-`let` machine | `have hs : … := rfl` | R12 |
| open a definition | `rw [evict]` / `unfold attendCache windowed attnOn` | R13, R22 |
| empty base case with `drop (0 - W)` | `rw [List.range_zero, List.map_nil, List.drop_nil]` then `rfl` | R14 |
| `List.range (n + 1)` → `List.range n ++ [n]`; map over `++` | `rw [List.range_succ, List.map_append]` | R15, R16 |
| drop from `l₁ ++ l₂`; two drops → one | `rw [List.drop_append]`, `rw [List.drop_drop]` | R17, R18 |
| compute lengths | `simp only [List.length_append, List.length_drop, List.length_map, List.length_range, List.length_singleton]` | R19 |
| equal lists up to drop counts | `congr 2 <;> omega` | R20, R21 |
| sides differ by `∘` only | `rfl` | R23 |
| base case of `ofFn` and `min 0 W` | `exact ⟨rfl, rfl⟩` | R24 |
| split the last entry off `List.ofFn` | `rw [List.ofFn_succ_last]` then `simp only [Fin.val_castSucc, Fin.val_last]` | R25, R26 |
| use half of an earlier `∧` theorem | `rw [(decode_eq_windowed A x W T).1]` | R27 |
| compare two `List.ofFn` lists pointwise | `congr 1` then `funext t` | R28 |
| window start is 0 | `rw [show (t : ℕ) + 1 - W = 0 by omega, ← range_eq_Ico]` | R29, R30 |
| see the state | infoview | |
