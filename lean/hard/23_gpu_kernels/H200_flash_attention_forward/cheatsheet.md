# H200 · FlashAttention forward pass equals standard attention: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (E001–E033), including `induction … with` on lists; E175 (the rescaling
`exp (x - m) * exp (m - m') = exp (x - m')`); M342 (an online-softmax fold, induction generalizing the
state) and M343 (`List.map_append`, `List.sum_append`, `List.sum_map_mul_right`, `simp only` under a
`fun`). **New here:** FlashAttention-2's forward pass for one query row: a three-field kernel state
`FState d` = (m, l, o) whose third field is a **vector** `Fin d → ℝ`; scalar multiplication `•` of
vectors and list sums of vectors (`List.smul_sum`, `smul_smul`); a fold over a list of blocks and
`List.flatten`; cancelling a common factor from a weighted average; the order facts that `grind`
handles.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp only`, or a term you pass to `exact`. It
says what changes (**goal**, **context**, or **goal list**), lists the placeholders with their types,
then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- Placeholders are written as Lean binders: `{α : Type}` is any type, `(xs : List α)`,
  `(v : Fin 2 → ℝ)`. A bracket such as `[AddMonoid M]` asks `M` to have `+` and `0`; `ℝ` and the
  vectors `Fin d → ℝ` both qualify.
- Bound variables get renamed when a rewrite rebuilds a `fun` (`fun p => …` may come back as
  `fun b => …` or `fun x => …`). The name does not matter.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `p : ℝ × (Fin d → ℝ)`, `p.1`, `p.2` | one key/value pair: `p.1` is its score `s`, `p.2` its value row `v` |
| `Fin d → ℝ` | a vector of length `d` (a row of V, or the output row) |
| `c • v` | the vector `v` scaled by the real `c` |
| `List.map f xs`, `(List.map f xs).sum` | the list `[f x₀, f x₁, …]`; its sum `f x₀ + f x₁ + …` (a vector sum when `f` returns vectors) |
| `blocks.flatten` | the blocks joined into one list: the whole KV sequence |
| `List.foldl blockStep s blocks` | run `blockStep` on each block in order, starting from the state `s` |
| `{ m := m0, l := 0, o := 0 }` | the start state `⟨m0, 0, 0⟩`; `0 : Fin d → ℝ` is the zero vector |
| `(…).m`, `(…).l`, `(…).o` | the running max, running denominator, output accumulator of a state |
| `List.foldl max s.m (List.map Prod.fst blk)` | `m'`: the max of `s.m` and every score in `blk` (what `simp only [blockStep]` leaves for the `let m'`) |
| `Real.exp (p.1 - m)` | `e^(s − m)`: one score relative to the reference point `m` |
| `g ∘ f` | the function `x ↦ g (f x)` (R10) |
| `S⁻¹` | `1 / S`; Lean has `0⁻¹ = 0`, so `attn [] = 0` |
| `ih : ∀ (s : FState d) (seen : …), …` | the induction hypothesis for the remaining blocks, for every state and seen list (R13) |

---

## Part 1 · `StateInv` (milestone 1)

Statement: you write the invariant, a `Prop` about a state `s` and the list `seen` of pairs it has read.
Read it off from the kernel: after a block, `l` and `o` are sums of `exp (score − m)` with `m` the state's
**own** running max. So `StateInv s seen` is the conjunction of two equations, `s.l = (sum over seen of
exp (p.1 − s.m))` and `s.o = (the same sum, each term `• p.2`)`. Both sides use `s.m`, whatever value it
has: the start `m0` is arbitrary and `l = o = 0` makes the empty sums match.

Why `s.m` and not the true max: `e^(s − m) · e^(m − m') = e^(s − m')` holds for **all** reals, so the
invariant survives a rescaling from any `m` (M343's `SRep` is the same idea). Over ℝ the value of the
running max does not matter for exactness at all: `kernel_eq_attn` would hold for any choice of `m'`.
On a float GPU it matters twice: no `exp` argument may be positive (overflow; that is Part 7, which
shows `m'` bounds every score read), and the max should be attained, so that one term is `exp 0 = 1`
and `l ≥ 1` (no underflow to `l = 0`). This model does not prove the second: `m0` may be any real,
larger than every score, where the real kernel starts at `-inf`.

## Part 2 · `block_inv` (milestone 2)

Statement: `StateInv s seen → StateInv (blockStep s blk) (seen ++ blk)`. After R1, R2 and `rw [hl, ho]`,
the `l` goal is

`(map (exp (p.1 - s.m)) seen).sum * exp (s.m - m') + (map (exp (p.1 - m')) blk).sum = (map (exp (p.1 - m')) (seen ++ blk)).sum`

(with `m'` written out as `List.foldl max s.m (List.map Prod.fst blk)`), and the `o` goal is the same with
`exp (s.m - m') • (…).sum` on the left and `• p.2` in every term.

**Which occurrence each `rw` hits.** `List.map_append` and `List.sum_append` match only the right side,
the one sum over `seen ++ blk`. `← List.sum_map_mul_right` needs `(…).sum * r`: only the `seen` sum
times `exp (s.m - m')` fits. In the `o` goal, `List.smul_sum` needs `r • (…).sum`: only
`exp (s.m - m') • (map … seen).sum` fits (the other `•`s scale a single `p.2`).

### Splitting and unfolding

**R1 · `obtain ⟨h1, h2⟩ := h`** changes the **context**: a hypothesis `h : A ∧ B` is replaced by its two
halves. `h` may be any proof of an `∧`, e.g. a milestone applied to arguments (`le_foldl_max xs m`).
Placeholders: `(A B G : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ⊢ G` | `h1 : A, h2 : B ⊢ G` |

**R2 · `simp only [d]`** changes the **goal**: it unfolds the definition `d`, inlines its `let`, and reads
a field of a structure literal (`{ x := a, y := b }.x` becomes `a`). With `rw [blockStep]` instead, the
goal keeps the whole `{ m := …, l := …, o := … }.l` literal, copied into every place the new `.m` occurs.
Placeholders: the toy `structure Pt` with fields `x y : ℝ`, and `shift p c := let c2 := 2 * c; ⟨p.x + c2, p.y⟩`.

| Before | After |
|---|---|
| `⊢ P (shift p c).x` | `⊢ P (p.x + 2 * c)` |

### Lists and scalars (the `l` goal)

**R3 · `List.map_append`** changes the **goal**: a map over `xs ++ ys` becomes two maps.
Placeholders: `{α : Type} (xs ys : List α) (f : α → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (List.map f (xs ++ ys))` | `⊢ P (List.map f xs ++ List.map f ys)` |

**R4 · `List.sum_append`** changes the **goal**: the sum over `xs ++ ys` becomes two sums. Placeholders:
`{M : Type} [AddMonoid M] (xs ys : List M)`; `M` can be `ℝ` or the vectors `Fin d → ℝ`.

| Before | After |
|---|---|
| `⊢ P (xs ++ ys).sum` | `⊢ P (xs.sum + ys.sum)` |

**R5 · `rw [← List.sum_map_mul_right]`** changes the **goal**. The lemma is
`(l.map fun b => f b * r).sum = (l.map f).sum * r`; right to left it moves the factor `r` into every
term. Placeholders: `{α : Type} (xs : List α) (f : α → ℝ) (r : ℝ)`.

| Before | After |
|---|---|
| `⊢ P ((List.map f xs).sum * r)` | `⊢ P (List.map (fun b => f b * r) xs).sum` |

**R6 · `simp only [← Real.exp_add]`** changes the **goal**: `exp a * exp b` becomes `exp (a + b)`, also
inside a `fun`. Placeholders: `{α : Type} (xs : List α) (f : α → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (List.map (fun b => Real.exp (f b) * Real.exp c) xs).sum` | `⊢ P (List.map (fun b => Real.exp (f b + c)) xs).sum` |

**R7 · `sub_add_sub_cancel`** changes the **goal**: `a - b + (b - c)` becomes `a - c`. In the `l` goal,
`p.1 - s.m + (s.m - m')` becomes `p.1 - m'`, and the two sides are then equal. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a - b + (b - c))` | `⊢ P (a - c)` |

### Vectors (the `o` goal)

**R8 · `List.smul_sum`** changes the **goal**: `r • l.sum` becomes the sum of `r • x` over `l`, so the
scalar moves into the sum. Right to left it only matches the literal shape `map (fun x => r • x) l`,
which is why both Part 2 and Part 4 push a scalar **in** and then merge maps (R9). Placeholders:
`(r : ℝ) (vs : List (Fin 2 → ℝ))`.

| Before | After |
|---|---|
| `⊢ P (r • vs.sum)` | `⊢ P (List.map (fun x => r • x) vs).sum` |

**R9 · `List.map_map`** changes the **goal**: two maps in a row become one map of the composition.
Placeholders: `{α β γ : Type} (l : List α) (f : α → β) (g : β → γ)`.

| Before | After |
|---|---|
| `⊢ P (List.map g (List.map f l))` | `⊢ P (List.map (g ∘ f) l)` |

**R10 · `simp only [Function.comp_def]`** changes the **goal**: `g ∘ f` is written out as
`fun x => g (f x)`, so that later lemmas see the term inside. Placeholders: as in R9.

| Before | After |
|---|---|
| `⊢ P (List.map (g ∘ f) l)` | `⊢ P (List.map (fun x => g (f x)) l)` |

**R11 · `smul_smul`** changes the **goal**: `a • b • v` becomes `(a * b) • v`. `•` groups to the right,
so `a • b • v` is `a • (b • v)`. Placeholders: `(a b : ℝ) (v : Fin 2 → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a • b • v)` | `⊢ P ((a * b) • v)` |

**R12 · `sub_add_sub_cancel'`** changes the **goal**: `a - b + (c - a)` becomes `c - b`. After R11 and
R6 the factor order is `exp (s.m - m') * exp (p.1 - s.m)`, so the exponent is
`s.m - m' + (p.1 - s.m)`: this is the shape, not R7's. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a - b + (c - a))` | `⊢ P (c - b)` |

**W1: scale a vector sum and merge the scalars** (R8, R9, R10, R11, then R6 closes the goal):

```lean-goal
⊢ Real.exp a • (List.map (fun x => Real.exp x • v x) xs).sum = (List.map (fun x => Real.exp (a + x) • v x) xs).sum
⊢ (List.map (fun x => Real.exp a • x) (List.map (fun x => Real.exp x • v x) xs)).sum = (List.map (fun x => Real.exp (a + x) • v x) xs).sum
⊢ (List.map ((fun x => Real.exp a • x) ∘ fun x => Real.exp x • v x) xs).sum = (List.map (fun x => Real.exp (a + x) • v x) xs).sum
⊢ (List.map (fun x => Real.exp a • Real.exp x • v x) xs).sum = (List.map (fun x => Real.exp (a + x) • v x) xs).sum
⊢ (List.map (fun x => (Real.exp a * Real.exp x) • v x) xs).sum = (List.map (fun x => Real.exp (a + x) • v x) xs).sum
```

---

## Part 3 · `fold_inv` (milestone 3)

Statement: `StateInv s seen → StateInv (blocks.foldl blockStep s) (seen ++ blocks.flatten)`. The KV loop
is a fold over the blocks, and the seen list grows block by block.

**R13 · `induction xs generalizing a with`** changes the **goal list**: one goal for `nil`, one for
`cons y ys` with `ih`. `generalizing a` makes `ih` hold for **every** `a`, which you need because the
fold over `y :: ys` continues from a new state. Here `a` is `s seen` (Part 3) or `m` (Part 6).
Placeholders: `(P : ℤ → List ℤ → Prop) (xs : List ℤ) (a : ℤ)`.

| Before | After |
|---|---|
| `a : ℤ, xs : List ℤ ⊢ P a xs` | `a : ℤ ⊢ P a []`, `ih : ∀ (a : ℤ), P a ys, a : ℤ ⊢ P a (y :: ys)` |

**R14 · `simpa using h`** **closes** the goal: `simp` simplifies the goal and `h` the same way, then `h`
must match. In the `nil` case it reduces `List.foldl blockStep s []` to `s` and `seen ++ [].flatten`
to `seen`. Placeholders: `{α : Type} (P : List α → Prop) (xs : List α) (h : P xs)`.

| Before | After |
|---|---|
| `h : P xs ⊢ P (xs ++ [])` | closed |

**R15 · `List.foldl_cons`** changes the **goal**: a fold over `x :: l` runs one step, then folds `l`
from the new accumulator. Placeholders: `(f : ℤ → ℤ → ℤ) (b x : ℤ) (l : List ℤ)`.

| Before | After |
|---|---|
| `⊢ P (List.foldl f b (x :: l))` | `⊢ P (List.foldl f (f b x) l)` |

**R16 · `List.flatten_cons`** changes the **goal**: the flatten of `l :: ls` is `l ++ ls.flatten`.
Placeholders: `{α : Type} (l : List α) (ls : List (List α))`.

| Before | After |
|---|---|
| `⊢ P (l :: ls).flatten` | `⊢ P (l ++ ls.flatten)` |

**R17 · `rw [← List.append_assoc]`** changes the **goal**: `a ++ (b ++ c)` becomes `a ++ b ++ c`, the
shape `ih` expects (`seen ++ blk` is the new seen list). Placeholders: `{α : Type} (a b c : List α)`.

| Before | After |
|---|---|
| `⊢ P (a ++ (b ++ c))` | `⊢ P (a ++ b ++ c)` |

**W2: a fold over blocks with a running total.** `blkSum t blk := t + blk.sum`; the invariant
`t = seen.sum` moves with the total and the seen list, exactly as `StateInv` does. After R13 the `cons`
case, then R15, R16, R17 together:

```lean-goal
⊢ List.foldl blkSum t (blk :: rest) = (seen ++ (blk :: rest).flatten).sum
⊢ List.foldl blkSum (blkSum t blk) rest = (seen ++ blk ++ rest.flatten).sum
```

Then `exact ih _ _ (…)` with a proof that the new total is the sum of `seen ++ blk`. In Part 3 that
proof is milestone 2.

---

## Part 4 · `epilogue_eq_attn` (milestone 4)

Statement: for **any** reference point `m`,
`(1 / (map exp (p.1 - m)).sum) • (map exp (p.1 - m) • p.2).sum = attn kv`. Each weight is
`exp (p.1 - m) = exp (-m) * exp p.1`, so both sums carry the factor `c = exp (-m)`, which cancels.
Prove the two facts `hS` (denominator) and `hT` (output) with `have` (TACTIC_STATES, "Adding facts"),
each stated with `exp (-m)` pulled out on the right, and prove them by pushing it back in.

**R18 · `rw [← List.sum_map_mul_left]`** changes the **goal**. The lemma is
`(l.map fun b => r * f b).sum = r * (l.map f).sum`: the factor on the left, which is where `hS` has
`exp (-m)`. Placeholders: `{α : Type} (xs : List α) (f : α → ℝ) (r : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (r * (List.map f xs).sum)` | `⊢ P (List.map (fun b => r * f b) xs).sum` |

**R19 · `neg_add_eq_sub`** changes the **goal**: `-a + b` becomes `b - a`. After R6 the exponent is
`-m + p.1`; this makes it `p.1 - m`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (-a + b)` | `⊢ P (b - a)` |

After `rw [hS, hT]` the left side is `(1 / (c * S)) • c • T`. `rw [smul_smul]` (R11) matches only there:
the right side, once `attn` is unfolded, is `(1 / S) • T` with no second `•` in front.

**R20 · `one_div_mul_eq_div`** changes the **goal**: `1 / a * b` becomes `b / a`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (1 / a * b)` | `⊢ P (b / a)` |

**R21 · `rw [div_mul_cancel_left₀ ha]`** changes the **goal**. The lemma is `a ≠ 0 → a / (a * b) = b⁻¹`.
Only `a ≠ 0` is needed; `b` may be `0`, so `kv = []` (`S = 0`) needs no case split. Placeholders:
`(a b : ℝ) (ha : a ≠ 0)`.

| Before | After |
|---|---|
| `ha : a ≠ 0 ⊢ P (a / (a * b))` | `ha : a ≠ 0 ⊢ P b⁻¹` |

**R22 · `(Real.exp_pos x).ne'`** is a **term**: `Real.exp_pos x : 0 < Real.exp x`, and `.ne'` turns
`0 < y` into `y ≠ 0`. Pass it as R21's argument: `div_mul_cancel_left₀ (Real.exp_pos (-m)).ne'`.

**R23 · `one_div`** changes the **goal**: `1 / a` becomes `a⁻¹`. In Part 4 it turns the right side's
`1 / S` into `S⁻¹`; the two sides are then equal and the rewrite closes the goal. Placeholders: `(a : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (1 / a)` | `⊢ P a⁻¹` |

**W3: a common factor cancels from a weighted average** (R11, R20, R21, then R23 closes the goal):

```lean-goal
⊢ (1 / (c * S)) • c • v = (1 / S) • v
⊢ (1 / (c * S) * c) • v = (1 / S) • v
⊢ (c / (c * S)) • v = (1 / S) • v
⊢ S⁻¹ • v = (1 / S) • v
```

---

## Part 5 · `kernel_eq_attn`

Statement: `kernel m0 blocks = attn blocks.flatten`. Milestone 3 from `⟨m0, 0, 0⟩` and `seen = []` gives
the invariant for the final state; `rw [kernel]` inlines the `let s`, `rw [hl, ho]` replaces the final
`.l` and `.o` by their sums, and the goal is then milestone 4's left side with `m` := the final running max
`(List.foldl blockStep { m := m0, l := 0, o := 0 } blocks).m`. `rw [epilogue_eq_attn]` finds that `m` by
itself and closes the goal.

**R24 · `rw [List.nil_append] at h1 h2`** changes the **context**: `[] ++ l` becomes `l` in both
hypotheses; the goal does not change. Placeholders: `{α : Type} (l : List α) (P Q : List α → Prop)`.

| Before | After |
|---|---|
| `h1 : P ([] ++ l), h2 : Q ([] ++ l) ⊢ P l ∧ Q l` | `h1 : P l, h2 : Q l ⊢ P l ∧ Q l` |

**R25 · `(by simp [d])`** **closes** a fact about sums over `[]` once `d` is unfolded: `simp` knows
`[].map f = []` and `[].sum = 0`, and reads the fields of `⟨m0, 0, 0⟩`. Written in place of a hypothesis,
`fold_inv blocks ⟨m0, 0, 0⟩ [] (by simp [StateInv])`, it proves the start invariant there. Placeholders:
the toy `tot t xs := t = (xs.map fun x => Real.exp x).sum`; `example : tot 0 [] := by simp [tot]`.

---

## Part 6 · `le_foldl_max` (milestone 5)

Statement: `m ≤ xs.foldl max m ∧ ∀ x ∈ xs, x ≤ xs.foldl max m`: the running max is at least its start and
at least every score it has read. Induct with `generalizing m` (R13): the fold over `y :: ys` continues from
`max m y`, so the `cons` case needs `ih` at `max m y`, and `grind` (R26) finds that instance by itself.
Without `generalizing m`, `ih` only speaks about the original `m` and `grind` fails.

**R26 · `grind`** **closes** a goal that follows from the hypotheses by order reasoning: it knows
`a ≤ max a b`, `b ≤ max a b`, transitivity, that `List.foldl f b (y :: ys)` is `List.foldl f (f b y) ys`, and
that `x ∈ y :: ys` means `x = y ∨ x ∈ ys`, and it instantiates a universal hypothesis such as
`ih : ∀ (m : ℝ), …` at the terms it needs (here `max m y`). Plain `grind` on the whole statement, without
the induction, fails. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `h : max a b ≤ c ⊢ a ≤ c ∧ b ≤ c` | closed |

**W4: a running min never exceeds its start** (R13, then R26, which uses `ih` at `min m y`):

```lean-goal
⊢ List.foldl min m xs ≤ m
⊢ List.foldl min m (y :: ys) ≤ m
```

---

## Part 7 · `exponents_nonpos`

Statement: `s.m - (blockStep s blk).m ≤ 0 ∧ ∀ p ∈ blk, p.1 - (blockStep s blk).m ≤ 0`. These are the two
arguments of `tl.exp` in a block step: `m_i - m_ij` (alpha) and `qk - m_ij` (each entry of `p`). Both
`≤ 0` means `tl.exp` returns a value in (0, 1] and cannot overflow, whatever the state. After R2 and R27
the goal is milestone 5 for the list `blk.map Prod.fst` of the block's scores, started at `s.m`:

`s.m ≤ List.foldl max s.m (List.map Prod.fst blk) ∧ ∀ p ∈ blk, p.1 ≤ List.foldl max s.m (List.map Prod.fst blk)`

**R27 · `simp only [sub_nonpos]`** changes the **goal**: every `a - b ≤ 0` becomes `a ≤ b` (the lemma is
`a - b ≤ 0 ↔ a ≤ b`; `simp only` rewrites with an `↔` like an `=`, also under `∀`). Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a - b ≤ 0)` | `⊢ P (a ≤ b)` |

**R28 · `List.mem_map_of_mem hp`** is a **term**: from `hp : p ∈ l` it gives `f p ∈ List.map f l`. With
`f = Prod.fst` it turns `p ∈ blk` into `p.1 ∈ List.map Prod.fst blk`, which is what milestone 5's second
half asks for. Placeholders: `{α β : Type} (f : α → β) (l : List α) (p : α) (hp : p ∈ l)`.

---

## Traps

- Do not tie `StateInv` to the max of `seen`: `s.m` is the max of `m0` and the scores read, which is
  larger than every score when `m0` is, and `seen = []` has no max at all. Use the state's own `s.m`.
- `induction blocks` without `generalizing s seen` gives an `ih` about the start state only, which is
  useless after the first block. Same for `m` in `le_foldl_max`.
- Two steps only help you read the goal: `List.foldl_cons` in milestone 3 and unfolding `blockStep` in
  Part 7. `exact` sees through both, since they hold by definition.
- `rw [blockStep]` instead of `simp only [blockStep]` leaves `{ m := …, l := …, o := … }.m` everywhere (R2).
- `rw [← Real.exp_add]` fails under `fun p => …`; use `simp only` (R6).
- To pull a scalar out of a vector sum, `rw [← List.smul_sum]` does not match `map (fun p => c • f p)`.
  State the fact with the scalar outside and push it **in** with `List.smul_sum`, `List.map_map` (R8, R9).
- The cancellation `1 / (c * S) * c = S⁻¹` needs `c ≠ 0` only. Do not split on `kv = []`.
- `rw [kernel]` must come before `rw [hl, ho]`: until `kernel` is unfolded, the goal has no `(…).l`.
- `rw` already closes `x = x`, so a trailing `rfl` after the last rewrite fails with "No goals".
- `grind` alone does not prove milestone 5; it needs the induction, with `generalizing m` (R13, R26).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| split an `∧` hypothesis | `obtain ⟨h1, h2⟩ := h` | R1 |
| unfold a def that builds a structure, read its fields | `simp only [d]` | R2 |
| split a sum over `xs ++ ys` | `rw [List.map_append, List.sum_append]` | R3, R4 |
| move a factor into a sum | `rw [← List.sum_map_mul_right]` / `rw [← List.sum_map_mul_left]` | R5, R18 |
| `exp a * exp b → exp (a + b)` under `fun` | `simp only [← Real.exp_add]` | R6 |
| cancel the middle term of two differences | `sub_add_sub_cancel` / `sub_add_sub_cancel'` | R7, R12 |
| move a scalar into a vector sum | `rw [List.smul_sum, List.map_map]`, `simp only [Function.comp_def]` | R8, R9, R10 |
| `a • b • v → (a * b) • v` | `smul_smul` | R11 |
| induction keeping a variable universal | `induction xs generalizing a with` | R13 |
| close a goal that `simp` makes equal to `h` | `simpa using h` | R14 |
| run one fold step / flatten one block | `rw [List.foldl_cons, List.flatten_cons]` | R15, R16 |
| `a ++ (b ++ c) → a ++ b ++ c` | `rw [← List.append_assoc]` | R17 |
| `-a + b → b - a` | `neg_add_eq_sub` | R19 |
| cancel `c ≠ 0` from `1 / (c * S) * c` | `rw [one_div_mul_eq_div, div_mul_cancel_left₀ hc, one_div]` | R20, R21, R23 |
| `exp x ≠ 0` | `(Real.exp_pos x).ne'` | R22 |
| rewrite in hypotheses | `rw [List.nil_append] at h1 h2` | R24 |
| a hypothesis about empty sums | `(by simp [d])` | R25 |
| order goals with `max`, `foldl`, `∈`, a universal `ih` | `grind` | R26 |
| `a - b ≤ 0 → a ≤ b` | `simp only [sub_nonpos]` | R27 |
| `p ∈ blk → p.1 ∈ blk.map Prod.fst` | `List.mem_map_of_mem hp` | R28 |
| see the state | infoview | |
