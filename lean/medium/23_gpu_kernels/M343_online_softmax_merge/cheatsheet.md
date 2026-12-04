# M343 · Merging softmax partial states (warp and CTA tree reductions): cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (E001–E033), including structural induction on an inductive type, and E175: the
online-softmax rescaling `exp (x - m) * exp (m - m') = exp (x - m')` with `Real.exp_add` and
`sub_add_sub_cancel`. **New here:** a softmax *partial state* `(m, l) : ℝ × ℝ` and the predicate `SRep`
that says which scores it stands for; the merge `comb` that a warp shuffle or a shared-memory step
performs; a reduction tree `RTree`; Mathlib's list lemmas (`List.map_append`, `List.sum_append`,
`List.sum_map_mul_right`, `List.mem_append`); case analysis on `∨` with `rcases`; and the order laws
`le_max_of_le_left`, `le_max_of_le_right`, `max_comm`, `max_assoc`.

Words: a **warp** is a group of 32 GPU threads that run in lockstep; each thread in it is a **lane**
(0–31). A **CTA** (cooperative thread array) is a thread block: several warps that share fast
shared memory and can wait for each other at a barrier. `__shfl_xor_sync(FULL, v, off)` gives a lane
the value `v` of lane `lane ^ off` in the same warp.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp only`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before
and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- Placeholders are written as Lean binders: `(xs : List ℝ)`, `(f : ℝ → ℝ)`, `(a b c : ℝ)`. The lemmas
  hold for any ring or linear order, so they apply to `ℝ` (the exercise) and `ℤ` (the guide's `mc`).
- Bound variables get renamed when a rewrite rebuilds a `fun` (`fun x => …` may come back as
  `fun b => …` or `fun b_1 => …`). The name does not matter.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `s : ℝ × ℝ`, `s.1`, `s.2` | a partial state `(m, l)`: `s.1 = m` is its reference point, `s.2 = l` its rescaled sum. In the kernel `m` is the running max; `SRep` allows any `m`, and Part 2's bound is what says it is ≥ every score |
| `max a.1 b.1` | `M`, the larger of the two maxima: the new reference point after a merge |
| `Real.exp (x - m)` | `e^(x − m)`, one score `x` relative to the reference point `m` |
| `List.map f xs` | the list `[f x₀, f x₁, …]` |
| `(List.map f xs).sum` | `f x₀ + f x₁ + …`; Lean prints `(…).sum` for `List.sum (…)` |
| `xs ++ ys` | the scores of `xs` followed by those of `ys` |
| `fun x => Real.exp (x - m)` | the function `x ↦ e^(x − m)`; `x` is a bound variable |
| `SRep s xs` | `s.2 = (List.map (fun x => Real.exp (x - s.1)) xs).sum`: the state `s` represents the scores `xs` |
| `comb a b` | the merged state `(M, a.2 · e^(a.1 − M) + b.2 · e^(b.1 − M))` with `M = max a.1 b.1` |
| `RTree.leaf x`, `l.node r` | a tree with one score `x`; a node that merges the subtrees `l` and `r` |
| `t.reduce`, `t.leaves` | the state the tree computes (`(x, 1)` at a leaf, `comb` at a node); its scores, left to right |
| `case leaf`, `case node` | the two goals of an induction on `RTree` |
| `ihl`, `ihr` | the induction hypotheses for the left and right subtrees; in Part 2 each is a conjunction `A ∧ B`, and `ihl.1 : A`, `ihl.2 : B` are its halves |
| `x ∈ xs` | `x` is one of the entries of the list `xs` |
| `∀ x ∈ xs, P x` | every entry `x` of `xs` satisfies `P x`; applied as `h x hx` with `hx : x ∈ xs` |
| `A ∨ B` | `A` or `B`; `rcases` splits it into two goals |
| `case node.inl`, `case node.inr` | the two goals `rcases` makes from `∨`: left side holds, right side holds |

---

## Part 1 · `srep_comb`

Statement: if `a` represents `xs` and `b` represents `ys`, then `comb a b` represents `xs ++ ys`. After
unfolding, the left side is `a.2 * exp (a.1 - M) + b.2 * exp (b.1 - M)` with `M = max a.1 b.1`, and the
right side is the sum over `xs ++ ys` relative to `M`. Replace `a.2`, `b.2` by their sums, split the right
side into an `xs` part and a `ys` part, and rescale each part with R4, then R5 + R6 (W2 shows the same
moves on another sum).

Why it works for **any** reference point: `SRep` does not ask `m` to be the max. `e^(x − m) · e^(m − M) =
e^(x − M)` holds for all reals, so the merge is exact whatever `m₁`, `m₂` are. The kernel uses the max only
so that every exponent `x − M` is `≤ 0` and `__expf` cannot overflow; Part 2's second half proves that.

**R1 · `simp only [d] at h ⊢`** changes the **context and the goal**: the defined name `d` is replaced by
its body in `h` and in the goal (`⊢` names the goal). Without `at`, only the goal changes. Placeholders:
`(x y : ℝ)`, with the guide's `sq x = x * x`. In the exercise, `d` is `SRep` and `comb` (also `RTree.reduce`,
`RTree.leaves`).

| Before | After |
|---|---|
| `h : sq x = y ⊢ P (sq x)` | `h : x * x = y ⊢ P (x * x)` |

**R2 · `List.map_append`** changes the **goal**: the lemma is
`List.map f (l₁ ++ l₂) = List.map f l₁ ++ List.map f l₂`. Placeholders: `(xs ys : List ℝ) (f : ℝ → ℝ)`.

| Before | After `rw [List.map_append]` |
|---|---|
| `⊢ P (List.map f (xs ++ ys))` | `⊢ P (List.map f xs ++ List.map f ys)` |

**R3 · `List.sum_append`** changes the **goal**: the lemma is `(l₁ ++ l₂).sum = l₁.sum + l₂.sum`.
Placeholders: `(xs ys : List ℝ)`.

| Before | After `rw [List.sum_append]` |
|---|---|
| `⊢ P (xs ++ ys).sum` | `⊢ P (xs.sum + ys.sum)` |

**R4 · `rw [← List.sum_map_mul_right]`** changes the **goal**. The lemma is
`List.sum_map_mul_right : (List.map (fun b => f b * r) l).sum = (List.map f l).sum * r`; right to left it
moves the factor `r` **into** the sum, onto every term. Placeholders: `(xs : List ℝ) (f : ℝ → ℝ) (r : ℝ)`.
In Part 1 the goal has two such products, `(… xs).sum * exp (a.1 - M)` and `(… ys).sum * exp (b.1 - M)`.
`rw` rewrites the **first one it finds, the left (`xs`) one**, so write it twice:
`rw [← List.sum_map_mul_right, ← List.sum_map_mul_right]`; the second hits the `ys` product.

| Before | After |
|---|---|
| `⊢ P ((List.map f xs).sum * r)` | `⊢ P (List.map (fun b => f b * r) xs).sum` |

**R5 · `simp only [← Real.exp_add]`** changes the **goal**: `Real.exp_add : exp (x + y) = exp x * exp y`,
used right to left, merges a product of exponentials into one, **also under `fun`**. `rw [← Real.exp_add]`
cannot do this inside `List.map (fun b => …)`: the term mentions the bound variable `b`. Placeholders:
`(xs : List ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (List.map (fun b => Real.exp b * Real.exp c) xs).sum` | `⊢ P (List.map (fun b => Real.exp (b + c)) xs).sum` |

**R6 · `sub_add_sub_cancel`** changes the **goal**: the lemma is `a - b + (b - c) = a - c`. It cancels the
old reference point in the exponent. Put it in the same `simp only` as R5 to use it under `fun`.
Placeholders: `(a b c : ℝ)`.

| Before | After `rw [sub_add_sub_cancel]` |
|---|---|
| `⊢ P (a - b + (b - c))` | `⊢ P (a - c)` |

**W2 · shift a sum of powers of 2 left by `k` bits** (`xs : List ℕ`, values in `ℤ`). The same two moves
on another object: R4 puts the factor `2 ^ k` under the `map`, then `simp only [← pow_add]` merges
`2 ^ b * 2 ^ k` into `2 ^ (b + k)` under the `fun` and closes the goal (`pow_add : a ^ (m + n) =
a ^ m * a ^ n` plays the role of `Real.exp_add`).

```lean-goal
⊢ (List.map (fun y => 2 ^ y) xs).sum * 2 ^ k = (List.map (fun y => 2 ^ (y + k)) xs).sum
⊢ (List.map (fun b => 2 ^ b * 2 ^ k) xs).sum = (List.map (fun y => 2 ^ (y + k)) xs).sum
```

---

## Part 2 · `reduce_srep`

Statement: for every reduction tree `t`, the state `t.reduce` represents the scores `t.leaves`, and its
reference point `t.reduce.1` is `≥` every score (so every exponent `x − m` is `≤ 0`). A warp reduction
(`__shfl_xor_sync` with offsets 16, 8, 4, 2, 1) is one such tree; a CTA reduction, whose warps then merge
their states through shared memory, is a bigger one. Prove it by induction: a leaf is one score; at a
node the `SRep` half is Part 1, and a score of the left subtree is `≤` the left max, hence `≤` the merged
max (and the same on the right).

**R7 · `induction t with | tip n => ?_ | join l r ihl ihr => ?_`** changes the **goal list and the
context**: one goal per constructor of the inductive type. In each goal `t` is replaced by that
constructor, and every subtree gets an induction hypothesis (here `ihl`, `ihr`). The names after a
constructor are its fields first, then the hypotheses. Placeholders: the guide's toy tree `Bin` (`tip`
holds one number, `join` two subtrees) and `(P : Bin → Prop)`. In the exercise the constructors are
`leaf x` and `node l r ihl ihr`.

| Before | After |
|---|---|
| `t : Bin ⊢ P t` | `n : ℤ ⊢ P (Bin.tip n)`, `l r : Bin, ihl : P l, ihr : P r ⊢ P (l.join r)` |

**R8 · `simp`** **closes** a goal about a one-element list: it evaluates `List.map f [c]` and its sum, then
`c - c = 0` and `Real.exp 0 = 1`, and `∀ y ∈ [c], …` becomes the single case `y = c`. In Part 2 the leaf
goal, after R1, is of this kind (automatic). Pass the definitions to the same call:
`simp [SRep, RTree.reduce, RTree.leaves]`. Placeholders: `(c : ℝ)`.

| Before | After |
|---|---|
| `⊢ 2 = (List.map (fun y => 2 * Real.exp (y - c)) [c]).sum ∧ ∀ y ∈ [c], y ≤ c + 1` | no goals |

In the `node` case the `SRep` half needs no unfolding: `(l.node r).reduce` **is** `comb l.reduce r.reduce`
and `(l.node r).leaves` **is** `l.leaves ++ r.leaves` by definition, and a term is checked up to unfolding
definitions. So `srep_comb ihl.1 ihr.1` proves it, and `refine ⟨srep_comb ihl.1 ihr.1, fun x hx => ?_⟩`
(R12's form) leaves only the bound, `x ≤ (l.node r).reduce.1` with `hx : x ∈ (l.node r).leaves`.

**R9 · `List.mem_append`** changes the **context** when used `at hx`: the lemma is
`x ∈ xs ++ ys ↔ x ∈ xs ∨ x ∈ ys`. In Part 2, `hx : x ∈ (l.node r).leaves` must first be unfolded to
`x ∈ l.leaves ++ r.leaves`, so put both in one call: `simp only [RTree.leaves, List.mem_append] at hx` (R1's
form). Placeholders: `(x : ℝ) (xs ys : List ℝ) (P : Prop)`.

| Before | After `rw [List.mem_append] at hx` |
|---|---|
| `hx : x ∈ xs ++ ys ⊢ P` | `hx : x ∈ xs ∨ x ∈ ys ⊢ P` |

**R10 · `rcases h with h | h`** changes the **goal list and the context**: a hypothesis `h : A ∨ B` gives
two goals with the same conclusion, one with `h : A` (`case inl`) and one with `h : B` (`case inr`). Write
`·` before each case. Placeholders: `(A B P : Prop)`.

| Before | After |
|---|---|
| `h : A ∨ B ⊢ P` | `h : A ⊢ P`, `h : B ⊢ P` |

**R11 · `le_max_of_le_left`, `le_max_of_le_right`** **close** a goal `a ≤ max b c`. The lemmas are
`le_max_of_le_left : a ≤ b → a ≤ max b c` and `le_max_of_le_right : a ≤ c → a ≤ max b c`: a bound on one
argument bounds the max. In Part 2 the goal `x ≤ (l.node r).reduce.1` **is** `x ≤ max l.reduce.1 r.reduce.1`
by definition, so `exact le_max_of_le_left (ihl.2 x hx)` closes the `inl` case and
`exact le_max_of_le_right (ihr.2 x hx)` the `inr` case. Placeholders: `(a b c : ℝ)`.

| Before | After `exact le_max_of_le_left h` |
|---|---|
| `h : a ≤ b ⊢ a ≤ max b c` | no goals |

| Before | After `exact le_max_of_le_right h` |
|---|---|
| `h : a ≤ c ⊢ a ≤ max b c` | no goals |

**W5 · a tree reduction computes the sum of its leaves** (`Bin.total`, `Bin.toList`). R7 with the `tip` case
closed by `simp`; in the `join` case, R1 shows the unfolded goal, then `rw [List.sum_append, ihl, ihr]`
closes it.

```lean-goal
⊢ t.total = t.toList.sum
⊢ (l.join r).total = (l.join r).toList.sum
⊢ l.total + r.total = (l.toList ++ r.toList).sum
```

**W6 · a bound on both halves bounds the concatenation** (here `0 ≤ x` on a list of reals). `intro x hx`,
then R9 on `hx`, then R10, then one `exact h x hx` per side:

| Step | State |
|---|---|
| start | `h1 : ∀ y ∈ xs, 0 ≤ y, h2 : ∀ y ∈ ys, 0 ≤ y ⊢ ∀ x ∈ xs ++ ys, 0 ≤ x` |
| `intro x hx` | `hx : x ∈ xs ++ ys ⊢ 0 ≤ x` |
| `rw [List.mem_append] at hx` | `hx : x ∈ xs ∨ x ∈ ys ⊢ 0 ≤ x` |
| `rcases hx with hx \| hx` | `hx : x ∈ xs ⊢ 0 ≤ x`, `hx : x ∈ ys ⊢ 0 ≤ x` |

---

## Part 3 · `comb_comm_assoc`

Statement: `comb a b = comb b a` for all states, and `comb (comb a b) c = comb a (comb b c)`. Together
these say the result of a reduction depends only on the multiset of scores: it does not depend on how the
shuffle pairs lanes or on the shape of the tree. Both are equations between pairs. Unfold `comb`, make
the first components (the maxima) equal with `max_comm` / `max_assoc`, then show the second components
(the sums) are equal.

**R12 · `refine ⟨fun a b => ?_, fun a b c => ?_⟩`** changes the **goal list and the context**: a
conjunction of two `∀` statements becomes two goals, with the variables already introduced. Placeholders:
`(P : ℤ → ℤ → Prop) (Q : ℤ → ℤ → ℤ → Prop)`.

| Before | After |
|---|---|
| `⊢ (∀ (a b : ℤ), P a b) ∧ ∀ (a b c : ℤ), Q a b c` | `a b : ℤ ⊢ P a b`, `a b c : ℤ ⊢ Q a b c` |

**R13 · `max_comm`** changes the **goal**: the lemma is `max a b = max b a`. `rw [max_comm]` instantiates
`a`, `b` with the **first** `max` it finds (scanning left to right) and rewrites every copy of that `max`.
In commutativity that is `max a.1 b.1` on the left, which becomes the right side's `max b.1 a.1`. Write
`max_comm x y` to choose. Placeholders: `(a b : ℝ)`.

| Before | After `rw [max_comm]` |
|---|---|
| `⊢ P (max a b)` | `⊢ P (max b a)` |

**R14 · `add_comm`** changes the **goal**: the lemma is `a + b = b + a`, and like R13 it hits the first `+`
it finds, here the left side's `a.2 * … + b.2 * …`. Placeholders: `(a b : ℝ)`.

| Before | After `rw [add_comm]` |
|---|---|
| `⊢ P (a + b)` | `⊢ P (b + a)` |

**R15 · `max_assoc`** changes the **goal**: the lemma is `max (max a b) c = max a (max b c)`. In
associativity only the left side contains `max (max _ _) _`, so `rw [max_assoc]` rewrites
`max (max a.1 b.1) c.1` at all its copies (the first component and the exponents) and both sides then use
the same maximum. Placeholders: `(a b c : ℝ)`.

| Before | After `rw [max_assoc]` |
|---|---|
| `⊢ P (max (max a b) c)` | `⊢ P (max a (max b c))` |

**R16 · `add_mul`** changes the **goal**: the lemma is `(a + b) * c = a * c + b * c`. It distributes the
outer rescaling factor over a merged sum. Placeholders: `(a b c : ℝ)`.

| Before | After `rw [add_mul]` |
|---|---|
| `⊢ P ((a + b) * c)` | `⊢ P (a * c + b * c)` |

**R17 · `mul_assoc`** changes the **goal**: the lemma is `a * b * c = a * (b * c)`. `*` groups to the left,
so `l * exp u * exp v` is `(l * exp u) * exp v`; R17 brings the two exponentials together for R5.
Placeholders: `(a b c : ℝ)`.

| Before | After `rw [mul_assoc]` |
|---|---|
| `⊢ P (a * b * c)` | `⊢ P (a * (b * c))` |

**R18 · `add_assoc`** changes the **goal**: the lemma is `a + b + c = a + (b + c)`. Placeholders:
`(a b c : ℝ)`.

| Before | After `rw [add_assoc]` |
|---|---|
| `⊢ P (a + b + c)` | `⊢ P (a + (b + c))` |

### Worked combinations (W1, W3, W4, on objects that are not the exercise's)

**W1 · two rescalings in a row are one rescaling.** R17, then R5 with R6 in one `simp only` closes the
goal. In associativity this happens to the terms of `a` and `b` (two rescalings: to `max a.1 b.1`, then to
the overall max) and to those of `b` and `c` on the right.

```lean-goal
⊢ l * Real.exp (m₁ - m₂) * Real.exp (m₂ - m₃) = l * Real.exp (m₁ - m₃)
⊢ l * (Real.exp (m₁ - m₂) * Real.exp (m₂ - m₃)) = l * Real.exp (m₁ - m₃)
```

**W3 · a (max, count) warp reduction `mc` is commutative.** `mc a b = (max a.1 b.1, a.2 + b.2)` merges two
lanes' (largest score, number of scores). R1, then R13, then R14 closes the goal:

```lean-goal
⊢ mc a b = mc b a
⊢ (max a.1 b.1, a.2 + b.2) = (max b.1 a.1, b.2 + a.2)
⊢ (max b.1 a.1, a.2 + b.2) = (max b.1 a.1, b.2 + a.2)
```

**W4 · … and associative.** R1, then R15 makes the first components equal, then R18 rewrites inside the
pair and closes the goal:

```lean-goal
⊢ mc (mc a b) c = mc a (mc b c)
⊢ (max (max a.1 b.1) c.1, a.2 + b.2 + c.2) = (max a.1 (max b.1 c.1), a.2 + (b.2 + c.2))
⊢ (max a.1 (max b.1 c.1), a.2 + b.2 + c.2) = (max a.1 (max b.1 c.1), a.2 + (b.2 + c.2))
```

In `comb_comm_assoc` the second components carry exponentials, so between R15 and R18 come R16 + R17
(distribute, regroup) and R5 + R6 (merge, W1), all in one `simp only`.

---

## Traps

- `rw [ha]` before unfolding the goal fails with "did not find an occurrence of the pattern": the goal
  still says `SRep (comb a b) …` and has no `a.2` in it. Unfold the goal first (R1). Unfolding `ha` and `hb`
  is optional: `rw` sees through `SRep` to the equation. It only makes them readable.
- One `rw [← List.sum_map_mul_right]` rescales only the `xs` part (the first product, R4). The `ys` part
  stays as `(…).sum * Real.exp …` and the final `simp only` leaves the goal unsolved. Write it twice.
- `rw [← Real.exp_add]` after R4 fails with "did not find an occurrence of the pattern
  `Real.exp ?x * Real.exp ?y`": both products are inside `fun b => …`. Use `simp only` (R5).
- `ring` does not finish Part 1 after R4, nor associativity after R15. It treats `Real.exp (u - v)` as an
  unknown and cannot merge `exp u * exp v` into `exp (u + v)`. Merge the exponentials first (R5, R6).
- `simp [comb]`, `grind [comb]` and `aesop` do not prove associativity: `simp [comb]` stops with both
  sides unfolded, maxima unmatched. (`grind [comb]` does prove commutativity alone.)
- Without `rw [max_assoc]`, the left side is relative to `max (max a.1 b.1) c.1` and the right side to
  `max a.1 (max b.1 c.1)`. These are equal, but no rewrite of the sums can see it, and the proof fails.
- In Part 2, `exact srep_comb ihl ihr` fails with "Application type mismatch": `ihl` is the
  conjunction `SRep l.reduce l.leaves ∧ ∀ x ∈ l.leaves, x ≤ l.reduce.1`. Use its first half, `ihl.1`.
- `rcases hx with hx | hx` straight on `hx : x ∈ (l.node r).leaves` fails with "Dependent elimination
  failed": `hx` is not yet an `∨`. Apply R9 first, and include `RTree.leaves` in that `simp only`:
  `simp only [List.mem_append] at hx` alone makes no progress, because `(l.node r).leaves` is not yet
  written as `_ ++ _`.
- `le_max_of_le_left` with the right subtree's bound (or the reverse) fails with "Application type
  mismatch": `_left` needs a bound by the **first** argument of the `max`, `l.reduce.1`.
- The state at a leaf is `(x, 1)` because `1 = e^(x − x)`: a single score is its own max. Starting from
  `(x, 0)` (an empty sum) would be wrong.
- All values are reals. With floats, `comb` stays commutative (`fmaxf`, `+` and `*` are), but it is not
  exactly associative after rounding (the topic's float trap shows this for sums), so different tree
  shapes can give different last bits.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold definitions in hypotheses and goal | `simp only [SRep, comb] at ha hb` plus the goal (R1's form) | R1 |
| map / sum over `xs ++ ys` → two parts | `rw [List.map_append, List.sum_append]` | R2, R3 |
| move a factor into a list sum | `rw [← List.sum_map_mul_right]` (once per product, left first) | R4 |
| `exp u * exp v` → `exp (u + v)`, also under `fun` | `simp only [← Real.exp_add]` | R5 |
| `a - b + (b - c)` → `a - c` | `sub_add_sub_cancel` (with R5 in one `simp only`) | R6 |
| move a factor into a list sum, merge under `fun` | `rw [← List.sum_map_mul_right]; simp only [← pow_add]` (or R5 + R6) | W2 |
| induction on a tree | `induction t with \| leaf x => … \| node l r ihl ihr => …` | R7 |
| one-element list, `exp (x - x)`, `∀ y ∈ [x], …` | `simp [names]` | R8 |
| halves of a conjunction hypothesis | `ihl.1`, `ihl.2` | Part 2 |
| `hx : x ∈ xs ++ ys` → `x ∈ xs ∨ x ∈ ys` | `simp only [defs, List.mem_append] at hx` | R9 |
| split `h : A ∨ B` into two goals | `rcases h with h \| h` | R10 |
| `a ≤ max b c` from `a ≤ b` (or `a ≤ c`) | `exact le_max_of_le_left h` (`le_max_of_le_right h`) | R11 |
| split `(∀ a b, …) ∧ ∀ a b c, …` | `refine ⟨fun a b => ?_, fun a b c => ?_⟩` | R12 |
| `max a b → max b a`, `a + b → b + a` | `rw [max_comm, add_comm]` (first match, left to right) | R13, R14 |
| `max (max a b) c → max a (max b c)` | `rw [max_assoc]` | R15 |
| distribute, regroup products | `add_mul`, `mul_assoc` | R16, R17 |
| two rescalings → one | `rw [mul_assoc]; simp only [← Real.exp_add, sub_add_sub_cancel]` | W1 |
| `a + b + c → a + (b + c)` | `rw [add_assoc]` | R18 |
| see the state | infoview | |
