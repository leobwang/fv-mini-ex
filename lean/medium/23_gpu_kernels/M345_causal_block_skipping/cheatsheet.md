# M345 · Causal mask: skip, mask or pass each KV block: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (E001–E033); M338's sums over `Finset.range` (`Finset.sum_congr`, `if_pos`);
the topic's habit (E174, M335) of modelling a kernel as a pure function, here the loop one query row
runs over the KV blocks. **New here:** a KV block `bj` of width `B` as the keys `c + B * bj` (offset
first, block second, as everywhere in this topic); where block `i / B` lies around `i`
(`B * (i / B) ≤ i < B * (i / B + 1)`); bounds with a product of two variables (`B * bj`), which
`omega` handles only as opaque unknowns; cutting a loop over `range nb` into before / at / after a
pivot block; a strict inequality between two sums (`Finset.sum_lt_sum`), to show the diagonal block
needs its mask.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`have`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal. `G : Prop` is any goal, in entries that only change the context.
- Placeholders are written as Lean binders. `[Decidable c]` asks that the proposition `c` can be tested
  by an `if`; every comparison `a ≤ b` on `ℕ` qualifies.
- Bound variables get renamed when a rewrite rebuilds a sum (`∑ c` may come back as `∑ x`). The name
  does not matter: `exact`, `rfl` and `rw` compare terms up to it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `∑ c ∈ Finset.range B, f c` | f 0 + f 1 + … + f (B − 1): the B keys of one block |
| `c + B * bj` | key number `c` of KV block `bj`: `start_n + offs_n` with `start_n = B * bj` |
| `i / B` | the diagonal block, the block that holds key `i` (rounded-down division) |
| `masked B i g bj` | block `bj` with the causal mask: keys `c + B * bj ≤ i` add `g`, the others 0 |
| `unmasked B g bj` | block `bj` with no mask: every key adds `g` |
| `if c + B * bj ≤ i then g (c + B * bj) else 0` | one key of a masked block: `tl.where(mask, qk, -inf)` followed by `exp` |
| `naive nb B i g` | the loop over all `nb` blocks, each masked |
| `kernel B i g` | the FlashAttention-2 loop: blocks `0 … i / B − 1` unmasked, block `i / B` masked |
| `(Finset.range n).sum g` | `∑ x ∈ Finset.range n, g x`, printed without the binder after a rewrite (R16) |
| `fun x => 1` | the function that sends every key to 1: then a sum counts the keys it lets in |
| `i % B` | where key `i` sits in its block: `i = i % B + B * (i / B)` (R24) |
| `a < b` on `ℕ` | the same as `a + 1 ≤ b` (by definition) |
| `h : n ≤ n + r` | what `obtain ⟨r, rfl⟩` leaves of `h : n ≤ m` once `m` is replaced (R13) |
| `case hle`, `case hlt` | the two goals `Finset.sum_lt_sum` leaves: `≤` at every term, `<` at one (R20) |

The kernel being modelled: `_attn_fwd_inner` in Triton's tutorial `06-fused-attention.py`, cut down
to one query row `offs_m = i` of the query block `start_m = i / B`, with `BLOCK_M = BLOCK_N = B`. This
is a paraphrase: the real loop also loads K and V, and updates the running max and the accumulator.

```
# STAGE 1: blocks strictly below the diagonal, no mask
lo, hi = 0, start_m * BLOCK_M
for start_n in range(lo, hi, BLOCK_N):
    qk = tl.dot(q, k)                                                # unmasked
# STAGE 2: the diagonal block only
lo, hi = start_m * BLOCK_M, (start_m + 1) * BLOCK_M
for start_n in range(lo, hi, BLOCK_N):
    mask = offs_m[:, None] >= (start_n + offs_n[None, :])
    qk = qk * qk_scale + tl.where(mask, 0, -1.0e6)                   # masked
# blocks after start_m: never loaded
```

Two simplifications. With `BLOCK_M ≠ BLOCK_N` (the tutorial's defaults are 128 and 64) STAGE 2 runs
over `BLOCK_M / BLOCK_N` KV blocks, and some of them can lie wholly after row `i`; the model has one.
The tutorial adds −10⁶ to a masked score, so its weight `exp2(−10⁶ − m)` is tiny but not 0; the model
makes it exactly 0, as the older FA2 tutorial did with `tl.where(mask, qk, float("-inf"))`.

---

## Part 1 · `pass_below`

Statement: `bj < i / B → masked B i g bj = unmasked B g bj`. Every key of a block below the diagonal
is at most `i`, so the mask keeps them all: the block can run without it. The arithmetic: key
`c + B * bj` (with `c < B`) is below `B * (bj + 1)`, the start of block `bj + 1`, which is at most
`B * (i / B)`, the start of block `i / B`, which is at most `i`.

### Unfolding and comparing sums term by term

**R1 · `rw [d]`** changes the **goal**: a defined name applied to its arguments is replaced by its
body. `rw [d₁, d₂]` unfolds two names. Placeholders: `def sq (x : ℤ) : ℤ := x * x`. The exercise needs
it in Part 3 (`naive`, `kernel`). In Parts 1 and 2 it is not needed: `apply` (R2, R9) looks through
`masked` and `unmasked` to the sums inside.

| Before | After |
|---|---|
| `⊢ P (sq x)` | `⊢ P (x * x)` |

**R2 · `apply Finset.sum_congr rfl`, then `intro x hx`** changes the **goal**, then the **context**.
`Finset.sum_congr : s₁ = s₂ → (∀ x ∈ s₂, f x = g x) → s₁.sum f = s₂.sum g`; `rfl` says both sums run
over the same set. Placeholders: `(s : Finset ℕ) (f g : ℕ → ℝ)`.

| Before | After `apply …` | After `intro x hx` |
|---|---|---|
| `⊢ ∑ x ∈ s, f x = ∑ x ∈ s, g x` | `⊢ ∀ x ∈ s, f x = g x` | `x : ℕ, hx : x ∈ s ⊢ f x = g x` |

**R3 · `rw [Finset.mem_range] at hx`** changes the **context**: `Finset.mem_range : x ∈ range n ↔ x < n`.
Placeholders: `(x n : ℕ)`.

| Before | After |
|---|---|
| `hx : x ∈ Finset.range n ⊢ G` | `hx : x < n ⊢ G` |

### Block bounds

**R4 · `have h1 : k * (a + 1) ≤ k * b := Nat.mul_le_mul_left k h`** changes the **context**. The lemma
is `Nat.mul_le_mul_left (k : ℕ) : n ≤ m → k * n ≤ k * m`. Since `a < b` is by definition `a + 1 ≤ b`,
`h : a < b` scales to `k * (a + 1) ≤ k * b`; write that type after `have h1 :`. Placeholders:
`(k a b : ℕ)`. In the exercise, `k` is the block width `B`: `bj < i / B` says block `bj + 1` starts at
or before block `i / B`, and `i / B < bj` says block `i / B + 1` starts at or before block `bj`.

| Before | After |
|---|---|
| `h : a < b ⊢ G` | `h1 : k * (a + 1) ≤ k * b ⊢ G` |

**R5 · `have h2 : k * (n / k) ≤ n := Nat.mul_div_le n k`** changes the **context**. The lemma is
`Nat.mul_div_le (n k : ℕ) : k * (n / k) ≤ n`: the block that holds `n` starts at or before `n`.
Placeholders: `(n k : ℕ)`.

| Before | After |
|---|---|
| `⊢ G` | `h2 : k * (n / k) ≤ n ⊢ G` |

**R6 · `rw [Nat.mul_add_one] at h`** changes the **context**: `Nat.mul_add_one : n * (m + 1) = n * m + n`.
Placeholders: `(k a b : ℕ)`.

| Before | After |
|---|---|
| `h : k * (a + 1) ≤ k * b ⊢ G` | `h : k * a + k ≤ k * b ⊢ G` |

**R7 · `omega`** **closes** a goal of linear arithmetic over `ℕ`/`ℤ` that follows from the hypotheses.
A product of two variables (`k * a`) or a quotient by a variable (`n / k`) is one unknown number to
it. Two such terms are the same unknown only if they are written the same way: `k * (a + 1)` and
`k * a` are unrelated until R6 distributes the first. Placeholders: `(k a b n c : ℕ)`.

| Closes |
|---|
| `hc : c < k, h1 : k * a + k ≤ k * b, h2 : k * b ≤ n ⊢ c + k * a < n + 1` |

**R8 · `rw [if_pos hc]`, `rw [if_neg hc]`** change the **goal**: `if c then a else b` becomes `a` when
`hc : c`, and `b` when `hc : ¬c`. `rw [if_pos (by omega)]` proves the condition on the spot.
Placeholders: `(c : Prop) [Decidable c] (a b : ℝ)`.

| Before | After `rw [if_pos hc]` (`hc : c`) | After `rw [if_neg hc]` (`hc : ¬c`) |
|---|---|---|
| `⊢ P (if c then a else b)` | `⊢ P a` | `⊢ P b` |

### Worked combinations (W1–W2)

**W1: a window whose `if` always holds, when the bound is given** (R2, R3, then R8 with R7). With
`h : k ≤ n`, every `c < k` is below `n`. The states:

```lean-goal
⊢ (∑ c ∈ Finset.range k, if c < n then f c else 0) = ∑ c ∈ Finset.range k, f c
⊢ ∀ x ∈ Finset.range k, (if x < n then f x else 0) = f x
⊢ (if c < n then f c else 0) = f c
```

After R3 the context holds `hc : c < k`, and `rw [if_pos (by omega)]` closes the goal. In Part 1 the
bound is not given: R4, R5 and R6 build it before the same last step.

**W2: a numeral width needs no help.** With `hc : c < 32` and `h : a < b`, `omega` alone proves
`c + 32 * a < 32 * b`: `32 * a` is linear. With a variable width `k` it cannot; that is why the
exercise goes through R4 and R6.

---

## Part 2 · `skip_above`

Statement: `i / B < bj → masked B i g bj = 0`. Every key of a block above the diagonal is after `i`, so
the mask hides them all and the kernel can skip the block. The arithmetic: `i < B * (i / B + 1)`, the
start of the block after the diagonal one, which is at most `B * bj`, at most the key `c + B * bj`.

**R9 · `apply Finset.sum_eq_zero`, then `intro x hx`** changes the **goal**, then the **context**.
`Finset.sum_eq_zero : (∀ x ∈ s, f x = 0) → ∑ x ∈ s, f x = 0`. Placeholders: `(s : Finset ℕ) (f : ℕ → ℝ)`.

| Before | After `apply …` | After `intro x hx` |
|---|---|---|
| `⊢ ∑ x ∈ s, f x = 0` | `⊢ ∀ x ∈ s, f x = 0` | `x : ℕ, hx : x ∈ s ⊢ f x = 0` |

**R10 · `have h1 : n < k * (n / k + 1) := Nat.lt_mul_div_succ n hk`** changes the **context**. The lemma
is `Nat.lt_mul_div_succ (n : ℕ) : 0 < k → n < k * (n / k + 1)`: the block after the one that holds `n`
starts after `n`. It needs `hk : 0 < k`; in the exercise `(by omega)` gets it from `hc : c < B`.
Placeholders: `(n k : ℕ)`.

| Before | After |
|---|---|
| `hk : 0 < k ⊢ G` | `h1 : n < k * (n / k + 1) ⊢ G` |

Then R4 (with `h : i / B < bj`), and `rw [if_neg (by omega)]` (R8, R7) closes the goal: what is left
is `0 = 0`, which `rw` closes by itself.

---

## Part 3 · `kernel_eq_naive`

Statement: `i < nb * B → kernel B i g = naive nb B i g`. The hypothesis also gives `0 < B`: a context
of `nb * 0 = 0` keys holds no key `i`. Write `nb = i / B + 1 + r`; the naive loop is then the `i / B`
blocks below the diagonal (Part 1: equal to unmasked), the diagonal block (masked in both loops), and
`r` blocks above it (Part 2: zero).

### Cutting the loop at the diagonal block

**R11 · `have hb : 0 < b := Nat.pos_of_mul_pos_left h0`** changes the **context**. The lemma is
`Nat.pos_of_mul_pos_left : 0 < a * b → 0 < b` (`a`, `b` implicit). Get `h0 : 0 < a * b` first with
`have h0 : 0 < a * b := by omega` from `h : n < a * b`: to `omega`, `a * b` is one unknown (R7).
Placeholders: `(a b n : ℕ)`.

| Before | After `have h0 …` | After `have hb …` |
|---|---|---|
| `h : n < a * b ⊢ G` | `h0 : 0 < a * b ⊢ G` | `hb : 0 < b ⊢ G` |

**R12 · `have hq : n / k + 1 ≤ m := (Nat.div_lt_iff_lt_mul hk).2 h`** changes the **context**. The lemma
is `Nat.div_lt_iff_lt_mul : 0 < k → (n / k < m ↔ n < m * k)`, and `.2` uses the `↔` from right to
left (`.1` from left to right). `n / k < m` is `n / k + 1 ≤ m`, the form R13 wants. Placeholders:
`(n m k : ℕ)`.

| Before | After |
|---|---|
| `h : n < m * k ⊢ G` | `hq : n / k + 1 ≤ m ⊢ G` |

**R13 · `obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h`** changes the **context and the goal**. The lemma
is `Nat.exists_eq_add_of_le : n ≤ m → ∃ r, m = n + r`. The pattern `rfl` substitutes the equation:
`m` disappears and `n + r` takes its place everywhere. Placeholders: `(n m : ℕ)`.

| Before | After |
|---|---|
| `h : n ≤ m ⊢ P m` | `r : ℕ, h : n ≤ n + r ⊢ P (n + r)` |

**R14 · `rw [Finset.sum_range_add]`** changes the **goal**: `∑ x ∈ range (n + m), f x` becomes the first
`n` terms plus the last `m`, re-indexed from 0 as `f (n + x)`. `rw` rewrites the first sum whose range
is written `range (_ + _)`. In the exercise that is only `range (i / B + 1 + r)`, read as
`(i / B + 1) + r`; `range (i / B)` has no `+`. Placeholders: `(f : ℕ → ℝ) (n m : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (∑ x ∈ Finset.range (n + m), f x)` | `⊢ P (∑ x ∈ Finset.range n, f x + ∑ x ∈ Finset.range m, f (n + x))` |

**R15 · `rw [Finset.sum_range_succ]`** changes the **goal**: a sum over `range (n + 1)` becomes the first
`n` terms plus the last one, `f n`. After R14 only `range (i / B + 1)` has the form `range (_ + 1)`, so
this splits off the diagonal block. Placeholders: `(f : ℕ → ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (∑ x ∈ Finset.range (n + 1), f x)` | `⊢ P (∑ x ∈ Finset.range n, f x + f n)` |

### Using Parts 1 and 2 inside the sums

Prove `below : ∀ bj ∈ Finset.range (i / B), masked B i g bj = unmasked B g bj` with `intro bj hbj`, R3
and Part 1, and `above : ∀ k ∈ Finset.range r, masked B i g (i / B + 1 + k) = 0` with `intro k _` and
Part 2, whose hypothesis `i / B < i / B + 1 + k` is `by omega` (R7: `i / B` is one unknown).

**R16 · `rw [Finset.sum_congr rfl h]`** changes the **goal**: R2 used as a rewrite. With
`h : ∀ x ∈ s, f x = g x` it replaces the sum over `s` of `f` by the sum of `g`, wherever it sits.
In the exercise only the right side has a sum of `masked` over `range (i / B)`; the left side's sum
is of `unmasked`. The result prints without the binder. Placeholders: `(s : Finset ℕ) (f g : ℕ → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ x ∈ s, f x)` | `⊢ P (s.sum g)` |

**R17 · `rw [Finset.sum_eq_zero h]`** changes the **goal**: with `h : ∀ x ∈ s, f x = 0`, the sum becomes
`0`. Placeholders: `(s : Finset ℕ) (f : ℕ → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ x ∈ s, f x)` | `⊢ P 0` |

**R18 · `rw [add_zero]`** changes the **goal**: `add_zero : a + 0 = a`. Placeholders: `(a : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a + 0)` | `⊢ P a` |

### Worked combinations (W3–W4)

**W3: a sum whose tail is zero** (R14, R17, R18), with `h2 : ∀ x ∈ Finset.range r, f (n + x) = 0`. The
goal after each step; `rw [add_zero]` then closes it, since both sides are the same:

```lean-goal
⊢ ∑ x ∈ Finset.range (n + r), f x = ∑ x ∈ Finset.range n, f x
⊢ ∑ x ∈ Finset.range n, f x + ∑ x ∈ Finset.range r, f (n + x) = ∑ x ∈ Finset.range n, f x
⊢ ∑ x ∈ Finset.range n, f x + 0 = ∑ x ∈ Finset.range n, f x
```

The exercise has one more piece in the middle, the diagonal block: R15 splits it off, and the front
sum needs R16 instead of staying as it is.

**W4: from `n < m` to `m = n + 1 + r`** (R13). `n < m` is by definition `n + 1 ≤ m`; restating it with
`have hq : n + 1 ≤ m := h` makes R13 substitute `n + 1 + r`. Without the restatement R13 still works
on `h`, but the goal shows `n.succ + r`. The exercise starts from `i < nb * B` instead, and needs R11
and R12 to reach `i / B + 1 ≤ nb`.

```lean-goal
⊢ P m
⊢ P (n + 1 + r)
```

---

## Part 4 · `diagonal_needs_mask`

Statement: `i % B + 1 < B → ∃ g, masked B i g (i / B) ≠ unmasked B g (i / B)`. Key `i` is key
`i % B` of the diagonal block, so the block holds a key after `i` exactly when `i % B + 1 < B`. That
key is `i % B + 1 + B * (i / B) = i + 1`. If the diagonal block ran unmasked, it would leak into row
`i`. To show it, pick `g` with `refine ⟨fun _ => 1, ?_⟩` (TACTIC_STATES, "Structure"): then each sum
counts the keys it lets in, and the masked block lets in at least one fewer.

### A strict inequality between two sums

**R19 · `apply ne_of_lt`** changes the **goal**: `ne_of_lt : a < b → a ≠ b`, so `a ≠ b` becomes
`a < b`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ a ≠ b` | `⊢ a < b` |

**R20 · `apply Finset.sum_lt_sum`** changes the **goal list**: `Finset.sum_lt_sum : (∀ i ∈ s, f i ≤ g i)
→ (∃ i ∈ s, f i < g i) → ∑ i ∈ s, f i < ∑ i ∈ s, g i`. Two goals come back, named `hle` and `hlt`;
prove each under a `·`. Placeholders: `(s : Finset ℕ) (f g : ℕ → ℝ)`. On the exercise, the terms come
back with `(fun x => 1) (c + B * (i / B))` not yet applied; R22 handles that.

| Before | After |
|---|---|
| `⊢ ∑ x ∈ s, f x < ∑ x ∈ s, g x` | `⊢ ∀ i ∈ s, f i ≤ g i` and `⊢ ∃ i ∈ s, f i < g i` |

**R21 · `split_ifs with hc`** changes the **goal list**: the goal holding `if c then a else b` becomes
two goals, one with `hc : c` and `a`, one with `hc : ¬c` and `b`. `split_ifs <;> norm_num` runs R22 on
both (TACTIC_STATES: `t <;> u`). Placeholders: `(c : Prop) [Decidable c]`.

| Before | After (first goal) | After (second goal) |
|---|---|---|
| `⊢ P (if c then 1 else 0)` | `hc : c ⊢ P 1` | `hc : ¬c ⊢ P 0` |

**R22 · `norm_num`** **closes** a number fact. It first applies a `fun` to its argument:
`(fun x => 1) a` becomes `1`. In the exercise it closes the two goals R21 leaves in `hle`,
`(fun x => 1) a ≤ (fun x => 1) a` and `0 ≤ (fun x => 1) a` for the key `a = c + B * (i / B)`, and the
last goal of `hlt`. Placeholders: `(a : ℕ)`.

| Closes |
|---|
| `⊢ 0 < (fun x => 1) a` |

**R23 · `refine ⟨x, ?_, ?_⟩`** changes the **goal list**: `∃ y ∈ s, Q y` is `∃ y, y ∈ s ∧ Q y`, so one
anonymous constructor fills the witness and leaves two goals. Placeholders: `(s : Finset ℕ)
(Q : ℕ → Prop) (x : ℕ)`. In the exercise the first goal is `i % B + 1 ∈ Finset.range B`: R3, then
`exact h`.

| Before | After |
|---|---|
| `⊢ ∃ y ∈ s, Q y` | `⊢ x ∈ s` and `⊢ Q x` |

**R24 · `have h1 : n % k + k * (n / k) = n := Nat.mod_add_div n k`** changes the **context**. The lemma
is `Nat.mod_add_div (m k : ℕ) : m % k + k * (m / k) = m`: offset plus width times block, the topic's
encoding. With it `omega` knows `i % B + 1 + B * (i / B) = i + 1`, so the key is hidden and
`rw [if_neg (by omega)]` (R8) takes the `else` branch. Placeholders: `(n k : ℕ)`.

| Before | After |
|---|---|
| `⊢ G` | `h1 : n % k + k * (n / k) = n ⊢ G` |

## Traps

- R4 is a fact for the context, not a rewrite: `have h1 : B * (bj + 1) ≤ B * (i / B) :=
  Nat.mul_le_mul_left B h`. Spell the type out: a bare `have h1 := Nat.mul_le_mul_left B h` states
  it as `B * bj.succ ≤ B * (i / B)`. R6 still rewrites that, but the spelled-out form is the one the
  skeleton and the hints use.
- `omega` fails on `c + B * bj ≤ i` from `h1 : B * (bj + 1) ≤ B * (i / B)`: to `omega`, `B * (bj + 1)`
  and `B * bj` are two unrelated unknowns. Distribute first (R6). A numeral width (`32 * bj`) needs no
  help (W2).
- `Nat.lt_mul_div_succ` needs `0 < B`. Part 2 has no such hypothesis, but `hc : c < B` gives it:
  `Nat.lt_mul_div_succ i (by omega)`.
- Use `Nat.exists_eq_add_of_le` with `i / B + 1 ≤ nb`, so `nb` becomes `i / B + 1 + r`, which R14
  splits at `i / B + 1`. `Nat.exists_eq_add_of_lt` gives `nb = i / B + r + 1` instead, and R14 then
  splits at `i / B + r`, the wrong place.
- Unfold `naive` before R14 and R15, or they have nothing to rewrite. Unfolding `kernel` early does no
  harm: its `range (i / B)` fits neither `range (_ + _)` nor `range (_ + 1)`.
- `rw [if_pos …]` and `rw [if_neg …]` leave `x = x` or `0 = 0`, which `rw` closes itself; a trailing
  `rfl` then fails with "No goals".
- Part 3 has no `0 < B` hypothesis, but `Nat.div_lt_iff_lt_mul` needs one: build it first (R11).
- In Part 4, `rw [if_neg (by omega)]` fails without `h1` from R24: `omega` does not know how `i % B`,
  `i / B` and `i` are related.
- `split_ifs <;> norm_num` needs `intro c hc` first: `hle` starts with `∀`.
- `rw` cannot reach a term under `∑` that mentions the bound variable; that is why Parts 1 and 2 first
  go to one key (R2, R9) instead of rewriting the `if` inside the sum.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a definition | `rw [naive, …, kernel]` | R1 |
| equal sums → one term | `apply Finset.sum_congr rfl; intro c hc` | R2 |
| sum `= 0` → one term | `apply Finset.sum_eq_zero; intro c hc` | R9 |
| `hc : c ∈ range n` → `c < n` | `rw [Finset.mem_range] at hc` | R3 |
| scale `a < b` by `k` | `have : k * (a + 1) ≤ k * b := Nat.mul_le_mul_left k h` | R4 |
| block of `n` starts at or before `n` | `Nat.mul_div_le n k : k * (n / k) ≤ n` | R5 |
| next block starts after `n` | `Nat.lt_mul_div_succ n hk : n < k * (n / k + 1)` | R10 |
| `n` as offset + width * block | `Nat.mod_add_div n k : n % k + k * (n / k) = n` | R24 |
| `k * (a + 1)` → `k * a + k` | `rw [Nat.mul_add_one] at h` | R6 |
| linear bound with product atoms | `omega` | R7 |
| take an `if` branch | `rw [if_pos (by omega)]` / `rw [if_neg (by omega)]` | R8 |
| split on an `if` | `split_ifs with hc` (then `<;> norm_num`) | R21 |
| `0 < b` from `0 < a * b` | `Nat.pos_of_mul_pos_left h0` | R11 |
| `n < m * k` → `n / k + 1 ≤ m` | `(Nat.div_lt_iff_lt_mul hk).2 h` | R12 |
| `m` → `n + r` | `obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h` | R13 |
| split `range (n + m)` / `range (n + 1)` | `rw [Finset.sum_range_add]` / `rw [Finset.sum_range_succ]` | R14, R15 |
| rewrite a sum pointwise / to 0 | `rw [Finset.sum_congr rfl h]` / `rw [Finset.sum_eq_zero h]` | R16, R17 |
| drop `+ 0` | `rw [add_zero]` | R18 |
| `a ≠ b` from `a < b` | `apply ne_of_lt` | R19 |
| `∑ f < ∑ g` | `apply Finset.sum_lt_sum` (goals `hle`, `hlt`) | R20 |
| witness for `∃ g, …` | `refine ⟨fun _ => 1, ?_⟩` (TACTIC_STATES) | |
| witness for `∃ y ∈ s, …` | `refine ⟨x, ?_, ?_⟩` | R23 |
| number fact, `fun` applied | `norm_num` | R22 |
| see the state | infoview | |
