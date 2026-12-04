# M318 · Roofline: kernel fusion never hurts: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033) and E166 (the roofline model, `ridge`, unfolding with
`rw [D] at h`, clearing one positive divisor with `div_le_iff₀`). **New here:** the roofline **time**
of a kernel, `kTime`, and the moves for `max` (bounding it from above, bounding a value by it,
deciding which side it takes), splitting a division over a sum or difference, comparing two quotients
by cross-multiplying (`div_le_div_iff₀`), and proving a general fact once (`have key : ∀ …`) to use it
on several kernels.

**The model.** A machine has peak compute `P` (flop/s) and memory bandwidth `β` (byte/s). A kernel
that does `F` flops and moves `Q` bytes between slow memory and the chip needs `F / P` seconds of
compute and `Q / β` seconds of transfer. The two overlap perfectly and nothing else costs time, so
the kernel takes `kTime P β F Q = max (F / P) (Q / β)` seconds. Its intensity is `F / Q` flop per
byte, and it is **bandwidth-bound** when that intensity is at most E166's ridge point
`ridge P β = P / β`; then the transfer time is the larger one. **Kernel fusion:** kernel 1 writes an
intermediate of `X` bytes to slow memory and kernel 2 reads it back, so `X` is counted once in `Q₁`
and once in `Q₂`. The fused kernel keeps it on chip: it does `F₁ + F₂` flops and moves
`Q₁ + Q₂ - 2 * X` bytes. (Physically `X ≤ Q₁` and `X ≤ Q₂`; the proofs need only `0 ≤ X`, and
Part 2 asks for `0 < Q₁ + Q₂ - 2 * X`.) All quantities are real numbers (`ℝ`), never floats.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`, `have` or `exact`. It says what changes
(**goal**, **context**, or **goal list**), lists the placeholders with their types, then shows the
proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` in an entry is "the rest of your goal" (`P : ℝ → Prop`), **not** the peak `P` of the exercise.
  The step changes only the part inside `P (…)`, wherever it sits in a larger goal.
- `G : Prop` is a goal the entry leaves alone (the entry changes the context), and `k` is a
  hypothesis that finishes the example once `h` is there. `Q : ℝ → Prop` in R10 is any statement
  about a number, not a byte count.
- "closes" means the tactic leaves no goal.
- `{α : Type} [LinearOrder α]` is any type whose elements can all be compared with `≤`; `ℕ`, `ℤ`, `ℚ`
  and `ℝ` qualify. The division lemmas need a field with an order; `ℚ` and `ℝ` qualify.
- The guide's `capped c x = min c (x + 1)` and `perUnit x n = x / n` (from E166) stand in for the
  exercise's definitions.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `kTime P β F Q` | the time in seconds of a kernel doing `F` flops and moving `Q` bytes |
| `max a b` | the larger of `a` and `b` |
| `F / P`, `Q / β` | compute time and transfer time (seconds) |
| `ridge P β` | the ridge-point intensity `P / β` (flop per byte), as in E166: a kernel of intensity `F / Q` exactly `P / β` has compute time `F / P` equal to transfer time `Q / β` (E166 writes the intensity as `I`) |
| `bandwidthBound P β F Q` | the kernel's intensity `F / Q` is at most `ridge P β` |
| `2 * X / β` | `(2 * X) / β`: `*` and `/` group to the left |
| `a / c` | real division; Lean also accepts `c = 0` (then `a / 0 = 0`), so `add_div` needs no hypothesis but the order lemmas ask for `0 < c` |
| `case h₁`, `case h₂` | the two goals `apply max_le` leaves: the left and the right side of the `max` |
| `∀ (F Q : ℝ), 0 < Q → …` | a fact about every kernel, used by applying it: `key F₁ Q₁ hQ₁ h₁` |
| `hβ.le` | `0 ≤ β`, obtained from `hβ : 0 < β` |

---

## Part 1 · `fusion_never_hurts`

Statement: if `0 < β` and `0 ≤ X`, then the fused time is at most the sum of the two unfused times.
On paper: bound the fused compute time and the fused transfer time separately by the right side.

**R1 · `unfold D`** changes the **goal**: every occurrence of the defined name `D` is replaced by its
body. Use it for `unfold kTime`. `rw [kTime]` is not enough here: it rewrites only the first
`kTime …` it meets (and copies of that exact term), and the goal has three different ones.
Placeholders: `(c x y : ℝ)`, with the guide's `capped c x = min c (x + 1)`.

| Before | After |
|---|---|
| `⊢ P (capped c x + capped c y)` | `⊢ P (min c (x + 1) + min c (y + 1))` |

**R2 · `apply max_le`** changes the **goal list**: one goal `max a b ≤ c` becomes two. The lemma is
`max_le : a ≤ c → b ≤ c → max a b ≤ c`: a `max` is below `c` when both sides are. Placeholders:
`{α : Type} [LinearOrder α] (a b c : α)`.

| Before | After |
|---|---|
| `⊢ max a b ≤ c` | `⊢ a ≤ c`, `⊢ b ≤ c` |

### The compute goal

**R3 · `rw [add_div]`** changes the **goal**. The lemma is `add_div : (a + b) / c = a / c + b / c`;
it holds for every `c`, even `0`. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P ((a + b) / c)` | `⊢ P (a / c + b / c)` |

**R4 · `have h := le_max_left a b`** changes the **context**: it adds `h : a ≤ max a b`. As an
argument, `le_max_left _ _` lets Lean find `a` and `b` from the goal. Placeholders:
`{α : Type} [LinearOrder α] (a b : α)`.

| Before | After |
|---|---|
| `⊢ G` | `h : a ≤ max a b ⊢ G` |

**R5 · `exact add_le_add h₁ h₂`** **closes** the goal. The lemma is
`add_le_add : a ≤ b → c ≤ d → a + c ≤ b + d`: add two inequalities side by side. Placeholders:
`(a b c d : ℝ)`.

| Before | After |
|---|---|
| `h₁ : a ≤ b, h₂ : c ≤ d ⊢ a + c ≤ b + d` | closes |

### The transfer goal

**R6 · `rw [sub_div]`** changes the **goal**. The lemma is `sub_div : (a - b) / c = a / c - b / c`.
Follow it with R3 to split the sum that is left. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P ((a - b) / c)` | `⊢ P (a / c - b / c)` |

**R7 · `have h : 0 ≤ a / c := div_nonneg ha hc.le`** changes the **context**. The lemma is
`div_nonneg : 0 ≤ a → 0 ≤ b → 0 ≤ a / b`. `hc.le` turns `hc : 0 < c` into `0 ≤ c`. For `ha` you can
write `(by linarith)` when `0 ≤ a` follows from the context (`0 ≤ 2 * X` from `hX`). Placeholders:
`(a c : ℝ) (ha : 0 ≤ a) (hc : 0 < c)`.

| Before | After |
|---|---|
| `⊢ G` | `h : 0 ≤ a / c ⊢ G` |

**R8 · `have h := le_max_right a b`** changes the **context**: it adds `h : b ≤ max a b`.
Placeholders: `{α : Type} [LinearOrder α] (a b : α)`.

| Before | After |
|---|---|
| `⊢ G` | `h : b ≤ max a b ⊢ G` |

**R9 · `linarith`** **closes** a goal `≤`, `<` or `=` that follows by adding up hypotheses (times
nonnegative numbers). It treats `a / c`, `max a b` and products as unknowns, and `x * y` and `y * x`
as the same unknown. It does **not** split `(a + b) / c` into `a / c + b / c`, and it does not know
anything about `max` except the facts you put in the context. Placeholders: `(a b c d : ℝ)`.

| Before | After |
|---|---|
| `h₁ : a ≤ max a b, h₂ : c ≤ max c d, h₃ : 0 ≤ d / b ⊢ a + c - d / b ≤ max a b + max c d` | closes |

**W1 · a `max` below a `max`** (guide W1): R1, R2; in the first goal R6 (it becomes
`x / n - y / n ≤ max (x / n) 0`), R7, R4, R9; the second goal is R8 itself
(`exact le_max_right (x / n) 0`). The states between the top-level steps:

```lean-goal
⊢ max (perUnit (x - y) n) 0 ≤ max (perUnit x n) 0
⊢ max ((x - y) / n) 0 ≤ max (x / n) 0
⊢ (x - y) / n ≤ max (x / n) 0
⊢ 0 ≤ max (x / n) 0
```

---

## Part 2 · `fusion_saving`

Statement: if `P`, `β`, `Q₁`, `Q₂` and the fused traffic `Q₁ + Q₂ - 2 * X` are positive and all three
kernels are bandwidth-bound, then the fused time is exactly the unfused time minus `2 * X / β`. Each
`max` takes its right side (the transfer time), and the rest is algebra. The work is the conversion
"intensity ≤ ridge" → "compute time ≤ transfer time", needed for three kernels: prove it once as `key`.

**R10 · `intro x hx`** changes the **goal and the context**: a goal `∀ x, A x → B x` loses its `∀` and
its `→`, and `x` and `hx : A x` join the context. Use it as the first line of `have key : ∀ … := by`.
Placeholders: `(Q : ℝ → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ (x : ℝ), 0 < x → Q x` | `x : ℝ, hx : 0 < x ⊢ Q x` |

**R11 · `rw [D] at h`** changes the **context**: the defined name `D` inside `h` is replaced by its
body; the goal is unchanged. List several names in one go: `rw [bandwidthBound, ridge] at hb`.
Placeholders: `(x n b : ℝ)`, with the guide's `perUnit x n = x / n`.

| Before | After |
|---|---|
| `h : perUnit x n ≤ b ⊢ G` | `h : x / n ≤ b ⊢ G` |

**W2 · one general fact, used three times** (guide W2): `have key : ∀ n : ℝ, 0 < n → 0 ≤ perUnit x n`,
proved inside its `:= by` block by R10, R1 (`unfold perUnit`) and `exact div_nonneg hx hn.le` (R7's
lemma, used to close the goal instead of adding a fact; put the cursor in the block to see those
states); then `have h1 := key a ha` and so on, and R9.

| Before | After `have key … := by …` | After `have h1 := key a ha` (and `h2`, `h3`) |
|---|---|---|
| `⊢ 0 ≤ perUnit x a + perUnit x b + perUnit x c` | `key : ∀ (n : ℝ), 0 < n → 0 ≤ perUnit x n ⊢ 0 ≤ perUnit x a + perUnit x b + perUnit x c` | `h1 : 0 ≤ perUnit x a, h2 : 0 ≤ perUnit x b, h3 : 0 ≤ perUnit x c ⊢ 0 ≤ perUnit x a + perUnit x b + perUnit x c` |

**R12 · `rw [div_le_div_iff₀ hb hd]`** changes the **goal** (or, with `at h`, the hypothesis `h`).
The lemma is `div_le_div_iff₀ : 0 < b → 0 < d → (a / b ≤ c / d ↔ a * d ≤ c * b)`: multiply both sides
by the two positive divisors, so each one ends up on the other side. The first proof is about the
**left** divisor, the second about the **right** one. Placeholders:
`(a b c d : ℝ) (hb : 0 < b) (hd : 0 < d)`.

| Before | After |
|---|---|
| `⊢ a / b ≤ c / d` | `⊢ a * d ≤ c * b` |

**W3 · one quotient comparison into another** (guide W3): R11 and R12 on `h`, R12 on the goal, then
R9, which accepts `y * n` for `n * y`. This is the shape of `key`.

| Before | After `rw [perUnit, perUnit, div_le_div_iff₀ hn hm] at h` | After `rw [div_le_div_iff₀ hy hm]` |
|---|---|---|
| `h : perUnit x n ≤ perUnit y m ⊢ x / y ≤ n / m` | `h : x * m ≤ y * n ⊢ x / y ≤ n / m` | `h : x * m ≤ y * n ⊢ x * m ≤ n * y` |

**R13 · `rw [max_eq_right h]`** changes the **goal**: `max a b` becomes `b`. The lemma is
`max_eq_right : a ≤ b → max a b = b`. `h` can be a term built on the spot, such as
`key _ _ hQ₁ h₁`; the `_`s are found from `h₁`. Placeholders: `{α : Type} [LinearOrder α] (a b : α)`.

| Before | After |
|---|---|
| `hab : a ≤ b ⊢ P (max a b)` | `hab : a ≤ b ⊢ P b` |

**R14 · `ring`** **closes** an identity that holds in every commutative ring. In `ℝ` it reads `a / c`
as `a * c⁻¹`, so it splits a division over a sum or a difference by itself, with no hypothesis on `c`.
It does not use hypotheses. What it cannot do is cancel: `c * c⁻¹ = 1` needs `c ≠ 0`, so `ring` fails
on it (`field_simp` with `hc : c ≠ 0` does it). That is what the `ring` row of `TACTIC_STATES.md` means
by "fails on `⁻¹` of variables"; splitting a division over a sum is not affected. Placeholders:
`(a b c d : ℝ)`.

| Before | After |
|---|---|
| `⊢ (a + b - d) / c = a / c + b / c - d / c` | closes |

**W4 · decide two `max`es, then compute** (guide W4): R13 twice, then R14.

| Before | After `rw [max_eq_right h₁, max_eq_right h₂]` |
|---|---|
| `⊢ max (a / e) (b / e) + max (c / e) (d / e) = (b + d) / e` | `⊢ b / e + d / e = (b + d) / e` |

---

## Traps

- `rw [kTime]` unfolds only the first `kTime …` it finds, here the fused one. Use `unfold kTime`
  (R1) to unfold all three.
- `linarith` cannot see inside a division: with `(Q₁ + Q₂ - 2 * X) / β` in the goal it fails
  ("linarith failed to find a contradiction") even with every `le_max` fact present. Split it with
  `sub_div` and `add_div` (R6, R3) first.
- The same holds at the end of Part 2: `linarith` fails on
  `(Q₁ + Q₂ - 2 * X) / β = Q₁ / β + Q₂ / β - 2 * X / β`; `ring` (R14) proves it.
- `rw [div_le_div_iff₀ …] at hb` before `rw [bandwidthBound, ridge] at hb` fails ("did not find an
  occurrence of the pattern"): `rw` does not look inside a defined name. Unfold first (R11).
- The two positivity proofs of `div_le_div_iff₀` go in the order of the divisors: left one first.
  For `F / Q ≤ P / β` that is `div_le_div_iff₀ hq hβ`; `div_le_div_iff₀ hβ hq` fails with "did not
  find an occurrence of the pattern ?m / β ≤ ?m / Q".
- Bandwidth-bound means the **right** side of `max (F / P) (Q / β)` wins: `max_eq_right`, not
  `max_eq_left`.
- Part 1 has no `0 < P`: `add_div` holds for every divisor, and only the transfer side needs a sign
  (`0 ≤ 2 * X / β`).
- In `have key : ∀ F Q : ℝ, …`, name the hypotheses something other than `hQ` (say `hq`, `hb`):
  `hQ` is already the fused kernel's hypothesis, and reusing the name hides it (`hQ✝`) inside `key`.
- `simp`, `grind`, `linarith`, `nlinarith` and the other automatic tactics do not prove either
  theorem: deciding the `max`es and clearing the divisions are steps only you supply.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold every `kTime` | `unfold kTime` | R1 |
| `max a b ≤ c` → two goals | `apply max_le` | R2 |
| `(a + b) / c` → `a / c + b / c` | `rw [add_div]` | R3 |
| `(a - b) / c` → `a / c - b / c` | `rw [sub_div]` | R6 |
| `a ≤ max a b` / `b ≤ max a b` | `le_max_left a b` / `le_max_right a b` | R4, R8 |
| add two inequalities | `exact add_le_add h₁ h₂` | R5 |
| `0 ≤ a / c` | `div_nonneg ha hc.le` | R7 |
| finish from hypotheses by adding them up | `linarith` | R9 |
| a fact for every kernel | `have key : ∀ F Q : ℝ, 0 < Q → … := by intro F Q hq hb` | R10 |
| unfold names in a hypothesis | `rw [bandwidthBound, ridge] at hb` | R11 |
| `a / b ≤ c / d` ↔ `a * d ≤ c * b` | `rw [div_le_div_iff₀ hb hd]` (`at h` for a hypothesis) | R12 |
| `max a b` → `b` from `a ≤ b` | `rw [max_eq_right h]` | R13 |
| algebra with divisions | `ring` | R14 |
| the vocabulary | `kTime P β F Q = max (F / P) (Q / β)`, `ridge P β = P / β`, `bandwidthBound P β F Q = (F / Q ≤ ridge P β)` | GOAL |
| see the state | infoview | |
