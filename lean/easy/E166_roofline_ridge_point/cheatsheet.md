# E166 · Roofline: the ridge point: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `rw` and `exact`. **New here:** the roofline model
that every performance problem of the memory-hierarchy topic uses, and the three moves that prove facts
about it: unfolding a definition inside a hypothesis (`rw [D] at h`), clearing a positive divisor from an
inequality (`div_le_iff₀`, `le_div_iff₀`), and deciding which side a `min` takes (`min_eq_left`,
`min_eq_right`).

**The model.** A machine has peak compute `P` (flop/s) and memory bandwidth `β` (byte/s). A kernel
does `F` flops and moves `Q` bytes; its arithmetic intensity is `I = F / Q` (flop per byte). Compute and
data transfer overlap perfectly and nothing else costs time, so the kernel runs at
`attainable P β I = min P (β * I)` flop/s: the lower of the **compute roof** `P` and the **memory
roof** `β * I` (bytes per second times flops per byte). The two roofs meet at the **ridge point**
`ridge P β = P / β`. Above it the kernel is compute-bound, below it bandwidth-bound. All quantities are
real numbers (`ℝ`), never floats.

## How to read an entry

Each entry is one tactic or one lemma used with `rw` or `exact`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before
and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` in an entry is "the rest of your goal" (`P : ℝ → Prop`), not the peak `P` of the exercise. The step
  changes only the part inside `P (…)`, wherever it sits in a larger goal.
- `G : Prop` is a goal the entry leaves alone (the entry changes a hypothesis), and `k` is a hypothesis
  that finishes the example once `h` has its new form.
- "closes" means the tactic leaves no goal.
- `{α : Type} [LinearOrder α]` is any type whose elements can all be compared with `≤`; `ℕ`, `ℤ`, `ℚ`
  and `ℝ` qualify. The division lemmas need an ordered field; `ℚ` and `ℝ` qualify.
- The guide's `capped c x = min c (x + 1)` and `perUnit x n = x / n` play the role of `attainable` and
  `ridge`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `ℝ` | the real numbers |
| `attainable P β I` | the throughput (flop/s) of a kernel of intensity `I` on peak `P`, bandwidth `β` |
| `ridge P β` | the ridge-point intensity `P / β` (flop per byte) |
| `min a b` | the smaller of `a` and `b` |
| `a / c` | real division; Lean also accepts `c = 0` (then `a / 0 = 0`), which is why the lemmas ask for `0 < c` |
| `β * I` | the memory roof: bandwidth times intensity |
| `hβ : 0 < β` | the bandwidth is positive |
| `h : ridge P β ≤ I` | the kernel's intensity is at or above the ridge |

---

## Part 1 · `compute_bound`

Statement: if `0 < β` and `ridge P β ≤ I`, then `attainable P β I = P`. At or above the ridge, the memory
roof is at least `P`, so the `min` is the compute roof. The work is in the hypothesis: turn
`ridge P β ≤ I` into `P ≤ β * I`, which is exactly what `min_eq_left` needs.

**R1 · `rw [D]`** changes the **goal**: the defined name, applied to all its arguments, is replaced by its
body. Use it for `rw [attainable]`. Placeholders: `(c x : ℝ)`, with the guide's
`capped c x = min c (x + 1)`.

| Before | After |
|---|---|
| `⊢ P (capped c x)` | `⊢ P (min c (x + 1))` |

**R2 · `rw [D] at h`** changes the **context**: the defined name `D` inside hypothesis `h` is replaced by
its body. The goal is unchanged. Use it for `rw [ridge] at h`. Placeholders: `(x n b : ℝ)`, with the guide's
`perUnit x n = x / n`.

| Before | After |
|---|---|
| `h : perUnit x n ≤ b ⊢ G` | `h : x / n ≤ b ⊢ G` |

**R3 · `rw [div_le_iff₀ hc] at h`** changes the **context**. The lemma is
`div_le_iff₀ : 0 < c → (a / c ≤ b ↔ a ≤ b * c)`: multiply both sides by the positive `c`. Giving `hc`
proves the positivity on the spot. The product comes out as `b * c`, with the divisor last.
Placeholders: `(a b c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `h : a / c ≤ b ⊢ G` | `h : a ≤ b * c ⊢ G` |

**R5 · `rw [mul_comm] at h`** changes the **context**. The lemma is `mul_comm : a * b = b * a`. With no
arguments, `rw` rewrites the first product it finds in `h` (and every copy of that same product).
Here that turns `I * β` into the memory roof's form `β * I`. Placeholders: `(a b d : ℝ)`.

| Before | After |
|---|---|
| `h : d ≤ a * b ⊢ G` | `h : d ≤ b * a ⊢ G` |

**R6 · `exact min_eq_left h`** **closes** the goal. The lemma is `min_eq_left : a ≤ b → min a b = a`.
`h` must say exactly `a ≤ b` for the `a` and `b` of the goal: `P ≤ I * β` does not fit `min P (β * I)`.
Placeholders: `{α : Type} [LinearOrder α] (a b : α)`.

| Before | After |
|---|---|
| `h : a ≤ b ⊢ min a b = a` | closes |

**W1 · a hypothesis about `perUnit`, step by step** (guide W1, for Part 2's shape): R2, R4, R5, then
`exact h`.

| Before | After `rw [perUnit] at h` | After `rw [le_div_iff₀ hn] at h` | After `rw [mul_comm] at h` |
|---|---|---|---|
| `h : x ≤ perUnit y n ⊢ n * x ≤ y` | `h : x ≤ y / n ⊢ n * x ≤ y` | `h : x * n ≤ y ⊢ n * x ≤ y` | `h : n * x ≤ y ⊢ n * x ≤ y` |

---

## Part 2 · `bandwidth_bound`

Statement: if `0 < β` and `I ≤ ridge P β`, then `attainable P β I = β * I`. At or below the ridge, the
memory roof is at most `P`, so the `min` is the memory roof. It mirrors Part 1: the division sits on the
right of `≤` now, so the lemma is `le_div_iff₀`, and the `min` takes its right side.

**R4 · `rw [le_div_iff₀ hc] at h`** changes the **context**. The lemma is
`le_div_iff₀ : 0 < c → (a ≤ b / c ↔ a * c ≤ b)`. Again the divisor comes out last. Placeholders:
`(a b c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `h : a ≤ b / c ⊢ G` | `h : a * c ≤ b ⊢ G` |

**R7 · `exact min_eq_right h`** **closes** the goal. The lemma is `min_eq_right : b ≤ a → min a b = b`.
Placeholders: `{α : Type} [LinearOrder α] (a b : α)`.

| Before | After |
|---|---|
| `h : b ≤ a ⊢ min a b = b` | closes |

**W2 · a capped value below its cap** (guide W2): R1, then R7.

| Before | After `rw [capped]` |
|---|---|
| `h : x + 1 ≤ c ⊢ capped c x = x + 1` | `h : x + 1 ≤ c ⊢ min c (x + 1) = x + 1` |

---

## Traps

- `rw [div_le_iff₀ hβ] at h` before `rw [ridge] at h` fails ("did not find an occurrence of the
  pattern"): `rw` looks for `_ / β` literally and does not see inside `ridge P β`. Unfold first.
- `div_le_iff₀` is for a division on the **left** of `≤` (Part 1), `le_div_iff₀` for one on the
  **right** (Part 2). The wrong one fails with the same "did not find" message.
- Both lemmas put the divisor last (`I * β`), but the model writes the memory roof as `β * I`. Without
  `rw [mul_comm] at h`, `exact min_eq_left h` fails with "type mismatch": `P ≤ I * β` is not
  `P ≤ β * I`. (`exact min_eq_left (by linarith)` also works: `linarith` treats `I * β` and `β * I` as
  the same term.)
- `simp [attainable, ridge] at *` does not finish: it leaves `h : P / β ≤ I ⊢ P ≤ β * I`, still with the
  division. `simp`, `grind`, `linarith` and `nlinarith` all fail on the theorems: clearing the
  division with `hβ` is the step only you can supply.
- `exact min_eq_left h` also works without `rw [attainable]`, since `exact` unfolds definitions; `rw`
  does not, so other steps on the goal need the unfolding.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a definition in the goal | `rw [attainable]` | R1 |
| unfold a definition in a hypothesis | `rw [ridge] at h` | R2 |
| `h : a / c ≤ b` → `h : a ≤ b * c` (needs `hc : 0 < c`) | `rw [div_le_iff₀ hc] at h` | R3 |
| `h : a ≤ b / c` → `h : a * c ≤ b` (needs `hc : 0 < c`) | `rw [le_div_iff₀ hc] at h` | R4 |
| swap a product in `h` | `rw [mul_comm] at h` | R5 |
| several rewrites in `h` in one step | `rw [l₁, l₂, l₃] at h` | R2–R5 |
| `min a b = a` from `h : a ≤ b` | `exact min_eq_left h` | R6 |
| `min a b = b` from `h : b ≤ a` | `exact min_eq_right h` | R7 |
| the roofline vocabulary | `attainable P β I = min P (β * I)`, `ridge P β = P / β` | GOAL |
| see the state | infoview | |
