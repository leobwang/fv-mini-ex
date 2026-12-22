# E142 · The geometric queue-length law sums to one: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `have`, `rw` and `exact`. **New here:** Mathlib's
infinite series (`HasSum`), and the queue model of the networks topic:

- An **M/M/1 queue** has one server. Packets arrive at random at rate `lam` (packets per second, on
  average) and are served at rate `mu`. Both the gaps between arrivals and the service times are
  exponentially distributed. (The names are `lam` and `mu` because `λ` is a Lean keyword.)
- The **utilisation** is `ρ = lam / mu`, the fraction of time the server is busy. The queue is stable
  when `ρ < 1`.
- The **stationary law** gives, for each `n : ℕ`, the long-run probability that `n` packets are in the
  system. For M/M/1 it is `(1 - ρ) * ρ ^ n`. This exercise takes that formula as given and proves that
  it is normalised: the probabilities sum to 1.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of the statement" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits. `G : Prop` is a goal that the step leaves alone.
- Placeholders are written as Lean binders: `(f : ℕ → ℝ)` is a sequence of reals, `(s c : ℝ)` are reals.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `HasSum f s` | the series with terms `f 0, f 1, f 2, …` converges to `s`. It is a statement (`Prop`) that includes convergence, not a number |
| `fun n => (1 - ρ) * ρ ^ n` | the sequence whose `n`-th term is `(1 - ρ) * ρ ^ n` |
| `fun i => …` | the same sequence with another bound name; Lean picks `i` in R2 |
| `(1 - ρ)⁻¹` | the inverse `1 / (1 - ρ)`. In Mathlib `0⁻¹ = 0`, so cancelling needs `1 - ρ ≠ 0` |
| `a ≠ 0` | `¬ (a = 0)` |

---

## Part 1 · `geometric_queue_law_hasSum`

Statement: for a real `ρ` with `0 ≤ ρ` and `ρ < 1`, `HasSum (fun n : ℕ => (1 - ρ) * ρ ^ n) 1`.
The plan works **forward**: start from a series Mathlib already knows and change it until it is the goal.

### Getting a series from the library and scaling it

**R1 · `have h := hasSum_geometric_of_lt_one h0 h1`** changes the **context**: it adds the geometric
series $\sum_n r^n = 1/(1-r)$. The lemma is
`hasSum_geometric_of_lt_one : 0 ≤ r → r < 1 → HasSum (fun n => r ^ n) (1 - r)⁻¹`. With `:=` and no
type, `have` takes the type of the term. Placeholders: `(r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1)`.

| Before | After |
|---|---|
| `⊢ G` | `h : HasSum (fun n => r ^ n) (1 - r)⁻¹ ⊢ G` |

**R2 · `have h := hf.mul_left c`** changes the **context**: from a series `hf` it makes the series with
every term, and the sum, multiplied by `c` on the left. The lemma is
`HasSum.mul_left (c) : HasSum f s → HasSum (fun i => c * f i) (c * s)`, and `hf.mul_left c` is short for
`HasSum.mul_left c hf`. Placeholders: `(f : ℕ → ℝ) (s c : ℝ) (hf : HasSum f s)`.

| Before | After |
|---|---|
| `hf : HasSum f s ⊢ G` | `h : HasSum (fun i => c * f i) (c * s) ⊢ G` |

### Cancelling the constant

**R3 · `rw [mul_inv_cancel₀] at h`** changes the **context and the goal list**. The lemma is
`mul_inv_cancel₀ : a ≠ 0 → a * a⁻¹ = 1`. `at h` rewrites in the hypothesis `h` and leaves the goal alone.
The condition `a ≠ 0` is added as a second goal. Write `rw [mul_inv_cancel₀ (by linarith)] at h` to
prove it on the spot (R4). Type the subscript `₀` as `\0`. Placeholders: `(a : ℝ)`; the lemma holds in
any type with division where only `0` has no inverse, such as `ℚ`, `ℝ`, `ℂ`.

| Before | After |
|---|---|
| `h : P (a * a⁻¹) ⊢ G` | `h : P 1 ⊢ G`, `⊢ a ≠ 0` |

**R4 · `linarith`** **closes** a goal that follows from the hypotheses by adding up linear inequalities.
On a goal `a ≠ b` it assumes `a = b` and looks for a contradiction. Placeholders: `(x : ℝ)`.

| Before | After |
|---|---|
| `hx : x < 3 ⊢ 3 - x ≠ 0` | no goals |

**R5 · `exact h`** **closes** the goal when `h` states it. The names of bound variables do not matter, so
`fun i => …` in `h` matches `fun n => …` in the goal. Placeholders: `(f : ℕ → ℝ) (s : ℝ)`.

| Before | After |
|---|---|
| `h : HasSum (fun i => f i) s ⊢ HasSum (fun n => f n) s` | no goals |

**W1 · dividing a series by its own sum** (guide W1). From `hf : HasSum f s` and `hs : 2 < s`, R2 with
`c := s⁻¹` gives the sum `s⁻¹ * s`. The inverse is on the left, so the cancelling lemma is
`inv_mul_cancel₀ : a ≠ 0 → a⁻¹ * a = 1`. The hypothesis `h` after each step, with the same goal throughout:

| Step | State after |
|---|---|
| `have h := hf.mul_left s⁻¹` | `h : HasSum (fun i => s⁻¹ * f i) (s⁻¹ * s) ⊢ HasSum (fun n => s⁻¹ * f n) 1` |
| `rw [inv_mul_cancel₀ (by linarith)] at h` | `h : HasSum (fun i => s⁻¹ * f i) 1 ⊢ HasSum (fun n => s⁻¹ * f n) 1` |
| `exact h` | no goals |

---

## Traps

- `exact h` right after R2 fails with "Type mismatch": the sum is still `(1 - ρ) * (1 - ρ)⁻¹`, and Lean
  does not cancel real numbers by itself. Do R3 first.
- `rw [mul_inv_cancel₀ …]` without `at h` fails ("Did not find an occurrence of the pattern"): the
  product is in `h`, and the goal has only `1`.
- `apply HasSum.mul_left` on the goal fails ("could not unify the conclusion"): the goal's sum is `1`,
  not a product `c * s`. That is why the proof works forward from `h`.
- `mul_left` and `mul_right` are different: `.mul_right (1 - ρ)` gives the terms `ρ ^ i * (1 - ρ)`, with
  the constant on the wrong side for this goal.
- `mul_inv_cancel₀ h1` fails: the lemma wants `1 - ρ ≠ 0`, and `h1` is `ρ < 1`. `linarith` bridges the two
  (R4); `norm_num` and `simp` do not, they stop at `¬1 - ρ = 0`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the series of `r ^ n` | `have h := hasSum_geometric_of_lt_one h0 h1` | R1 |
| multiply a series by `c` | `have h := hf.mul_left c` | R2 |
| both at once | `(hasSum_geometric_of_lt_one h0 h1).mul_left c` | R1, R2 |
| `a * a⁻¹` → `1` inside `h` | `rw [mul_inv_cancel₀ (by linarith)] at h` | R3, R4 |
| `a⁻¹ * a` → `1` inside `h` | `rw [inv_mul_cancel₀ (by linarith)] at h` | W1 |
| `3 - x ≠ 0` from `x < 3` | `linarith` | R4 |
| `h` is the goal | `exact h` | R5 |
| see the state | infoview | |
