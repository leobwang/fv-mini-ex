# H209 · Roll's estimator: the full autocovariance structure: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). E181 (bid-ask bounce on 32 outcomes) computed the
lag-1 covariance `-s²/4` for one fixed 3-step model by brute force over a finite sample space; this
problem proves the whole autocovariance structure for every lag and every probability space. Topic 06
(M091) used `Var` of a sum of independent variables. **New here:** Mathlib's covariance `cov[X, Y; μ]`
and its bilinearity lemmas, `MemLp X 2 μ` (square-integrable) as the side condition they need,
independence `X ⟂ᵢ[μ] Y` killing a covariance, a `Prop` structure bundling hypotheses, case analysis
on index tests (`split_ifs`, `if_pos`/`if_neg` with `omega`), and `Real.sqrt`.

**Trading notions used:**

| Word | Meaning here |
|---|---|
| bid, ask | the best price to sell at (bid) and to buy at (ask); the ask is higher |
| spread `s` | ask minus bid. The quotes sit at `m t ± s/2` around the efficient price |
| efficient price, mid `m t` | the "true" value; a random walk `m (t+1) = m t + u (t+1)` |
| shock `u t` | the news between two trades; variance `σ²` |
| trade sign `q t` | `+1` if trade `t` was a buy (it printed at the ask), `-1` if a sell (at the bid); variance 1 |
| trade price `p t` | `m t + (s/2) · q t`: what the tape shows |
| price change `dp t` | `p (t+1) - p t = u (t+1) + (s/2)·(q (t+1) - q t)` |
| bid-ask bounce | prints bounce randomly between bid and ask even with no news (the signs `q t` are independent); `q (t+1)` enters `dp t` with `+s/2` and `dp (t+1)` with `-s/2`, which makes them negatively correlated |
| autocovariance at lag `k` | `cov[dp t, dp (t+k)]`: (1) is lag 1, (2) is every lag `≥ 2`, (3) is lag 0 (the variance) |
| lag-1 autocorrelation | `cov[dp t, dp (t+1)] / Var[dp t]`, a number in `[-1, 1]`; (5) says it is in `[-1/2, 0]` |
| Roll's estimator | (4): read the spread off the tape as `s = 2·√(-cov[dp t, dp (t+1)])`, no quotes needed |

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`apply`/`exact`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before
and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. The guide fixes a sample space with a measure once, with
  `variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}`; `X Y Z : Ω → ℝ` are random variables on it. A bracket such as
  `[IsProbabilityMeasure μ]` is a requirement (a *type class*): here, `μ` has total mass 1. Each entry says
  which brackets it needs.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `μ : Measure Ω`, `IsProbabilityMeasure μ` | `μ` assigns probabilities to events of `Ω`, total mass 1 |
| `X : Ω → ℝ` | a real random variable |
| `X + Y`, `X - Y`, `c • X` | functions combined pointwise: `(X + Y) ω = X ω + Y ω`, `(c • X) ω = c * X ω` |
| `cov[X, Y; μ]` | the covariance `E[(X - E X)(Y - E Y)]` under `μ` (`ProbabilityTheory.covariance`) |
| `Var[X; μ]` | the variance `E[(X - E X)²]` under `μ` |
| `MemLp X 2 μ` | `X` is square-integrable: `E[X²] < ∞`. Every bilinearity lemma needs it for its sums |
| `AEMeasurable X μ` | `X` is measurable up to a null set; `covariance_self` needs only this |
| `X ⟂ᵢ[μ] Y` | `X` and `Y` are independent under `μ` |
| `RollModel μ q u σ` | the bundle of hypotheses; `hm.memLp_q i`, `hm.var_u i`, `hm.indep_qq i j h`, … are its parts |
| `√x` | `Real.sqrt x` |
| `if i = j then a else 0` | a number that depends on whether two indices are equal |
| `case pos`, `case neg` | the two goals `split_ifs` makes: condition true, condition false |
| `inst✝ : IsProbabilityMeasure μ` | an unnamed instance argument; you never use it by name |

---

## Part 1 · `memLp_dp` (milestone 1)

Statement: every price change `dp s q u t` is square-integrable. It is a sum, a scalar multiple and a
difference of square-integrable variables, and each operation keeps `MemLp _ 2 μ`.

**R1 · `hw.memLp i`** changes the **context**: a field of a `Prop` structure is a hypothesis. `hm :
RollModel μ q u σ` holds seven facts; `hm.memLp_q i : MemLp (q i) 2 μ`, `hm.indep_qq i j h : q i ⟂ᵢ[μ] q j`
and so on. The guide's placeholder bundle is `Family μ w`. Placeholders: `(w : ℕ → Ω → ℝ) (hw : Family μ w)`.

| Before | After `have h := hw.memLp 3` |
|---|---|
| `hw : Family μ w ⊢ G` | `h : MemLp (w 3) 2 μ ⊢ G` |

**R2 · `apply MemLp.add`** changes the **goal list**. The lemma is
`MemLp X p μ → MemLp Y p μ → MemLp (X + Y) p μ`. Placeholders: `(X Y : Ω → ℝ)`. As a term:
`hX.add hY`.

| Before | After |
|---|---|
| `⊢ MemLp (X + Y) 2 μ` | `⊢ MemLp X 2 μ`, `⊢ MemLp Y 2 μ` |

**R3 · `apply MemLp.sub`** changes the **goal list**, the same way for `X - Y`. As a term: `hX.sub hY`.

| Before | After |
|---|---|
| `⊢ MemLp (X - Y) 2 μ` | `⊢ MemLp X 2 μ`, `⊢ MemLp Y 2 μ` |

**R4 · `apply MemLp.const_smul`** changes the **goal**: `MemLp X p μ → ∀ c, MemLp (c • X) p μ`.
Placeholders: `(X : Ω → ℝ) (c : ℝ)`. As a term: `hX.const_smul c` (or `hX.const_smul _`).

| Before | After |
|---|---|
| `⊢ MemLp (c • X) 2 μ` | `⊢ MemLp X 2 μ` |

**R6 · `rw [mix]`** changes the **goal**: a definition applied to arguments is replaced by its body with the
arguments filled in (Lean uses the definition's equation). Placeholders: `mix c X Y := X + c • Y`. In the
exercise, `rw [dp]` does the same for `dp s q u t`.

| Before | After |
|---|---|
| `⊢ P (mix c X Y)` | `⊢ P (X + c • Y)` |

---

## Part 2 · `cov_dp_left` (milestone 2)

Statement: for any square-integrable `Z`,
`cov[dp i, Z] = cov[u (i+1), Z] + s/2 · (cov[q (i+1), Z] - cov[q i, Z])`. Covariance is linear in its left
argument.

**R7 · `rw [covariance_add_left hX hY hZ]`** changes the **goal**. The lemma is
`MemLp X 2 μ → MemLp Y 2 μ → MemLp Z 2 μ → cov[X + Y, Z; μ] = cov[X, Z; μ] + cov[Y, Z; μ]`; it needs
`[IsFiniteMeasure μ]`, which a probability measure is. `covariance_add_right` is the same for the right
argument. Placeholders: `(X Y Z : Ω → ℝ)` with their `MemLp` facts.

| Before | After |
|---|---|
| `⊢ P cov[X + Y, Z; μ]` | `⊢ P (cov[X, Z; μ] + cov[Y, Z; μ])` |

**R8 · `rw [covariance_smul_left]`** changes the **goal**: `cov[c • X, Y; μ] = c * cov[X, Y; μ]`. No `MemLp`
needed. `covariance_smul_right` is the right-argument version. Placeholders: `(X Y : Ω → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P cov[c • X, Y; μ]` | `⊢ P (c * cov[X, Y; μ])` |

**R9 · `rw [covariance_sub_left hX hY hZ]`** changes the **goal**:
`cov[X - Y, Z; μ] = cov[X, Z; μ] - cov[Y, Z; μ]`, with the same three `MemLp` arguments as R7.

| Before | After |
|---|---|
| `⊢ P cov[X - Y, Z; μ]` | `⊢ P (cov[X, Z; μ] - cov[Y, Z; μ])` |

**W1: expand a defined combination (R6, R7, R8).** With `mix c X Y = X + c • Y`, the second `MemLp` fact
is built inline as `hY.const_smul c` (R4):

```lean-goal
⊢ cov[mix c X Y, Z; μ] = cov[X, Z; μ] + c * cov[Y, Z; μ]
⊢ cov[X + c • Y, Z; μ] = cov[X, Z; μ] + c * cov[Y, Z; μ]
⊢ cov[X, Z; μ] + cov[c • Y, Z; μ] = cov[X, Z; μ] + c * cov[Y, Z; μ]
```

and R8 closes it.

---

## Part 3 · `cov_q_q` (milestone 3)

Statement: `cov[q i, q j] = 1` if `i = j` and `0` otherwise. On the diagonal it is the variance; off it,
the signs are independent.

**R13 · `split_ifs with h`** changes the **goal list and the context**: a goal containing `if c then a else b`
becomes two goals, one with `h : c` and the `if` replaced by `a`, one with `h : ¬c` and `b`. Without
`with h` the hypotheses get inaccessible names. Placeholders: `(i j : ℕ) (a : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (if i = j then a else 0)` | `h : i = j ⊢ P a`, `h : ¬i = j ⊢ P 0` |

**R14 · `subst h`** changes the **context and the goal**: `h : i = j` (a variable on one side) is used up and
that variable is replaced everywhere. Placeholders: `(w : ℕ → ℝ) (i j : ℕ)`.

| Before | After |
|---|---|
| `h : i = j ⊢ P (w i) (w j)` | `⊢ P (w i) (w i)` |

**R5 · `hX.aemeasurable`** changes the **context**: `MemLp X p μ → AEMeasurable X μ`. `covariance_self` asks
for `AEMeasurable`, not `MemLp`. Placeholders: `(X : Ω → ℝ) (hX : MemLp X 2 μ)`.

| Before | After `have hA := hX.aemeasurable` |
|---|---|
| `hX : MemLp X 2 μ ⊢ G` | `hA : AEMeasurable X μ ⊢ G` |

**R11 · `rw [covariance_self hA]`** changes the **goal**: `AEMeasurable X μ → cov[X, X; μ] = Var[X; μ]`.
Right to left, `rw [← covariance_self hA]` turns a variance into a covariance (used in Part 8).
Placeholders: `(X : Ω → ℝ) (hA : AEMeasurable X μ)`.

| Direction | Before | After |
|---|---|---|
| `rw [covariance_self hA]` | `⊢ P cov[X, X; μ]` | `⊢ P Var[X; μ]` |
| `rw [← covariance_self hA]` | `⊢ P Var[X; μ]` | `⊢ P cov[X, X; μ]` |

**R12 · `apply IndepFun.covariance_eq_zero hXY`** changes the **goal list**. The lemma is
`X ⟂ᵢ[μ] Y → MemLp X 2 μ → MemLp Y 2 μ → cov[X, Y; μ] = 0`. As a term:
`hXY.covariance_eq_zero hX hY`. Placeholders: `(X Y : Ω → ℝ) (hXY : X ⟂ᵢ[μ] Y)`.

| Before | After |
|---|---|
| `hXY : X ⟂ᵢ[μ] Y ⊢ cov[X, Y; μ] = 0` | `⊢ MemLp X 2 μ`, `⊢ MemLp Y 2 μ` |

**W3: split on an index, then use the bundle's fields (R13, R14, R5, R11, R1).** For
`(if i = j then cov[w i, w j; μ] else 4) = 4` with `Var[w i] = 4`, `split_ifs with h` gives

```lean-goal
⊢ cov[w i, w j; μ] = 4
⊢ 4 = 4
```

In the first, `subst h` and then `rw [covariance_self (hw.memLp i).aemeasurable, hw.var_eq]`; the second is
`rfl`.

---

## Part 4 · `cov_u_u` (milestone 4)

Statement: `cov[u i, u j] = σ²` if `i = j` and `0` otherwise. The same three steps as Part 3, with the
fields `hm.memLp_u`, `hm.var_u` and `hm.indep_uu`.

---

## Part 5 · `cov_dp` (milestone 5)

Statement: the whole autocovariance function,
`cov[dp i, dp j] = (σ² + s²/2 if i = j) - (s²/4 if i + 1 = j or j + 1 = i)`. Expand both arguments (nine
covariances of single variables), replace each by the table of Parts 3–4 or by `0`, and check the index
cases.

**R10 · `rw [covariance_comm X]`** changes the **goal**: `cov[X, Y; μ] = cov[Y, X; μ]`. With the first
argument given, only a covariance whose left argument is `X` turns around. Milestone 2 expands only the
left argument, so turn a covariance around to expand its right one. Placeholders: `(X Y Z : Ω → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (cov[X, Y; μ] + cov[Y, Z; μ])` | `⊢ P (cov[Y, X; μ] + cov[Y, Z; μ])` |

**R16 · `simp only [h]` with `h : ∀ a b, f a b = 0`** changes the **goal**: every instance of `f _ _` is
rewritten, whatever the arguments. `rw [h]` would rewrite only the instances matching the first one it
finds. Milestones 3 and 4 work the same way: `simp only [cov_q_q hm]` rewrites every `cov[q _, q _; μ]`.
Placeholders: `(f : ℕ → ℕ → ℝ) (h : ∀ a b, f a b = 0)`.

| Before | After |
|---|---|
| `⊢ P (f 1 2 + 2 * f 3 4)` | `⊢ P (0 + 2 * 0)` |

**R17 · `omega`** **closes** any goal whose `ℕ`/`ℤ` hypotheses contradict each other, even when the goal is
about reals (it then proves `False` from the hypotheses). Placeholders: `(i j : ℕ) (a b : ℝ)`.

| Before | After |
|---|---|
| `h1 : i + 1 = j, h2 : j + 1 = i ⊢ a = b` | no goals |

**R18 · `t <;> first | u₁ | u₂`** changes the **goal list**: run `t`, then on every goal it produced try `u₁`,
and `u₂` where `u₁` fails. After `split_ifs`, some branches carry contradictory index tests and a real goal
that may be false (`omega`, R17); the others are ring identities (`ring`).

| Before `split_ifs <;> first \| omega \| ring` | After |
|---|---|
| `⊢ ((if i = j then a else 0) + if i + 1 = j then 0 else 0) = if j = i then a else 0` | no goals |

**W2: independence and `covariance_self` together (R7's right version, R11, R12).** `cov[X, X + Y] = Var[X]`
when `X ⟂ᵢ Y`:

```lean-goal
⊢ cov[X, X + Y; μ] = Var[X; μ]
⊢ cov[X, X; μ] + cov[X, Y; μ] = Var[X; μ]
⊢ Var[X; μ] + cov[X, Y; μ] = Var[X; μ]
⊢ Var[X; μ] + 0 = Var[X; μ]
```

then `rw [add_zero]`.

---

## Part 6 · `roll_lag_one`

Statement (1): `cov[dp t, dp (t+1)] = -s²/4`. Milestone 5 at `i = t`, `j = t + 1`: the diagonal test is
false and the lag-1 test is true.

**R15 · `rw [if_pos h]`, `rw [if_neg h]`** change the **goal**: pick the branch of an `if` once you can prove
the condition (`if_pos`) or its negation (`if_neg`). When the condition is index arithmetic, `h` is
`(by omega)`, and `if_pos rfl` handles `t = t`. `rw` rewrites the first `if` it meets, so give them in the
order the `if`s appear. Placeholders: `(t : ℕ) (a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (if t + 3 = t then a else b)` | `⊢ P b` |
| `⊢ P (if t + 3 = 3 + t then a else b)` | `⊢ P a` |

---

## Part 7 · `roll_lag_far`

Statement (2): for `k ≥ 2`, `cov[dp t, dp (t+k)] = 0`: the bounce lasts one step and the shocks are
independent, so the price changes are uncorrelated beyond lag 1. Milestone 5 and R15 twice, with
`(by omega)` using `hk`.

---

## Part 8 · `roll_variance`

Statement (3): `Var[dp t] = σ² + s²/2`. Turn the variance into `cov[dp t, dp t]` with R11 right to left
(R5 on milestone 1 gives the `AEMeasurable` fact), then milestone 5 at `i = j = t` and R15.

---

## Part 9 · `roll_estimator`

Statement (4): for `s ≥ 0`, `s = 2·√(-cov[dp t, dp (t+1)])`. By (1) the root is `√((s/2)²) = s/2`.

**R19 · `rw [Real.sqrt_sq]`** changes the **goal list**: `0 ≤ a → √(a ^ 2) = a`. The goal is rewritten and a
side goal `0 ≤ a` is added; write `Real.sqrt_sq (by positivity)` to close it on the spot. The argument must
literally be a square `(…) ^ 2`. Placeholders: `(a : ℝ)`.

| Before | After |
|---|---|
| `⊢ P √(a ^ 2)` | `⊢ P a`, `⊢ 0 ≤ a` |

**R20 · `positivity`** **closes** goals `0 ≤ e` and `0 < e` when `e` is built from squares, positive
constants, and variables with a non-negativity hypothesis in context. Placeholders: `(a b : ℝ) (hb : 0 ≤ b)`.

| Before | After |
|---|---|
| `hb : 0 ≤ b ⊢ 0 ≤ a ^ 2 + b / 3` | no goals |

**W4: a root of a perfect square.** Rewrite the radicand into `(…) ^ 2` with a `have … := by ring`, then
R19 with R20:

```lean-goal
⊢ √(9 * a ^ 2) = 3 * a
⊢ √((3 * a) ^ 2) = 3 * a
```

---

## Part 10 · `roll_autocorrelation`

Statement (5): `-1/2 ≤ cov[dp t, dp (t+1)] / Var[dp t] ≤ 0`. After (1) and (3) this is
`-1/2 ≤ (-s²/4) / (σ² + s²/2) ≤ 0`. The denominator is `0` exactly when `σ = s = 0`, and Lean defines
`x / 0 = 0`, which lies in the interval.

**R21 · `rcases h.eq_or_lt with h | h`** changes the **goal list and the context**: from `h : a ≤ b`
(`LE.le.eq_or_lt : a ≤ b → a = b ∨ a < b`), one goal with `a = b` and one with `a < b`. Placeholders:
`(d : ℝ) (hd : 0 ≤ d)`.

| Before | After |
|---|---|
| `hd : 0 ≤ d ⊢ P` | `h : 0 = d ⊢ P`, `h : 0 < d ⊢ P` |

**R22 · `rw [div_zero]`** changes the **goal**: `a / 0 = 0`. In the `0 = d` case, first `rw [← h]` to put the
`0` into the denominator. Placeholders: `(a : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a / 0)` | `⊢ P 0` |

**R23 · `rw [le_div_iff₀ hc]`** changes the **goal**: `0 < c → (a ≤ b / c ↔ a * c ≤ b)`, clearing a positive
denominator. Placeholders: `(a b c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `hc : 0 < c ⊢ a ≤ b / c` | `⊢ a * c ≤ b` |

**R24 · `apply div_nonpos_of_nonpos_of_nonneg`** changes the **goal list**: `a ≤ 0 → 0 ≤ b → a / b ≤ 0`. It
needs only `0 ≤ b`, so it covers the zero denominator too. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ a / b ≤ 0` | `⊢ a ≤ 0`, `⊢ 0 ≤ b` |

**R25 · `nlinarith [sq_nonneg x]`** **closes** a polynomial inequality. The terms in brackets are extra
facts (`sq_nonneg x : 0 ≤ x ^ 2`) that it may multiply and add. Placeholders: `(x y : ℝ)`.

| Before | After |
|---|---|
| `⊢ -(y ^ 2 + x ^ 2) ≤ -y ^ 2` | no goals |

**W5: a ratio whose denominator may be `0`.** `-1 ≤ -x² / (x² + y²)`: after `hD` (R20) and R21, both cases
show the same goal with a different `h`:

| Case | State |
|---|---|
| `0 = …` | `h : 0 = x ^ 2 + y ^ 2 ⊢ -1 ≤ -x ^ 2 / (x ^ 2 + y ^ 2)` |
| `0 < …` | `h : 0 < x ^ 2 + y ^ 2 ⊢ -1 ≤ -x ^ 2 / (x ^ 2 + y ^ 2)` |

The first: `rw [← h, div_zero]; norm_num`. The second: `rw [le_div_iff₀ h]; nlinarith [sq_nonneg y]`.

---

## Traps

- **The proof starts with `by`.** Tactics only run after `by`. Replacing `sorry` with `rw [dp]` directly
  gives an error such as ``Unknown identifier `rw` `` (with `split_ifs`, ``Unknown identifier `split_ifs` ``).
- **A FAIL with no Lean error in sight: run `./check -v lean H209`.** The short report shows the last 25 lines,
  which are the checker's own probes (`#print axioms`, elaborated definitions); Lean's real errors come
  before them. `-v` prints everything.
- **Bilinearity lemmas leave `MemLp` side goals.** A bare `rw [covariance_add_left]` adds three goals
  `MemLp _ 2 μ` after the main one, and neither `simp` nor `fun_prop` proves them. Pass the three facts as
  arguments (R7, R9), built from the fields of `hm` with R2–R4.
- **`covariance_comm` without an argument turns the FIRST covariance in the goal around**, which may not be
  the one you mean. Name its left argument: `rw [covariance_comm (q i)]` (R10).
- **`covariance_self` wants `AEMeasurable`, not `MemLp`.** Feed it `(hm.memLp_q i).aemeasurable` (R5).
- **There is no "variance of a sum" step here.** `Var[dp t]` is `cov[dp t, dp t]` (R11 right to left), and
  then milestone 5 does the work. `variance_add` exists but needs more bookkeeping, and `variance_mul` is
  deprecated.
- **`split_ifs <;> ring` fails** on the branches whose index tests contradict (`j + 1 = i + 1` and `¬i = j`):
  the real goal there can be false. Let `omega` close them first (R17, R18).
- **Keep the Pi form.** `dp` is `u (t+1) + (s / 2) • (q (t+1) - q t)` with functions added and scaled
  pointwise. A `fun ω => …` version of the same variable does not match `covariance_add_left` or
  `covariance_smul_left` syntactically, so `rw` fails on it.
- **The denominator in (5) can be `0`.** `le_div_iff₀` needs `0 < c`; split with R21 first. In the `0` case
  Lean's `x / 0 = 0` makes the bound hold.
- **`Real.sqrt_sq` needs a literal square.** `√(-(-s ^ 2 / 4))` is not of the form `√(a ^ 2)`; prove
  `-(-s ^ 2 / 4) = (s / 2) ^ 2` by `ring` and `rw` with it first (W4).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact from the bundle | `hm.memLp_q i`, `hm.var_u i`, `hm.indep_qq i j h` | R1 |
| `MemLp` of `X + Y`, `X - Y`, `c • X` | `hX.add hY`, `hX.sub hY`, `hX.const_smul c` | R2–R4 |
| `AEMeasurable` from `MemLp` | `hX.aemeasurable` | R5 |
| unfold `dp` | `rw [dp]` | R6 |
| `cov[X + Y, Z]`, `cov[c • X, Y]`, `cov[X - Y, Z]` | `rw [covariance_add_left hX hY hZ, covariance_smul_left, covariance_sub_left hX hY hZ]` | R7–R9 |
| swap the two arguments of one covariance | `rw [covariance_comm X]` | R10 |
| `cov[X, X]` ↔ `Var[X]` | `rw [covariance_self hA]` / `rw [← covariance_self hA]` | R11 |
| independent ⇒ covariance 0 | `hXY.covariance_eq_zero hX hY` | R12 |
| split an `if` | `split_ifs with h` | R13 |
| use up `h : i = j` | `subst h` | R14 |
| pick a branch of an `if` | `rw [if_pos (by omega)]` / `rw [if_neg (by omega)]` / `if_pos rfl` | R15 |
| rewrite every instance of a `∀`-equation | `simp only [h, cov_q_q hm]` | R16 |
| contradictory index hypotheses | `omega` | R17 |
| try two closers on every goal | `split_ifs <;> first \| omega \| ring` | R18 |
| `√(a ^ 2) = a` | `rw [Real.sqrt_sq (by positivity)]` | R19, R20 |
| `0 ≤ e` from squares | `positivity` | R20 |
| denominator `0` or positive | `rcases hD.eq_or_lt with h \| h` | R21 |
| `a / 0` | `rw [div_zero]` | R22 |
| clear a positive denominator | `rw [le_div_iff₀ h]` | R23 |
| `a / b ≤ 0` | `div_nonpos_of_nonpos_of_nonneg ha hb` | R24 |
| polynomial inequality with a square | `nlinarith [sq_nonneg x]` | R25 |
| see the state | infoview | |
