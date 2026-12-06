# H166 · Overbetting: the critical Kelly fraction: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033) and
[M286](../../../medium/18_quantitative_finance/M286_kelly_two_outcome/problem.lean): the betting
model, the frozen `growth` and `kellyFrac`, the bound `log x ≤ x - 1`, `field_simp`, `positivity`,
`linarith` versus `nlinarith`. M286 proves that `f*` is the best stake by an inequality; this
exercise studies the whole curve `f ↦ growth p b f` with calculus.

**New here:** derivatives (`HasDerivAt`, built piece by piece, and `deriv`), "strictly increasing
because the derivative is positive" (`strictMonoOn_of_deriv_pos`), continuity from a derivative,
intervals as sets (`Set.Icc`, `Set.Ico`, `Set.Ioo`, `interior`), the intermediate value theorem,
unique existence `∃!`, and `Real.exp` for picking a witness. Finance notions:

- **Proportional betting, net odds, log growth, edge, Kelly fraction:** as in M286. A stake `f`
  multiplies wealth by `1 + b * f` on a win and by `1 - f` on a loss; `growth p b f` is the
  expected log of that factor; after `n` rounds wealth is about `exp (n * growth p b f)` times the
  start. The Kelly fraction `f* = p - (1 - p) / b` maximises `growth`.
- **Overbetting.** Staking more than `f*`. The growth rate falls as the stake rises past `f*`.
- **Critical fraction `fc`.** The stake above `f*` where the growth rate reaches 0. For stakes in
  `(fc, 1)` the growth rate is negative, so wealth shrinks to 0 in the long run, even though every
  bet has an edge. For a small edge `fc` is about `2 f*`: betting twice Kelly gives back all the
  growth. That is why practitioners bet a fraction of Kelly, never more.
- **Shape of the curve.** `growth p b 0 = 0` (no bet, no change). `growth` rises on `[0, f*]`,
  peaks at `f*`, falls on `[f*, 1)`, and tends to `-∞` as `f → 1` (the loss factor `1 - f` goes to
  0). The derivative is `b (f* - f) / ((1 + b f)(1 - f))`, whose sign is the sign of `f* - f`.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`.
- `G : Prop` is any goal, and a hypothesis `k : … → G` is only there to finish the example: the
  entry is about what enters the context.
- Placeholders are written as Lean binders: `(x y : ℝ)` are any real numbers, `(g : ℝ → ℝ)` any
  real function, `(s D : Set ℝ)` any sets of reals.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `growth p b f` | the expected log growth `p * Real.log (1 + b * f) + (1 - p) * Real.log (1 - f)` |
| `growth p b` | the function `f ↦ growth p b f` (two arguments given, the stake left open) |
| `kellyFrac p b` | the Kelly fraction `f* = p - (1 - p) / b` |
| `Set.Icc a b`, `Set.Ico a b`, `Set.Ioo a b` | the intervals `[a, b]`, `[a, b)`, `(a, b)` |
| `x ∈ Set.Icc a b` | `a ≤ x ∧ x ≤ b`: an `∧` you can split (R18) or build with `⟨h0, h1⟩` |
| `HasDerivAt g g' x` | `g` is differentiable at `x` with derivative `g'` |
| `deriv g x` | the derivative of `g` at `x` as a number (R21 replaces it by a known value) |
| `fun i => g i + e i` | a function written out; the bound name (`i`, `x`, `y`) does not matter |
| `ContinuousOn g s` | `g` is continuous at every point of `s`, looking only inside `s` |
| `ContinuousWithinAt g s x` | `g` is continuous at `x`, looking only inside `s` |
| `ContinuousAt g x` | `g` is continuous at `x` (stronger than `ContinuousWithinAt`) |
| `StrictMonoOn g s` | on `s`, `a < b` implies `g a < g b` |
| `StrictAntiOn g s` | on `s`, `a < b` implies `g b < g a` |
| `interior s` | the points of `s` with a whole open interval around them inside `s` |
| `Convex ℝ s` | `s` contains the segment between any two of its points (every interval does) |
| `∃ x ∈ s, P x` | some `x` in `s` has `P x` |
| `∃! x, P x` | exactly one `x` has `P x`: one exists, and every `y` with `P y` equals it |
| `(fun x => A x ∧ P x) y` | `A y ∧ P y`, not yet simplified (left by R40; `rintro` sees through it) |
| `Real.exp z` | `e^z`; always positive |
| `case hf`, `case hf'` | the continuity goal and the derivative goal after R15 |
| `case refine_1`, `case inl` | goals made by `refine` (one per `?_`) and by `rcases … with h \| h` |

---

## Part 1 · `kelly_mem` (milestone 1)

Statement: with `p < 1`, `0 < b` and the edge `1 - p < p * b`, the Kelly fraction lies in `(0, 1)`:
`0 < kellyFrac p b ∧ kellyFrac p b < 1`. This is M286's first theorem; every later proof needs it.

**R1 · `rw [div_lt_iff₀ hc]`** changes the **goal**: the lemma is `0 < c → (a / c < b ↔ a < b * c)`.
Placeholders: `(a b c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `⊢ a / c < b` | `⊢ a < b * c` |

**R2 · `apply div_pos`** changes the **goal list**: `0 < a / c` becomes the two goals `0 < a` and
`0 < c`. As a term, `div_pos ha hc : 0 < a / c` does it in one go (`div_pos (by linarith) hb`).
Placeholders: `(a c : ℝ)`.

| Before | After |
|---|---|
| `⊢ 0 < a / c` | `⊢ 0 < a`, `⊢ 0 < c` |

**R3 · `unfold d`** changes the **goal**: a defined name is replaced by its body. The guide's
`tilt c x` stands in for `growth p b f` or `kellyFrac p b`. Placeholders: `(c x : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (tilt c x)` | `⊢ P (Real.log (1 + x) + c * Real.log (2 - x))` |

**R4 · `linarith`** **closes** a goal that follows from the hypotheses by adding them up with
nonnegative coefficients (`<`, `≤`, `=` between linear expressions).

**R5 · `obtain ⟨h1, h2⟩ := thm args`** changes the **context**: it applies an earlier theorem of the
file and names both halves of its `∧`. Placeholders: the guide theorem `twin_pos x hx : 0 < x - 1 ∧ 0 < x`.

| Before | After |
|---|---|
| `⊢ G` | `h1 : 0 < x - 1, h2 : 0 < x ⊢ G` |

---

## Part 2 · `growth_hasDerivAt` (milestone 2)

Statement: if both wealth factors are positive at `f` (`0 < 1 + b * f`, `0 < 1 - f`) and `0 < b`,
then `growth p b` has derivative `b * (kellyFrac p b - f) / ((1 + b * f) * (1 - f))` at `f`. The
denominator is positive, so the sign of the derivative is the sign of `f* - f`.

`HasDerivAt g g' x` is built like the function itself: start from `fun x => x` and wrap one
operation at a time (R6–R11). Each step gives a new fact; Lean writes the derivative its own way
(`b * 1`, `-1 / (1 - f)`), and R13 then reduces the goal to an equation between two numbers.

**R6 · `hasDerivAt_id' x`** changes the **context**: the identity function has derivative `1`.
Placeholders: `(x : ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : HasDerivAt (fun x => x) 1 x ⊢ G` |

**R7 · `hd.const_mul c`** changes the **context**: multiplying a function by a constant multiplies
its derivative. Placeholders: `(g : ℝ → ℝ) (g' x c : ℝ) (hd : HasDerivAt g g' x)`.

| Before | After |
|---|---|
| `hd : HasDerivAt g g' x ⊢ G` | `h : HasDerivAt (fun y => c * g y) (c * g') x ⊢ G` |

**R8 · `hd.const_add c`** changes the **context**: adding a constant leaves the derivative alone.

| Before | After |
|---|---|
| `hd : HasDerivAt g g' x ⊢ G` | `h : HasDerivAt (fun x => c + g x) g' x ⊢ G` |

**R9 · `hd.const_sub c`** changes the **context**: `c - g` has derivative `-g'`.

| Before | After |
|---|---|
| `hd : HasDerivAt g g' x ⊢ G` | `h : HasDerivAt (fun x => c - g x) (-g') x ⊢ G` |

**R10 · `hd.log hne`** changes the **context**: the chain rule for the natural log,
`(log ∘ g)' = g' / g`. It needs `hne : g x ≠ 0`, the argument of the log is nonzero at `x`
(get it from a positivity fact with R12: `hA.ne'`).

| Before | After |
|---|---|
| `hd : HasDerivAt g g' x, hne : g x ≠ 0 ⊢ G` | `h : HasDerivAt (fun y => Real.log (g y)) (g' / g x) x ⊢ G` |

**R11 · `hd.fun_add he`** changes the **context**: the derivative of a sum is the sum of the
derivatives. Placeholders: also `(e : ℝ → ℝ) (e' : ℝ) (he : HasDerivAt e e' x)`.

| Before | After |
|---|---|
| `hd : HasDerivAt g g' x, he : HasDerivAt e e' x ⊢ G` | `h : HasDerivAt (fun i => g i + e i) (g' + e') x ⊢ G` |

**R12 · `.ne'`, `.ne`, `.le`** change the **context**: from `hx : 0 < x` they give `x ≠ 0`,
`0 ≠ x` and `0 ≤ x`. They also work inside a term: `hA.ne'`, `hk0.le`, `(Real.exp_pos z).ne'`.

| Before | After |
|---|---|
| `⊢ G` | `h1 : x ≠ 0, h2 : 0 ≠ x, h3 : 0 ≤ x ⊢ G` |

**R13 · `apply h.congr_deriv`** changes the **goal**: with `h : HasDerivAt g u x`, the goal
`HasDerivAt g v x` becomes `u = v`. The function in `h` and in the goal must agree (after R3 they
do: both are `fun … => …` with the same body). Placeholders: `(g : ℝ → ℝ) (u v x : ℝ)`.

| Before | After |
|---|---|
| `h : HasDerivAt g u x ⊢ HasDerivAt g v x` | `⊢ u = v` |

**R14 · `field_simp`** changes the **goal**: it multiplies out every denominator it can prove
nonzero from the context (`hc : 0 < c` here), and usually leaves an identity for `ring`.
Placeholders: `(x c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `hc : 0 < c ⊢ 2 + c * (x - 2 / c) = c * x` | `⊢ 2 + (c * x - 2) = c * x` |

**W1 · the whole chain on `tilt c`** (R6–R11, R3, R13, R14). `hw`, `hl` are the inner factors,
then `h := (hw.log hA.ne').fun_add ((hl.log hB.ne').const_mul c)`. The goal, then after `unfold tilt`,
after `apply h.congr_deriv`, after `field_simp`:

```lean-goal
⊢ HasDerivAt (tilt c) ((2 - x - c * (1 + x)) / ((1 + x) * (2 - x))) x
⊢ HasDerivAt (fun x => Real.log (1 + x) + c * Real.log (2 - x)) ((2 - x - c * (1 + x)) / ((1 + x) * (2 - x))) x
⊢ 1 / (1 + x) + c * (-1 / (2 - x)) = (2 - x - c * (1 + x)) / ((1 + x) * (2 - x))
⊢ 2 - x + -((1 + x) * c) = 2 - x - (1 + x) * c
```

`ring` closes the last one.

---

## Part 3 · `growth_strictMonoOn` (milestone 3)

Statement: `growth p b` is strictly increasing on `[0, f*]`: a larger stake up to Kelly grows faster.

The route is the mean value theorem in Mathlib's packaging (R15): on a convex set, continuity plus a
positive derivative at interior points gives strict monotonicity. Both goals are proved pointwise
from milestone 2.

**R15 · `apply strictMonoOn_of_deriv_pos hD`** changes the **goal list**: `StrictMonoOn g D` becomes
continuity on `D` and a positive derivative on `interior D`. `strictAntiOn_of_deriv_neg` is the
"decreasing" version (Part 4). Placeholders: `(g : ℝ → ℝ) (D : Set ℝ) (hD : Convex ℝ D)`.

| Before | After |
|---|---|
| `hD : Convex ℝ D ⊢ StrictMonoOn g D` | `⊢ ContinuousOn g D`, `⊢ ∀ x ∈ interior D, 0 < deriv g x` |
| `hD : Convex ℝ D ⊢ StrictAntiOn g D` | `⊢ ContinuousOn g D`, `⊢ ∀ x ∈ interior D, deriv g x < 0` |

**R16 · `convex_Icc a b`, `convex_Ico a b`** change the **context**: intervals are convex. Give them
straight to R15: `apply strictMonoOn_of_deriv_pos (convex_Icc 0 (kellyFrac p b))`. Alone, write
the type (`have h1 : Convex ℝ (Set.Icc a b) := convex_Icc a b`), or Lean cannot tell which scalars
are meant.

| Before | After |
|---|---|
| `⊢ G` | `h1 : Convex ℝ (Set.Icc a b), h2 : Convex ℝ (Set.Ico a b) ⊢ G` |

**R17 · `intro x hx`** on `ContinuousOn g s` changes the **goal and the context**: `ContinuousOn` is
by definition `∀ x ∈ s, ContinuousWithinAt g s x`, so `intro` works directly. On the derivative goal
`∀ x ∈ interior D, …` it is the usual `intro`. Placeholders: `(g : ℝ → ℝ) (s : Set ℝ)`.

| Before | After |
|---|---|
| `⊢ ContinuousOn g s` | `x : ℝ, hx : x ∈ s ⊢ ContinuousWithinAt g s x` |

**R18 · `obtain ⟨h0, h1⟩ := hx`** changes the **context**: membership in an interval is an `∧` of
two bounds. The same works for `Set.Ico`, `Set.Ioo` (strict bounds). To build a membership, write
`⟨h0, h1⟩`, for example `⟨le_rfl, hk0.le⟩ : 0 ∈ Set.Icc 0 (kellyFrac p b)`.

| Before | After |
|---|---|
| `hx : x ∈ Set.Icc a b ⊢ G` | `h0 : a ≤ x, h1 : x ≤ b ⊢ G` |

**R19 · `h.continuousAt`, then `.continuousWithinAt`** change the **context**, then **close** the
goal: a function with a derivative at `x` is continuous at `x`, hence within any set. In one line:
`exact (growth_hasDerivAt p b x hb hA hB).continuousAt.continuousWithinAt`.

| Before | After `have hc := h.continuousAt` |
|---|---|
| `h : HasDerivAt g g' x ⊢ ContinuousWithinAt g s x` | `hc : ContinuousAt g x ⊢ ContinuousWithinAt g s x` |

**R20 · `rw [interior_Icc] at hx`** changes the **context**: the interior of `[a, b]` is `(a, b)`.
`interior_Ico` does the same for `[a, b)`. Placeholders: `(a b x : ℝ)`.

| Before | After |
|---|---|
| `hx : x ∈ interior (Set.Icc a b) ⊢ G` | `hx : x ∈ Set.Ioo a b ⊢ G` |

**R21 · `rw [h.deriv]`** changes the **goal**: `HasDerivAt.deriv : HasDerivAt g g' x → deriv g x = g'`
replaces the number `deriv g x` by the value you proved.

| Before | After |
|---|---|
| `h : HasDerivAt g g' x ⊢ P (deriv g x)` | `⊢ P g'` |

**R22 · `mul_pos`** changes the **context** (or closes a goal with `exact`): `0 < a → 0 < c → 0 < a * c`.
`apply mul_pos hb` leaves the second factor as the goal.

| Before | After |
|---|---|
| `⊢ G` | `h : 0 < a * c ⊢ G` |

**R23 · `nlinarith`** **closes** a goal that needs a product of two hypotheses, here `0 < c` times
`0 ≤ y - k` for `hc : 0 < c, hk : 0 < k, hy : k ≤ y ⊢ 0 < 1 + c * y`. `positivity` fails on that
goal: it looks only at the shape of `1 + c * y` and never reads `hy`. In the exercise:
`0 < 1 + b * x` from `0 < b` and a bound such as `kellyFrac p b ≤ x`, and `0 < p` from `0 < b`
and the edge `1 - p < p * b`.

**W2 · strictly increasing from the derivative** (R15–R21, R2). For `fun x => Real.log (1 + x)` on
`[0, 1]`: R15 with R16 gives the two goals; continuity by R17, R18, R19; the sign by R17, R20, R18,
R21 and `div_pos one_pos hA`.

```lean-goal
⊢ StrictMonoOn (fun x => Real.log (1 + x)) (Set.Icc 0 1)
⊢ ContinuousOn (fun x => Real.log (1 + x)) (Set.Icc 0 1)
⊢ ∀ x ∈ interior (Set.Icc 0 1), 0 < deriv (fun x => Real.log (1 + x)) x
```

---

## Part 4 · `growth_strictAntiOn` (milestone 4)

Statement: `growth p b` is strictly decreasing on `[f*, 1)`: past Kelly, a larger stake grows slower.
The interval is open at 1 because `Real.log (1 - f)` is not the loss factor's log at `f = 1`
(Mathlib sets `Real.log 0 = 0`). Same steps as Part 3 with `strictAntiOn_of_deriv_neg` (R15),
`convex_Ico` (R16), `interior_Ico` (R20), and one new sign lemma.

**R24 · `apply div_neg_of_neg_of_pos`, `apply mul_neg_of_pos_of_neg ha`** change the **goal list**:
`a < 0 → 0 < c → a / c < 0` and `0 < a → c < 0 → a * c < 0`. Placeholders: `(a c : ℝ)`.

| Before | After |
|---|---|
| `⊢ a / c < 0` | `⊢ a < 0`, `⊢ 0 < c` |
| `ha : 0 < a ⊢ a * c < 0` | `⊢ c < 0` |

---

## Part 5 · `exists_losing_bet` (milestone 5)

Statement: some stake `f1` with `f* < f1 < 1` has `growth p b f1 < 0`.

Why it holds: `log (1 + b * f1) ≤ b * f1 < b` whatever `f1 < 1` is, while `log (1 - f1)` is as
negative as you like when `1 - f1` is tiny. Put `t = 1 - f1` and ask for `log t ≤ -(b / (1 - p))`:
then `(1 - p) * log t ≤ -b`, which beats the win term. A `t` with a prescribed log comes from
`Real.exp`: `log (exp z) = z`. Multiplying by `1 - f*` keeps `t` below `1 - f*`.

**R25 · `obtain ⟨t, h1, h2⟩ : ∃ t, A t ∧ B t`** changes the **goal list**: first prove the claim,
then continue with `t` and its facts in the context. Write `:= by …` after the claim to prove it in
place (the solution's form), or put the proof as the next `·` block (the guide's form).

| Before | After |
|---|---|
| `⊢ G` | `⊢ ∃ t, 0 < t ∧ t < 1`, `t : ℝ, h1 : 0 < t, h2 : t < 1 ⊢ G` |

**R26 · `refine ⟨w, ⟨?_, ?_⟩, ?_⟩`** on `∃ x ∈ Set.Ioo a b, P x` changes the **goal list**: `w` is
the witness, the inner pair is the interval membership (R18), the last `?_` is `P w`. A claim
`∃ t, A t ∧ B t ∧ C t` takes `refine ⟨w, ?_, ?_, ?_⟩`. A goal you can close on the spot may take a
term instead of `?_`, such as `by linarith`.

| Before | After |
|---|---|
| `⊢ ∃ x ∈ Set.Ioo a b, P x` | `⊢ a < w`, `⊢ w < b`, `⊢ P w` |

**R27 · `positivity`** **closes** `0 < e` or `0 ≤ e` when `e` is built from positive pieces. It knows
that `Real.exp` is positive and uses a hypothesis such as `hu : 0 < 1 - u` for a piece it cannot sign
itself: it closes `⊢ 0 < (1 - u) * Real.exp (-(v / (1 - u)))`.

**R28 · `rw [Real.exp_lt_one_iff]`, then `rw [neg_lt_zero]`** change the **goal**:
`Real.exp z < 1 ↔ z < 0` and `-c < 0 ↔ 0 < c`. Placeholders: `(c : ℝ)`.

| Before | After R28a | After R28b |
|---|---|---|
| `⊢ Real.exp (-c) < 1` | `⊢ -c < 0` | `⊢ 0 < c` |

**R29 · `mul_lt_of_lt_one_right`** changes the **context**: `0 < a → c < 1 → a * c < a`
(multiplying by a factor below 1 makes a positive number smaller).

| Before | After |
|---|---|
| `⊢ G` | `h : a * c < a ⊢ G` |

**R30 · `rw [Real.log_mul hx hy]`, then `rw [Real.log_exp]`** change the **goal**:
`x ≠ 0 → y ≠ 0 → Real.log (x * y) = Real.log x + Real.log y` and `Real.log (Real.exp z) = z`.
Placeholders: `(x z : ℝ) (hx : x ≠ 0)`; `hy` is `(Real.exp_pos z).ne'` (R31).

| Before | After `log_mul` | After `log_exp` |
|---|---|---|
| `⊢ P (Real.log (x * Real.exp z))` | `⊢ P (Real.log x + Real.log (Real.exp z))` | `⊢ P (Real.log x + z)` |

**R31 · `Real.exp_pos z`** changes the **context**: `0 < Real.exp z`; with R12, `Real.exp z ≠ 0`.
Write `(Real.exp_pos _).ne'` to let Lean find `z`.

| Before | After |
|---|---|
| `⊢ G` | `h : Real.exp z ≠ 0 ⊢ G` |

**R32 · `Real.log_nonpos`** changes the **context**: `0 ≤ x → x ≤ 1 → Real.log x ≤ 0`.

| Before | After |
|---|---|
| `⊢ G` | `h : Real.log x ≤ 0 ⊢ G` |

**R33 · `Real.log_le_sub_one_of_pos`** changes the **context**: `0 < x → Real.log x ≤ x - 1` (M286).

| Before | After |
|---|---|
| `⊢ G` | `h : Real.log x ≤ x - 1 ⊢ G` |

**R34 · `rw [sub_sub_cancel]`** changes the **goal**: `a - (a - c) = c`. In the exercise it turns
`Real.log (1 - (1 - t))` into `Real.log t`.

| Before | After |
|---|---|
| `⊢ P (a - (a - c))` | `⊢ P c` |

**R35 · `mul_le_mul_of_nonneg_left`** changes the **context**: `b ≤ c → 0 ≤ a → a * b ≤ a * c`,
a bound times a nonnegative weight.

| Before | After |
|---|---|
| `⊢ G` | `g : a * u ≤ a * v ⊢ G` |

**R36 · `linarith [t₁, t₂]`** **closes** the goal using the extra facts `tᵢ` as well as the context.
`linarith` treats every product of unknowns (`a * v`) and every quotient (`v / a`) as one more
unknown. So it never multiplies two facts (pass the products, R35, R22), and it does not know that
`a * (v / a) = v`: prove that with `field_simp` (R14) and keep it in the context. The guide's
example closes `ha : 0 < a, h : u ≤ v / a, e : a * (v / a) = v ⊢ a * u ≤ v`.

**W3 · a number with a very negative log** (R26, R27, R28, R30). Witness `Real.exp (-5)`; the three
goals after `refine` are closed by `positivity`, by R28 and `norm_num`, and by `rw [Real.log_exp]`.

```lean-goal
⊢ ∃ t, 0 < t ∧ t < 1 ∧ Real.log t ≤ -5
⊢ 0 < Real.exp (-5)
⊢ Real.exp (-5) < 1
⊢ Real.log (Real.exp (-5)) ≤ -5
```

---

## Part 6 · `critical_fraction_exists_unique`

Statement: with an edge, exactly one `fc` with `f* < fc < 1` has `growth p b fc = 0`.

Existence: `growth` is positive at `f*` (it rose from `growth p b 0 = 0`) and negative at the
milestone-5 stake `f1`; it is continuous on `[f*, f1]`, so by the intermediate value theorem it
is 0 somewhere in between. Uniqueness: it is strictly decreasing on `[f*, 1)`, so it is 0 at most
once there.

**R37 · `simp [d]`** at a zero argument changes the **goal**: `c * 0`, `1 - 0`, `Real.log 1` all
simplify, so a log term at stake `0` vanishes. `simp [growth]` proves `growth p b 0 = 0`.

| Before | After |
|---|---|
| `⊢ P (c * Real.log (1 - c * 0))` | `⊢ P 0` |

**R38 · `hg ha hb hab`** for `hg : StrictMonoOn g s` changes the **context**: `StrictMonoOn` is a
function of three arguments, the two memberships (built with R18's `⟨_, _⟩`) and `a < b`; the
result is `g a < g b`. For `StrictAntiOn` the result is `g b < g a`. Placeholders:
`(g : ℝ → ℝ) (a b : ℝ) (hg : StrictMonoOn g (Set.Icc a b)) (hab : a < b)`.

| Before | After `have h := hg ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab` |
|---|---|
| `⊢ G` | `h : g a < g b ⊢ G` |

**R39 · `intermediate_value_Icc'`** changes the **context**: for `a ≤ b` and `g` continuous on
`[a, b]`, every value between `g b` and `g a` is `g c` for some `c ∈ [a, b]`. It needs no
monotonicity: the primed version only lists the end values the other way round,
`Set.Icc (g b) (g a) ⊆ g '' Set.Icc a b`, which suits a function that is high at `a` and low at `b`. The value `0` lies in `Set.Icc (g b) (g a)` when
`g b ≤ 0 ≤ g a`, written `⟨hb, ha⟩`. `obtain` unpacks the point, its two bounds and `g c = 0`.

| Before | After `obtain ⟨c, ⟨hc1, hc2⟩, hgc⟩ := intermediate_value_Icc' hab hc ⟨hb, ha⟩` |
|---|---|
| `⊢ G` | `c : ℝ, hgc : g c = 0, hc1 : a ≤ c, hc2 : c ≤ b ⊢ G` |

**R40 · `refine ⟨w, ⟨?_, hw⟩, ?_⟩`** on `∃! x, A x ∧ P x` changes the **goal list**: `∃! x, Q x`
is "`Q w` for some `w`, and every `y` with `Q y` is `w`". Give the witness and the facts you have;
each `?_` becomes a goal. Placeholders: `(A P : ℝ → Prop) (w : ℝ) (hw : P w)`.

| Before | After |
|---|---|
| `⊢ ∃! x, A x ∧ P x` | `⊢ A w`, `⊢ ∀ (y : ℝ), (fun x => A x ∧ P x) y → y = w` |

**R41 · `apply lt_of_le_of_ne h`** changes the **goal**: with `h : a ≤ b`, the goal `a < b` becomes
`a ≠ b`. Then `intro` gives `a = b`, and the goal is `False` (`a ≠ b` means `a = b → False`).

| Before | After |
|---|---|
| `h : a ≤ b ⊢ a < b` | `⊢ a ≠ b` |

**R42 · `rintro y ⟨⟨h1, h2⟩, hy⟩`** changes the **goal and the context**: `intro` and `obtain` in one
step. It also sees through `(fun x => …) y`. On `∀ f ∈ Set.Ioo 0 fc, …` write `rintro f ⟨hf0, hf1⟩`.

| Before | After |
|---|---|
| `⊢ ∀ (y : ℝ), y ∈ Set.Ioo a b ∧ P y → Q y` | `y : ℝ, hy : P y, h1 : a < y, h2 : y < b ⊢ Q y` |

**R43 · `hg.injOn hx hy heq`** **closes** `x = y`: a strictly monotone function takes each value
at most once (`StrictAntiOn.injOn : StrictAntiOn g s → Set.InjOn g s`). It needs `hx : x ∈ s`,
`hy : y ∈ s` and `heq : g x = g y`; from `hx0 : g x = 0` and `hy0 : g y = 0` that is
`hx0.trans hy0.symm`. The guide closes
`hg : StrictAntiOn g s, hx : x ∈ s, hy : y ∈ s, hx0 : g x = 0, hy0 : g y = 0 ⊢ x = y` with
`exact hg.injOn hx hy (hx0.trans hy0.symm)`.

**W4 · one zero of a decreasing function** (R39–R43). On `[a, b]`, `g` continuous, strictly
decreasing, `0 < g a` and `g b < 0`: R39 gives `c`, R40 states it, R42 and R43 give uniqueness.
The goal, after `refine ⟨c, ⟨⟨hc1, hc2⟩, hgc⟩, ?_⟩`, after the `rintro`:

```lean-goal
⊢ ∃! x, x ∈ Set.Icc a b ∧ g x = 0
⊢ ∀ (y : ℝ), (fun x => x ∈ Set.Icc a b ∧ g x = 0) y → y = c
⊢ y = c
```

---

## Part 7 · `critical_fraction_sign`

Statement: if `f* < fc < 1` and `growth p b fc = 0`, then growth is positive on `(0, fc)` and
negative on `(fc, 1)`. A stake in `(0, fc)` is either at most `f*` (compare with `0`, milestone 3)
or above it (compare with `fc`, milestone 4); a stake in `(fc, 1)` is compared with `fc`.

**R44 · `rcases le_or_gt a b with h | h`** changes the **goal list**: two goals, one with `a ≤ b`
and one with `b < a`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : a ≤ b ⊢ G`, `h : b < a ⊢ G` |

The rest is R5, R18, R37, R38 and R42, then `rw [h0] at h'` or `rw [hzero] at h'` turns
`growth p b 0 < growth p b f` into `0 < growth p b f`.

---

## Traps

- `growth p b` (two arguments) is a function of the stake. `unfold growth` turns it into
  `fun f => …`, which is what R13 needs to match the function of your `HasDerivAt` fact.
- `field_simp` clears only denominators it can prove nonzero from the context: `hb : 0 < b` for the
  `/ b` inside `kellyFrac`, `hq : 0 < 1 - p` for `/ (1 - p)`. Without them it stops early and
  `ring` fails.
- `positivity` proves `0 < 1 + b * x` only from `0 ≤ x`. When you know `kellyFrac p b ≤ x` and
  `0 < kellyFrac p b`, use `nlinarith` (R23).
- The derivative test (R15) asks for the derivative only at interior points, but for continuity on
  the whole set. That is why the decreasing part is `[f*, 1)`: at `1` the log breaks down.
- Run the intermediate value theorem from `f*`, not from `0`: `growth p b 0 = 0`, so `0` is itself a
  zero of `growth`. The spec asks for the zero in `(f*, 1)`.
- Standalone `convex_Icc a b` needs its type written out (R16).
- `linarith` does not know `(1 - p) * (b / (1 - p)) = b`: prove it as a `have` first (R36).
- Mathlib's `Real.log` is defined everywhere (`Real.log 0 = 0`, `Real.log (-x) = Real.log x`), so
  every log lemma asks for a positivity or `≠ 0` hypothesis.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| clear a positive divisor in `a / c < b` | `rw [div_lt_iff₀ hc]` | R1 |
| `0 < a / c`, `0 < a * c` | `div_pos ha hc`, `mul_pos ha hc` | R2, R22 |
| unfold a definition | `unfold growth` | R3 |
| linear finish / with extra facts | `linarith` / `linarith [t₁, t₂]` | R4, R36 |
| both halves of an earlier theorem | `obtain ⟨h1, h2⟩ := thm args` | R5 |
| derivative of `x`, `c * g`, `c + g`, `c - g` | `hasDerivAt_id' x`, `.const_mul c`, `.const_add c`, `.const_sub c` | R6–R9 |
| derivative of `log ∘ g`, of `g + e` | `hd.log hne`, `hd.fun_add he` | R10, R11 |
| `x ≠ 0` / `0 ≤ x` from `0 < x` | `hx.ne'` / `hx.le` | R12 |
| match the derivative's value | `apply h.congr_deriv` | R13 |
| clear denominators | `field_simp`, then `ring` | R14 |
| strictly increasing / decreasing on an interval | `apply strictMonoOn_of_deriv_pos (convex_Icc a b)` / `strictAntiOn_of_deriv_neg (convex_Ico a b)` | R15, R16 |
| prove `ContinuousOn` pointwise | `intro x hx`, then `exact h.continuousAt.continuousWithinAt` | R17, R19 |
| split / build an interval membership | `obtain ⟨h0, h1⟩ := hx` / `⟨h0, h1⟩` | R18 |
| interior of `[a, b]`, `[a, b)` | `rw [interior_Icc] at hx`, `rw [interior_Ico] at hx` | R20 |
| replace `deriv g x` | `rw [h.deriv]` | R21 |
| a product of two hypotheses | `nlinarith` | R23 |
| `a / c < 0`, `a * c < 0` | `apply div_neg_of_neg_of_pos`, `apply mul_neg_of_pos_of_neg ha` | R24 |
| claim a witness and name its facts | `obtain ⟨t, h1, h2⟩ : ∃ t, … := by …` | R25 |
| give a witness | `refine ⟨w, ⟨?_, ?_⟩, ?_⟩` | R26 |
| positivity of products with `exp` | `positivity` | R27 |
| `exp z < 1`, `exp z ≠ 0` | `rw [Real.exp_lt_one_iff, neg_lt_zero]`, `(Real.exp_pos _).ne'` | R28, R31 |
| `a * c < a` for `c < 1` | `mul_lt_of_lt_one_right ha hc` | R29 |
| `log (x * exp z)` | `rw [Real.log_mul hx hy, Real.log_exp]` | R30 |
| `log x ≤ 0`, `log x ≤ x - 1` | `Real.log_nonpos h0 h1`, `Real.log_le_sub_one_of_pos hx` | R32, R33 |
| `a - (a - c)` | `rw [sub_sub_cancel]` | R34 |
| weight a bound | `mul_le_mul_of_nonneg_left h ha` | R35 |
| a value at stake 0 | `simp [growth]` | R37 |
| use `StrictMonoOn` at two points | `hg ⟨_, _⟩ ⟨_, _⟩ hab` | R38 |
| intermediate value theorem | `obtain ⟨c, ⟨hc1, hc2⟩, hgc⟩ := intermediate_value_Icc' hab hc ⟨hb, ha⟩` | R39 |
| prove `∃!` | `refine ⟨w, ⟨?_, hw⟩, ?_⟩` | R40 |
| `a < b` from `a ≤ b` and `a ≠ b` | `apply lt_of_le_of_ne h` | R41 |
| introduce and split | `rintro y ⟨⟨h1, h2⟩, hy⟩` | R42 |
| at most one zero | `hg.injOn hx hy (hx0.trans hy0.symm)` | R43 |
| case on `a ≤ b` | `rcases le_or_gt a b with h \| h` | R44 |
| see the state | infoview | |
