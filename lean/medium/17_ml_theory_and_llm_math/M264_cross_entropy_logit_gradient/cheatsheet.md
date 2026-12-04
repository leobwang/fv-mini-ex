# M264 · The cross-entropy gradient is p minus one-hot: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `intro`, `exact`, `have` (E021) and
`refine` with `?_`. `positivity` (R1) comes from E037 and is explained here. E151 introduced `softmax` and
`unfold`; M263 introduced `lse x = log (∑ j, exp (x j))`, `Real.log_div`, `Real.log_exp` and
`Finset.sum_div`. They come back as R2–R5 and R8. M160 (d/dβ log Z, topic 09) introduced
`HasDerivAt f f' x` ("`f` has derivative `f'` at the point `x`") and the rules `.exp`, `.log`,
`HasDerivAt.fun_sum` and `HasDerivAt.congr_deriv` in one variable. They come back as R13–R15 and R17, with
full explanations for a learner who skipped topic 09. **New here:** cross-entropy `ce z y = lse z - z y`;
the one-hot sum `Fintype.sum_ite_eq'`; a derivative along a line in `ℝⁿ⁺¹` (below); the rules
`hasDerivAt_mul_const`, `.const_add` and `.sub`; `HasDerivAt.fun_sum` used as a term with
`(_ : j ∈ univ)` (M160 used it with `apply`); and naming an implicit argument, `(x := 0)` (R11).

Why it matters: a classifier outputs logits `z`, and its loss on the true label `y` is the cross-entropy
`ce z y = log (∑ j, exp (z j)) - z y`. Part 1 shows that this is `-log p_y`, the negative log-probability
of the label under `p = softmax z`. Part 3 shows that its gradient in `z` is `p - e_y`, where `e_y` is the
one-hot vector (`1` at `y`, `0` elsewhere): this is the formula every framework uses in the backward pass of
softmax plus cross-entropy. Part 2 shows that this gradient sums to 0, so adding the same number to every
logit does not change the loss to first order. A derivative in `ℝⁿ⁺¹` is stated along a line: move the
logits as `z + t • v` and differentiate in the single real variable `t` at `t = 0`; the result is the
gradient dotted with `v`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`, `have`, `exact` or `refine`. It says what changes
(**goal**, **context**, or **goal list**), lists the placeholders with their types, then shows the proof
state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal. `G : Prop` is any goal; an entry that only adds a hypothesis shows
  the new hypothesis and leaves `⊢ G` alone (the hypothesis `g` or `t` in the guide only finishes the example).
- "no goals" means the tactic closed the goal.
- Placeholders are written as Lean binders. `{ι : Type} [Fintype ι]` is any finite index type (`Fin 3`,
  `Fin (n + 1)`, `Bool`), which a `∑ j` over all indices needs; `[DecidableEq ι]` lets `if j = i` be
  evaluated (`Fin (n + 1)` has it). `Fin (m + 1)` with `f`, `w` replaces the exercise's `Fin (n + 1)` with
  `z`, `v`, so that `positivity` sees a nonempty index type.
- Guide objects and their roles: `nrm f i = f i / tot f` plays `softmax` and `tot f = ∑ j, f j` plays
  `lse`, for `unfold` (R2) and for `refine` seeing through a definition (R17). `f : ℝ → ℝ`,
  `A j : ℝ → ℝ`, `B` stand for the functions of `t` that the exercise builds: the line
  `fun t => z j + t * v j`, the term `fun t => exp (z j + t * v j)`, the label's line.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin (n + 1) → ℝ` | a real vector with indices `0, …, n`: the logits `z` or a direction `v` |
| `rexp t`, `log t` | `Real.exp t` (`e^t`) and `Real.log t` (natural log); you type `exp`, `log` under `open Real` |
| `∑ j, f j` | the sum of `f j` over every index `j`; after a rewrite Lean may rename the bound variable to `x` or `i` |
| `if j = y then 1 else 0` | the one-hot vector at the label `y`: `1` at `j = y`, `0` elsewhere |
| `HasDerivAt f f' x` | `f : ℝ → ℝ` is differentiable at `x` with derivative `f'` |
| `fun t => ce (fun j => z j + t * v j) y` | the loss along the line `z + t • v` through the logits, as a function of `t` |
| `f - g` (functions) | the function `t ↦ f t - g t`; the rule `.sub` prints its result this way (R16) |
| `z j + 0 * v j` | the line at `t = 0`; Lean does not simplify `0 * v j` on its own (R18) |
| `a / b` | real division; Lean defines `a / 0 = 0` and `log 0 = 0`, so lemmas about `/` and `log` ask for `≠ 0` |

---

## Part 1 · `ce_eq_neg_log_softmax`

Statement: `ce z y = -log (softmax z y)`. After `unfold ce lse softmax` the goal reads
`log S - z y = -log (exp (z y) / S)` with `S = ∑ j, exp (z j)`; the log rules finish it.

**R1 · `positivity`** **closes** `0 < e` (or `e ≠ 0`) when `e` is built from positive pieces. It knows
`exp t > 0` and that a sum of positive terms over a nonempty index type such as `Fin (m + 1)` is positive.
It does not unfold definitions. Placeholders: `{m : ℕ} (f : Fin (m + 1) → ℝ)`.

| Before | After |
|---|---|
| `⊢ 0 < ∑ j, rexp (f j)` | no goals |

**R2 · `unfold nrm tot`** changes the **goal**: every listed name is replaced by its body, in one step.
In the exercise, `unfold ce lse softmax` exposes all three. Placeholders:
`{ι : Type} [Fintype ι] (f : ι → ℝ) (i : ι)`.

| Before | After |
|---|---|
| `⊢ P (nrm f i)` | `⊢ P (f i / ∑ j, f j)` |

**R3 · `have h := (Real.exp_pos a).ne'`** changes the **context**. `Real.exp_pos a : 0 < rexp a`, and
`.ne'` turns `0 < b` into `b ≠ 0`. Write `hS.ne'` for a fact `hS : 0 < S`. Both can go straight into a
lemma argument. Placeholders: `(a : ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : rexp a ≠ 0 ⊢ G` |

**R4 · `rw [Real.log_div hx hy]`** changes the **goal**. The lemma is
`x ≠ 0 → y ≠ 0 → log (x / y) = log x - log y`. Placeholders: `(x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0)`.

| Before | After |
|---|---|
| `⊢ P (log (x / y))` | `⊢ P (log x - log y)` |

**R5 · `rw [Real.log_exp]`** changes the **goal**: `log (exp a) = a`. Placeholders: `(a : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (log (rexp a))` | `⊢ P a` |

What remains is `log S - z y = -(z y - log S)`, which `ring` closes (TACTIC_STATES).

**W1: minus the log of a ratio** (R4 with R3's `(Real.exp_pos 2).ne'` and `hS.ne'`, then R5, then `ring`):

```lean-goal
⊢ -log (rexp 2 / S) = log S - 2
⊢ -(log (rexp 2) - log S) = log S - 2
⊢ -(2 - log S) = log S - 2
```

---

## Part 2 · `grad_sum_eq_zero`

Statement: `∑ j, (softmax z j - if j = y then 1 else 0) = 0`. The probabilities sum to `1` and the one-hot
vector sums to `1`. Split the sum first, then evaluate each half.

**R6 · `rw [Finset.sum_sub_distrib]`** changes the **goal**. The lemma is
`∑ x ∈ s, (f x - g x) = ∑ x ∈ s, f x - ∑ x ∈ s, g x`. Placeholders: `{ι : Type} [Fintype ι] (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, (f i - g i))` | `⊢ P (∑ x, f x - ∑ x, g x)` |

**R7 · `rw [Fintype.sum_ite_eq']`** changes the **goal**. The lemma is
`Fintype.sum_ite_eq' i f : ∑ j, (if j = i then f j else 0) = f i`: only the `i`-th term survives. `f j`
may be a constant, so `∑ j, if j = y then 1 else 0` becomes `1`. Placeholders:
`{ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) (i : ι)`.

| Before | After |
|---|---|
| `⊢ P (∑ j, if j = i then f j else 0)` | `⊢ P (f i)` |

**R8 · `rw [← Finset.sum_div]`** changes the **goal**. The lemma is
`Finset.sum_div : (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a`, and `←` uses it right to left: a common
denominator moves out of the sum. Placeholders: `{ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i / c)` | `⊢ P ((∑ i, f i) / c)` |

**R9 · `rw [div_self h]`** changes the **goal**. The lemma is `a ≠ 0 → a / a = 1`. Placeholders:
`(a : ℝ) (h : a ≠ 0)`.

| Before | After |
|---|---|
| `⊢ P (a / a)` | `⊢ P 1` |

**R10 · `rw [sub_self]`** changes the **goal**: `a - a = 0`. After rewriting, `rw` tries `rfl`, so a goal
that becomes `0 = 0` is closed. Placeholders: `(a : ℝ)`.

| Before | After |
|---|---|
| `⊢ a - a = 0` | no goals |

**W2: weights minus a one-hot vector** (R6, then R7, which closes the goal):

```lean-goal
⊢ ∑ j, (q j - if j = i then 1 else 0) = ∑ j, q j - 1
⊢ (∑ x, q x - ∑ x, if x = i then 1 else 0) = ∑ j, q j - 1
```

---

## Part 3 · `ce_hasDerivAt`

Statement: along every direction `v`, the loss `t ↦ ce (fun j => z j + t * v j) y` has derivative
`∑ j, (softmax z j - if j = y then 1 else 0) * v j` at `t = 0`. Unfolded, the function is
`t ↦ log (∑ j, exp (z j + t * v j)) - (z y + t * v y)`. Build its derivative from the inside out with the
rules below, each giving a `HasDerivAt` fact. Lean's form of the result is
`(∑ j, exp (z j + 0 * v j) * v j) / ∑ j, exp (z j + 0 * v j) - v y`; R17 then lets you prove that this
equals the stated gradient.

### The rules

**R11 · `exact hasDerivAt_mul_const c`** **closes** the goal. The lemma is
`hasDerivAt_mul_const c : HasDerivAt (fun x => x * c) c x` at any point `x`: the slope of `t ↦ t * c` is
`c`. The point `x` is an implicit argument: Lean fills it in from the goal. Inside a `have` no goal fixes
it, so name it: `hasDerivAt_mul_const (x := 0) c` is the fact at the point `0` (W4, Traps).
Placeholders: `(c x : ℝ)`.

| Before | After |
|---|---|
| `⊢ HasDerivAt (fun t => t * c) c x` | no goals |

**R12 · `exact h.const_add a`** **closes** the goal. The lemma is
`HasDerivAt.const_add a : HasDerivAt f f' x → HasDerivAt (fun x => a + f x) f' x`: adding a constant keeps
the slope. With R11 inside it, `(hasDerivAt_mul_const (v j)).const_add (z j)` proves the line fact for
coordinate `j`. Placeholders: `(f : ℝ → ℝ) (f' x a : ℝ) (h : HasDerivAt f f' x)`.

| Before | After |
|---|---|
| `h : HasDerivAt f f' x ⊢ HasDerivAt (fun t => a + f t) f' x` | no goals |

**R13 · `have h2 := h.exp`** changes the **context**: the chain rule for `exp`,
`HasDerivAt.exp : HasDerivAt f f' x → HasDerivAt (fun x => rexp (f x)) (rexp (f x) * f') x`. Placeholders:
`(f : ℝ → ℝ) (f' x : ℝ) (h : HasDerivAt f f' x)`.

| Before | After |
|---|---|
| `h : HasDerivAt f f' x ⊢ G` | `h2 : HasDerivAt (fun x => rexp (f x)) (rexp (f x) * f') x ⊢ G` |

**R14 · `have h := HasDerivAt.fun_sum (fun j (_ : j ∈ univ) => hA j)`** changes the **context**: the sum
rule, `(∀ i ∈ u, HasDerivAt (A i) (A' i) x) → HasDerivAt (fun y => ∑ i ∈ u, A i y) (∑ i ∈ u, A' i) x`.
The binder `(_ : j ∈ univ)` tells Lean the finset `u` (Traps). In the exercise `hA j` is `(hline j).exp`.
Placeholders: `{ι : Type} [Fintype ι] (A : ι → ℝ → ℝ) (A' : ι → ℝ) (x : ℝ)`,
`(hA : ∀ j, HasDerivAt (A j) (A' j) x)`.

| Before | After |
|---|---|
| `hA : ∀ (j : ι), HasDerivAt (A j) (A' j) x ⊢ G` | `h : HasDerivAt (fun y => ∑ i, A i y) (∑ i, A' i) x ⊢ G` |

**R15 · `have h2 := h.log hx`** changes the **context**: the chain rule for `log`,
`HasDerivAt.log : HasDerivAt f f' x → f x ≠ 0 → HasDerivAt (fun y => log (f y)) (f' / f x) x`. For a sum
of exponentials write `(by positivity)` for `hx` (R1). Placeholders:
`(f : ℝ → ℝ) (f' x : ℝ) (h : HasDerivAt f f' x) (hx : f x ≠ 0)`.

| Before | After |
|---|---|
| `h : HasDerivAt f f' x, hx : f x ≠ 0 ⊢ G` | `h2 : HasDerivAt (fun y => log (f y)) (f' / f x) x ⊢ G` |

**R16 · `have h := hf.sub hg`** changes the **context**: the difference rule,
`HasDerivAt f f' x → HasDerivAt g g' x → HasDerivAt (f - g) (f' - g') x`. The function prints as `f - g`,
the pointwise difference. Placeholders: `(f g : ℝ → ℝ) (f' g' x : ℝ)`.

| Before | After |
|---|---|
| `hf : HasDerivAt f f' x, hg : HasDerivAt g g' x ⊢ G` | `h : HasDerivAt (f - g) (f' - g') x ⊢ G` |

**W3: the slope of `t ↦ exp (2 + t * 3)` at 0** (`hl` by R11 → R12, then R13, R17, R18; R18 closes the goal).
After R13 the context has `h : HasDerivAt (fun x => rexp (2 + x * 3)) (rexp (2 + 0 * 3) * 3) 0`; R17 leaves
the second goal:

```lean-goal
⊢ HasDerivAt (fun t => rexp (2 + t * 3)) (rexp 2 * 3) 0
⊢ rexp (2 + 0 * 3) * 3 = rexp 2 * 3
```

**W4: the log of a sum of exponentials** (R11 at the point `0`, written `(x := 0)`, R13, R14, then R15 with
`(by positivity)`, which closes the goal). R14 adds `hsum : HasDerivAt (fun y => ∑ i, rexp (y * w i)) (∑ i, rexp (0 * w i) * w i) 0`
for the goal

```lean-goal
⊢ HasDerivAt (fun t => log (∑ j, rexp (t * w j))) ((∑ j, rexp (0 * w j) * w j) / ∑ j, rexp (0 * w j)) 0
```

### Matching the stated derivative

**R17 · `refine h.congr_deriv ?_`** changes the **goal**. The lemma is
`HasDerivAt.congr_deriv : HasDerivAt f f' x → f' = g' → HasDerivAt f g' x`: keep `h`'s function and
prove only that its derivative equals the goal's. `refine` accepts `h` when its function equals the
goal's after unfolding definitions: below the goal has `tot` and a `fun t => … - B t`, and `h` has the
body of `tot` and `… - B`. In the exercise, `h`'s function is the goal's with `ce` and `lse` unfolded, so
no `unfold` is needed first. Placeholders: `{ι : Type} [Fintype ι] (A : ι → ℝ → ℝ) (B : ℝ → ℝ) (D E x : ℝ)`.

| Before | After |
|---|---|
| `h : HasDerivAt ((fun t => ∑ j, A j t) - B) D x ⊢ HasDerivAt (fun t => (tot fun j => A j t) - B t) E x` | `h : HasDerivAt ((fun t => ∑ j, A j t) - B) D x ⊢ D = E` |

**R18 · `simp only [zero_mul, add_zero]`** changes the **goal**: `zero_mul b : 0 * b = 0` and
`add_zero a : a + 0 = a`, applied everywhere, under `∑` too. Placeholders: `{ι : Type} [Fintype ι] (f w : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ j, rexp (f j + 0 * w j))` | `⊢ P (∑ x, rexp (f x))` |

**R19 · `simp only [sub_mul, ite_mul, one_mul, zero_mul, div_mul_eq_mul_div]`** changes the **goal**: it
multiplies a factor `* c` into a difference and into an `if`. The lemmas are
`sub_mul : (a - b) * c = a * c - b * c`, `ite_mul : (if p then a else b) * c = if p then a * c else b * c`,
`one_mul : 1 * a = a`, `zero_mul : 0 * a = 0` and `div_mul_eq_mul_div : a / b * c = a * c / b`.
Placeholders: `{ι : Type} [Fintype ι] [DecidableEq ι] (a w : ι → ℝ) (b : ℝ) (i : ι)`.

| Before | After |
|---|---|
| `⊢ P (∑ j, (a j / b - if j = i then 1 else 0) * w j)` | `⊢ P (∑ x, (a x * w x / b - if x = i then w x else 0))` |

After R19 the stated gradient is a sum of differences; R6, R7 and R8 bring it to
`(∑ x, rexp (z x) * v x) / ∑ x, rexp (z x) - v y`, the same as `h`'s derivative, and the last `rw` closes the
goal by `rfl`.

**W5: weights over a free denominator `Q`, minus one-hot, against `w`** (R19, R6, R7, then R8, which closes
the goal):

```lean-goal
⊢ ∑ j, (q j / Q - if j = i then 1 else 0) * w j = (∑ j, q j * w j) / Q - w i
⊢ ∑ x, (q x * w x / Q - if x = i then w x else 0) = (∑ j, q j * w j) / Q - w i
⊢ (∑ x, q x * w x / Q - ∑ x, if x = i then w x else 0) = (∑ j, q j * w j) / Q - w i
```

---

## Traps

- `HasDerivAt.fun_sum (fun j _ => …)` fails with "don't know how to synthesize implicit argument `u`":
  nothing says which finset to sum over. Write `(fun j (_ : j ∈ univ) => …)` (R14).
- `HasDerivAt.fun_sum (fun j (_ : j ∈ univ) => (hasDerivAt_mul_const (w j)).exp)` inside a `have`, without
  `(x := 0)`, fails with "don't know how to synthesize implicit argument `x`": nothing fixes the point
  (R11). The exercise's `hline` avoids this because its stated type ends in `0`.
- `convert h using 1` instead of R17 leaves goals about instances, such as
  `instAddCommGroup = normedAddCommGroup.toAddCommGroup`, next to an equation between the two functions
  and the one between the derivatives. Use
  `refine h.congr_deriv ?_`, which keeps `h`'s function and asks only for the derivative.
- `.log` needs `f x ≠ 0` because Lean's `log 0 = 0`. Here `f x` is the sum at `t = 0`; `(by positivity)` proves
  it (R1, R15). Likewise `Real.log_div` and `div_self` need `≠ 0` facts: use `.ne'` (R3).
- The rules evaluate at the point: `(hline j).exp` gives the derivative `rexp (z j + 0 * v j) * v j`, and
  nothing simplifies `0 * v j` until you do (R18).
- `Finset.sum_ite_eq'` (the `Finset` version) leaves `if y ∈ univ then v y else 0`; `Fintype.sum_ite_eq'`
  (R7) gives `v y` directly.
- R19 needs all of its lemmas. Without `ite_mul` (move `* v j` into the `if`) or `zero_mul` (turn
  `else 0 * v j` into `else 0`), R7 fails: "Did not find an occurrence of the pattern
  `∑ j, if j = ?i then ?f j else 0`". Without `one_mul`, R7 leaves `1 * v y` and the last `rw` no longer
  closes the goal.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `0 < ∑ j, exp (…)` or `… ≠ 0` | `positivity` | R1 |
| expose several definitions | `unfold ce lse softmax` | R2 |
| `exp a ≠ 0`, `S ≠ 0` from `hS : 0 < S` | `(Real.exp_pos a).ne'`, `hS.ne'` | R3 |
| `log (x / y)` → `log x - log y` | `rw [Real.log_div hx hy]` | R4 |
| `log (exp a)` → `a` | `rw [Real.log_exp]` | R5 |
| arithmetic identity | `ring` | TACTIC_STATES |
| `∑ (f - g)` → `∑ f - ∑ g` | `rw [Finset.sum_sub_distrib]` | R6 |
| one-hot sum → the label's term | `rw [Fintype.sum_ite_eq']` | R7 |
| `∑ i, f i / c` → `(∑ i, f i) / c` | `rw [← Finset.sum_div]` | R8 |
| `a / a` → `1` | `rw [div_self ha]` | R9 |
| `a - a` → `0`, closing `0 = 0` | `rw [sub_self]` | R10 |
| slope of `t * c` | `hasDerivAt_mul_const c` | R11 |
| slope of `a + f t` | `h.const_add a` | R12 |
| slope of `exp (f t)` | `h.exp` | R13 |
| slope of `∑ j, A j t` | `HasDerivAt.fun_sum (fun j (_ : j ∈ univ) => hA j)` | R14 |
| slope of `log (f t)` | `h.log (by positivity)` | R15 |
| slope of `f t - g t` | `hf.sub hg` | R16 |
| keep the function, change the derivative | `refine h.congr_deriv ?_` | R17 |
| `a + 0 * b` → `a` | `simp only [zero_mul, add_zero]` | R18 |
| multiply `* c` into `-` and `if` | `simp only [sub_mul, ite_mul, one_mul, zero_mul, div_mul_eq_mul_div]` | R19 |
