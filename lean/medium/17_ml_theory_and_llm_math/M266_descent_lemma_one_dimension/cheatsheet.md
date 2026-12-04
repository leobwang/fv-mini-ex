# M266 · The descent lemma from a Lipschitz derivative: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `intro`, `have`, `rcases` (E006) and
`·` bullets. `linarith` comes from E035 (here R11, R17), `field_simp` from E045 (here R20), and
`HasDerivAt` with `hasDerivAt_id'`, `.const_mul`, `.add` and `.congr_deriv` from E105 (here R1, R2,
R5, R6); this problem reuses them. **New here:** the derivative rules `.sub_const`, `.const_add`,
`.pow` and `.sub`; half-lines `Ici a`, `Iic a`, `Ioi a`, `Iio a` and their `interior`; turning the
sign of a derivative into monotonicity (`monotoneOn_of_hasDerivWithinAt_nonneg`,
`antitoneOn_of_hasDerivWithinAt_nonpos`); and the absolute-value lemmas `abs_of_pos`, `le_abs_self`.

Why it matters: a loss `f` whose gradient `f'` is L-Lipschitz (`|f' u - f' v| ≤ L * |u - v|`) is called
*L-smooth*. Part 1 proves the quadratic upper bound that every analysis of gradient descent starts
from, `f y ≤ f x + f' x * (y - x) + L / 2 * (y - x) ^ 2`. Part 2 applies it to one gradient step with
learning rate `1 / L`: the loss drops by at least `f' x ^ 2 / (2 * L)`. H158 (gradient descent on a
convex smooth loss) takes the many-dimensional version of Part 1 as a hypothesis.

## How to read an entry

Each entry is one tactic or one lemma used with `have`, `rw`, `refine` or `exact`. It says what changes
(**goal**, **context**, or **goal list**), lists the placeholders with their types, then shows the proof
state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`.
  `G : Prop` is any goal; an entry that only adds a hypothesis shows the new hypothesis and leaves
  `⊢ G` alone.
- "no goals" means the tactic closed the goal.
- Roles: the guide's `φ φ' : ℝ → ℝ` with `hφ : ∀ u, HasDerivAt φ (φ' u) u` play `f`, `f'` and `hf`;
  `K` plays `L`; `a`, `b` play `x`, `y`; `t` and `s` are the moving point. The guide's
  `fun x => 5 + 3 * (x - a) ^ 2 - φ x` (W1) plays the auxiliary function `g` of the SKELETON, and
  `d e : ℝ → ℝ` with derivatives `d' e'` are any two differentiable pieces.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `HasDerivAt f v t` | `f` is differentiable at the point `t` and its derivative there is `v` |
| `HasDerivWithinAt f v S t` | the same, but only points of the set `S` are used to approach `t` |
| `f' u` | an ordinary function named `f'`; the hypothesis `hf` says it is the derivative of `f` |
| `\|z\|` | absolute value of the real `z` |
| `Ici a`, `Iic a` | the closed half-lines `[a, ∞)` and `(-∞, a]` (`Set.Ici`, `Set.Iic`; `open Set`) |
| `Ioi a`, `Iio a` | the open half-lines `(a, ∞)` and `(-∞, a)` |
| `t ∈ Ioi a` | by definition `a < t` (and `b ∈ Ici a` is `a ≤ b`); a proof of one is accepted for the other |
| `interior S` | the points of `S` with a small interval around them inside `S`; `interior (Ici a) = Ioi a` |
| `MonotoneOn g S` | `∀ a ∈ S, ∀ b ∈ S, a ≤ b → g a ≤ g b` (`AntitoneOn`: `g b ≤ g a`) |
| `(fun x => x - a) ^ 2` | a function raised to a power: the function `x ↦ (x - a) ^ 2` |
| `(fun x => …) + φ`, `(fun x => …) - φ` | sum or difference of functions, pointwise |
| `↑2 * (s - a) ^ (2 - 1) * 1` | the raw power-rule derivative: `2 (s - a)`, before `ring` tidies it |
| `(fun t => …) x` | the lambda applied to `x`, not yet simplified (R17) |

---

## Part 1 · `descent_lemma`

Statement: `f y ≤ f x + f' x * (y - x) + L / 2 * (y - x) ^ 2` for all `x y`, when `f' u` is the derivative
of `f` at every `u` and `f'` is L-Lipschitz. The proof studies
`g t = f x + f' x * (t - x) + L / 2 * (t - x) ^ 2 - f t`: `g x = 0`, and the goal is `0 ≤ g y`. Its
derivative is `f' x + L * (t - x) - f' t`, which the Lipschitz bound makes `≥ 0` for `t > x` and `≤ 0`
for `t < x`. So `g` grows away from `x` on both sides.

### Building the derivative of g

**R1 · `have h := (hasDerivAt_id' s).sub_const a`** changes the **context**. `hasDerivAt_id' s` says the
identity `fun x => x` has derivative `1` at `s`; `.sub_const a` subtracts the constant `a` from the
function and keeps the derivative. Placeholders: `(a s : ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : HasDerivAt (fun x => x - a) 1 s ⊢ G` |

**R2 · `have h2 := h.const_mul c`** changes the **context**: the function is multiplied by the constant `c`,
and so is the derivative. Placeholders: `(a s c : ℝ)`.

| Before | After |
|---|---|
| `h : HasDerivAt (fun x => x - a) 1 s ⊢ G` | `h2 : HasDerivAt (fun y => c * (y - a)) (c * 1) s ⊢ G` |

**R3 · `have h2 := h.const_add c`** changes the **context**: `c` is added to the function; the derivative
is unchanged. Placeholders: `(d : ℝ → ℝ) (d' s c : ℝ)`.

| Before | After |
|---|---|
| `h : HasDerivAt d d' s ⊢ G` | `h2 : HasDerivAt (fun x => c + d x) d' s ⊢ G` |

**R4 · `have h2 := h.pow 2`** changes the **context**: the power rule with the chain rule built in,
derivative `↑2 * d s ^ (2 - 1) * d'`. Placeholders: `(a s : ℝ)`.

| Before | After |
|---|---|
| `h : HasDerivAt (fun x => x - a) 1 s ⊢ G` | `h2 : HasDerivAt ((fun x => x - a) ^ 2) (↑2 * (s - a) ^ (2 - 1) * 1) s ⊢ G` |

**R5 · `have h3 := h1.add h2`, `have h4 := h1.sub h2`** change the **context**: sum and difference rules.
Placeholders: `(d e : ℝ → ℝ) (d' e' s : ℝ)`.

| Before | After |
|---|---|
| `h1 : HasDerivAt d d' s, h2 : HasDerivAt e e' s ⊢ G` | `h3 : HasDerivAt (d + e) (d' + e') s, h4 : HasDerivAt (d - e) (d' - e') s ⊢ G` |

**R6 · `refine h.congr_deriv ?_`** changes the **goal**. The lemma is
`HasDerivAt.congr_deriv : HasDerivAt f f' x → f' = g' → HasDerivAt f g' x`. The function in `h` is
written with `-` between functions, the goal's is one lambda; `refine` (and `exact`) accept that as the
same function, so only the derivative values are left to match, usually by `ring`. You can also write it
in one go: `exact h.congr_deriv (by ring)`. Placeholders: `(φ φ' : ℝ → ℝ) (a s : ℝ)`.

| Before | After |
|---|---|
| `h : HasDerivAt ((fun x => 5 + 3 * (x - a)) - φ) (3 * 1 - φ' s) s ⊢ HasDerivAt (fun x => 5 + 3 * (x - a) - φ x) (3 - φ' s) s` | `⊢ 3 * 1 - φ' s = 3 - φ' s` |

**W1: the derivative of `5 + 3 (x - a)² - φ x`** (R1; R4, R2, R3 in one `have`; R5's `.sub`; R6; `ring`).
This is the shape of `hg` in step 1 of the SKELETON, with one piece fewer:

```lean-goal
⊢ HasDerivAt (fun x => 5 + 3 * (x - a) ^ 2 - φ x) (6 * (s - a) - φ' s) s
⊢ 3 * (↑2 * (s - a) ^ (2 - 1) * 1) - φ' s = 6 * (s - a) - φ' s
```

| After R1 | After `have h2 := ((h1.pow 2).const_mul 3).const_add 5` |
|---|---|
| `h1 : HasDerivAt (fun x => x - a) 1 s ⊢ HasDerivAt (fun x => 5 + 3 * (x - a) ^ 2 - φ x) (6 * (s - a) - φ' s) s` | `h2 : HasDerivAt (fun x => 5 + 3 * ((fun x => x - a) ^ 2) x) (3 * (↑2 * (s - a) ^ (2 - 1) * 1)) s ⊢ HasDerivAt (fun x => 5 + 3 * (x - a) ^ 2 - φ x) (6 * (s - a) - φ' s) s` |

### The sign of g' on each side of x

**R7 · `rw [interior_Ici]`** changes the **goal**: `interior (Ici a)` becomes `Ioi a`. The monotonicity
lemmas (R14, R15) ask for the sign on the interior only, so you prove it for `t > a`, where
`|t - a| = t - a`. The mirror is `rw [interior_Iic]`. Placeholders: `(a : ℝ)`.

| Before | After |
|---|---|
| `⊢ ∀ t ∈ interior (Ici a), P t` | `⊢ ∀ t ∈ Ioi a, P t` |
| `⊢ ∀ t ∈ interior (Iic a), P t` | `⊢ ∀ t ∈ Iio a, P t` |

**R8 · `have hd : 0 < t - a := sub_pos.mpr ht`** changes the **context**. `sub_pos : 0 < a - b ↔ b < a`,
and `.mpr` uses it right to left. `ht : t ∈ Ioi a` is by definition `a < t`, so it is accepted as is.
For `ht : t ∈ Iio a` write `have hd : 0 < a - t := sub_pos.mpr ht`. Placeholders: `(a t : ℝ)`.

| Before | After |
|---|---|
| `ht : t ∈ Ioi a ⊢ G` | `hd : 0 < t - a ⊢ G` |

**R9 · `rw [abs_of_pos hd] at h`** changes the **context**. The lemma is `abs_of_pos : 0 < a → |a| = a`.
Passing `hd` fixes which absolute value is rewritten (Traps). Placeholders: `(φ' : ℝ → ℝ) (K a t : ℝ)`.

| Before | After |
|---|---|
| `h : \|φ' t - φ' a\| ≤ K * \|t - a\| ⊢ G` | `h : \|φ' t - φ' a\| ≤ K * (t - a) ⊢ G` |

**R10 · `have h5 := le_abs_self z`** changes the **context**: `z ≤ |z|`. The mirror `neg_abs_le z : -|z| ≤ z`
gives the other side (W2). Placeholders: `(z : ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h5 : z ≤ \|z\| ⊢ G` |

**R11 · `linarith`** **closes** a goal that is a linear consequence of the hypotheses. It treats `|w|`
(and any `φ' t`) as an unknown and multiplies out products such as `K * (t - a)` into the unknowns
`K * t`, `K * a`, so the two facts below combine: `v ≤ |w| ≤ K * t - K * a`. Placeholders:
`(K a t v w : ℝ)`.

| Before | After |
|---|---|
| `h1 : \|w\| ≤ K * (t - a), h2 : v ≤ \|w\| ⊢ v + K * a ≤ K * t` | no goals |

**W2: the lower side of a Lipschitz bound with constant 3** (R7, `intro t ht`, the Lipschitz fact at
`t, a`, R8 → R9, `neg_abs_le` in place of R10, R11):

```lean-goal
⊢ ∀ t ∈ interior (Ici a), -(3 * (t - a)) ≤ φ' t - φ' a
⊢ ∀ t ∈ Ioi a, -(3 * (t - a)) ≤ φ' t - φ' a
⊢ -(3 * (t - a)) ≤ φ' t - φ' a
```

| After `have h4 := hLip3 t a` | After R8, R9 | After `have h5 := neg_abs_le (φ' t - φ' a)` |
|---|---|---|
| `h4 : \|φ' t - φ' a\| ≤ 3 * \|t - a\| ⊢ -(3 * (t - a)) ≤ φ' t - φ' a` | `h4 : \|φ' t - φ' a\| ≤ 3 * (t - a), hd : 0 < t - a ⊢ -(3 * (t - a)) ≤ φ' t - φ' a` | `h5 : -\|φ' t - φ' a\| ≤ φ' t - φ' a ⊢ -(3 * (t - a)) ≤ φ' t - φ' a` |

### From the sign of g' to g x ≤ g y

**R12 · `have hc : ContinuousOn φ (Ici a) := HasDerivAt.continuousOn fun t _ => hφ t`** changes the
**context**. `HasDerivAt.continuousOn : (∀ x ∈ s, HasDerivAt f (f' x) x) → ContinuousOn f s`: a function
with a derivative at every point of `s` is continuous on `s`. Written as an argument of R14 the set is
known; in a standalone `have`, give the type (Traps). Placeholders: `(φ φ' : ℝ → ℝ) (a : ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `hc : ContinuousOn φ (Ici a) ⊢ G` |

**R13 · `have hw := (hφ t).hasDerivWithinAt`** changes the **context**: a derivative at `t` is also a
derivative within any set, which is the form R14 asks for. Placeholders: `(φ φ' : ℝ → ℝ) (a t : ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `hw : HasDerivWithinAt φ (φ' t) (Ioi a) t ⊢ G` |

**R14 · `have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a) hc hd hs`** changes the
**context**. The lemma is
`Convex ℝ D → ContinuousOn f D → (∀ x ∈ interior D, HasDerivWithinAt f (f' x) (interior D) x) →
(∀ x ∈ interior D, 0 ≤ f' x) → MonotoneOn f D`: a derivative `≥ 0` inside `D` makes `f` monotone on `D`.
`convex_Ici a : Convex ℝ (Ici a)` (a half-line has no gaps); `hc` is R12; `hd` is
`fun t _ => (hφ t).hasDerivWithinAt` (R13); `hs` is the sign fact. Placeholders: `(φ φ' : ℝ → ℝ) (a : ℝ)`.

| Before | After |
|---|---|
| `hs : ∀ t ∈ interior (Ici a), 0 ≤ φ' t ⊢ G` | `hm : MonotoneOn φ (Ici a) ⊢ G` |

**R15 · `have hm := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic a) hc hd hs`** changes the
**context**: the mirror of R14 for a derivative `≤ 0` on `Iic a`. Placeholders: as R14.

| Before | After |
|---|---|
| `hs : ∀ t ∈ interior (Iic a), φ' t ≤ 0 ⊢ G` | `hm : AntitoneOn φ (Iic a) ⊢ G` |

**R16 · `have h := hm self_mem_Ici hab hab`** changes the **context**. `MonotoneOn φ (Ici a)` takes three
proofs: `a ∈ Ici a` (`self_mem_Ici`), `b ∈ Ici a` and `a ≤ b`. The last two are the same statement by
definition, so `hab : a ≤ b` fills both. For `hm : AntitoneOn φ (Iic a)` and `hba : b ≤ a`, write
`hm hba self_mem_Iic hba`. Placeholders: `(φ : ℝ → ℝ) (a b : ℝ)`.

| Before | After |
|---|---|
| `hm : MonotoneOn φ (Ici a), hab : a ≤ b ⊢ G` | `h : φ a ≤ φ b ⊢ G` |
| `hm : AntitoneOn φ (Iic a), hba : b ≤ a ⊢ G` | `h : φ a ≤ φ b ⊢ G` |

**R17 · `linarith` on a lambda applied to points** **closes** the goal. When the function in R16 is a lambda,
the fact reads `(fun t => …) a ≤ (fun t => …) b`. `linarith` applies the lambdas and simplifies
`(a - a) ^ 2` to `0` by itself, with no `simp` step first. Placeholders: `(φ : ℝ → ℝ) (K a b : ℝ)`.

| Before | After |
|---|---|
| `h : (fun t => K * (t - a) ^ 2 - φ t) a ≤ (fun t => K * (t - a) ^ 2 - φ t) b ⊢ φ b ≤ φ a + K * (b - a) ^ 2` | no goals |

**R18 · `rcases le_total a b with hab | hba`** changes the **goal list**: `le_total a b : a ≤ b ∨ b ≤ a`, and
`rcases` makes one goal per side. Placeholders: `(a b : ℝ) (P : Prop)`.

| Before | After |
|---|---|
| `⊢ P` | `hab : a ≤ b ⊢ P`, `hba : b ≤ a ⊢ P` |

**W3: a function with derivative `≤ 0` left of `a` is smallest at `a` there** (R15 with R12, R13 as
arguments; then R16 closes the goal with `exact`):

| Before | After R15 |
|---|---|
| `hs : ∀ t ∈ interior (Iic a), φ' t ≤ 0, hba : b ≤ a ⊢ φ a ≤ φ b` | `hm : AntitoneOn φ (Iic a) ⊢ φ a ≤ φ b` |

---

## Part 2 · `gradient_step_decrease`

Statement: for `0 < L`, `f (x - f' x / L) ≤ f x - f' x ^ 2 / (2 * L)`. One gradient step with learning
rate `1 / L` lowers the loss by at least `f' x ^ 2 / (2 * L)`. It is Part 1 at `y = x - f' x / L`; what
is left is algebra.

**R19 · `have h := hT u v`** changes the **context**: a hypothesis or theorem `∀ u v, Q u v` gives
`Q u v` once you pass the arguments. A theorem takes its explicit arguments in the order of its binders,
data first, then hypotheses: `descent_lemma f f' L x y hf hLip`. Placeholders:
`(Q : ℝ → ℝ → Prop) (a c K : ℝ)`.

| Before | After |
|---|---|
| `hT : ∀ (u v : ℝ), Q u v ⊢ G` | `h : Q a (a - c / K) ⊢ G` |

**R20 · `field_simp`** changes the **goal**: it multiplies out the denominators. It needs `K ≠ 0`, and a
hypothesis `hK : 0 < K` in the context is enough. Its output is often an unusual arrangement; `ring`
closes it. Placeholders: `(K c : ℝ)`.

| Before | After |
|---|---|
| `hK : 0 < K ⊢ c / K * K = c` | no goals |
| `hK : 0 < K ⊢ c * (c / K) - K * (c / K) ^ 2 = 0` | `hK : 0 < K ⊢ c ^ 2 * (1 - 1) = K * 0` |

**W4: a step of size `c / (2 K)` instead of `c / K`** (R20, then `ring`):

```lean-goal
⊢ c * -(c / (2 * K)) + K / 2 * (c / (2 * K)) ^ 2 = -(3 * c ^ 2) / (8 * K)
⊢ c ^ 2 * (-2 ^ 2 + 1) * 8 = -(c ^ 2 * 2 ^ 3 * 3)
```

Finish Part 2 with `linarith` (R11): it combines `h` with your equation `e`.

---

## Traps

- `rw [abs_of_pos (sub_pos.mpr ht)] at h4` fails: with no type given, `abs_of_pos` rewrites the first
  `|…|` it meets in `h4`, which is `|f' t - f' x|`, and then asks for `f' x < f' t` ("Application type
  mismatch"). State `hd : 0 < t - x` first (R8), then `rw [abs_of_pos hd] at h4`.
- The Lipschitz fact must be taken with the arguments in the right order: `hLip t x` for `t > x` (so
  `|t - x|` appears) and `hLip x t` for `t < x` (so `|x - t|` appears, with `0 < x - t`).
- `convert h using 1` instead of R6 (on R6's example) opens four goals, not one: two instance equations
  (`Real.instAddCommGroup = Real.normedAddCommGroup.toAddCommGroup` and
  `Semiring.toModule = RCLike.toInnerProductSpaceReal.toModule`), the function equation
  `(fun x => 5 + 3 * (x - a) - φ x) = (fun x => 5 + 3 * (x - a)) - φ`, and only then
  `3 - φ' s = 3 * 1 - φ' s`. `ring` on the first one fails ("`ring_nf` made no progress"); each of the
  first three needs its own `rfl`. Use `.congr_deriv`, which leaves only the derivative equation.
- `have hc := HasDerivAt.continuousOn fun t _ => hφ t` fails ("don't know how to synthesize implicit
  argument `s`"): Lean cannot guess the set. Give the type (R12), or pass the term straight to R14,
  where the set is known.
- `hm hab` with `hm : MonotoneOn φ (Ici a)` is not yet `φ a ≤ φ b`: `MonotoneOn` takes three proofs, both
  memberships first and then the order (R16).
- One monotone half-line covers only one case: `MonotoneOn g (Ici x)` says nothing about `y < x`. Split
  with `rcases le_total x y` (R18) and use `AntitoneOn g (Iic x)` (R15) on the other side.
- Without `hL : 0 < L` in the context, `field_simp` keeps the `/ L` (it cannot know `L ≠ 0`), and `ring`
  then fails. Keep `hL` in the context when you call it.
- `hpos` and `hneg` are stated with `interior (Ici x)` and `interior (Iic x)`, the form R14 and R15 ask
  for. `rw [interior_Ici]` (R7) turns them into `Ioi x`, `Iio x` before `intro`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| derivative of `t - a` | `(hasDerivAt_id' t).sub_const a` | R1 |
| times a constant / plus a constant | `h.const_mul c`, `h.const_add c` | R2, R3 |
| square of a function | `h.pow 2` | R4 |
| sum / difference of functions | `h1.add h2`, `h1.sub h2` | R5 |
| fix the derivative value | `exact h.congr_deriv (by ring)` | R6 |
| `interior (Ici a)` → `Ioi a` | `rw [interior_Ici]` (`interior_Iic` for `Iic a`) | R7 |
| `t ∈ Ioi a` → `0 < t - a` | `have hd : 0 < t - a := sub_pos.mpr ht` | R8 |
| drop the absolute value of a positive number | `rw [abs_of_pos hd] at h` | R9 |
| `z ≤ \|z\|`, `-\|z\| ≤ z` | `le_abs_self z`, `neg_abs_le z` | R10 |
| finish a linear goal | `linarith` | R11, R17 |
| continuity from a derivative | `HasDerivAt.continuousOn fun t _ => hφ t` | R12 |
| derivative within a set | `(hφ t).hasDerivWithinAt` | R13 |
| derivative `≥ 0` → monotone on `Ici a` | `monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a) hc hd hs` | R14 |
| derivative `≤ 0` → antitone on `Iic a` | `antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic a) hc hd hs` | R15 |
| use monotone / antitone | `hm self_mem_Ici hab hab`, `hm hba self_mem_Iic hba` | R16 |
| case split on the order | `rcases le_total a b with hab \| hba` | R18 |
| use the first theorem at a point | `have h := descent_lemma f f' L x y hf hLip` | R19 |
| clear `/ K` | `field_simp` (with `hK : 0 < K` in the context), then `ring` | R20 |
