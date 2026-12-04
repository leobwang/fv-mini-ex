# M265 · Forward-mode AD with dual numbers is correct: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `simp only [f]` (E010), `exact`,
`constructor` and `obtain`; structural induction on `ℕ` (E014) and on lists (E015); and E153, which
introduced dual numbers `ℝ[ε]`, `inl`, `ε`, `fst`, `snd` and the product rule `DualNumber.snd_mul` (R4–R7
here repeat its entries, R7 folding its `inl` and `ε` rules into one `simp`). **New here:** induction on your own expression type, with one induction hypothesis
per subterm; Mathlib's derivative statement `HasDerivAt f f' x` and its rules for constants, the identity,
sums, products and `exp` (`hasDerivAt_const`, `hasDerivAt_id`, `HasDerivAt.add`, `HasDerivAt.mul`,
`HasDerivAt.exp`); and `HasDerivAt.congr_deriv`, which rewrites the derivative value.

Why it matters: forward-mode automatic differentiation (AD) runs a program on dual numbers `x + 1 ε` instead
of reals. Every operation carries a pair (value, derivative), and the derivative part follows the sum,
product and chain rules. The exercise proves, for every expression, that the pair that comes out is
exactly (value, true derivative), with `HasDerivAt` as the meaning of "true derivative".

## How to read an entry

Each entry is one tactic or one lemma used with `rw`, `have` or `exact`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before
and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : R → Prop`, or `P : R → R → Prop` when an entry rewrites two parts at
  once). The step changes only the part inside `P (…)`, wherever it sits in a larger goal. `G : Prop` is any
  goal; an entry that only adds a hypothesis shows the new hypothesis and leaves `⊢ G` alone.
- "no goals" means the tactic closed the goal.
- Placeholders are written as Lean binders. `{R : Type} [Semiring R]` is any type with `+`, `*`, `0` and `1`
  with the usual laws (ℕ, ℤ, ℚ, ℝ, ℂ qualify; the exercise uses ℝ). `f g : ℝ → ℝ` are any real functions,
  `f' g' x : ℝ` derivative values and a point.
- Guide objects and their roles: the guide's `Tm` (terms built from `x`, `neg`, `add`) plays `Expr`, and its
  `ev` plays `eval` (and shows how any clause-by-clause definition, `evalD` included, unfolds). `f`, `g` play
  `eval a`, `eval b`; `d`, `e` play `evalD a (inl x + ε)`, `evalD b (inl x + ε)`; `h1`, `h2` play your
  `ha1`, `ha2`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `ℝ[ε]`, `DualNumber ℝ` | dual numbers `a + b ε` with `a b : ℝ` and `ε * ε = 0` |
| `inl a` | the real `a` as a dual number, `a + 0 ε` |
| `fst d`, `d.fst`, `(inl a).fst` | the real part `a` of `d = a + b ε` (the value); Lean prints all three forms |
| `snd d`, `d.snd` | the ε-coefficient `b` of `d` (the derivative part) |
| `b • ε` | `0 + b ε`: the scalar `b` times `ε` |
| `Expr.const c`, `Expr.var`, `a.add b`, `a.mul b`, `a.exp` | the constructors of `Expr`; `a.add b` is `Expr.add a b` |
| `eval (a.add b)` | the function `fun x => eval a x + eval b x`, not yet unfolded (R3, R14) |
| `HasDerivAt f f' x` | `f : ℝ → ℝ` is differentiable at `x` with derivative `f'` |
| `f + g`, `f * g` (functions) | the functions `fun y => f y + g y` and `fun y => f y * g y` |
| `id` | the identity function `fun y => y` |
| `fun x => c` | the constant function with value `c` |
| `Real.exp t` | `e^t` |
| `case add.left`, `case add.right` | in the `add` case of the induction: the value half and the derivative half |
| `inst✝ : Semiring R` | the type-class assumption from `[Semiring R]`; `✝` marks a hypothesis with no usable name |

---

## Part 1 · `evalD_value_and_derivative`

Statement: for every expression `e` and every `x : ℝ`, with `d = inl x + ε`,
`(evalD e d).fst = eval e x ∧ HasDerivAt (eval e) (evalD e d).snd x`. The value part of the output is the
value of `e`, and the ε-coefficient is the derivative of `x ↦ eval e x` at `x`.

### Induction on the expression

**R1 · `induction t with | x => ?_ | neg a iha => ?_ | add a b iha ihb => ?_`** changes the **goal list**:
one goal per constructor of the type. In each goal `t` is replaced by that constructor. A constructor with
subterms puts them in the context, with one induction hypothesis per subterm: the statement for that subterm.
You choose the names after each constructor's name. Placeholders: `(P : Tm → Prop) (t : Tm)`. For `Expr`
there are five cases: `const c`, `var`, `add a b iha ihb`, `mul a b iha ihb`, `exp a iha`.

| Before | After |
|---|---|
| `t : Tm ⊢ P t` | `⊢ P Tm.x`, `a : Tm, iha : P a ⊢ P a.neg`, `a b : Tm, iha : P a, ihb : P b ⊢ P (a.add b)` |

**R2 · `obtain ⟨h1, h2⟩ := ih`** changes the **context**: a hypothesis `A ∧ B` is replaced by its two halves.
In the exercise each induction hypothesis is a conjunction (value half, derivative half). Placeholders:
`(A B G : Prop)`.

| Before | After |
|---|---|
| `ih : A ∧ B ⊢ G` | `h1 : A, h2 : B ⊢ G` |

### Unfolding one step

**R3 · `simp only [ev]`** changes the **goal**: `ev` applied to a constructor becomes the right side of that
clause. It works with the last argument (`ev (.add a b) y`) and without it (`ev (.add a b)` becomes a
`fun`). `ev a` with a variable `a` stays as it is: no clause matches. In the exercise, `simp only [evalD, eval]`
unfolds one step of both in the value half; in the derivative half `simp only [evalD]` is enough (var, mul,
exp), since `exact` unfolds `eval` itself, and const and add need no unfolding at all (R14). Placeholders:
`(a b : Tm) (y : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (ev (a.add b) y)` | `⊢ P (ev a y + ev b y)` |
| `⊢ P (ev (a.add b))` | `⊢ P fun x => ev a x + ev b x` |

### Parts of dual numbers (from E153)

**R4 · `rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add]`** changes the **goal**: `fst (d + e) = fst d + fst e`
and `snd (d + e) = snd d + snd e`. Placeholders: `{R : Type} [Semiring R] (d e : R[ε])`.

| Before | After |
|---|---|
| `⊢ P (fst (d + e)) (snd (d + e))` | `⊢ P (fst d + fst e) (snd d + snd e)` |

**R5 · `rw [TrivSqZeroExt.fst_mul]`** changes the **goal**: `fst (d * e) = fst d * fst e`. Placeholders as R4.

| Before | After |
|---|---|
| `⊢ P (fst (d * e))` | `⊢ P (fst d * fst e)` |

**R6 · `rw [DualNumber.snd_mul]`** changes the **goal**: `snd (d * e) = fst d * snd e + snd d * fst e`, the
product rule `(u v)' = u v' + u' v`. Placeholders as R4. Write the full name (Traps).

| Before | After |
|---|---|
| `⊢ P (snd (d * e))` | `⊢ P (fst d * snd e + snd d * fst e)` |

**R7 · `simp`** changes the **goal**: it applies R4, `TrivSqZeroExt.fst_inl` / `snd_inl`
(`fst (inl a) = a`, `snd (inl a) = 0`), `DualNumber.fst_eps` / `snd_eps` (`fst ε = 0`, `snd ε = 1`) and the
scalar rules, and drops `+ 0`, `* 1`. The parts of `inl a + b • ε` come out as `a` and `b`, those of
`inl a + ε` as `a` and `1`. Placeholders: `{R : Type} [Semiring R] (a b : R)`.

| Before | After |
|---|---|
| `⊢ P (fst (inl a + b • ε)) (snd (inl a + b • ε))` | `⊢ P a b` |
| `⊢ P (fst (inl a + ε)) (snd (inl a + ε))` | `⊢ P a 1` |

### Derivative rules

`HasDerivAt f f' x` says that `f : ℝ → ℝ` has derivative `f'` at the point `x`. Each rule below builds such a
fact. Use it with `exact` (it closes a goal of the same shape, R14) or with `have` (it adds the fact).

**R8 · `exact hasDerivAt_const x c`** **closes** the goal: a constant function has derivative `0`. The lemma is
`hasDerivAt_const x c : HasDerivAt (fun _ => c) 0 x`: the point comes first, then the constant.
Placeholders: `(x c : ℝ)`.

| Before | After |
|---|---|
| `⊢ HasDerivAt (fun x => c) 0 x` | no goals |

**R9 · `exact hasDerivAt_id x`** **closes** the goal: the identity has derivative `1`. The lemma is
`hasDerivAt_id x : HasDerivAt id 1 x`. Placeholders: `(x : ℝ)`.

| Before | After |
|---|---|
| `⊢ HasDerivAt id 1 x` | no goals |

**R10 · `have h := hf.add hg`** changes the **context**: the sum rule. `HasDerivAt.add` turns
`hf : HasDerivAt f f' x` and `hg : HasDerivAt g g' x` into `HasDerivAt (f + g) (f' + g') x`. Placeholders:
`(f g : ℝ → ℝ) (f' g' x : ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : HasDerivAt (f + g) (f' + g') x ⊢ G` |

**R11 · `have h := hf.mul hg`** changes the **context**: the product rule. `HasDerivAt.mul` gives
`HasDerivAt (f * g) (f' * g x + f x * g') x`: the derivative of the **left** factor comes first, the
opposite order to R6. Placeholders as R10.

| Before | After |
|---|---|
| `⊢ G` | `h : HasDerivAt (f * g) (f' * g x + f x * g') x ⊢ G` |

**R12 · `have h := hf.exp`** changes the **context**: the chain rule for `exp`. `HasDerivAt.exp` gives
`HasDerivAt (fun x => Real.exp (f x)) (Real.exp (f x) * f') x`. The result mentions `f x`, the value of the
inner function. Placeholders: `(f : ℝ → ℝ) (f' x : ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : HasDerivAt (fun x => Real.exp (f x)) (Real.exp (f x) * f') x ⊢ G` |

**R13 · `apply hf.congr_deriv`** changes the **goal**: `HasDerivAt.congr_deriv : HasDerivAt f f' x → f' = g' →
HasDerivAt f g' x`. A derivative fact whose value is written differently still proves the goal once you show
the two values are equal. The usual form does both in one line: `exact hf.congr_deriv (by ring)`.
Placeholders: `(f : ℝ → ℝ) (a b x : ℝ)`.

| Before | After |
|---|---|
| `hf : HasDerivAt f (b + a) x ⊢ HasDerivAt f (a + b) x` | `⊢ b + a = a + b` |

### Matching up to unfolding

**R14 · `exact`** **closes** a goal when the term's type matches it **after unfolding definitions**. R10
produces `f + g`, and `exact hf.add hg` still closes a goal written `fun y => f y + g y`, because `f + g` on
functions unfolds to that. For the same reason `exact` sees through `ev (.add a b)`, which unfolds to
`fun y => ev a y + ev b y`, through `ev .x`, which unfolds to `fun y => y`, the body of `id`, and through the
parts of dual numbers: `snd (d + e)` unfolds to `snd d + snd e` (R4) and `snd (inl c)` to `0`. So in the
exercise the const and add derivative halves are one `exact` each, with no unfolding first. What `exact` does
**not** do is arithmetic: `snd (inl a + ε)` unfolds to `0 + 1`, which is not `1` until `simp` (R7) says so, and
`a * b' + a' * b` and `a' * b + a * b'` are different terms (R13). Placeholders: as R10, `(a b : Tm)`,
`(d e : ℝ[ε])`, `(c : ℝ)`.

| Before | After |
|---|---|
| `⊢ HasDerivAt (fun y => f y + g y) (f' + g') x` | no goals |
| `⊢ HasDerivAt (ev (a.add b)) (f' + g') x` | no goals |
| `⊢ HasDerivAt (ev Tm.x) 1 x` | no goals |
| `⊢ HasDerivAt (fun y => f y + g y) (snd (d + e)) x` | no goals |
| `⊢ HasDerivAt (fun x => c) (inl c).snd x` | no goals |

### Worked combinations (W1–W2, on objects that are not the exercise's)

**W1: a chain-rule case with `sin` instead of `exp`.** `d : ℝ[ε]` carries the value of `f` (`h1 : fst d = f x`)
and its derivative (`h2 : HasDerivAt f (snd d) x`). `HasDerivAt.sin` is R12 for `Real.sin`, with derivative
`Real.cos (f x) * f'`. R7 (`simp`) reads off the ε-coefficient, `rw [h1]` turns `fst d` into `f x` so the rule's
statement matches, then `exact h2.sin`:

```lean-goal
⊢ HasDerivAt (fun y => Real.sin (f y)) (inl (Real.sin (fst d)) + (Real.cos (fst d) * snd d) • ε).snd x
⊢ HasDerivAt (fun y => Real.sin (f y)) (Real.cos (fst d) * snd d) x
⊢ HasDerivAt (fun y => Real.sin (f y)) (Real.cos (f x) * snd d) x
```

**W2: a square instead of a product.** R6, then `rw [h1]`, then R11 with R13. The two orders really differ,
so `exact h2.mul h2` alone fails with a type mismatch; `exact (h2.mul h2).congr_deriv (by ring)` closes it:

```lean-goal
⊢ HasDerivAt (fun y => f y * f y) (snd (d * d)) x
⊢ HasDerivAt (fun y => f y * f y) (fst d * snd d + snd d * fst d) x
⊢ HasDerivAt (fun y => f y * f y) (f x * snd d + snd d * f x) x
```

---

## Traps

- **One induction for both halves.** If you `constructor` first and then run a separate induction for the
  derivative half alone, its `mul` and `exp` cases have no value facts `ha1`, `hb1`, and you cannot turn
  `fst (evalD a d)` into `eval a x`. Induct on the conjunction (or prove the value half first as your own lemma).
- **Rewrite with `ha1` before the derivative rule.** `HasDerivAt.mul` and `HasDerivAt.exp` state their
  derivative with `eval a x`; `evalD` wrote `fst (evalD a d)`. `exact ha2.exp` fails until `rw [ha1]` (W1).
- **The two product rules have opposite orders** (R6 against R11). `exact ha2.mul hb2` gives a type mismatch;
  use `exact (ha2.mul hb2).congr_deriv (by ring)` (R13).
- **`rw [eval]` and `unfold eval` fail on `HasDerivAt (eval (a.add b)) …`**: `rw` says "Failed to rewrite using
  equation theorems", because `eval` is not applied to a point there. `simp only [eval]` works (R3), and
  `exact` needs neither (R14).
- **`snd_mul` is ambiguous** under `open DualNumber TrivSqZeroExt`: write `DualNumber.snd_mul` (E153).
- **Point first:** `hasDerivAt_const x c` and `hasDerivAt_id x` take the point `x` as their first explicit
  argument.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one goal per constructor, with induction hypotheses | `induction e with \| const c => … \| add a b iha ihb => …` | R1 |
| split a hypothesis `A ∧ B` | `obtain ⟨ha1, ha2⟩ := iha` | R2 |
| split the goal `A ∧ B` | `constructor` | TACTIC_STATES |
| one step of a recursive definition | `simp only [evalD, eval]` | R3 |
| parts of `+`, `*` | `rw [fst_add]`, `rw [fst_mul]`, `rw [DualNumber.snd_mul]` | R4–R6 |
| parts of `inl a + b • ε`, `inl a + ε` | `simp` | R7 |
| replace `fst (evalD a d)` by `eval a x` | `rw [ha1]` | TACTIC_STATES |
| derivative of a constant / the identity | `exact hasDerivAt_const x c` / `exact hasDerivAt_id x` | R8, R9 |
| sum / product / `exp` rule | `exact ha2.add hb2` / `ha2.mul hb2` (with R13) / `exact ha2.exp` | R10–R12 |
| derivative value written another way | `exact h.congr_deriv (by ring)` | R13 |
| goal is the rule's statement up to unfolding | `exact` | R14 |
| see the state | infoview | |
