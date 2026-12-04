# E153 · Dual numbers carry a derivative: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** Mathlib's dual numbers `DualNumber R`
(notation `R[ε]`), built as `TrivSqZeroExt R R`: the unit `ε`, the embedding `inl`, the components `fst` and
`snd`, `ext` for dual numbers, and the product rule `DualNumber.snd_mul`. Topic 17's forward-mode AD medium
(M265) evaluates whole expressions in `ℝ[ε]` with exactly these lemmas, inside an induction.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : R → Prop`, or `P : R → R → Prop` when an entry rewrites the two
  components at once). The step changes only the part inside `P (…)`, wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{R : Type}` is any type. A bracket such as `[Semiring R]` is a
  requirement on `R` (a *type class*): `R` has `+`, `*`, `0` and `1` with the usual laws, though not
  necessarily `-`. `ℕ`, `ℤ`, `ℚ`, `ℝ` and `ℂ` qualify; the exercise uses `ℝ`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `R[ε]`, `DualNumber R` | dual numbers over `R`: pairs written `a + b ε` with `a b : R`, multiplied using `ε * ε = 0` |
| `ε` | the dual unit `0 + 1 ε` (`DualNumber.eps`; the notation needs `open DualNumber`) |
| `inl a` | the number `a` seen as a dual number, `a + 0 ε` (`TrivSqZeroExt.inl`) |
| `fst d`, `d.fst` | the real part `a` of `d = a + b ε`; Lean prints both forms, they mean the same |
| `snd d`, `d.snd` | the ε-coefficient `b` of `d = a + b ε`. For `d = f(x + ε)` it is `f'(x)` |
| `c • d` | scalar `c : R` times the dual number `d`: `c • (a + b ε) = c a + c b ε`. `b • ε` is `0 + b ε` |
| `c • a` with `c a : R` | the same scalar action between two numbers of `R`, which is just `c * a` (R9) |
| `case h1`, `case h2` | after `ext`: the real-part goal and the ε-coefficient goal (R3) |
| `inst✝ : Semiring R` | the type-class assumption from the placeholder `[Semiring R]`; `✝` marks a hypothesis with no usable name |

Why this computes derivatives: `(a + a' ε)(b + b' ε) = ab + (a b' + a' b) ε + a' b' ε² = ab + (a b' + a' b) ε`.
The ε-coefficient obeys the product rule (R5), so evaluating a polynomial `f` at `x + ε` gives `f(x) + f'(x) ε`.

---

## Part 1 · `eps_squared_is_zero`

Statement: `(ε * ε : DualNumber ℝ) = 0`. This is the rule that defines dual numbers, and Mathlib has it as a
lemma.

**R1 · `rw [DualNumber.eps_mul_eps]`** changes the **goal**. The lemma is `ε * ε = 0`. After rewriting, `rw`
tries `rfl`, so a goal that becomes `0 = 0` is closed. Placeholders: `{R : Type} [Semiring R]`,
`(P : R[ε] → Prop)`.

| Before | After |
|---|---|
| `⊢ P (ε * ε)` | `⊢ P 0` |

---

## Part 2 · `square_carries_derivative`

Statement: `(inl x + ε : DualNumber ℝ) ^ 2 = inl (x ^ 2) + (2 * x) • ε`, i.e. `(x + ε)² = x² + 2x ε`. The real
part is `f(x) = x²` and the ε-coefficient is `f'(x) = 2x`.

### Splitting the equation

**R2 · `rw [pow_two]`** changes the **goal**. The lemma is `pow_two : a ^ 2 = a * a`. Placeholders:
`{M : Type} [Monoid M] (a : M)`. `M` needs only an associative `*` with a `1`; `ℝ`, `ℝ[ε]` and square matrices
qualify. After it, the product lemmas R4 and R5 can match.

| Before | After |
|---|---|
| `⊢ P (a ^ 2)` | `⊢ P (a * a)` |

**R3 · `ext`** changes the **goal list**. It uses `TrivSqZeroExt.ext`: two dual numbers are equal when their
real parts are equal and their ε-coefficients are equal. One goal becomes two, named `h1` and `h2`.
Placeholders: `{R : Type} [Semiring R] (d e : R[ε])`. Work on them with `·` (TACTIC_STATES, "Structure").

| Before | After |
|---|---|
| `⊢ d = e` | `⊢ fst d = fst e`, `⊢ snd d = snd e` |

### Components of a product

**R4 · `rw [TrivSqZeroExt.fst_mul]`** changes the **goal**. The lemma is `fst (d * e) = fst d * fst e`: real
parts multiply. Placeholders: `{R : Type} [Semiring R] (d e : R[ε])`.

| Before | After |
|---|---|
| `⊢ P (fst (d * e))` | `⊢ P (fst d * fst e)` |

**R5 · `rw [DualNumber.snd_mul]`** changes the **goal**. The lemma is
`snd (d * e) = fst d * snd e + snd d * fst e`: the ε-coefficient of a product follows the product rule
`(f g)' = f g' + f' g`. Placeholders: `{R : Type} [Semiring R] (d e : R[ε])`. Write the full name (Traps).

| Before | After |
|---|---|
| `⊢ P (snd (d * e))` | `⊢ P (fst d * snd e + snd d * fst e)` |

### Components of `inl`, `ε`, `+` and `•`

`simp` applies R6–R9 by itself (R10). They are listed so you can read what it did.

**R6 · `rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add]`** changes the **goal**: `fst (d + e) = fst d + fst e`
and `snd (d + e) = snd d + snd e`. Placeholders: `{R : Type} [Semiring R] (d e : R[ε])`.

| Before | After |
|---|---|
| `⊢ P (fst (d + e)) (snd (d + e))` | `⊢ P (fst d + fst e) (snd d + snd e)` |

**R7 · `rw [TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl]`** changes the **goal**: `fst (inl a) = a` and
`snd (inl a) = 0`. Placeholders: `{R : Type} [Semiring R] (a : R)`.

| Before | After |
|---|---|
| `⊢ P (inl a).fst (inl a).snd` | `⊢ P a 0` |

**R8 · `rw [DualNumber.fst_eps, DualNumber.snd_eps]`** changes the **goal**: `fst ε = 0` and `snd ε = 1`.
Placeholders: `{R : Type} [Semiring R]`.

| Before | After |
|---|---|
| `⊢ P (fst ε) (snd ε)` | `⊢ P 0 1` |

**R9 · `rw [TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul]`, then `rw [smul_eq_mul, smul_eq_mul]`** change the
**goal**: `fst (c • d) = c • fst d` and `snd (c • d) = c • snd d`, then `smul_eq_mul : c • a = c * a` turns
the scalar action between two numbers into a product. Placeholders: `{R : Type} [Semiring R] (c : R)
(d : R[ε])`.

| Before | After the first `rw` | After `rw [smul_eq_mul, smul_eq_mul]` |
|---|---|---|
| `⊢ P (fst (c • d)) (snd (c • d))` | `⊢ P (c • fst d) (c • snd d)` | `⊢ P (c * fst d) (c * snd d)` |

**R10 · `simp`** changes the **goal**: it applies R6–R9 and cleans up `+ 0`, `0 +`, `* 1`, `* 0`. The
components of `inl a + b • ε` come out as `a` and `b`. Placeholders: `{R : Type} [Semiring R] (a b : R)`.

| Before | After |
|---|---|
| `⊢ P (fst (inl a + b • ε)) (snd (inl a + b • ε))` | `⊢ P a b` |

After `simp`, what is left is an identity between numbers of `R`, such as `x * x = x ^ 2`: finish it with
`ring` (TACTIC_STATES, "Closing").

### Worked combinations (W1–W2, on objects that are not the exercise's)

**W1: a product of two different dual numbers,** `(inl a + ε) * (inl b + ε) = inl (a * b) + (b + a) • ε`.
`ext` (R3) gives the two component goals:

```lean-goal
⊢ fst ((inl a + ε) * (inl b + ε)) = fst (inl (a * b) + (b + a) • ε)
⊢ snd ((inl a + ε) * (inl b + ε)) = snd (inl (a * b) + (b + a) • ε)
```

The first closes with R4 then `simp`; the second is W2.

**W2: the ε-coefficient one step at a time.** R5 (the product rule), then R10, then `ring`, since `simp`
leaves `a + b` against the stated `b + a`:

```lean-goal
⊢ ((inl a + ε) * (inl b + ε)).snd = b + a
⊢ fst (inl a + ε) * (inl b + ε).snd + snd (inl a + ε) * (inl b + ε).fst = b + a
⊢ a + b = b + a
```

---

## Traps

- **`snd_mul` is ambiguous.** With `open DualNumber TrivSqZeroExt`, the bare name `snd_mul` means both
  `DualNumber.snd_mul` (R5, the product-rule form) and `TrivSqZeroExt.snd_mul` (a general form with a
  `MulOpposite.op` factor), and `rw [snd_mul]` fails with "Ambiguous term". Write `DualNumber.snd_mul`.
  `fst_mul` has only one meaning, but writing `TrivSqZeroExt.fst_mul` in full does no harm.
- **The product lemmas need a product.** R4 and R5 do not match `d ^ 2`; turn the square into `d * d` with
  R2 first.
- **`simp` alone also closes both components.** It knows `TrivSqZeroExt.snd_pow`,
  `snd (d ^ n) = n • fst d ^ (n - 1) • snd d`: the power rule. The product-rule route is the lesson here
  because the forward-mode AD medium (M265) meets products of arbitrary dual numbers, not powers.
- **No `<;>` chains after `ext` here.** `ext <;> simp [pow_two] <;> ring` compiles but warns
  "Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice" (`linter.unnecessarySeqFocus`): `simp` closes the
  real-part goal, so `ring` runs on one goal only. Use one `·` block per goal.
- `ε` is notation from `open DualNumber`; without the `open`, write `DualNumber.eps`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `ε * ε` → `0` | `rw [DualNumber.eps_mul_eps]` | R1 |
| `d ^ 2` → `d * d` | `rw [pow_two]` | R2 |
| dual-number equation → real part and ε-coefficient | `ext`, then one `·` per goal | R3 |
| real part of a product | `rw [TrivSqZeroExt.fst_mul]` | R4 |
| ε-coefficient of a product (product rule) | `rw [DualNumber.snd_mul]` | R5 |
| components of `+`, `inl`, `ε`, `•` | `simp` (or R6–R9 by name) | R6–R10 |
| `c • a` between numbers → `c * a` | `rw [smul_eq_mul]` | R9 |
| the identity of numbers that is left | `ring` | TACTIC_STATES |
| see the state | infoview | |
