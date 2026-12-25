# E155 · The risk-neutral probability of a binomial step: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** the conventions of the quantitative-finance
topic (topic 18) for binomial models: the up factor `u`, the down factor `d` and the per-period rate `r`
are real numbers with `d < u`, the bond's gross return is `1 + r`, and the risk-neutral up probability is
the frozen definition `q r u d = (1 + r - d) / (u - d)`. It lies between 0 and 1 exactly when
`d ≤ 1 + r ≤ u`; otherwise it is only a weight, for example `q 2 2 1 = 2`. The replication, CRR and American-call problems of
topic 18 reuse exactly this `q`. Also new: `noncomputable def`, getting `x ≠ 0` from a strict inequality,
and clearing denominators with `field_simp`.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`, or `P : Prop` when the step only changes the context).
  The step changes only the part inside `P (…)`, wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[Field K]` is a
  requirement on the type (a *type class*). Each entry says which familiar types meet it; `ℝ` meets all of
  them here.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `u`, `d` | the up and down factors: after one period the stock price `s` is `u * s` or `d * s` |
| `r` | the riskless interest rate per period; one unit in the bond grows to `1 + r` |
| `q r u d` | the risk-neutral up probability `(1 + r - d) / (u - d)`; the down probability is `1 - q r u d` |
| `q r u d * u + (1 - q r u d) * d` | the expected gross stock return when up has weight `q` and down has weight `1 - q` |
| `noncomputable def` | a definition Lean can reason about but not run (real division cannot be computed) |
| `a / b` | real division. In Lean `a / 0 = 0`, so facts about `/` usually need `b ≠ 0` |
| `a ≠ b` | `¬ (a = b)` |
| `hab.ne'` | the lemma `LT.lt.ne'` applied to `hab : a < b`; the dot picks the lemma from the type of `hab` |

---

## Part 1 · `risk_neutral_probability`

Statement: for reals `r`, `u`, `d` with `d < u`, `q r u d * u + (1 - q r u d) * d = 1 + r`. Under the
risk-neutral weights the stock earns, on average, exactly the riskless return: this is what makes the
discounted stock price a martingale, and it is the equation `q` is defined to solve. The proof is algebra
once the fraction `q` is cleared; the work is giving `field_simp` the fact `u - d ≠ 0`.

### Opening a definition

**R1 · `unfold D`** changes the **goal**: every occurrence of the named definition is replaced by its
body. Placeholders: `(x : ℝ)`, with the guide's `noncomputable def half (x : ℝ) : ℝ := x / 2`.

| Before | After `unfold half` |
|---|---|
| `⊢ P (half x)` | `⊢ P (x / 2)` |

### A nonzero denominator from a strict inequality

**R2 · `hab.ne'`** changes the **context** (inside `have`). The lemma is `LT.lt.ne' : a < b → b ≠ a`: a strict
inequality gives a disequality with the sides swapped (`hab.ne` gives `a ≠ b`). Placeholders:
`{α : Type} [Preorder α] (a b : α) (hab : a < b)`; `[Preorder α]` means `α` has `≤` and `<`, as `ℝ`, `ℚ`,
`ℤ` and `ℕ` do.

| Before | After `have hne : b ≠ a := hab.ne'` |
|---|---|
| `hab : a < b ⊢ P` | `hne : b ≠ a ⊢ P` |

**R3 · `sub_ne_zero.2`** changes the **context** (inside `have`). The lemma is
`sub_ne_zero : a - b ≠ 0 ↔ a ≠ b`; `.2` (also written `.mpr`) uses the iff right to left, turning
`a ≠ b` into `a - b ≠ 0`. Placeholders: `{G : Type} [AddGroup G] (a b : G) (hab : a ≠ b)`;
`[AddGroup G]` means `G` has `+`, `0` and `-`, as `ℝ`, `ℚ` and `ℤ` do (not `ℕ`). Chained with R2:
`sub_ne_zero.2 hdu.ne'` turns `hdu : d < u` into `u - d ≠ 0` in one term.

| Before | After `have hsub : a - b ≠ 0 := sub_ne_zero.2 hab` |
|---|---|
| `hab : a ≠ b ⊢ P` | `hsub : a - b ≠ 0 ⊢ P` |

### Clearing denominators

**R4 · `field_simp`** changes the **goal**: for every denominator it can prove nonzero (from a hypothesis
`hb : b ≠ 0` in the context, or because it is a nonzero numeral), it multiplies both sides of the equation by
it and simplifies, so no division by it is left. What remains is usually an identity of `+`, `-`, `*` that
`ring` closes; sometimes `field_simp` closes the goal itself (W1). The exact arrangement of the result (`b * c`
vs `c * b`) is `field_simp`'s choice, so finish with `ring` rather than `exact`. Placeholders:
`{K : Type} [Field K] (a b c : K) (hb : b ≠ 0)`; `[Field K]` means `K` has `+ - * /` with the usual laws, as
`ℝ`, `ℚ` and `ℂ` do.

| Before | After |
|---|---|
| `hb : b ≠ 0 ⊢ a / b + c = 1` | `⊢ a + b * c = b` |

**W1: R1, `have`, R4 on a discount factor.** `disc r x = x / (1 + r)` discounts `x` by one period, and with
`hr : 0 < 1 + r` the fact `1 + r ≠ 0` is `hr.ne'` (R2 with `0 < 1 + r`). After `unfold disc` the goal is the
one below, and `field_simp` closes it on its own:

```lean-goal
⊢ disc r (s * (1 + r)) = s
⊢ s * (1 + r) / (1 + r) = s
```

**W2: R1, R2 → R3, R4, then `ring` on an interpolation weight.** `w a b x = (x - a) / (b - a)` with `a < b`.
The goal `1 - w a b x = (b - x) / (b - a)` is opened by `unfold w`, `have h : b - a ≠ 0 := sub_ne_zero.2 hab.ne'`
supplies the nonzero denominator, `field_simp` multiplies through by `b - a`, and `ring` closes the rest:

```lean-goal
⊢ 1 - w a b x = (b - x) / (b - a)
⊢ 1 - (x - a) / (b - a) = (b - x) / (b - a)
⊢ b - a - (x - a) = b - x
```

---

## Traps

- **`field_simp` without `u - d ≠ 0` in the context** does not fail: it only rearranges the goal and leaves
  both divisions by `u - d`, and then `ring` fails. `d < u` is not enough; it needs the `≠ 0` form (R2 → R3).
- **Open `q` first.** `field_simp` does not unfold `q r u d`, so without R1 it treats `q r u d` as an unknown
  number and `ring` is left with `q r u d * u - q r u d * d + d = 1 + r`.
- **`hdu.ne` gives `d ≠ u`**, the wrong way round for `u - d`. Use `hdu.ne'` (R2), or `sub_ne_zero.2 hdu.ne`
  would prove `d - u ≠ 0`, which `field_simp` cannot use for `u - d`.
- **`ring` alone fails on the unfolded goal.** It treats `(u - d)⁻¹` as an unknown and cannot cancel it against
  `u - d`; that cancellation is `field_simp`'s job.
- **Why `d < u`?** If `u = d` then `u - d = 0`, Lean's `x / 0 = 0` makes `q r u d = 0`, and the statement
  becomes `d = 1 + r`, false in general.
- `grind` and `try?` are banned: `grind` closes the goal after unfolding `q`, which skips the lesson.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| open the definition | `unfold q` | R1 |
| `a < b` → `b ≠ a` | `hab.ne'` | R2 |
| `a ≠ b` → `a - b ≠ 0` | `sub_ne_zero.2 hab` | R3 |
| `d < u` → `u - d ≠ 0` in the context | `have h : u - d ≠ 0 := sub_ne_zero.2 hdu.ne'` | R2, R3 |
| clear denominators known to be `≠ 0` | `field_simp` | R4 |
| close a polynomial identity | `ring` | TACTIC_STATES |
| see the state | infoview | |
