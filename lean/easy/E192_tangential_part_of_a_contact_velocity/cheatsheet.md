# E192 · The tangential part of a contact velocity: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** vectors in the plane as
`EuclideanSpace ℝ (Fin 2)`, Mathlib's real inner product `⟪a, b⟫_ℝ`, and the norm `‖a‖`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `E` with `[NormedAddCommGroup E] [InnerProductSpace ℝ E]` is any
  real vector space with a dot product and the length that comes from it. `V2` qualifies.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `V2` | short for `EuclideanSpace ℝ (Fin 2)`: vectors in the plane, with the usual dot product and length |
| `⟪a, b⟫_ℝ` | the inner (dot) product of `a` and `b`, a real number. The `_ℝ` names the scalars |
| `‖a‖` | the length (norm) of `a`; `‖a‖ = 1` says `a` is a unit vector |
| `r • a` | the number `r` times the vector `a` |
| `⟪n, v⟫_ℝ • n` | the part of `v` along the unit normal `n` |
| `tangential n v` | `v - ⟪n, v⟫_ℝ • n`: the part of `v` along the contact surface |

The notation `⟪a, b⟫_ℝ` needs the line `open scoped InnerProductSpace`, which the exercise already has.

---

## Part 1 · `inner_tangential_eq_zero`

Statement: if `‖n‖ = 1`, then `⟪n, tangential n v⟫_ℝ = 0`: the tangential velocity has no component along the
normal. Route: unfold (R1) → expand the inner product (R2, R3) → use the unit length (R4, R5) → algebra (R6).

### Unfolding a definition

**R1 · `rw [g]`** changes the **goal**: it replaces a defined function, applied to its arguments, by its body.
Placeholders: `g` defined by `def g (x y : ℝ) : ℝ := x + 2 * y`, and `(x y : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (g x y)` | `⊢ P (x + 2 * y)` |

### Expanding an inner product

**R2 · `rw [inner_sub_right]`** changes the **goal**. The lemma is `⟪a, b - c⟫_ℝ = ⟪a, b⟫_ℝ - ⟪a, c⟫_ℝ`; "right"
means the difference is in the second slot. Placeholders: `(a b c : E)`.

| Before | After |
|---|---|
| `⊢ P ⟪a, b - c⟫_ℝ` | `⊢ P (⟪a, b⟫_ℝ - ⟪a, c⟫_ℝ)` |

**R3 · `rw [inner_smul_right]`** changes the **goal**. The lemma is `⟪a, r • b⟫_ℝ = r * ⟪a, b⟫_ℝ`: a number comes
out of the second slot, and `•` (number times vector) becomes `*` (number times number). Placeholders:
`(a b : E) (r : ℝ)`. The number `r` may itself be an inner product.

| Before | After |
|---|---|
| `⊢ P ⟪a, r • b⟫_ℝ` | `⊢ P (r * ⟪a, b⟫_ℝ)` |

### From inner product to norm

**R4 · `rw [real_inner_self_eq_norm_sq]`** changes the **goal**. The lemma is `⟪a, a⟫_ℝ = ‖a‖ ^ 2`. It needs the
same vector in both slots. Placeholders: `(a : E)`.

| Before | After |
|---|---|
| `⊢ P ⟪a, a⟫_ℝ` | `⊢ P (‖a‖ ^ 2)` |

**R5 · `rw [ha]`** changes the **goal**: a hypothesis `ha : ‖a‖ = r` replaces the norm by its known value.
Placeholders: `(a : E) (r : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (‖a‖ ^ 2)` | `⊢ P (r ^ 2)` |

### Finishing

**R6 · `ring`** **closes** an equation that holds for all real numbers. It treats each inner product as an
unknown number, and it does not use hypotheses. Placeholders: `(a b : E)`.

| Before | After |
|---|---|
| `⊢ ⟪a, b⟫_ℝ * 2 ^ 2 - 4 * ⟪a, b⟫_ℝ = 0` | no goals |

### Worked combination (W1, on vectors that are not the exercise's)

**W1: a vector of length 2 against `3 • a - b`.** Given `ha : ‖a‖ = 2`, apply R2, R3, R4, R5. The goal goes
through these states, and `ring` (R6) closes the last one:

```lean-goal
⊢ ⟪a, 3 • a - b⟫_ℝ = 12 - ⟪a, b⟫_ℝ
⊢ ⟪a, 3 • a⟫_ℝ - ⟪a, b⟫_ℝ = 12 - ⟪a, b⟫_ℝ
⊢ 3 * ⟪a, a⟫_ℝ - ⟪a, b⟫_ℝ = 12 - ⟪a, b⟫_ℝ
⊢ 3 * ‖a‖ ^ 2 - ⟪a, b⟫_ℝ = 12 - ⟪a, b⟫_ℝ
⊢ 3 * 2 ^ 2 - ⟪a, b⟫_ℝ = 12 - ⟪a, b⟫_ℝ
```

---

## Traps

- `rw [inner_sub_right]` before R1 fails: `rw` does not see the `-` hidden inside `tangential n v`.
- `ring` straight after R4 fails. It does not read `hn`, so it cannot know `‖n‖ = 1`; `rw [hn]` first.
- `‖n‖ = 1` is needed. For any other length, `v - ⟪n, v⟫_ℝ • n` has normal part `⟪n, v⟫_ℝ * (1 - ‖n‖ ^ 2)`.
- The order inside `⟪n, v⟫_ℝ` matters to `rw`. `⟪v, n⟫_ℝ` is the same number but different text;
  `real_inner_comm` swaps the two.
- `inner_sub_left` and `inner_smul_left` are for the first slot. Here the first slot is just `n`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a definition `g` | `rw [g]` | R1 |
| inner product of a difference | `rw [inner_sub_right]` | R2 |
| number out of an inner product | `rw [inner_smul_right]` | R3 |
| `⟪a, a⟫_ℝ` → `‖a‖ ^ 2` | `rw [real_inner_self_eq_norm_sq]` | R4 |
| use a known length `ha : ‖a‖ = r` | `rw [ha]` | R5 |
| finish the algebra | `ring` | R6 |
