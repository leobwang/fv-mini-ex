# E186 · Pinhole camera: back-projection at known depth: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** points as functions `Fin 3 → ℝ`, the pinhole
camera model in the camera's own frame, and `field_simp` for equations with fractions.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `C` is "the rest of your goal" (`C : α → Prop`). The step changes only the part inside `C (…)`, wherever it
  sits in a larger goal. (Other cheatsheets call it `P`; here `P` is the exercise's point.)
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[AddGroup α]`
  is a requirement on `α` (a *type class*). Each entry says which familiar types meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin 3 → ℝ` | a point with three real coordinates, counted from 0 |
| `P 0`, `P 1`, `P 2` | the x, y and z coordinates of `P`. The camera looks along z, so `P 2` is the depth |
| `![a, b, c]` | the vector with entries `a`, `b`, `c` |
| `ℝ × ℝ`, `uv.1`, `uv.2` | a pair of reals (here a pixel) and its two components |
| `K.f`, `K.cx`, `K.cy` | the fields of the structure `K`: focal length and image centre, in pixels |
| `(fun i => i) ⟨0, ⋯⟩` | the index `0`, printed this way after `fin_cases` |
| `case «0»` | the goal for coordinate 0 |

---

## Part 1 · `backproject_project`

Statement: if `K.f ≠ 0` and `P 2 ≠ 0`, then projecting `P` to a pixel and back-projecting that pixel at depth
`P 2` gives `P`. Route: one goal per coordinate (R1, R2) → unfold and tidy (R3–R6) → clear fractions (R7).

### Equation between points → coordinates

**R1 · `ext i`** changes the **goal and the context**. It uses `funext`: two functions are equal when they
agree at every argument, and a vector is a function of its index. Placeholders:
`{α : Type} (v w : Fin 3 → α)`.

| Before | After |
|---|---|
| `⊢ v = w` | `i : Fin 3 ⊢ v i = w i` |

**R2 · `fin_cases i`** changes the **goal list and the context**. `i` leaves the context, and there is one goal
for each value `0, 1, 2`. Placeholders: `(C : Fin 3 → Prop)`.

| Before | After |
|---|---|
| `i : Fin 3 ⊢ C i` | `⊢ C ((fun i => i) ⟨0, ⋯⟩)`, `⊢ C ((fun i => i) ⟨1, ⋯⟩)`, `⊢ C ((fun i => i) ⟨2, ⋯⟩)` |

### Evaluating one coordinate

`simp` applies R4–R6 by itself. Pass it the names of the definitions to unfold (R3).

**R3 · `simp only [g]`** changes the **goal**: it replaces a defined function, applied to its arguments, by its
body. Placeholders: `g` defined by `def g (a b : ℝ) : ℝ × ℝ := (a + b, a * b)`, and `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ C (g a b)` | `⊢ C (a + b, a * b)` |

**R4 · `simp only []`** changes the **goal**: a component of an explicit pair becomes that component. The empty
list means "no lemmas, only evaluate"; plain `simp` does it too. Placeholders:
`{α β : Type} (a : α) (b : β) (C : α → β → Prop)`.

| Before | After |
|---|---|
| `⊢ C (a, b).1 (a, b).2` | `⊢ C a b` |

**R5 · entry of a vector literal, by `simp`** changes the **goal**. `simp` uses `Matrix.cons_val_…` for this
without being told. Placeholders: `{α : Type} (a b c : α)`.

| Before | After |
|---|---|
| `⊢ C (![a, b, c] 1)` | `⊢ C b` |

**R6 · `add_sub_cancel_right`** changes the **goal**. The lemma is `a + b - b = a`. Placeholders:
`{α : Type} [AddGroup α] (a b : α)` (α has `+`, `0` and `-`; `ℝ` qualifies).

| Before | After |
|---|---|
| `⊢ C (a + b - b)` | `⊢ C a` |

### Fractions

**R7 · `field_simp`** changes the **goal**: it cancels common factors and multiplies out denominators. It
cancels `b` only if it can show `b ≠ 0`, and it finds a hypothesis `hb : b ≠ 0` in the context by itself. If
both sides become the same, it **closes** the goal. Placeholders: `(a b c : ℝ) (hb : b ≠ 0)`.

| Before | After |
|---|---|
| `⊢ a / b = c` | `⊢ a = b * c` |
| `⊢ b * (a / b) = a` | no goals |

### Worked combinations (W1–W2, on a sensor that is not the exercise's camera)

**W1: undoing a gain and an offset.** `enc k o v = (v 0 / k + o, v 1 / k + o)` turns two readings into a pair,
and `dec k o w = ![k * (w.1 - o), k * (w.2 - o)]` turns it back. The claim is `dec k o (enc k o v) = v` for
`k ≠ 0`. After `ext i` and `fin_cases i` (R1, R2), `all_goals simp [dec, enc]` (R3–R6) leaves

```lean-goal
⊢ k * (v 0 / k) = v 0
⊢ k * (v 1 / k) = v 1
```

and `all_goals field_simp` (R7) closes both.

**W2: why `≠ 0` is needed.** Lean defines `a / 0 = 0` (the lemma `div_zero`), so `0 * (5 / 0)` is not `5`.
`rw [div_zero]` shows it:

```lean-goal
⊢ 0 * (5 / 0) ≠ 5
⊢ 0 * 0 ≠ 5
```

---

## Traps

- Depth means the z coordinate `P 2`, not the length of the ray from the camera to the point. A depth camera
  reports the first, a laser range finder the second. `backproject` with the ray length gives a wrong point off the optical axis.
- `field_simp` straight after `fin_cases` leaves `backproject K (project K P) (P 2) …` in place: it does not
  unfold your definitions. Use `simp` with their names first (R3).
- `simp` without `ext` and `fin_cases` stops at an equation `![…, …, P 2] = P` between whole vectors.
- `ring` does not close the last two goals: it does not know `P 2 * (P 2)⁻¹ = 1`, which needs `P 2 ≠ 0`.
- `t1 ; t2` runs `t2` on the first goal only. After `fin_cases`, use `<;>` or `all_goals`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| vector equation → one coordinate | `ext i` | R1 |
| one goal per index | `fin_cases i` | R2 |
| unfold definitions | `simp only [g]` | R3 |
| `(a, b).1` → `a` | `simp only []` or `simp` | R4 |
| entry of `![a, b, c]` | `simp` | R5 |
| `a + b - b` → `a` | `simp` or `rw [add_sub_cancel_right]` | R6 |
| R3–R6 in every goal at once | `all_goals simp [names]` | W1 |
| clear denominators, given `hb : b ≠ 0` | `field_simp` | R7 |
