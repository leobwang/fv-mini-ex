# E188 · The sup norm on value functions: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** value functions `S → ℝ` over a finite set of
states, and Mathlib's sup norm on functions.

## How to read an entry

Each entry is one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{ι : Type}` is any type. A bracket such as `[Fintype ι]`
  is a requirement on `ι` (a *type class*). Each entry says which familiar types meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `[Fintype S]` | `S` has finitely many elements (here: the states) |
| `V : S → ℝ`, `V s` | a value function, and its value at the state `s` |
| `V - W` | the function whose value at `s` is `V s - W s` |
| `\|x\|` | the absolute value of the real number `x` |
| `‖x‖` with `x : ℝ` | the norm of a real number, equal to `\|x\|` (R1) |
| `‖V‖` with `V : S → ℝ` | the sup norm: the largest `\|V s\|`, or `0` if `S` is empty |

---

## Part 1 · `coord_le`

Statement: at every state `s`, `|V s - W s| ≤ ‖V - W‖`. Route: absolute value → norm (R1), two entries → one
entry of `V - W` (R2), then the library bound (R3).

**R1 · `rw [Real.norm_eq_abs]`** changes the **goal**. The lemma is `‖x‖ = |x|`; `←` uses it right to left.
Placeholders: `(x : ℝ)`.

| Step | Before | After |
|---|---|---|
| `rw [Real.norm_eq_abs]` | `⊢ P ‖x‖` | `⊢ P \|x\|` |
| `rw [← Real.norm_eq_abs]` | `⊢ P \|x\|` | `⊢ P ‖x‖` |

**R2 · `rw [← Pi.sub_apply]`** changes the **goal**. The lemma is `(f - g) i = f i - g i`, and right to left it
turns a difference of two entries into one entry of `f - g`. Placeholders:
`{ι α : Type} [Sub α] (f g : ι → α) (i : ι)` (α has `-`; `ℝ` qualifies).

| Before | After |
|---|---|
| `⊢ P (f i - g i)` | `⊢ P ((f - g) i)` |

**R3 · `norm_le_pi_norm f i`** is a proof of `‖f i‖ ≤ ‖f‖`: one entry is at most the sup norm. With `have` it
changes the **context**. If the goal already has this form, `exact norm_le_pi_norm f i` **closes** it.
Placeholders: `{ι : Type} [Fintype ι] (f : ι → ℝ) (i : ι)`, and `(Q : Prop)` for any goal.

| Before | After `have h := norm_le_pi_norm f i` |
|---|---|
| `⊢ Q` | `h : ‖f i‖ ≤ ‖f‖ ⊢ Q` |

---

## Part 2 · `norm_le_of_coord`

Statement: if `0 ≤ c` and `|V s| ≤ c` at every state `s`, then `‖V‖ ≤ c`. Route: one inequality per state (R4),
then norm → absolute value (R1), which is the hypothesis `h`.

**R4 · `rw [pi_norm_le_iff_of_nonneg hr]`** changes the **goal**. The lemma is
`0 ≤ r → (‖f‖ ≤ r ↔ ∀ i, ‖f i‖ ≤ r)`, and `hr : 0 ≤ r` proves its hypothesis. Placeholders:
`{ι : Type} [Fintype ι] (f : ι → ℝ) (r : ℝ) (hr : 0 ≤ r)`.

| Before | After |
|---|---|
| `⊢ ‖f‖ ≤ r` | `⊢ ∀ (i : ι), ‖f i‖ ≤ r` |

### Worked combinations (W1–W3, on the vector `(2, -3)`)

**W1: an upper bound.** `‖![2, -3]‖ ≤ 3` by R4, `intro i` and R1. Then `fin_cases i` gives one goal per entry,
and `norm_num` closes each. The first three steps give the states below. Lean prints the index type `Fin 2` as
`Fin (Nat.succ 1)` here.

```lean-goal
⊢ ∀ (i : Fin (Nat.succ 1)), ‖![2, -3] i‖ ≤ 3
⊢ ‖![2, -3] i‖ ≤ 3
⊢ |![2, -3] i| ≤ 3
```

**W2: a lower bound.** `3 ≤ ‖![2, -3]‖` by R3 at the index `1`, then R1 in the hypothesis
(`rw [Real.norm_eq_abs] at h`). `norm_num at h` then evaluates `|-3|`:

| Before | After `norm_num at h` |
|---|---|
| `h : \|![2, -3] 1\| ≤ ‖![2, -3]‖ ⊢ 3 ≤ ‖![2, -3]‖` | `h : 3 ≤ ‖![2, -3]‖ ⊢ 3 ≤ ‖![2, -3]‖` |

So the norm is exactly 3. The Euclidean length would be `√13`.

**W3: why R4 needs `0 ≤ r`.** A function on `Fin 0` has no entries, so "every entry is at most `-1`" holds, but
its norm is `0`, which is not at most `-1`.

---

## Traps

- `norm_le_pi_norm` is stated with `‖f i‖`. A goal or hypothesis with `|f i|` needs R1 first if the next tactic
  compares text: after `have h := norm_le_pi_norm (V - W) s`, `linarith` fails on `|V s - W s| ≤ ‖V - W‖`, because it
  treats `‖(V - W) s‖` and `|V s - W s|` as unrelated numbers.
- Name the function: `exact norm_le_pi_norm (V - W) s`. With `_` in place of `V - W`, Lean cannot guess it from
  `|V s - W s|` and reports "typeclass instance problem is stuck".
- `rw [norm_le_pi_norm f i]` is an error: the lemma is an inequality, and `rw` needs `=` or `↔`.
- After R4 the goal starts with `∀`. `rw [Real.norm_eq_abs]` does not find `‖V i‖` under it, so do `intro s` first.
- `rw [pi_norm_le_iff_of_nonneg]` without `hc` works, but adds the goal `0 ≤ c`.
- `‖V‖` is not the Euclidean length `√(∑ s, V s ^ 2)`. Functions `S → ℝ` always carry the sup norm in Mathlib.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `\|x\|` → `‖x‖` | `rw [← Real.norm_eq_abs]` | R1 |
| `‖x‖` → `\|x\|` | `rw [Real.norm_eq_abs]` | R1 |
| `f i - g i` → `(f - g) i` | `rw [← Pi.sub_apply]` | R2 |
| `‖f i‖ ≤ ‖f‖` | `norm_le_pi_norm f i` | R3 |
| `‖f‖ ≤ r` → a bound per entry | `rw [pi_norm_le_iff_of_nonneg hr]` | R4 |
