# E161 · Saturation keeps a command in range: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `rw`, `exact`, `apply` and `constructor`.
**New here:** `max` and `min` on the reals, closed intervals `Set.Icc`, and the saturation function of
the control topic:

- **Commands and limits are real numbers** (`ℝ`), never `Float`. A *controller* computes a command
  `u`; the *actuator* is the device that carries it out, and it can only deliver values from `lo` to
  `hi`.
- **Saturation** is `sat lo hi u = max lo (min hi u)`. The limits come first, so `sat lo hi` is a
  function of the command alone.
- **`lo ≤ hi` is a hypothesis of a theorem, not part of the definition.** `sat` is defined for any
  limits, but it is meant to be used with `lo ≤ hi`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`exact`/`apply`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- `{α : Type} [LinearOrder α]` is any type whose elements can all be compared with `≤` (a *type
  class*); `[Preorder α]` asks for less, a reflexive and transitive `≤`. `ℝ`, `ℤ` and `ℕ` meet both.
- The guide's `capped cap x = min cap x` (a price `x` limited from above by `cap`) plays the role of
  `sat`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `sat lo hi u` | the command `u` after saturation; its body is `max lo (min hi u)` |
| `max a b`, `min a b` | the larger, the smaller of `a` and `b` |
| `Set.Icc lo hi` | the closed interval from `lo` to `hi`, both ends included (`I` interval, `c` closed on the left, `c` closed on the right) |
| `x ∈ Set.Icc lo hi` | `lo ≤ x ∧ x ≤ hi` |
| `case left`, `case right` | the two goals after `constructor` on an `∧` |
| `case h₁`, `case h₂` | the two goals after `apply max_le`: first argument, second argument |

---

## Part 1 · `sat_mem_Icc`

Statement: if `lo ≤ hi`, then `sat lo hi u ∈ Set.Icc lo hi` for every command `u`. Whatever the
controller asks for, the actuator receives a value it can deliver.

**R1 · `unfold D`** changes the **goal**: the defined name `D` is replaced by its body, with the
arguments filled in. Placeholders: `(cap x : ℝ) (P : ℝ → Prop)`, with the guide's `capped`.

| Before | After |
|---|---|
| `⊢ P (capped cap x)` | `⊢ P (min cap x)` |

**R2 · `rw [Set.mem_Icc]`** changes the **goal**: membership in a closed interval becomes two
inequalities. The lemma is `Set.mem_Icc : x ∈ Set.Icc a b ↔ a ≤ x ∧ x ≤ b`. Placeholders:
`{α : Type} [Preorder α] (a b x : α)`.

| Before | After |
|---|---|
| `⊢ x ∈ Set.Icc a b` | `⊢ a ≤ x ∧ x ≤ b` |

**R3 · `exact le_max_left a b`** **closes** the goal. The lemma is `le_max_left a b : a ≤ max a b`.
Placeholders: `{α : Type} [LinearOrder α] (a b : α)`. `exact le_max_left _ _` also works: Lean fills
each `_` from the goal.

| Before | After |
|---|---|
| `⊢ a ≤ max a b` | no goals |

**R4 · `apply max_le`** changes the **goal list**: to bound a `max` from above, bound each argument.
The lemma is `max_le : a ≤ c → b ≤ c → max a b ≤ c`. Placeholders:
`{α : Type} [LinearOrder α] (a b c : α)`.

| Before | After |
|---|---|
| `⊢ max a b ≤ c` | `⊢ a ≤ c`, `⊢ b ≤ c` |

If you already have both proofs, `exact max_le hac hbc` does it in one step.

**R5 · `exact min_le_left a b`** **closes** the goal. The lemma is `min_le_left a b : min a b ≤ a`.
Placeholders: `{α : Type} [LinearOrder α] (a b : α)`.

| Before | After |
|---|---|
| `⊢ min a b ≤ a` | no goals |

**W1 · a `max` alone lands in an interval** (guide W1), given `hab : a ≤ b` and `hxb : x ≤ b`: R2,
`constructor`, R3 for the left goal, R4 for the right one.

```lean-goal
⊢ max a x ∈ Set.Icc a b
⊢ a ≤ max a x ∧ max a x ≤ b
⊢ a ≤ max a x
⊢ max a x ≤ b
```

---

## Part 2 · `sat_eq_self`

Statement: if `u ∈ Set.Icc lo hi`, then `sat lo hi u = u`. Saturation does not touch a command that the
actuator can already deliver. No hypothesis `lo ≤ hi` is needed: it follows from `lo ≤ u ≤ hi`.

**R6 · `rw [Set.mem_Icc] at hx`** changes the **context**: the lemma of R2, applied to a hypothesis.
Placeholders: `{α : Type} [Preorder α] (a b x : α) (G : Prop)`.

| Before | After |
|---|---|
| `hx : x ∈ Set.Icc a b ⊢ G` | `hx : a ≤ x ∧ x ≤ b ⊢ G` |

**R7 · `obtain ⟨h₁, h₂⟩ := h`** changes the **context**: a hypothesis `A ∧ B` is replaced by its two
halves. Placeholders: `(A B G : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ⊢ G` | `h₁ : A, h₂ : B ⊢ G` |

**R8 · `rw [min_eq_right hba]`** changes the **goal**. The lemma is `min_eq_right : b ≤ a → min a b = b`:
when the second (right) argument is the smaller one, the `min` is that argument. Placeholders:
`{α : Type} [LinearOrder α] (a b : α) (hba : b ≤ a)`.

| Before | After |
|---|---|
| `⊢ P (min a b)` | `⊢ P b` |

**R9 · `rw [max_eq_right hab]`** changes the **goal**. The lemma is `max_eq_right : a ≤ b → max a b = b`:
when the right argument is the larger one, the `max` is that argument. Placeholders:
`{α : Type} [LinearOrder α] (a b : α) (hab : a ≤ b)`.

| Before | After |
|---|---|
| `⊢ P (max a b)` | `⊢ P b` |

**W2 · a price already below the cap is unchanged** (guide W2): R6 and R7 change
only the context, to `h₁ : 0 ≤ x` and `h₂ : x ≤ cap`; then R1 and R8. After R8 the goal is
`x = x`, which `rw` closes by itself.

```lean-goal
⊢ capped cap x = x
⊢ min cap x = x
```

---

## Traps

- `rw [min_eq_right h₂]` before `unfold sat` fails with "Did not find an occurrence of the pattern":
  `rw` does not look inside the name `sat`. Unfold first (R1).
- Remove the `min` before the `max`. `rw [max_eq_right h₁]` as the first rewrite looks for `max lo u`,
  but the goal still has `max lo (min hi u)`.
- `left` and `right` in `min_eq_right`, `max_eq_right`, `le_max_left` and `min_le_left` say which
  **argument** is meant, not which side of the equation.
- Without `lo ≤ hi` the first theorem is false: `sat 1 0 5 = 1`, and `1` is not in `Set.Icc 1 0`, which
  is empty.
- `simp [sat]` alone does not finish either theorem: it stops at `lo ≤ hi` in the first (it does not use
  `h` by itself) and at `max lo (min hi u) = u` in the second.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| replace `sat` by its body | `unfold sat` | R1 |
| `x ∈ Set.Icc a b` → `a ≤ x ∧ x ≤ b` in the goal | `rw [Set.mem_Icc]` | R2 |
| the same in a hypothesis | `rw [Set.mem_Icc] at hx` | R6 |
| split a goal `A ∧ B` | `constructor` | TACTIC_STATES |
| split a hypothesis `A ∧ B` | `obtain ⟨h₁, h₂⟩ := h` | R7 |
| `a ≤ max a b` / `min a b ≤ a` | `exact le_max_left _ _` / `exact min_le_left _ _` | R3, R5 |
| `max a b ≤ c` | `apply max_le` | R4 |
| `min a b → b` when `b ≤ a` | `rw [min_eq_right hba]` | R8 |
| `max a b → b` when `a ≤ b` | `rw [max_eq_right hab]` | R9 |
| see the state | infoview | |
