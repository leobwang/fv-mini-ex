# M267 · Symmetric int8 quantization error is at most s/2: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `unfold` (E012), `have` (E021) and
`exact`. `omega` (R10) is E011, `linarith` (R8) is E035, `positivity` (R20) is E037 and `exact_mod_cast`
(R9) is E063; each is explained again here. M263 introduced the maximum `univ.sup' univ_nonempty f`,
`Finset.le_sup'` and rewriting with an earlier theorem; this problem reuses them. **New here:** Mathlib's
`round` (nearest integer) and its two error lemmas; moving between an integer `k : ℤ` and its cast
`↑k : ℝ`; the absolute-value lemmas `abs_div`, `abs_mul`, `abs_le`, `abs_of_pos`, `abs_sub_comm`; and the
clamp lemmas `min_eq_right`, `max_eq_right`.

Why it matters: int8 weight and activation quantization stores each real `x` as an integer code
`q = round (x / s)` clamped to `[-127, 127]` (the symmetric subset: `-128` is never produced, and there is
no zero-point offset), and reads it back as `s * q`. The absmax recipe picks `s = (max_i |v i|) / 127`, so the
largest entry maps to `±127`. Part 1 shows that the clamp never fires for inputs in range, Part 2 that the
round-trip error is at most half a grid step `s / 2`, and Part 3 that the absmax scale puts every entry in
range. All of it is over ℝ, never floats.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`, `have` or `exact`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before
and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : ℝ → Prop` or `P : ℤ → Prop`). The step changes only the part
  inside `P (…)`, wherever it sits in a larger goal. `G : Prop` is any goal; an entry that only adds a
  hypothesis shows the new hypothesis and leaves `⊢ G` alone.
- "no goals" means the tactic closed the goal.
- The guide's objects stand in for the exercise's:
  - `clip k = max (-7) (min 7 k)` (a 4-bit clamp) plays the clamp inside `quantize`, and it is the
    definition `unfold` opens (R1), as you will for `quantize`, `dequantize` and `absmaxScale`.
  - `y : ℝ` plays the scaled input `x / s`, and `k : ℤ` plays the code `round (x / s)`.
  - `7` and `8` play `127` and `128`; the scales `2` and `3` play `s`.
  - `fun j => |y j|` over `Fin (m + 1)` plays `fun i => |v i|` over `Fin (n + 1)`.
  - `F`, `G` with `hF` play an earlier theorem you rewrite with (R13) or apply (R22).
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `round y` | the integer nearest to `y : ℝ`, halves rounded up (`round y = ⌊y + 1 / 2⌋`); it has type `ℤ` |
| `↑(round y)`, `↑k` | that integer cast back into `ℝ`, so it can meet real numbers |
| `max (-127) (min 127 k)` | `k` clamped into `[-127, 127]` |
| `\|a\|` | the absolute value of `a` |
| `univ.sup' ⋯ fun i => \|v i\|` | `M = max_i \|v i\|`, the absmax of `v`; `⋯` hides the proof that there is an index |
| `(univ.sup' ⋯ fun i => \|v i\|) / 127` | the absmax scale `absmaxScale v`, once unfolded |
| `a / b` | real division; Lean defines `a / 0 = 0`, so lemmas that cancel a division ask for `b ≠ 0` or `0 < b` |

---

## Part 1 · `quantize_eq_round`

Statement: if `0 < s` and `|x| ≤ 127 * s`, then `quantize s x = round (x / s)`: the clamp does nothing.
The plan: `|x / s| ≤ 127`, so the rounded value `↑r` lies strictly between `-128` and `128` as a real; as an
integer, `r` is then in `[-127, 127]`, and `min 127 r = r`, `max (-127) r = r`.

### The scaled input is in range

**R1 · `unfold clip`** changes the **goal**: the defined name is replaced by its body. Placeholders:
`(k : ℤ)`.

| Before | After |
|---|---|
| `⊢ P (clip k)` | `⊢ P (max (-7) (min 7 k))` |

**R2 · `rw [abs_div]`** changes the **goal**. The lemma is `|a / b| = |a| / |b|`. Placeholders:
`(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P \|a / b\|` | `⊢ P (\|a\| / \|b\|)` |

**R3 · `rw [abs_of_pos hb]`** changes the **goal**. The lemma is `0 < b → |b| = b`. Placeholders:
`(b : ℝ) (hb : 0 < b)`.

| Before | After |
|---|---|
| `hb : 0 < b ⊢ P \|b\|` | `hb : 0 < b ⊢ P b` |

**R4 · `rw [div_le_iff₀ hc]`** changes the **goal**. The lemma is `0 < c → (a / c ≤ b ↔ a ≤ b * c)`:
multiply out a positive denominator. Placeholders: `(a b c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `hc : 0 < c ⊢ a / c ≤ b` | `hc : 0 < c ⊢ a ≤ b * c` |

**W1: the scale 2** (R2, R3 and R4 with `(by norm_num : (0 : ℝ) < 2)`, then `exact hx`):

```lean-goal
⊢ |x / 2| ≤ 7
⊢ |x| / |2| ≤ 7
⊢ |x| / 2 ≤ 7
⊢ |x| ≤ 7 * 2
```

The last goal is exactly the hypothesis `hx : |x| ≤ 7 * 2`. In the exercise the order `127 * s` in `hx`
matches what R4 produces, so `exact hx` closes it too.

### The rounded value is strictly between -128 and 128

**R5 · `rw [abs_le] at h`** changes the **context**. The lemma is `|a| ≤ b ↔ -b ≤ a ∧ a ≤ b`.
Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `h : \|a\| ≤ b ⊢ G` | `h : -b ≤ a ∧ a ≤ b ⊢ G` |

**R6 · `have h := round_le_add_half y`** changes the **context**: `round y` is at most `y + 1 / 2`.
Placeholders: `(y : ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : ↑(round y) ≤ y + 1 / 2 ⊢ G` |

**R7 · `have h := sub_half_lt_round y`** changes the **context**: `round y` is more than `y - 1 / 2`.
Placeholders: `(y : ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : y - 1 / 2 < ↑(round y) ⊢ G` |

**R8 · `linarith`** **closes** a goal that is a linear consequence of the hypotheses. It treats
`↑(round y)`, `|…|` and `univ.sup' ⋯ f` as unknowns, and it uses both halves of a hypothesis `A ∧ B`, so
`h` from R5 needs no splitting. Placeholders: `(y r : ℝ)`.

| Before | After |
|---|---|
| `h : -7 ≤ y ∧ y ≤ 7, hr : r ≤ y + 1 / 2 ⊢ r < 8` | no goals |

### From ℝ to ℤ, and the clamp

**R9 · `exact_mod_cast h`** **closes** an integer goal from the same fact about casts. `h : ↑k < 8` lives
in `ℝ`; the goal `k < 8` lives in `ℤ`. `exact_mod_cast` reads the numeral `8` in `h` as a cast too and
matches them. Placeholders: `(k : ℤ)`.

| Before | After |
|---|---|
| `h : ↑k < 8 ⊢ k < 8` | no goals |

**R10 · `omega`** **closes** a linear goal over `ℤ` or `ℕ` from hypotheses over `ℤ` or `ℕ`. Over the
integers, `k < 8` means `k ≤ 7`. It ignores real hypotheses, which is why R9 comes first. Placeholders:
`(k : ℤ)`.

| Before | After |
|---|---|
| `h : k < 8 ⊢ k ≤ 7` | no goals |

**R11 · `rw [min_eq_right h]`** changes the **goal**. The lemma is `b ≤ a → min a b = b`. Write
`rw [min_eq_right (by omega)]` to prove `b ≤ a` on the spot. Placeholders: `(a b : ℤ) (h : b ≤ a)`.

| Before | After |
|---|---|
| `⊢ P (min a b)` | `⊢ P b` |

**R12 · `rw [max_eq_right h]`** changes the **goal**. The lemma is `a ≤ b → max a b = b`. Placeholders:
`(a b : ℤ) (h : a ≤ b)`.

| Before | After |
|---|---|
| `⊢ P (max a b)` | `⊢ P b` |

**W2: a real in [-7, 7] rounds to a code below 8** (R5, R6, `have hup : (round y : ℝ) < 8 := by linarith`
(R8), then R9):

```lean-goal
⊢ round y < 8
```

| After R5 | After R6 and `hup` |
|---|---|
| `hy : -7 ≤ y ∧ y ≤ 7 ⊢ round y < 8` | `h1 : ↑(round y) ≤ y + 1 / 2, hup : ↑(round y) < 8 ⊢ round y < 8` |

**W3: the 4-bit clip is a no-op on codes strictly between -8 and 8** (R1, then R11 and R12, each with
`(by omega)`; the last `rw` closes `k = k` by itself):

```lean-goal
⊢ clip k = k
⊢ max (-7) (min 7 k) = k
⊢ max (-7) k = k
```

---

## Part 2 · `quantize_error`

Statement: if `0 < s` and `|x| ≤ 127 * s`, then `|dequantize s (quantize s x) - x| ≤ s / 2`. Part 1 turns
the code into `r = round (x / s)`. Then `s * ↑r - x = s * (↑r - x / s)`, and `|↑r - x / s| ≤ 1 / 2`.

**R13 · `rw [hF a ha]`** changes the **goal**. `hF : ∀ c, 0 < c → F c = G c` is an equation with a
hypothesis; giving the argument `a` and the proof `ha : 0 < a` picks the instance, and every `F a` becomes
`G a`. An earlier theorem such as `quantize_eq_round s x hs hx` is used the same way. Placeholders:
`(F G : ℝ → ℤ) (a : ℝ) (ha : 0 < a)`.

| Before | After |
|---|---|
| `⊢ P (F a)` | `⊢ P (G a)` |

**R14 · `have h := abs_sub_round y`** changes the **context**: `y` and its rounding differ by at most
`1 / 2`. Placeholders: `(y : ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : \|y - ↑(round y)\| ≤ 1 / 2 ⊢ G` |

**R15 · `rw [mul_sub]`** changes the **goal**. The lemma is `a * (b - c) = a * b - a * c`.
Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a * (b - c))` | `⊢ P (a * b - a * c)` |

**R16 · `rw [mul_div_cancel₀ a hb]`** changes the **goal**. The lemma is `b ≠ 0 → b * (a / b) = a`. Get
`hb` from `h : 0 < b` as `h.ne'`; for a numeral, write `(by norm_num : (3 : ℝ) ≠ 0)`. Write `_` for `a` to
let `rw` find it. Placeholders: `(a b : ℝ) (hb : b ≠ 0)`.

| Before | After |
|---|---|
| `hb : b ≠ 0 ⊢ P (b * (a / b))` | `hb : b ≠ 0 ⊢ P a` |

**R17 · `rw [abs_mul]`** changes the **goal**. The lemma is `|a * b| = |a| * |b|`. Placeholders:
`(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P \|a * b\|` | `⊢ P (\|a\| * \|b\|)` |

**R18 · `rw [abs_sub_comm]`** changes the **goal**. The lemma is `|a - b| = |b - a|`. Use it to make the
goal's difference match the one in a hypothesis. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P \|a - b\|` | `⊢ P \|b - a\|` |

**R19 · `have h' := mul_le_mul_of_nonneg_left h hc`** changes the **context**. The lemma is
`a ≤ b → 0 ≤ c → c * a ≤ c * b`: multiply both sides by a nonnegative `c`. From `hs : 0 < s`, pass `hs.le`.
Placeholders: `(a b c : ℝ) (h : a ≤ b) (hc : 0 ≤ c)`.

| Before | After |
|---|---|
| `h : a ≤ b, hc : 0 ≤ c ⊢ G` | `h' : c * a ≤ c * b ⊢ G` |

**W4: scaling an error of at most 1 / 2 by 3 gives at most 3 / 2** (R17, R3 with
`(by norm_num : (0 : ℝ) < 3)`, then R19 and `linarith` (R8)). It starts from a hypothesis
`h : |a - b| ≤ 1 / 2` whose difference is already in the goal's order; in the exercise you first get
there with `abs_sub_round` (R14), the factoring fact `e` (R15, R16) and `abs_sub_comm` (R18):

```lean-goal
⊢ |3 * (a - b)| ≤ 3 / 2
⊢ |3| * |a - b| ≤ 3 / 2
⊢ 3 * |a - b| ≤ 3 / 2
```

| After R19 |
|---|
| `h' : 3 * \|a - b\| ≤ 3 * (1 / 2) ⊢ 3 * \|a - b\| ≤ 3 / 2` |

`h'` ends in `3 * (1 / 2)` and the goal in `3 / 2`: equal numbers, different text, so `exact h'` fails and
`linarith` closes it.

---

## Part 3 · `absmax_quantize_error`

Statement: with `M = univ.sup' univ_nonempty (fun i => |v i|) > 0` and the absmax scale
`absmaxScale v = M / 127`, every entry satisfies the bound of Part 2. Two facts feed Part 2: the scale is
positive, and `|v i| ≤ 127 * absmaxScale v`, which is `|v i| ≤ M` once `127 * (M / 127)` cancels (R16).

**R20 · `positivity`** **closes** `0 < e` when `e` is built from positive pieces. For a piece it cannot see
into, such as `univ.sup' ⋯ f`, it uses a hypothesis `0 < piece` from the context; without `ha` the example
fails. It does not unfold definitions, so `unfold absmaxScale` first. Placeholders:
`{m : ℕ} (y : Fin (m + 1) → ℝ)`.

| Before | After |
|---|---|
| `ha : 0 < univ.sup' ⋯ fun j => \|y j\| ⊢ 0 < (univ.sup' ⋯ fun j => \|y j\|) / 3` | no goals |

**R21 · `exact Finset.le_sup' f (Finset.mem_univ i)`** with `f := fun j => |y j|` **closes** "an entry is at
most the max" (M263). The lemma proves `(fun j => |y j|) i ≤ …`, and `exact` accepts it for `|y i| ≤ …`,
since applying the `fun` to `i` gives exactly `|y i|`. Placeholders:
`{m : ℕ} (y : Fin (m + 1) → ℝ) (i : Fin (m + 1))`.

| Before | After |
|---|---|
| `⊢ \|y i\| ≤ univ.sup' ⋯ fun j => \|y j\|` | no goals |

**R22 · `exact hF _ _ ha hb`** **closes** the goal with an earlier theorem. Each `_` is an argument Lean
reads off the goal; the hypothesis proofs are given by name. Use it as `exact quantize_error _ _ hs hx`.
Placeholders: `(F : ℝ → ℝ → ℝ) (a b : ℝ) (ha : 0 < a) (hb : a ≤ b)`.

| Before | After |
|---|---|
| `ha : 0 < a, hb : a ≤ b ⊢ F a b ≤ a / 2` | no goals |

**W5: every entry fits under 3 times the scale `(max_j |y j|) / 3`** (R16 with
`(by norm_num : (3 : ℝ) ≠ 0)`, then R21):

```lean-goal
⊢ |y i| ≤ 3 * ((univ.sup' ⋯ fun j => |y j|) / 3)
⊢ |y i| ≤ univ.sup' ⋯ fun j => |y j|
```

---

## Traps

- `omega` ignores hypotheses about real numbers. Bounds on `↑(round (x / s))` proved by `linarith` are
  facts in `ℝ`; turn them into facts about `round (x / s)` in `ℤ` with `exact_mod_cast` (R9) before the
  clamp step, or `omega` reports a counterexample.
- Write the type on a negative real numeral: `have hdn : (-128 : ℝ) < round (x / s)`. The cast on the
  right then makes the comparison real, and `linarith` can prove it.
- The clamp is a no-op only in range. Out of range it does fire: `x / s = 127.5` rounds to `128`, which the
  clamp cuts to `127`. In range, `hxs : |x / s| ≤ 127` gives `↑r ≤ 127.5 < 128` (R6) and
  `-128 < -127.5 ≤ ↑r` (R7), and over ℤ that is `-127 ≤ r ≤ 127`.
- `round_mono` and `round_le_round` do not exist; bound `round` through `round_le_add_half` and
  `sub_half_lt_round` (R6, R7).
- `positivity` does not unfold `absmaxScale`, and it cannot prove `0 < M` for the max on its own: unfold
  first, and keep `hM` in the context (R20).
- `mul_le_mul_of_nonneg_left` gives `s * (1 / 2)`, the goal says `s / 2`: finish with `linarith`, not
  `exact` (W4).
- `abs_sub_round` speaks about `|y - ↑(round y)|`; after factoring, the goal has `|↑(round y) - y|`.
  `rw [abs_sub_comm]` (R18) makes them match, which `linarith` needs: it treats the two absolute values
  as different unknowns.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| expose a definition | `unfold quantize` / `unfold dequantize` / `unfold absmaxScale` | R1 |
| `\|a / b\|` → `\|a\| / \|b\|` | `rw [abs_div]` | R2 |
| `\|b\|` → `b` when `0 < b` | `rw [abs_of_pos hb]` | R3 |
| `a / c ≤ b` → `a ≤ b * c` when `0 < c` | `rw [div_le_iff₀ hc]` | R4 |
| open `\|a\| ≤ b` in a hypothesis | `rw [abs_le] at h` | R5 |
| `↑(round y) ≤ y + 1 / 2` | `have h := round_le_add_half y` | R6 |
| `y - 1 / 2 < ↑(round y)` | `have h := sub_half_lt_round y` | R7 |
| finish a linear goal (uses `A ∧ B` hypotheses) | `linarith` | R8 |
| real fact about `↑k` → integer fact about `k` | `exact_mod_cast h` | R9 |
| integer arithmetic | `omega` | R10 |
| `min a b` → `b`, `max a b` → `b` | `rw [min_eq_right (by omega)]`, `rw [max_eq_right (by omega)]` | R11, R12 |
| rewrite with an earlier theorem | `rw [quantize_eq_round s x hs hx]` | R13 |
| `\|y - ↑(round y)\| ≤ 1 / 2` | `have h := abs_sub_round y` | R14 |
| factor out `s` | `rw [mul_sub, mul_div_cancel₀ x hs.ne']` | R15, R16 |
| `\|a * b\|` → `\|a\| * \|b\|` | `rw [abs_mul]` | R17 |
| `\|a - b\|` → `\|b - a\|` | `rw [abs_sub_comm]` | R18 |
| multiply an inequality by `c ≥ 0` | `have h' := mul_le_mul_of_nonneg_left h hc` | R19 |
| `0 < M / 127` from `0 < M` | `positivity` | R20 |
| entry ≤ max of `\|v i\|` | `exact Finset.le_sup' (fun i => \|v i\|) (Finset.mem_univ i)` | R21 |
| close with an earlier theorem | `exact quantize_error _ _ hs hx` | R22 |
| add a fact | `have h : T := by …` | TACTIC_STATES |
