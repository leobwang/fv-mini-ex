# M403 · Baumgarte stabilization shrinks the constraint error geometrically: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). E192 (the normal part of a velocity) helps but is not needed.
**New here:** inner products in the plane, a simulation step on a pair `(position, velocity)`, a closed form for a
run, and the limit of a geometric sequence.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`. When a step changes the context
  instead, the goal is a bare `G`.
- `E` in R2–R4 and R7 is any type with `[NormedAddCommGroup E] [InnerProductSpace ℝ E]`: vectors with a norm and a
  real inner product. `V2` is one.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `V2` | vectors in the plane, `EuclideanSpace ℝ (Fin 2)` |
| `⟪n, x⟫_ℝ` | the inner (dot) product, a real number. Type `\<<` and `\>>` for the brackets |
| `‖n‖` | the length (norm) of `n`; `hn : ‖n‖ = 1` says that `n` is a unit vector |
| `r • n` | the number `r` times the vector `n` (`\smul`) |
| `C n d x` | the constraint error `⟪n, x⟫_ℝ - d`: signed distance from the line, 0 on the line |
| `g`, `h` | the acceleration (for example gravity) and the length of one time step |
| `β` | the fraction of the error that one step should remove |
| `s.1`, `s.2` | position and velocity of the state `s` |
| `(bstep n g d h β s).2` | the velocity after one step from `s` |
| `run n g d h β x0 v0 k` | the state after `k` steps from position `x0` and velocity `v0` |
| `Tendsto a atTop (𝓝 L)` | the sequence `a k` tends to `L` as `k` goes to infinity (`𝓝` is typed `\nhds`) |
| `fun k => a k` | the sequence `a 0, a 1, a 2, …` |

The model has one particle, one line, exact real arithmetic and no force limit. The correction may push or pull with
any strength, so nothing here says how large the velocity becomes when `h` is small.

The final `sorry` of each theorem is replaced by `by` and your tactics, indented below it.

---

## Part 1 · `bstep_error`

Statement: one step multiplies the error by `1 - β`, and the normal velocity after the step is `-(β / h)` times the
old error. The second half is the reason for the first: moving for a time `h` with that velocity changes the error by
`-β` times itself.

### The velocity half

**R1 · `simp only [f]`** changes the **goal**: it replaces the name `f` by its body, substitutes each `let`, and
computes `.1` and `.2` of a pair. Placeholders: `(p : ℝ × ℝ)`, and `f p` is `let w := p.1 * p.2; (p.1 + 2 * w, w)`.

| Before | After |
|---|---|
| `⊢ P (f p).2` | `⊢ P (p.1 * p.2)` |

**R2 · `rw [inner_sub_right]`** changes the **goal**. The lemma is `⟪a, b - c⟫_ℝ = ⟪a, b⟫_ℝ - ⟪a, c⟫_ℝ`.
Placeholders: `(a b c : E)`.

| Before | After |
|---|---|
| `⊢ P ⟪a, b - c⟫_ℝ` | `⊢ P (⟪a, b⟫_ℝ - ⟪a, c⟫_ℝ)` |

**R3 · `rw [inner_smul_right]`** changes the **goal**. The lemma is `⟪a, r • b⟫_ℝ = r * ⟪a, b⟫_ℝ`: a number on the
right side moves out. Placeholders: `(a b : E) (r : ℝ)`.

| Before | After |
|---|---|
| `⊢ P ⟪a, r • b⟫_ℝ` | `⊢ P (r * ⟪a, b⟫_ℝ)` |

**R4 · `rw [real_inner_self_eq_norm_sq]`** changes the **goal**. The lemma is `⟪a, a⟫_ℝ = ‖a‖ ^ 2`. After it, a
hypothesis `‖a‖ = 1` can be used with `rw`. Placeholders: `(a : E)`.

| Before | After |
|---|---|
| `⊢ P ⟪a, a⟫_ℝ` | `⊢ P (‖a‖ ^ 2)` |

**R5 · `ring`** **closes** an identity of numbers. Every inner product counts as one unknown number. It knows that
`r ^ (k + 1)` is `r * r ^ k`. It never uses a hypothesis, and it does not cancel `h * (1 / h)`. Placeholders:
`(t x r c : ℝ) (k : ℕ)`.

| Before | After |
|---|---|
| `⊢ t - (t + x) * 1 ^ 2 = -x` | no goals |
| `⊢ r * (r ^ k * c) = r ^ (k + 1) * c` | no goals |

### The position half

**R6 · `have hx : T := rfl`** changes the **context**: it adds an equation `T` whose two sides become the same when
the definitions are unfolded. You choose the form of `T`, so names can stay folded in it. Placeholders:
`(p : ℝ × ℝ)`, `f` as in R1, `(G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `hx : (f p).1 = p.1 + 2 * (f p).2 ⊢ G` |

**R7 · `rw [inner_add_right]`** changes the **goal**. The lemma is `⟪a, b + c⟫_ℝ = ⟪a, b⟫_ℝ + ⟪a, c⟫_ℝ`.
Placeholders: `(a b c : E)`.

| Before | After |
|---|---|
| `⊢ P ⟪a, b + c⟫_ℝ` | `⊢ P (⟪a, b⟫_ℝ + ⟪a, c⟫_ℝ)` |

**R8 · `field_simp`** changes the **goal**: it cancels denominators in an equation. It has to know that each one is
not 0, from a hypothesis such as `hy : y ≠ 0`. It may also reorder factors, so finish with `ring`. Placeholders:
`(x y z : ℝ)`.

| Before | After |
|---|---|
| `hy : y ≠ 0 ⊢ y * (x / y) = z` | `⊢ x = z` |

**W1: an inner product as a number.** `a` is a unit vector, `b` any vector, `t` a number. R7, R3, R4, `rw [ha]`,
then `ring`:

```lean-goal
⊢ ⟪a, b + (2 * t) • a⟫_ℝ - t = ⟪a, b⟫_ℝ + t
⊢ ⟪a, b⟫_ℝ + ⟪a, (2 * t) • a⟫_ℝ - t = ⟪a, b⟫_ℝ + t
⊢ ⟪a, b⟫_ℝ + 2 * t * ⟪a, a⟫_ℝ - t = ⟪a, b⟫_ℝ + t
⊢ ⟪a, b⟫_ℝ + 2 * t * ‖a‖ ^ 2 - t = ⟪a, b⟫_ℝ + t
⊢ ⟪a, b⟫_ℝ + 2 * t * 1 ^ 2 - t = ⟪a, b⟫_ℝ + t
```

---

## Part 2 · `run_error`

Statement: after `k` steps the error is `(1 - β) ^ k` times the error at the start. `bstep_error` holds for every
state `s`, so it holds for the state that `run` has reached.

**R9 · `induction k with`** changes the **goal list**: one goal for 0, and one for `k + 1` with the induction
hypothesis `ih`. Placeholders: `(P : ℕ → Prop) (k : ℕ)`. Write

```
induction k with
| zero => tactics
| succ k ih => tactics
```

| Before | After |
|---|---|
| `⊢ P k` | `⊢ P 0`, `ih : P k ⊢ P (k + 1)` |

**R10 · `rw [u]`** for a recursive function `u` changes the **goal**: `u q (k + 1)` becomes the right side of the
`| k + 1` line of its definition. Placeholders: `(q : ℝ × ℝ) (k : ℕ)`, and `u q (k + 1)` is defined as `f (u q k)`.

| Before | After |
|---|---|
| `⊢ P (u q (k + 1))` | `⊢ P (f (u q k))` |

**R11 · `rw [(H _ ha).1]`** changes the **goal**: it rewrites with the first half of a proved `A ∧ B` (`.2` is the
second half). `H` needs an argument and a hypothesis: write `_` for an argument that `rw` can find in the goal,
and give the hypothesis by name. Placeholders: `(F : ℝ → ℝ) (a x : ℝ) (B : ℝ → Prop)`.

| Before | After |
|---|---|
| `H : ∀ (y : ℝ), 0 < a → F y = a * y ∧ B y, ha : 0 < a ⊢ P (F x)` | `⊢ P (a * x)` |

**W2: from one step to every run.** `swap` exchanges the components of a pair, and `swaps q k` does it `k` times.
`swap_sum` is a fact about one `swap`: an `∧` whose first half says that the sum stays the same. The `k + 1` case,
with R10, then R11, then `exact ih`:

```lean-goal
⊢ (swaps q (k + 1)).1 + (swaps q (k + 1)).2 = q.1 + q.2
⊢ (swap (swaps q k)).1 + (swap (swaps q k)).2 = q.1 + q.2
⊢ (swaps q k).1 + (swaps q k).2 = q.1 + q.2
```

---

## Part 3 · `run_error_tendsto`

Statement: for `0 < β < 2` the error tends to 0. For `1 < β < 2` the factor `1 - β` is negative: the particle jumps
to the other side of the line in each step, but it still gets closer.

**R12 · `rw [abs_lt]`** changes the **goal**. The lemma is `|a| < b ↔ -b < a ∧ a < b`. Split the `∧` with
`constructor`. `linarith` **closes** each half when it follows from the hypotheses by adding them and multiplying them
by numbers. Placeholders: `(a b x y : ℝ)`.

| Before | After |
|---|---|
| `⊢ \|a\| < b` | `⊢ -b < a ∧ a < b` |
| `h1 : x < y, h2 : y < 3 ⊢ -3 < -y` | no goals |

**R13 · `have hp := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr`** changes the **context**. The lemma says that the
powers of `r` tend to 0 if `|r| < 1`. Placeholders: `(r : ℝ) (hr : |r| < 1) (G : Prop)`.

| Before | After |
|---|---|
| `hr : \|r\| < 1 ⊢ G` | `hp : Tendsto (fun n => r ^ n) atTop (𝓝 0) ⊢ G` |

**R14 · `have hc := ha.mul_const c`** changes the **context**. The lemma is `Filter.Tendsto.mul_const`: if `a k` tends
to `L`, then `a k * c` tends to `L * c`. `ha.mul_const` is short for the lemma applied to `ha`. Placeholders:
`(a : ℕ → ℝ) (L c : ℝ)`.

| Before | After |
|---|---|
| `ha : Tendsto a atTop (𝓝 L) ⊢ G` | `hc : Tendsto (fun x => a x * c) atTop (𝓝 (L * c)) ⊢ G` |

**R15 · `rw [zero_mul] at hq`** changes the **context**: `at hq` makes `rw` work on the hypothesis `hq` instead of the
goal. The lemma is `0 * c = 0`. Placeholders: `(c : ℝ) (Q : ℝ → Prop)`.

| Before | After |
|---|---|
| `hq : Q (0 * c) ⊢ G` | `hq : Q 0 ⊢ G` |

**R16 · `simp only [H]`** changes the **goal**: it rewrites with `H` also under `fun k => …`, where `rw` cannot. If `H`
has hypotheses, give them: `simp only [H h1 h2]`. Placeholders: `(a b : ℕ → ℝ) (P : (ℕ → ℝ) → Prop)`.

| Before | After |
|---|---|
| `H : ∀ (k : ℕ), a k = b k ⊢ P fun k => a k + 1` | `⊢ P fun k => b k + 1` |

**W3: a sequence that changes sign.** `(-1 / 3) ^ k` tends to 0, by R12 and R13. The bound, a fact of its own, first:

```lean-goal
⊢ |-1 / 3| < 1
⊢ -1 < -1 / 3 ∧ -1 / 3 < 1
```

---

## Part 4 · `run_error_beta_one`

Statement: for `β = 1` the error is 0 from the first step on. The factor `1 - β` is 0, but `0 ^ 0 = 1`, so the
statement needs `1 ≤ k`: at `k = 0` the particle is still where it started. Use `rw [run_error …]` and
`rw [sub_self]` (`a - a = 0`) first.

**R17 · `rw [zero_pow (by omega)]`** changes the **goal**. The lemma is `k ≠ 0 → 0 ^ k = 0`, and `(by omega)` proves
`k ≠ 0` from a bound on `k` in the context. Placeholders: `(k : ℕ)`.

| Before | After |
|---|---|
| `hk : 3 ≤ k ⊢ P (0 ^ k)` | `⊢ P 0` |

---

## Part 5 · `run_error_beta_zero`

Statement: for `β = 0` the error never changes. Correcting only the velocity stops new error but leaves the old one.
After `rw [run_error …]` the goal contains `(1 - 0) ^ k`, and `simp`
([`TACTIC_STATES.md`](../../../TACTIC_STATES.md), "Rewriting and simplifying") computes it.

---

## Traps

- If you unfold `bstep` in the position half, `(bstep …).2` disappears from the goal and `rw [hv]` finds nothing. Use
  the `rfl` fact (R6), in which `bstep` stays folded.
- `rw [C]` unfolds only the first `C n d …` it finds, and every copy of that one. The error of the old position is a
  different term, so it needs a second `C`, after `hv`.
- `rw [bstep]` leaves `(…, …).2` in the goal. `simp only [bstep]` computes it (R1).
- `ring` alone does not finish the position half: it leaves `h * h⁻¹`. Use `field_simp` first; it needs `hh`.
- `rw [run_error …]` fails in Part 3 with "Did not find an occurrence of the pattern", because `k` is bound by `fun`.
  Use `simp only` (R16). Without `hn hh`, `simp only [run_error]` makes no progress.
- `linarith` does not know what `|…|` means. Split it with `abs_lt` first.
- `rw [zero_pow]` without the argument adds a second goal `k ≠ 0`. Plain `simp` stops at `¬k = 0 ∨ …`.
- `try?` is banned: once the theorems before them are proved, it finds Parts 2, 4 and 5 by itself. The induction, and
  seeing which factor each `β` gives, are the point.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a step function → its formula | `simp only [f]` | R1 |
| `⟪a, b - c⟫_ℝ`, `⟪a, b + c⟫_ℝ` | `rw [inner_sub_right]`, `rw [inner_add_right]` | R2, R7 |
| `⟪a, r • b⟫_ℝ` | `rw [inner_smul_right]` | R3 |
| `⟪a, a⟫_ℝ` for a unit vector | `rw [real_inner_self_eq_norm_sq, ha]` | R4 |
| an identity of numbers | `ring` | R5 |
| link two components, names folded | `have hx : … = … := rfl` | R6 |
| cancel `y * (x / y)` | `field_simp`, with `hy : y ≠ 0` | R8 |
| a fact for every `k` | `induction k with …` | R9 |
| unfold one recursive step | `rw [u]` | R10 |
| rewrite with half of an `∧` | `rw [(H _ ha).1]` | R11 |
| `\|a\| < b` | `rw [abs_lt]; constructor <;> linarith` | R12 |
| powers tend to 0 | `tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr` | R13 |
| a limit times a constant | `ha.mul_const c` | R14 |
| rewrite in a hypothesis | `rw [zero_mul] at hq` | R15 |
| rewrite under `fun k => …` | `simp only [H]` | R16 |
| `0 ^ k` | `rw [zero_pow (by omega)]` | R17 |
