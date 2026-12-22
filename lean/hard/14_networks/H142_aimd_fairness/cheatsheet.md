# H142 · AIMD congestion control converges to fairness: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `have`, `rw`, `intro`, `apply`, `exact`, `constructor`, the
structured `induction`. **New here:** a function iterated `t` times, proofs about an `if`, inequalities over `ℝ`,
the ceiling `⌈r⌉₊`, antitone (never increasing) functions, and limits with `Filter.Tendsto`.

**The model.** Two flows share a link with capacity `C`. While the load `x.1 + x.2` is at most `C`, both rates grow
by `α`. When the load is above `C`, both rates are multiplied by `β`. An example with `C = 10`, `α = 1`, `β = 1/2`:

| Cycle `t` | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
| rates | 8, 1 | 9, 2 | 4.5, 1 | 5.5, 2 | 6.5, 3 | 7.5, 4 | 3.75, 2 |
| load | 9 | 11 | 5.5 | 7.5 | 9.5 | 11.5 | 5.75 |
| congested | no | yes | no | no | no | yes | no |
| gap (difference) | 7 | 7 | 3.5 | 3.5 | 3.5 | 3.5 | 1.75 |

An increase keeps the gap, and a decrease multiplies it by `β`. The load grows by `2 * α` in every cycle without
congestion, so decreases keep coming. This is why AIMD is fair. The other combinations are not: with an additive
decrease the gap never shrinks, and with a multiplicative increase and decrease the ratio of the rates never changes
(Chiu and Jain, 1989).

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : ℝ → Prop`, for example). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal. `G : Prop` is a goal that the step does not touch.
- "no goals" means that the step closes the goal.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `x.1`, `x.2` | the two components of the pair `x : ℝ × ℝ`: the rates of flow 1 and flow 2 |
| `(a, b).1` | the first component of a written-out pair, so `a` (R9) |
| `(step α β C)^[t] x₀` | `step α β C` applied `t` times to `x₀` |
| `(if A then x else y).1` | the first component of `x` if `A` holds, of `y` if not (R5) |
| `¬C < x.1 + x.2` | the load is not above `C`; the same as `x.1 + x.2 ≤ C` |
| `\|a - b\|` | the absolute value; for two rates this is the gap |
| `↑n` | the natural number `n` as a real number |
| `⌈r⌉₊` | the least natural number that is at least `r` (0 if `r` is negative) |
| `t / w` with `t w : ℕ` | division in `ℕ`, rounded down |
| `Antitone f` | `f` never increases: `a ≤ b` gives `f b ≤ f a` |
| `Tendsto f atTop (𝓝 0)` | `f n → 0` as `n → ∞`. `atTop` is "towards infinity", `𝓝 0` is "near 0" |
| `Tendsto u atTop atTop` | `u n → ∞` as `n → ∞` |
| `f ∘ u` | the composition: `(f ∘ u) n = f (u n)` |
| `(fun x => x / w) t` | the same as `t / w`; Lean did not evaluate the function yet |
| `‖r‖` | the norm; for a real number it is `\|r\|` (R34) |

---

## Part 1 · `run_succ`

Milestone 1: `run α β C x₀ (t + 1) = step α β C (run α β C x₀ t)`. One more cycle is one more `step`, applied last.

**R1 · `unfold D` or `rw [D]`** changes the **goal**: the defined name `D` becomes its body. For a definition with
arguments, `rw [D]` rewrites the first full application it finds. Placeholders: `(x x₀ : ℝ × ℝ) (n : ℕ)`; `pour` and
`jars` are defined in the guide.

| Before | After |
|---|---|
| `⊢ P (pour x)` | `⊢ P (if 1 < x.1 then (x.1 / 2, x.2) else (x.1, x.2 + 1))` |
| `⊢ P (jars x₀ n)` | `⊢ P (pour^[n] x₀)` |

**R2 · `rw [Function.iterate_succ_apply']`** changes the **goal**: the LAST application of `f` moves to the outside.
The lemma without `'` takes out the first application instead, `f^[n] (f x)`, which does not help here. `rw` tries
`rfl` afterwards, so it can close the goal. Placeholders: `{α : Type} (f : α → α) (x : α) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (f^[n + 1] x)` | `⊢ P (f (f^[n] x))` |

## Part 2 · `nonneg`

Milestone 2: both rates are at least 0 at every time.

**R3 · `induction n with | zero => … | succ n ih => …`** changes the **goal list**: one goal for `0`, one for `n + 1`
with the induction hypothesis `ih`. (The guide writes `?_` for each case, so that the infoview shows both goals.)
Placeholders: `(Q : ℕ → Prop) (n : ℕ)`.

| Before | After |
|---|---|
| `n : ℕ ⊢ Q n` | `⊢ Q 0`, `n : ℕ, ih : Q n ⊢ Q (n + 1)` |

For `0` you need no `rw`: `run α β C x₀ 0` computes to `x₀`, so `exact ⟨h1, h2⟩` is accepted.

**R4 · `obtain ⟨…⟩ := h`** changes the **context**: it takes an `∧` or an `∃` apart. `h` can be any term, such as
`nonneg α β C x₀ hα hβ0 h1 h2 t`. Placeholders: `(A B : Prop) (Q : ℕ → Prop) (n : ℕ)`.

| Before | After |
|---|---|
| `h : A ∧ B ⊢ G` | `ha : A, hb : B ⊢ G` |
| `h : ∃ u, n ≤ u ∧ Q u ⊢ G` | `u : ℕ, hu : n ≤ u, hq : Q u ⊢ G` |

**R5 · `split_ifs with h`** changes the **goal list**: one goal per branch. The condition is `h` in the first one and
its negation is `h` in the second one. If the same `if` appears twice in the goal, both copies are split together.
Placeholders: `{α : Type} (A : Prop) (x y : α)`.

| Before | After |
|---|---|
| `⊢ P (if A then x else y)` | `h : A ⊢ P x`, `h : ¬A ⊢ P y` |

**R6 · `positivity`** **closes** `0 ≤ e` and `0 < e`. It works through `+`, `*`, `/`, `^` and looks up each variable
in the context, so it needs `0 ≤ x` there as a hypothesis of its own, not inside an `∧`. Placeholders: `(a x : ℝ)`.

| Before | After |
|---|---|
| `ha : 0 < a, hx : 0 ≤ x ⊢ 0 ≤ a * x` | no goals |
| `ha : 0 < a, hx : 0 ≤ x ⊢ 0 ≤ x + a` | no goals |

**W1** (R1–R6 together) proves in the same way that two jars never get a negative content. After `unfold jars`, the
one-step lemma is

```lean-goal
⊢ pour^[n + 1] x₀ = pour (pour^[n] x₀)
```

## Part 3 · `aimd_bounded`

Statement: at every time `t`, the load is at most `max (x₀.1 + x₀.2) (C + 2 * α)`. A decrease does not raise the
load. An increase only happens when the load is at most `C`, so it ends at most at `C + 2 * α`.

**R7 · `le_max_left _ _`, `le_rfl`** **close** `a ≤ max a b` and `a ≤ a`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ a ≤ max a b` | no goals |
| `⊢ a ≤ a` | no goals |

**R8 · `refine le_trans ?_ h`** changes the **goal**: with `h : b ≤ c` it is enough to stay below `b`. Placeholders:
`(a b c : ℝ)`.

| Before | After |
|---|---|
| `h : b ≤ c ⊢ a ≤ c` | `⊢ a ≤ b` |

**R9 · `dsimp only`** changes the **goal**: it evaluates `(a, b).1` to `a` and `(a, b).2` to `b`. This makes the goal
readable. The `rw`, `linarith` and `positivity` steps of this exercise also work without it. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a, b).1 (a, b).2` | `⊢ P a b` |

**R10 · `rw [← mul_add]`, `rw [← mul_sub]`** change the **goal**: they take out a common left factor. Placeholders:
`(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a * b + a * c)` | `⊢ P (a * (b + c))` |
| `⊢ P (a * b - a * c)` | `⊢ P (a * (b - c))` |

**R11 · `mul_le_of_le_one_left`** changes the **goal list**: `a * b ≤ b` follows from `0 ≤ b` and `a ≤ 1`. As a term:
`mul_le_of_le_one_left hb ha`. From `hβ1 : β < 1` you get `β ≤ 1` by `hβ1.le`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ a * b ≤ b` | `⊢ 0 ≤ b`, `⊢ a ≤ 1` |

**R12 · `add_nonneg ha hb`, `abs_nonneg a`** **close** `0 ≤ a + b` and `0 ≤ |a|`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `ha : 0 ≤ a, hb : 0 ≤ b ⊢ 0 ≤ a + b` | no goals |
| `⊢ 0 ≤ \|a\|` | no goals |

**R13 · `apply le_max_of_le_right`** changes the **goal**: it is enough to stay below the second argument of `max`.
Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ a ≤ max b c` | `⊢ a ≤ c` |

**R14 · `linarith`** **closes** a goal (`≤`, `<`, `=` or `False`) that follows from the hypotheses by adding them and
multiplying them by numbers. It understands `¬a < x` as `x ≤ a`. Placeholders: `(a x y : ℝ)`.

| Before | After |
|---|---|
| `h : ¬a < x, hy : y ≤ 3 ⊢ x + 2 * y ≤ a + 6` | no goals |

## Part 4 · `gap_step`

Milestone 3: the gap `|rate 1 - rate 2|` after one cycle is `β` times the old gap if the cycle was congested, and the
old gap if not. After `rw [run_succ, step]` the same condition stands on both sides, and one `split_ifs` handles both.

**R15 · `rw [abs_mul]`, then `rw [abs_of_pos ha]`** change the **goal**: a positive factor leaves the absolute value.
Give the proof `ha : 0 < a`, or `rw` adds it as a new goal. Placeholders: `(a b : ℝ) (ha : 0 < a)`.

| Before | After `rw [abs_mul]` | After `rw [abs_of_pos ha]` |
|---|---|---|
| `⊢ P \|a * b\|` | `⊢ P (\|a\| * \|b\|)` | `⊢ P (a * \|b\|)` |

**R16 · `rw [add_sub_add_right_eq_sub]`** changes the **goal**: a summand on both sides of `-` cancels. Placeholders:
`(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a + c - (b + c))` | `⊢ P (a - b)` |

## Part 5 · `congestion_soon`

Milestone 4: in any `window α C = ⌈C / (2 * α)⌉₊ + 2` cycles in a row, at least one is congested. The proof assumes the
opposite, so every cycle of the window is an increase. Then the load at the last cycle, number
`⌈C / (2 * α)⌉₊ + 1`, is at least `2 * α * (⌈C / (2 * α)⌉₊ + 1)`, which is at least `C + 2 * α`. This is above `C`.

**R17 · `by_contra! h`** changes the **goal and the context**: the goal becomes `False`, and `h` is the negated goal
with the negation pushed inside. `∃ … ∧ …` becomes `∀ … → …`, and `c < f u` becomes `f u ≤ c`. Placeholders:
`(f : ℕ → ℝ) (c : ℝ) (n m : ℕ)`.

| Before | After |
|---|---|
| `⊢ ∃ u, n ≤ u ∧ u < m ∧ c < f u` | `h : ∀ (u : ℕ), n ≤ u → u < m → f u ≤ c ⊢ False` |

**R18 · `push_cast`** changes the **goal**: a cast moves inside, and `↑0`, `↑1` become the numerals `0`, `1`. Use
`push_cast at h` for a hypothesis. Placeholders: `(n : ℕ)`, with the goal in `ℝ`.

| Before | After |
|---|---|
| `⊢ P ↑(n + 1)` | `⊢ P (↑n + 1)` |

**R19 · `omega`** **closes** linear facts about `ℕ` and `ℤ`. It uses the hypotheses. The product `n * w` counts as one
unknown. Placeholders: `(n u w t : ℕ)`.

| Before | After |
|---|---|
| `hu : u < n * w + w, ht : n * w + w ≤ t ⊢ u + 1 ≤ t` | no goals |

Use it in place for side conditions: `hno (t + j) (by omega) (by omega)`.

**R20 · `rw [if_pos hA]`, `rw [if_neg hn]`** change the **goal**: an `if` with a known condition becomes that branch.
`if_neg` needs a proof of `¬A`; from `hb : b ≤ a`, `not_lt.mpr hb` proves `¬a < b`. Both also work with `at h`.
Placeholders: `{α : Type} (A : Prop) (a b : ℝ) (x y : α)`.

| Before | After |
|---|---|
| `hA : A ⊢ P (if A then x else y)` | `⊢ P x` |
| `hb : b ≤ a ⊢ P (if a < b then x else y)` | `⊢ P y` |

**R21 · `have h : r ≤ ⌈r⌉₊ := Nat.le_ceil r`** changes the **context**: a real number is at most its ceiling.
Placeholders: `(r : ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : r ≤ ↑⌈r⌉₊ ⊢ G` |

**R22 · `rw [div_le_iff₀ hc] at h`** changes the **context**: it moves a positive denominator to the other side.
`rw [div_le_iff₀ (by positivity)] at h` proves `0 < c` on the spot. Placeholders: `(a b c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `h : a / c ≤ b ⊢ G` | `h : a ≤ b * c ⊢ G` |

**W2** is the same argument for a counter `f` that gains at least 2 whenever it is at most 5. It opens with R17:

| Before | After `by_contra! hno` |
|---|---|
| `⊢ ∃ u < 4, 5 < f u` | `hno : ∀ u < 4, f u ≤ 5 ⊢ False` |

Lean prints `∀ u, u < 4 → …` as `∀ u < 4, …`. You use both in the same way: `hno 3 (by omega)`.

## Part 6 · `contract`

Milestone 5: if `k` windows are over at time `t`, the gap is at most `β ^ k` times the initial gap.

**R23 · `apply antitone_nat_of_succ_le`** changes the **goal**: for a function on `ℕ` it is enough to compare
neighbours. Placeholders: `(f : ℕ → ℝ)`.

| Before | After |
|---|---|
| `⊢ Antitone f` | `⊢ ∀ (n : ℕ), f (n + 1) ≤ f n` |

**R24 · `induction k generalizing t with …`** changes the **goal list** as in R3, but `ih` holds for every `t`. You
need this when the step uses `ih` at another time than `t`. Placeholders: `(Q : ℕ → ℕ → Prop) (k t : ℕ)`.

| Before | After |
|---|---|
| `k t : ℕ ⊢ Q k t` | `⊢ Q 0 t`, `ih : ∀ (t : ℕ), Q k t ⊢ Q (k + 1) t` |

A hypothesis about `k` and `t`, such as `ht`, becomes an assumption of `ih`: call it as `ih u hu`.

**R25 · `pow_zero`, `one_mul`, `mul_zero`, `add_zero`, `add_one_mul`** with `rw` change the **goal** (or `at h`, the
context). Placeholders: `(a b : ℝ) (f : ℕ → ℝ) (n k w : ℕ)`.

| Before | After | With |
|---|---|---|
| `⊢ P (a ^ 0 * b)` | `⊢ P (1 * b)` | `rw [pow_zero]` |
| `⊢ P (1 * b)` | `⊢ P b` | `rw [one_mul]` |
| `⊢ P (a * 0) (f (n + 0))` | `⊢ P 0 (f (n + 0))` | `rw [mul_zero]` |
| `⊢ P 0 (f (n + 0))` | `⊢ P 0 (f n)` | `rw [add_zero]` |
| `⊢ P ((k + 1) * w)` | `⊢ P (k * w + w)` | `rw [add_one_mul]` |

**R26 · use `hf : Antitone f`** as a function: `hf h : f b ≤ f a` when `h : a ≤ b`. The order turns around. As a
tactic it changes the **goal**. `Nat.zero_le t : 0 ≤ t` is the `h` for the start. Placeholders:
`(f : ℕ → ℝ) (a b : ℕ)`.

| Before | After |
|---|---|
| `hf : Antitone f ⊢ f b ≤ f a` | `⊢ a ≤ b` |

**R27 · `calc`** **closes** the goal by a chain. Each line has its own proof after `:=`, and `_` stands for the
previous right side. `≤` and `=` can be mixed. Placeholders: `(a b c d : ℝ)`.

| Before | After |
|---|---|
| `h1 : a ≤ b, h2 : b = c, h3 : c ≤ d ⊢ a ≤ d` | no goals |

**R28 · `mul_le_mul_of_nonneg_left`** changes the **goal list**: the same factor `a ≥ 0` on the left of both sides can
be dropped. As a term: `mul_le_mul_of_nonneg_left h ha`. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ a * b ≤ a * c` | `⊢ b ≤ c`, `⊢ 0 ≤ a` |

**W3** chains R24–R28 for a charge `q` that is halved in every window of 2 steps. It starts from

```lean-goal
⊢ q t ≤ (1 / 2) ^ k * q 0
```

## Part 7 · `aimd_fair`

Statement: `(run α β C x₀ t).1 - (run α β C x₀ t).2` tends to 0. Use milestone 5 with `k = t / window α C`. The bound
is `β ^ (t / window α C) * |x₀.1 - x₀.2|`. Build its limit as a hypothesis, from the inside out (R29–R32), and
compare once at the end (R33).

**R29 · `have h := tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1`** changes the **context**: powers of a number in
`[0, 1)` tend to 0. From `hβ0 : 0 < β` you get `0 ≤ β` by `hβ0.le`. Placeholders: `(r : ℝ)`.

| Before | After |
|---|---|
| `h0 : 0 ≤ r, h1 : r < 1 ⊢ G` | `h : Tendsto (fun n => r ^ n) atTop (𝓝 0) ⊢ G` |

**R30 · `have h := Nat.tendsto_div_const_atTop hw`** changes the **context**: `n / w → ∞` for a fixed `w ≠ 0`.
Placeholders: `(w : ℕ)`.

| Before | After |
|---|---|
| `hw : w ≠ 0 ⊢ G` | `h : Tendsto (fun x => x / w) atTop atTop ⊢ G` |

**R31 · `have h := hf.comp hu`** changes the **context**: limits compose. The outer function comes first, the inner
one is the argument. Placeholders: `(f : ℕ → ℝ) (u : ℕ → ℕ)`.

| Before | After |
|---|---|
| `hf : Tendsto f atTop (𝓝 0), hu : Tendsto u atTop atTop ⊢ G` | `h : Tendsto (f ∘ u) atTop (𝓝 0) ⊢ G` |

**R32 · `have h := hf.mul_const c`, then `rw [zero_mul] at h`** changes the **context**: it multiplies a limit by a
constant. The new limit is written `0 * c`, and `zero_mul` turns it into `0`. Placeholders: `(f : ℕ → ℝ) (c : ℝ)`.

| After `have h := hf.mul_const c` | After `rw [zero_mul] at h` |
|---|---|
| `h : Tendsto (fun x => f x * c) atTop (𝓝 (0 * c)) ⊢ G` | `h : Tendsto (fun x => f x * c) atTop (𝓝 0) ⊢ G` |

**R33 · `apply squeeze_zero_norm _ hb`** changes the **goal**: when the bound `b` tends to 0, it is enough that
`‖f n‖ ≤ b n` for every `n`. Placeholders: `(f b : ℕ → ℝ)`.

| Before | After |
|---|---|
| `hb : Tendsto b atTop (𝓝 0) ⊢ Tendsto f atTop (𝓝 0)` | `⊢ ∀ (n : ℕ), ‖f n‖ ≤ b n` |

**R34 · `rw [Real.norm_eq_abs]`** changes the **goal**: the norm of a real number is its absolute value. Placeholders:
`(r : ℝ)`.

| Before | After |
|---|---|
| `⊢ P ‖r‖` | `⊢ P \|r\|` |

**R35 · `Nat.div_mul_le_self n w`** **closes** `n / w * w ≤ n`: division rounds down. Placeholders: `(n w : ℕ)`.

| Before | After |
|---|---|
| `⊢ n / w * w ≤ n` | no goals |

**W4** does this for a function `z` with a bound per window of 3 steps. After `rw [Real.norm_eq_abs]`, and then after
`apply hz`, the goals are

```lean-goal
⊢ |z t| ≤ ((fun n => (1 / 4) ^ n) ∘ fun x => x / 3) t * 7
⊢ (fun x => x / 3) t * 3 ≤ t
```

`apply hz` found `k` by itself: it matched `(1 / 4) ^ k` with the composition. `exact` accepts R35 for the last goal,
since the two sides are equal after evaluation.

---

## Traps

- `rw [step]` before `rw [run_succ]` fails with "Failed to rewrite using equation theorems for `step`": there is no
  `step` in the goal until `run_succ` has produced one.
- `t + (j + 1)` is not literally `t + j + 1`. Without `rw [← add_assoc]` first, `rw [run_succ]` fails with "Did not
  find an occurrence of the pattern `run ?α ?β ?C ?x₀ (?t + 1)`".
- `if_neg hle` with `hle : … ≤ C` is an "Application type mismatch": it expects `¬C < …`. Write
  `if_neg (not_lt.mpr hle)`.
- `omega` does not unfold `window`. It fails with a "possible counterexample" that contains `↑(window α C)`, or with
  "No usable constraints found". Use `unfold window` first.
- `omega` treats `(k + 1) * window α C` and `k * window α C` as two unrelated unknowns. Use `rw [add_one_mul] at ht`.
- `linarith` treats `↑(j + 1)` and `↑j` as unrelated, and also `↑(⌈r⌉₊ + 1)` and `↑⌈r⌉₊`. Use `push_cast` (also
  `at hlast`) before it.
- `linarith` cannot prove `β * x + β * y ≤ x + y`: it does not multiply hypotheses. Use R10 and R11, or `nlinarith`.
- `positivity` does not look inside `ih : A ∧ B`. It fails with "failed to prove positivity/nonnegativity/nonzeroness"
  until you take `ih` apart (R4).
- In a `have` with a cast, write the type: `∀ j : ℕ, …`. In `∀ j, j ≤ 3 → 2 * (j : ℝ) ≤ …`, Lean makes `j` itself a
  real number.
- `induction k` without `generalizing t` gives an `ih` about the fixed `t` only. Then `ih u hu` is an "Application type
  mismatch": `ih` expects a proof of `k * window α C ≤ t`.
- `apply squeeze_zero_norm _ hbound` fails while the limit in `hbound` is `0 * |x₀.1 - x₀.2|`. Lean does not
  simplify it for you: `rw [zero_mul] at hbound`.
- `squeeze_zero` (without `_norm`) also asks for `0 ≤ f t`. The difference of the rates can be negative, so that goal
  is not provable.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a definition | `unfold D` / `rw [D]` | R1 |
| take the last step out of `f^[n + 1] x` | `rw [Function.iterate_succ_apply']` | R2 |
| induction on time | `induction n with \| zero => … \| succ n ih => …` | R3 |
| induction with `ih` for every `t` | `induction k generalizing t with …` | R24 |
| take apart `∧`, `∃` | `obtain ⟨u, hu, hq⟩ := h` | R4 |
| one goal per branch of an `if` | `split_ifs with h` | R5 |
| choose a branch | `rw [if_pos h]` / `rw [if_neg (not_lt.mpr h)]` | R20 |
| `0 ≤ e` from signs | `positivity` | R6, R12 |
| `(a, b).1 → a` | `dsimp only` | R9 |
| below a `max` | `exact le_max_left _ _` / `apply le_max_of_le_right` | R7, R13 |
| go through a middle value | `refine le_trans ?_ h` / `calc` | R8, R27 |
| `a * b + a * c → a * (b + c)` | `rw [← mul_add]` (`mul_sub` for `-`) | R10 |
| `a * b ≤ b` with `a ≤ 1` | `mul_le_of_le_one_left hb ha` | R11 |
| `a * b ≤ a * c` | `mul_le_mul_of_nonneg_left h ha` | R28 |
| positive factor out of an absolute value | `rw [abs_mul, abs_of_pos ha]` | R15 |
| `a + c - (b + c) → a - b` | `rw [add_sub_add_right_eq_sub]` | R16 |
| linear facts over `ℝ` / over `ℕ` | `linarith` / `omega` | R14, R19 |
| assume the opposite | `by_contra! h` | R17 |
| `↑(n + 1) → ↑n + 1` | `push_cast` | R18 |
| `r ≤ ↑⌈r⌉₊` | `Nat.le_ceil r` | R21 |
| `a / c ≤ b → a ≤ b * c` | `rw [div_le_iff₀ (by positivity)] at h` | R22 |
| `Antitone f` from one step | `apply antitone_nat_of_succ_le` | R23 |
| use `Antitone f` | `hf h` with `h : a ≤ b` | R26 |
| `r ^ n → 0`, `n / w → ∞` | `tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1`, `Nat.tendsto_div_const_atTop hw` | R29, R30 |
| compose limits, multiply by a constant | `(hf.comp hu).mul_const c`, `rw [zero_mul] at h` | R31, R32 |
| limit 0 from a bound | `apply squeeze_zero_norm _ hb` | R33 |
| `‖r‖ → \|r\|` | `rw [Real.norm_eq_abs]` | R34 |
| `n / w * w ≤ n` | `Nat.div_mul_le_self n w` | R35 |
