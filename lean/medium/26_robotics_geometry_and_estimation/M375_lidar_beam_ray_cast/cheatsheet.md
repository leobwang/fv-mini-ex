# M375 · A simulated LiDAR beam returns the first hit: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** squared norms of complex numbers in
coordinates, `Real.sqrt`, a function that returns an `Option` through an `if`, and closing quadratic goals
with `linear_combination` and `linarith`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal. `G` is a goal that the step does not touch.
- Placeholders are written as Lean binders, such as `(a b : ℝ)`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `p + ↑s * u` | the point of the beam at range `s`. `↑s` is the real number `s` cast into `ℂ` |
| `‖z‖` | the length of the complex number `z`, a real number. `‖p - c‖` is a distance |
| `(starRingEnd ℂ) z` | Lean's name for the complex conjugate `conj z` |
| `z.re`, `z.im` | the real and imaginary part: the x and y coordinate |
| `Complex.normSq z` | the squared length, `z.re * z.re + z.im * z.im` |
| `(conj u * w).re` | the dot product of the planar vectors `u` and `w` |
| `closest p u c` | the range at which the line of the beam is nearest to `c`. It is negative when `c` is behind the sensor |
| `disc p u c r` | `r²` minus the squared distance from `c` to that line. It is negative when the line misses the circle |
| `√x` | `Real.sqrt x` |
| `some d`, `none` | the two forms of an `Option ℝ`: the beam returned range `d`, or no return |
| `case pos`, `case neg` | the goals where the condition of the `if` holds, or fails |

---

## Part 1 · `beam_dist_sq`

Statement: `‖p + s * u - c‖ ^ 2 = s ^ 2 - 2 * s * closest p u c + ‖p - c‖ ^ 2`. The squared distance from a point
of the beam to the centre is a quadratic in the range `s`. Go to coordinates, where it is plain algebra plus
one use of `‖u‖ = 1`.

### `‖u‖ = 1` in coordinates

**R1 · `have h : T := proof`** changes the **context**: it adds `h`. The goal stays the same. Placeholders:
`(T G : Prop)`. If you write it as `have h : T := by …`, indent the proof lines further than `have`.

| Before | After |
|---|---|
| `⊢ G` | `h : T ⊢ G` |

**R2 · `rw [← Complex.normSq_apply]`** changes the **goal**. The lemma is
`normSq z = z.re * z.re + z.im * z.im`, and `←` uses it right to left. Placeholders: `(z : ℂ)`.

| Before | After |
|---|---|
| `⊢ P (z.re * z.re + z.im * z.im)` | `⊢ P (Complex.normSq z)` |

**R3 · `rw [← Complex.sq_norm]`** changes the **goal**. The lemma is `‖z‖ ^ 2 = normSq z`, used right to left.
Now a fact about `‖z‖` can be used with `rw`. Placeholders: `(z : ℂ)`.

| Before | After |
|---|---|
| `⊢ P (Complex.normSq z)` | `⊢ P (‖z‖ ^ 2)` |

**R4 · `rw [one_pow]`** changes the **goal**. The lemma is `1 ^ n = 1`. Placeholders: `(n : ℕ)`, with `1 : ℝ`.

| Before | After |
|---|---|
| `⊢ P (1 ^ n)` | `⊢ P 1` |

### The goal in coordinates

**R5 · `simp only [f, Complex.sq_norm, Complex.normSq_apply]`** changes the **goal**: it unfolds the definition
`f` and applies R3 and R2 left to right, so every squared norm becomes coordinates. Placeholders: `(z : ℂ)`,
and `f` defined by `f z := (conj z).re`.

| Before | After |
|---|---|
| `⊢ P (f z) (‖z‖ ^ 2)` | `⊢ P ((starRingEnd ℂ) z).re (z.re * z.re + z.im * z.im)` |

**R6 · `simp`** changes the **goal**: it knows the real and imaginary parts of `+`, `-`, `*`, `conj` and of a
real number cast into `ℂ`. Placeholders: `(z w : ℂ) (s : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (z + ↑s * w).re ((starRingEnd ℂ) z * w).re` | `⊢ P (z.re + s * w.re) (z.re * w.re + z.im * w.im)` |

**R7 · `linear_combination e * h`** **closes** an equation. It checks with `ring` that
(left side − right side) of the goal equals `e` times (left side − right side) of `h`. You must find `e`:
subtract the two sides of the goal by hand and look for the sides of `h`. Placeholders: `(x y a : ℝ)` with
`h : x * x + y * y = 1`. This goal is closed by `linear_combination a ^ 2 * h`:

| Before |
|---|
| `h : x * x + y * y = 1 ⊢ a * x * (a * x) + a * y * (a * y) = a ^ 2` |

**W1: a squared norm in coordinates.** `v` and `I * v` are perpendicular and `hv : ‖v‖ = 1`. Prove
`hv2 : v.re * v.re + v.im * v.im = 1` (R2 → R3 → `rw [hv]`, R4). Then R5 and R6 give these goals, and
`linear_combination (a ^ 2 + b ^ 2) * hv2` closes the last:

```lean-goal
⊢ ‖↑a * v + ↑b * (Complex.I * v)‖ ^ 2 = a ^ 2 + b ^ 2
⊢ (a * v.re + -(b * v.im)) * (a * v.re + -(b * v.im)) + (a * v.im + b * v.re) * (a * v.im + b * v.re) = a ^ 2 + b ^ 2
```

---

## Part 2 · `castCircle_sound`

Statement: if `castCircle p u c r = some d`, then `0 < d`, the point at range `d` is on the circle, and every
earlier point of the beam is strictly outside. In terms of the quadratic of Part 1, `d` is its smaller root.

### Two facts to prepare

**R8 · `have h2 := (sq_lt_sq₀ ha hb).2 h`** changes the **context**: it squares both sides of `h : a < b`. The
lemma is `0 ≤ a → 0 ≤ b → (a ^ 2 < b ^ 2 ↔ a < b)`, and `.2` takes it right to left. Type `₀` as `\0`. For
`ha : 0 < a`, write `ha.le : 0 ≤ a`; `norm_nonneg _` proves `0 ≤ ‖z‖`. Placeholders: `(a : ℝ) (z : ℂ)`.

| Before | After |
|---|---|
| `h : a < ‖z‖ ⊢ G` | `h : a < ‖z‖, h2 : a ^ 2 < ‖z‖ ^ 2 ⊢ G` |

**R9 · `have h : k x = body := rfl`** changes the **context**: it states a definition as an equation, which
`linarith` can then use. Placeholders: `(x : ℝ)`, and `k` defined by `k x := x ^ 2 - 3`.

| Before | After |
|---|---|
| `⊢ G` | `h : k x = x ^ 2 - 3 ⊢ G` |

### Taking the `Option` apart

**R10 · `simp only [lift] at h`** changes the **context**: the name in `h` becomes its body. Placeholders:
`(x d : ℝ)`, and `lift : ℝ → Option ℝ` defined by an `if`, as shown.

| Before | After |
|---|---|
| `h : lift x = some d ⊢ G` | `h : (if 0 ≤ x ∧ x < 4 then some (2 - √x) else none) = some d ⊢ G` |

**R11 · `split_ifs at h with hc`** changes the **goal list**: one goal for each branch of the `if`, with the
condition (or its negation) as `hc`. A branch where `h` says `none = some d` or `some a = none` is impossible,
and it is closed for you. So one goal is left here. Placeholders: `(A : Prop) [Decidable A] (a d : ℝ)`.
`[Decidable A]` is what `if A` needs; real inequalities have it.

| Before | After |
|---|---|
| `h : (if A then some a else none) = some d ⊢ G` | `hc : A, h : some a = some d ⊢ G` |
| `h : (if A then some a else none) = none ⊢ G` | `hc : ¬A, h : none = none ⊢ G` |

**R12 · `obtain ⟨ha, hb⟩ := hc`** changes the **context**: it takes an `∧` apart. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `hc : A ∧ B ⊢ G` | `ha : A, hb : B ⊢ G` |

**R13 · `rw [Option.some.injEq] at h`** changes the **context**: two equal `some` values have equal contents.
Placeholders: `(a d : ℝ)`.

| Before | After |
|---|---|
| `h : some a = some d ⊢ G` | `h : a = d ⊢ G` |

**R14 · `subst h`** changes the **goal and the context**: with `h : a - b = d`, the variable `d` is replaced by
`a - b` everywhere, and `d` and `h` disappear. Placeholders: `(a b d : ℝ)`.

| Before | After |
|---|---|
| `h : a - b = d ⊢ P d` | `⊢ P (a - b)` |

### The square root

**R15 · `have h0 := Real.sqrt_nonneg x`** changes the **context**. It needs no hypothesis. Placeholders: `(x : ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h0 : 0 ≤ √x ⊢ G` |

**R16 · `have h2 := Real.sq_sqrt hx`** changes the **context**. The lemma is `0 ≤ x → √x ^ 2 = x`. Placeholders:
`(x : ℝ) (hx : 0 ≤ x)`.

| Before | After |
|---|---|
| `hx : 0 ≤ x ⊢ G` | `h2 : √x ^ 2 = x ⊢ G` |

**R17 · `refine ⟨?_, ?_, ?_⟩`** changes the **goal list**: one goal becomes three. Placeholders: `(A B C : Prop)`.
Start each one with `·`.

| Before | After |
|---|---|
| `⊢ A ∧ B ∧ C` | `⊢ A`, `⊢ B`, `⊢ C` |

**R18 · `rw [sub_pos]`** changes the **goal**. The lemma is `0 < a - b ↔ b < a`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ 0 < a - b` | `⊢ b < a` |

**R19 · `rw [Real.sqrt_lt' hy]`** changes the **goal**: it removes a root on the left of `<`. The lemma is
`0 < y → (√x < y ↔ x < y ^ 2)`. Placeholders: `(x y : ℝ) (hy : 0 < y)`.

| Before | After |
|---|---|
| `⊢ √x < y` | `⊢ x < y ^ 2` |

**R20 · `linarith`** **closes** a goal (`=`, `<` or `≤`) that follows by adding multiples of hypotheses. It
multiplies out the goal first and then treats `w ^ 2`, `a * w` and `√x` as unknowns. Placeholders:
`(a w x : ℝ)`.

| Before |
|---|
| `h : w ^ 2 = x ⊢ (a - w) ^ 2 + 2 * a * w = a ^ 2 + x` |

**W2: what a `some` answer tells you.** `lift` is the function of R10. From `h : lift x = some d`, apply
R10 → R11 → R12, R13 → R14. Then R16 and `refine ⟨?_, ?_⟩` leave two goals. The first takes R18 → R19 → R20.
R19 needs a proof of `0 < 2`: write `rw [sub_pos, Real.sqrt_lt' (by norm_num)]`. The second takes R20:

```lean-goal
⊢ 0 < d ∧ (2 - d) ^ 2 = x
⊢ 0 < 2 - √x ∧ (2 - (2 - √x)) ^ 2 = x
⊢ 0 < 2 - √x
⊢ (2 - (2 - √x)) ^ 2 = x
```

### From norms to squares

The formula of Part 1 is about `‖…‖ ^ 2`, but the claims are about `‖…‖`. Square both sides of the goal first.

**R21 · `rw [← sq_eq_sq₀ ha hb]`** changes the **goal**. The lemma is `0 ≤ a → 0 ≤ b → (a ^ 2 = b ^ 2 ↔ a = b)`,
used right to left. Placeholders: `(z : ℂ) (b : ℝ) (hb : 0 < b)`; here write
`rw [← sq_eq_sq₀ (norm_nonneg _) hb.le]`.

| Before | After |
|---|---|
| `⊢ ‖z‖ = b` | `⊢ ‖z‖ ^ 2 = b ^ 2` |

**R22 · `rw [H _ _ hx]`** changes the **goal**: it rewrites with a theorem `H` that has a hypothesis. Each `_` is
found from the goal, and `hx` proves the hypothesis. Placeholders: `(F K : ℝ → ℝ → ℝ) (a x : ℝ)` and
`H : ∀ s x, 0 < x → F s x = K s x`. Your `beam_dist_sq` has four arguments before its hypothesis.

| Before | After |
|---|---|
| `hx : 0 < x ⊢ P (F a x)` | `⊢ P (K a x)` |

**R23 · `intro s hs`** changes the **goal and the context**: the variable and the hypothesis move into the
context. Add one more name for each further `→`. Placeholders: `(Q : ℝ → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ (s : ℝ), 0 ≤ s → Q s` | `s : ℝ, hs : 0 ≤ s ⊢ Q s` |

**R24 · `rw [← sq_lt_sq₀ ha hb]`** changes the **goal**: R21 for `<`. Placeholders: `(z : ℂ) (a : ℝ) (ha : 0 < a)`;
here write `rw [← sq_lt_sq₀ ha.le (norm_nonneg _)]`.

| Before | After |
|---|---|
| `⊢ a < ‖z‖` | `⊢ a ^ 2 < ‖z‖ ^ 2` |

**R25 · `linarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]`** **closes** a goal that needs a product.
`sub_pos.2 h1 : 0 < a - s` comes from `h1 : s < a`, and `mul_pos` multiplies two positive facts. `linarith`
never multiplies hypotheses by itself, so you hand it the product. Placeholders: `(a b s : ℝ)`. The table shows
the same step in two halves: `have h := mul_pos …` first, then a plain `linarith` closes the goal.

| Before | After `have h := mul_pos (sub_pos.2 h1) (sub_pos.2 h2)` |
|---|---|
| `h1 : s < a, h2 : s < b ⊢ s * (a + b) < s ^ 2 + a * b` | `h : 0 < (a - s) * (b - s) ⊢ s * (a + b) < s ^ 2 + a * b` |

---

## Part 3 · `castCircle_complete`

Statement: if `castCircle p u c r = none`, then every point of the beam is strictly outside the circle. There are
two ways to get `none`: the line misses the circle (`disc < 0`), or the circle is behind the sensor
(`closest ≤ 0`). It uses R8–R11 and R22–R24 again (the second row of R11), plus three new entries.

**R26 · `rw [not_and_or, not_le, not_lt] at hc`** changes the **context**: the negation of an `∧` becomes an `∨`,
and each negated inequality turns around. Placeholders: `(a b : ℝ)`.

| Before | After `rw [not_and_or] at hc` | After `rw [not_le, not_lt] at hc` |
|---|---|---|
| `hc : ¬(0 ≤ a ∧ 0 < b) ⊢ G` | `hc : ¬0 ≤ a ∨ ¬0 < b ⊢ G` | `hc : a < 0 ∨ b ≤ 0 ⊢ G` |

**R27 · `rcases hc with ha | hb`** changes the **goal list**: one goal for each side of an `∨`. Placeholders:
`(A B : Prop)`.

| Before | After |
|---|---|
| `hc : A ∨ B ⊢ G` | `ha : A ⊢ G`, `hb : B ⊢ G` |

**R28 · `linarith [sq_nonneg e]` and `linarith [mul_nonneg hx (neg_nonneg.2 hy)]`** **close** a goal that needs a
square, or the product of a number `≥ 0` and a number `≤ 0`. You can list several facts, separated by commas.
`sq_nonneg e : 0 ≤ e ^ 2` needs no hypothesis. `neg_nonneg.2 hy : 0 ≤ -y` comes from `hy : y ≤ 0`. Placeholders:
`(x y : ℝ)`. The table shows the fact added by `have h := …`; then a plain `linarith` closes the goal.

| Before | After |
|---|---|
| `⊢ 2 * x * y ≤ x ^ 2 + y ^ 2` | `h : 0 ≤ (x - y) ^ 2 ⊢ 2 * x * y ≤ x ^ 2 + y ^ 2` |
| `hx : 0 ≤ x, hy : y ≤ 0 ⊢ x * y ≤ 0` | `h : 0 ≤ x * -y ⊢ x * y ≤ 0` |

**W3: what a `none` answer tells you.** From `h : lift x = none`, apply R10 → R11 → R26 → R27. The goal does not
change, but each case has its own `hx`. Each closes with one square (R28):

| Case | State | Close it with |
|---|---|---|
| the root does not exist | `hx : x < 0 ⊢ 0 < x ^ 2 - 2 * x + 1` | `linarith [sq_nonneg x]` |
| the root is too large | `hx : 4 ≤ x ⊢ 0 < x ^ 2 - 2 * x + 1` | `linarith [sq_nonneg (x - 4)]` |

**W4: the sign of a quadratic.** The first goal has the roots 1 and 3 and `h1 : x < 1`: first prove `h3 : x < 3`,
then use R25. The second has no root, because it is `(x - 2) ^ 2 + 1`: use `linarith [sq_nonneg (x - 2)]` (R28).

```lean-goal
⊢ 0 < x ^ 2 - 4 * x + 3
⊢ 0 < x ^ 2 - 4 * x + 5
```

---

## Traps

- Replace `sorry` with `by …` on its own line; leave the `-- END SPEC` line alone.
- **`none` is a claim, not an error.** It plays the role of `+inf`, "no return", in a ROS `LaserScan` message.
  That is why it needs its own theorem.
- **Why the sensor must be outside.** Put the sensor at 0, looking along `u = 1`, with `r = 1`. For `c = 1/2` the
  simulator answers `some (-1/2)`, a negative range. For `c = 0` it answers `none`, although the beam meets the
  circle at range 1. Both theorems are false without `hout`.
- `rw [disc] at h2` also unfolds the `disc` inside the root, so the root in `h2` no longer
  matches the root in the goal. Keep `disc` folded and add its equation as a separate fact (R9).
- Without that equation, `linarith` sees `disc p u c r` as an unknown number and fails.
- `rw [beam_dist_sq _ _ _ _ hu]` fails with `Did not find an occurrence of the pattern` while the goal still has
  `‖…‖` without `^ 2`. Square first (R21, R24).
- `rw` cannot work under `∀ s`. Use `intro` (R23) before R24.
- `rw [← sq_lt_sq₀]` without its two arguments adds the side goals `0 ≤ r` and `0 ≤ ‖…‖`. Leaving out `hu` in R22
  adds the side goal `‖u‖ = 1`.
- `split_ifs` sees an `if` only after the definition is unfolded, and only in the goal unless you write `at h`.
  Otherwise it says `no if-then-else conditions to split`.
- `ring` cannot close Part 1: it does not know `‖u‖ = 1`. Neither can `linarith`, which does not multiply `hu2` by
  `s ^ 2`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| add a fact | `have h : T := by …` | R1 |
| coordinates → squared norm | `rw [← Complex.normSq_apply, ← Complex.sq_norm]` | R2, R3 |
| `1 ^ n → 1` | `rw [one_pow]` | R4 |
| squared norms → coordinates | `simp only [f, Complex.sq_norm, Complex.normSq_apply]`, then `simp` | R5, R6 |
| equation that is a multiple of `h` | `linear_combination e * h` | R7 |
| square both sides of a hypothesis | `(sq_lt_sq₀ ha.le (norm_nonneg _)).2 h` | R8 |
| a definition as an equation | `have h : k x = … := rfl` | R9 |
| split an `if` in `h` | `simp only [f] at h`, then `split_ifs at h with hc` | R10, R11 |
| take `A ∧ B` apart | `obtain ⟨ha, hb⟩ := hc` | R12 |
| `some a = some d`, then replace `d` | `rw [Option.some.injEq] at h`, then `subst h` | R13, R14 |
| facts about `√x` | `Real.sqrt_nonneg x`, `Real.sq_sqrt hx` | R15, R16 |
| split `A ∧ B ∧ C` | `refine ⟨?_, ?_, ?_⟩` | R17 |
| `0 < a - √x → x < a ^ 2` | `rw [sub_pos, Real.sqrt_lt' ha]` | R18, R19 |
| add up hypotheses | `linarith` | R20 |
| square both sides of the goal | `rw [← sq_eq_sq₀ ha hb]` / `rw [← sq_lt_sq₀ ha hb]` | R21, R24 |
| use a theorem with a hypothesis | `rw [H _ _ hx]` | R22 |
| move `∀` and `→` into the context | `intro s hs` | R23 |
| `s` before both roots | `linarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]` | R25 |
| negated `∧` → two cases | `rw [not_and_or, not_le, not_lt] at hc`, then `rcases hc with ha \| hb` | R26, R27 |
| a square, or `≥ 0` times `≤ 0` | `linarith [sq_nonneg e]` / `linarith [mul_nonneg hx (neg_nonneg.2 hy)]` | R28 |
| see the state | infoview | |
