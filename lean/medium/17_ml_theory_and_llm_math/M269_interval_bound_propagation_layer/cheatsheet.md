# M269 · Interval bound propagation through one ReLU layer is sound: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `have`, `intro`, `constructor` and `<;>`;
`obtain` (E005), `linarith` (E035, R10 here). E152 introduced `relu t = max t 0`, vectors `Fin n → ℝ`,
matrices `Matrix (Fin m) (Fin n) ℝ` and `*ᵥ`. M263 introduced `Finset.sum_le_sum` (R12 here) and the
`(_ : j ∈ univ)` binder. **New here:** interval bound propagation (IBP) in its centre/radius form; the
coordinate of `W *ᵥ x + b` as an explicit sum (`Pi.add_apply`, `Matrix.mulVec`, `dotProduct`); the
entrywise absolute value `W.map abs`; and the absolute-value lemmas `abs_le`, `abs_mul`,
`Finset.abs_sum_le_sum_abs`, `mul_le_mul_of_nonneg_left`, `max_le_max`.

Why it matters: a robustness certifier (IBP, as in "certified training") must say, for every input `x`
in a box `l ≤ x ≤ u`, where each neuron's output can land, without trying the inputs one by one. IBP
pushes the box through the layer: the centre goes through `W` and `b` as usual, and the radius goes
through `|W|`, because each coordinate of `x` can move up to its radius in either direction. Part 1
proves the box after the affine map is sound, Part 2 that it stays sound through ReLU, Part 3 that the
bounds are in the right order.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`, `simp only`, `have` or `exact`. It says what
changes (**goal**, **context**, or **goal list**), lists the placeholders with their types, then shows
the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal. `G : Prop` is any goal; an entry that only adds a hypothesis shows
  the new hypothesis and leaves `⊢ G` alone.
- "no goals" means the tactic closed the goal.
- Placeholders are written as Lean binders. `{p q : ℕ}` are sizes, `{ι : Type}` is any index type.
  Every entry works over `ℝ`.
- Guide objects and the roles they play: `M v d` stand for `W x b`; `k t` for the row and column
  indices `i j`; `lo hi` for the box ends `l u`. `shiftBy M v d = M *ᵥ v + d` has the shape of
  `outMid` for `unfold` (R1). `capPair p q = (max p 1, max q 1)` stands in for `ibpLayer` with
  `max · 1` in place of `relu` (W5). In W6, `F G H` stand for the lower bound, `relu (W *ᵥ x + b)` and
  the upper bound.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin n → ℝ` | a real vector with coordinates `x 0, …, x (n - 1)` |
| `Matrix (Fin m) (Fin n) ℝ` | an `m × n` real matrix; `W i j` is row `i`, column `j` |
| `W *ᵥ x` | the matrix-vector product, `(W *ᵥ x) i = ∑ j, W i j * x j` (needs `open Matrix`) |
| `(W *ᵥ x + b) i` | coordinate `i` of the vector `W *ᵥ x + b`: the pre-activation of neuron `i` |
| `W.map abs` | the matrix with entries `\|W i j\|`; `W.map abs i j` is printed for one entry |
| `\|a\|` | the absolute value of the real `a` |
| `∑ j, f j` | the sum over all indices `j`; after a rewrite Lean may rename `j` to `x`, or to `x_1` when `x` is taken |
| `mid l u`, `rad l u` | the centre `(l j + u j) / 2` and the radius `(u j - l j) / 2` of the box, per coordinate |
| `outMid W b l u`, `outRad W l u` | `W *ᵥ mid l u + b` and `W.map abs *ᵥ rad l u`: centre and radius after the affine map |
| `(ibpLayer W b l u).1 i` | coordinate `i` of the first (lower) vector of the pair; `.2` is the upper one |
| `(a, c).1` | the first component of a pair, `a` |
| `relu t` | `max t 0` |
| `-(hi - lo) ≤ s - lo ∧ s - lo ≤ hi - lo` | what `\|s - lo\| ≤ hi - lo` becomes after `rw [abs_le]` |

---

## Part 1 · `affine_in_box`

Statement: if every `l j ≤ x j ≤ u j`, then `outMid W b l u i - outRad W l u i ≤ (W *ᵥ x + b) i ≤
outMid W b l u i + outRad W l u i`. Subtracting the centre leaves the error
`e = ∑ j, W i j * (x j - mid l u j)`. Each `x j - mid l u j` is at most `rad l u j` in absolute value, so
`|e| ≤ ∑ j, |W i j| * rad l u j`, and that sum is `outRad W l u i`.

### The error identity

**R1 · `unfold D`** changes the **goal**: the defined name is replaced by its body. A body that is a
vector expression (no `fun`) stays applied to the coordinate: `(M *ᵥ v + d) k`. The same tactic opens
`outMid`, `outRad`, `mid` and `rad`. Placeholders: `{p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
(v : Fin q → ℝ) (d : Fin p → ℝ) (k : Fin p)`, with the guide's `shiftBy M v d = M *ᵥ v + d`.

| Before | After |
|---|---|
| `⊢ P (shiftBy M v d k)` | `⊢ P ((M *ᵥ v + d) k)` |

**R2 · `rw [Pi.add_apply]`** changes the **goal**. The lemma is `(f + g) i = f i + g i`: a coordinate of
a sum of vectors is the sum of the coordinates. One `rw` fixes `f` and `g` at the first match, so
`(W *ᵥ x + b) i` and `(W *ᵥ mid l u + b) i` need `rw [Pi.add_apply, Pi.add_apply]`. Placeholders:
`{ι : Type} (f g : ι → ℝ) (k : ι)`.

| Before | After |
|---|---|
| `⊢ P ((f + g) k)` | `⊢ P (f k + g k)` |

**R3 · `simp only [Matrix.mulVec, dotProduct]`** changes the **goal**: a coordinate of `M *ᵥ v` becomes
the sum it stands for. `Matrix.mulVec M v k` is the dot product of row `k` with `v`, and
`dotProduct v w = ∑ i, v i * w i`. Placeholders: `{p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
(v : Fin q → ℝ) (k : Fin p)`.

| Before | After |
|---|---|
| `⊢ P ((M *ᵥ v) k)` | `⊢ P (∑ x, M k x * v x)` |

**R4 · `simp only [mul_sub]`** changes the **goal**. The lemma is `a * (b - c) = a * b - a * c`;
`simp only` applies it under the binder `∑`, where `rw` cannot reach. Placeholders:
`{q : ℕ} (a v w : Fin q → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ t, a t * (v t - w t))` | `⊢ P (∑ x, (a x * v x - a x * w x))` |

**R5 · `simp only [Finset.sum_sub_distrib]`** changes the **goal**. The lemma is
`∑ x ∈ s, (f x - g x) = ∑ x ∈ s, f x - ∑ x ∈ s, g x`. Placeholders: `{q : ℕ} (f g : Fin q → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ t, (f t - g t))` | `⊢ P (∑ x, f x - ∑ x, g x)` |

After R1–R5, `key` is an identity in the unknowns `∑ …` and `b i`, which `ring` closes (TACTIC_STATES).

**W1: without an offset, the difference of two products is one sum** (R3, R4, then R5 makes both sides
identical and closes the goal). With an offset `d`, R2 comes first and `ring` cancels the `d k`.

```lean-goal
⊢ (M *ᵥ v) k - (M *ᵥ w) k = ∑ t, M k t * (v t - w t)
⊢ ∑ x, M k x * v x - ∑ x, M k x * w x = ∑ t, M k t * (v t - w t)
⊢ ∑ x, M k x * v x - ∑ x, M k x * w x = ∑ x, (M k x * v x - M k x * w x)
```

### The error is at most the radius

**R6 · `have h : |∑ t, f t| ≤ ∑ t, |f t| := Finset.abs_sum_le_sum_abs f univ`** changes the
**context**. The lemma is `Finset.abs_sum_le_sum_abs f s : |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i|`, the
triangle inequality for a finite sum. With the type written out, `Finset.abs_sum_le_sum_abs _ _` finds
`f` and `univ` by itself; without it, pass the terms as a `fun`. Placeholders: `{q : ℕ} (f : Fin q → ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : \|∑ t, f t\| ≤ ∑ t, \|f t\| ⊢ G` |

**R7 · `rw [abs_mul]`** changes the **goal**: `|a * b| = |a| * |b|`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P \|a * b\|` | `⊢ P (\|a\| * \|b\|)` |

**R8 · `obtain ⟨h1, h2⟩ := h`** changes the **context**: a proof of `A ∧ B` becomes its two halves.
`h` can be any proof of a conjunction: `hx j` for `hx : ∀ j, A j ∧ B j`, or a theorem applied to its
arguments (`affine_in_box W b l u x hx i`). Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ⊢ G` | `h1 : A, h2 : B ⊢ G` |

**R9 · `rw [abs_le]`** changes the **goal** (or, with `at h`, the **context**). The lemma is
`|a| ≤ b ↔ -b ≤ a ∧ a ≤ b`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ \|a\| ≤ b` | `⊢ -b ≤ a ∧ a ≤ b` |
| `h : \|a\| ≤ b ⊢ False` | `h : -b ≤ a ∧ a ≤ b ⊢ False` |

**R10 · `linarith`** **closes** a goal that follows linearly from the hypotheses. Numerals such as `/ 2`
are fine. `|…|`, `∑ …` and `max …` are unknowns to it, so `|e| ≤ r` says nothing about `e` until R9
splits it. It uses both halves of a hypothesis `A ∧ B` by itself. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `h : a ≤ b ∧ b ≤ c / 2 ⊢ 2 * a ≤ c` | no goals |

**W2: distance to the lower end of an interval** (R9, then `constructor <;> linarith` closes both
halves). In the exercise the same steps, after `unfold mid rad`, give `|x j - mid l u j| ≤ rad l u j`.

```lean-goal
⊢ |s - lo| ≤ hi - lo
⊢ -(hi - lo) ≤ s - lo ∧ s - lo ≤ hi - lo
```

**R11 · `exact mul_le_mul_of_nonneg_left h (abs_nonneg a)`** **closes** `|a| * b ≤ |a| * c`. The lemma
is `mul_le_mul_of_nonneg_left : b ≤ c → 0 ≤ a → a * b ≤ a * c`: multiplying by a nonnegative number
keeps `≤`. `abs_nonneg a : 0 ≤ |a|`. Placeholders: `(a b c : ℝ) (h : b ≤ c)`.

| Before | After |
|---|---|
| `h : b ≤ c ⊢ \|a\| * b ≤ \|a\| * c` | no goals |

**R12 · `have h := Finset.sum_le_sum (fun t (_ : t ∈ univ) => hle t)`** changes the **context**. The
lemma is `Finset.sum_le_sum : (∀ i ∈ s, f i ≤ g i) → s.sum f ≤ s.sum g`; the binder `(_ : t ∈ univ)`
says the sum runs over all indices. Placeholders: `{q : ℕ} (f g : Fin q → ℝ) (hle : ∀ t, f t ≤ g t)`.

| Before | After |
|---|---|
| `⊢ G` | `h : ∑ i, f i ≤ ∑ i, g i ⊢ G` |

**R13 · `simp only [Matrix.map_apply]`** changes the **goal**. The lemma is
`M.map f i j = f (M i j)`: the entries of `M.map abs` are the absolute values of the entries of `M`.
Placeholders: `{p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (k : Fin p) (t : Fin q)`.

| Before | After |
|---|---|
| `⊢ P (M.map abs k t)` | `⊢ P \|M k t\|` |

**W3: inputs bounded by 2 instead of a radius.** R6 gives `h1`. The term bound
`h2 : ∀ t, |a t * v t| ≤ |a t| * 2` is `intro t`, R7 (the goal becomes `|a t| * |v t| ≤ |a t| * 2`),
then R11 with `hv t`. R12 sums it into `h3`, and `linarith` closes the goal from `h1` and `h3`. The goal
stays the same throughout; only the context grows:

| After R6 | After R12 |
|---|---|
| `h1 : \|∑ t, a t * v t\| ≤ ∑ t, \|a t * v t\| ⊢ \|∑ t, a t * v t\| ≤ ∑ t, \|a t\| * 2` | `h3 : ∑ i, \|a i * v i\| ≤ ∑ i, \|a i\| * 2 ⊢ \|∑ t, a t * v t\| ≤ ∑ t, \|a t\| * 2` |

**W4: a coordinate of `M.map abs *ᵥ w` as a sum** (R3, then R13 makes both sides identical). This is
how `outRad W l u i` turns into `∑ j, |W i j| * rad l u j` after `unfold outRad`.

```lean-goal
⊢ (M.map abs *ᵥ w) k = ∑ t, |M k t| * w t
⊢ ∑ x, M.map abs k x * w x = ∑ t, |M k t| * w t
```

---

## Part 2 · `ibpLayer_sound`

Statement: for `x` in the box, `(ibpLayer W b l u).1 i ≤ relu ((W *ᵥ x + b) i) ≤ (ibpLayer W b l u).2 i`.
Read through the definitions, the three numbers are `max (outMid … - outRad …) 0`,
`max ((W *ᵥ x + b) i) 0` and `max (outMid … + outRad …) 0`, and Part 1 orders what is inside the `max`.
`relu` is monotone, so the order survives.

**R14 · `exact max_le_max h le_rfl`** **closes** `max a e ≤ max c e` from `h : a ≤ c`. The lemma is
`max_le_max : a ≤ c → b ≤ d → max a b ≤ max c d`, and `le_rfl : e ≤ e` handles the equal second
arguments (here `0`). `exact` unfolds `relu` and the pair projections `.1 i`, `.2 i` by itself, so no
`unfold` is needed first (W5 shows this). Placeholders: `(a c e : ℝ) (h : a ≤ c)`.

| Before | After |
|---|---|
| `h : a ≤ c ⊢ max a e ≤ max c e` | no goals |

**W5: bounds survive `max · 1`** (`constructor`, then R14 in each goal). The goals still show
`(capPair p q).1` and `.2`; `exact` reads them as `max p 1` and `max q 1` without an `unfold`:

```lean-goal
⊢ (capPair p q).1 ≤ max s 1 ∧ max s 1 ≤ (capPair p q).2
⊢ (capPair p q).1 ≤ max s 1
⊢ max s 1 ≤ (capPair p q).2
```

---

## Part 3 · `ibpLayer_le`

Statement: if every `l j ≤ u j`, then `(ibpLayer W b l u).1 i ≤ (ibpLayer W b l u).2 i`. The box is not
empty: it contains its centre `mid l u`. Part 2 at `x := mid l u` puts one number between the two
bounds, and `≤` chains.

**R15 · `linarith [h k]`** **closes** the goal using the extra fact `h k`. `linarith` reads only
hypotheses that are (in)equalities, so a `∀` such as `h : ∀ k, lo k ≤ hi k` must be instantiated; the
brackets add the instance. Placeholders: `{q : ℕ} (lo hi : Fin q → ℝ) (k : Fin q)`.

| Before | After |
|---|---|
| `h : ∀ (k : Fin q), lo k ≤ hi k ⊢ lo k ≤ (lo k + 3 * hi k) / 4` | no goals |

**R16 · `exact le_trans h1 h2`** **closes** `a ≤ c` from `h1 : a ≤ b` and `h2 : b ≤ c`. Placeholders:
`(a b c : ℝ)`.

| Before | After |
|---|---|
| `h1 : a ≤ b, h2 : b ≤ c ⊢ a ≤ c` | no goals |

**W6: a sandwich at one witness gives an ordering** (R8 on `hs lo le_rfl hlh`, the witness `s := lo`,
then R16). In the exercise the witness is `mid l u` and the sandwich is Part 2.

```lean-goal
⊢ F lo hi ≤ H lo hi
```

---

## Traps

- `rw [mul_sub]` cannot reach `W i j * (x j - mid l u j)` under `∑ j`; use `simp only [mul_sub]` (R4).
- `rw [Pi.add_apply]` rewrites one vector sum: `(W *ᵥ x + b) i` and `(W *ᵥ mid l u + b) i` need it twice.
- After R3, a bound variable may print as `x_1`, because the input vector is already called `x`. It is
  only a name.
- `linarith` treats `|e|` as an unknown, so `hle : |e| ≤ r` alone proves nothing about `e`: turn it into
  `-r ≤ e ∧ e ≤ r` with `rw [abs_le] at hle` first (R9).
- `linarith` does not unfold definitions: open `mid` and `rad` before proving
  `|x j - mid l u j| ≤ rad l u j`, and open `outRad` (R1, R3, R13) before the final `linarith` of step 2.
- A hypothesis `∀ j, …` is invisible to `linarith`: take `hx j` apart (R8) or pass `h j` in brackets (R15).
- `Finset.abs_sum_le_sum_abs _ _` needs the stated type to know what is summed. Without a type, pass
  the terms: `Finset.abs_sum_le_sum_abs (fun j => W i j * (x j - mid l u j)) univ` (R6).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| open a definition | `unfold outMid` / `unfold mid rad` | R1 |
| `(f + g) k` → `f k + g k` | `rw [Pi.add_apply]` | R2 |
| `(M *ᵥ v) k` → `∑ t, M k t * v t` | `simp only [Matrix.mulVec, dotProduct]` | R3 |
| `a * (b - c)` under `∑` | `simp only [mul_sub]` | R4 |
| `∑ (f - g)` → `∑ f - ∑ g` | `simp only [Finset.sum_sub_distrib]` | R5 |
| identity in the unknowns | `ring` | TACTIC_STATES |
| `\|∑ f\| ≤ ∑ \|f\|` | `have h : \|∑ t, f t\| ≤ ∑ t, \|f t\| := Finset.abs_sum_le_sum_abs _ _` | R6 |
| `\|a * b\|` → `\|a\| * \|b\|` | `rw [abs_mul]` | R7 |
| halves of `A ∧ B` | `obtain ⟨h1, h2⟩ := h` | R8 |
| `\|a\| ≤ b` ↔ two bounds | `rw [abs_le]`, `rw [abs_le] at h` | R9 |
| finish a linear goal | `linarith` | R10 |
| multiply a bound by `\|a\|` | `exact mul_le_mul_of_nonneg_left h (abs_nonneg a)` | R11 |
| termwise bound → sum bound | `have h := Finset.sum_le_sum (fun t (_ : t ∈ univ) => hle t)` | R12 |
| `M.map abs k t` → `\|M k t\|` | `simp only [Matrix.map_apply]` | R13 |
| `max a 0 ≤ max c 0` from `a ≤ c` | `exact max_le_max h le_rfl` | R14 |
| `linarith` with an instance of a `∀` | `linarith [h k]` | R15 |
| chain `a ≤ b ≤ c` | `exact le_trans h1 h2` | R16 |
