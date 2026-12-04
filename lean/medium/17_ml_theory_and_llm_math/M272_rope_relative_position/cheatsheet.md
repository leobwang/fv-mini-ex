# M272 · RoPE scores depend only on relative position: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `intro` (E003) and `rw`, `rw [← h]` (E009);
`congr` (E051, used here with a depth, R2); `push_cast` (E063, R10); complex numbers with `re`, `I` and
`conj`, and `ring_nf` (E073, R11). **New here:** the complex exponential `cexp` as a rotation; the conjugate
as the ring map `starRingEnd ℂ` and the lemmas that push it through products, `cexp`, real casts and `I`
(`map_mul`, `Complex.exp_conj`, `Complex.conj_ofReal`, `Complex.conj_I`); termwise equality of sums
(`Finset.sum_congr`); `ring_nf` as a closer that also normalizes inside `cexp`; and
`Complex.norm_exp_ofReal_mul_I`.

Why it matters: RoPE (rotary position embedding, used by LLaMA-style transformers) splits the query and the key
of an attention head into p pairs of reals and turns pair `i` by the angle `m * θ i`, where `m` is the token's
position and `θ i` a fixed frequency. The attention score is the dot product of query and key. Part 1 proves
that the score of a query at `m` with a key at `n` depends on `m` and `n` only through `m - n`; Part 2 states
it as shift invariance; Part 3 proves that the turn changes no length.

One complex number is one 2×2 rotation block. The pair `(x, y)` is `z = x + y I`, and
`z * cexp (φ * I) = (x cos φ - y sin φ) + (x sin φ + y cos φ) I`, which is the matrix
`[[cos φ, -sin φ], [sin φ, cos φ]]` applied to `(x, y)`. For a second pair `w = u + v I`,
`Re (z * conj w) = x u + y v`, the real dot product of the two pairs, so `rscore` adds up the real dot
products of all p pairs.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℂ → Prop`, or `ℝ → Prop`). The step changes only the part inside
  `P (…)`, wherever it sits in a larger goal.
- "no goals" means the tactic closed the goal.
- Placeholders are written as Lean binders. `{ι : Type} [Fintype ι]` is any finite index type (`Fin 3`,
  `Fin p`, `Bool`), which is what a `∑ i` over all indices needs.
- The guide's objects and their roles here:
  - `spin φ z i = z i * cexp (↑(φ i) * I)` turns coordinate `i` by its own angle `φ i`. It plays `rope θ m`,
    whose angle is `φ i = ↑m * θ i`.
  - `pair z w = ∑ i, z i * w i` plays `rscore` for `unfold` (it has no `conj` and no `.re`).
  - `z w : ℂ` play `q i` and `k i`, the angles `a b : ℝ` play `↑m * θ i` and `↑n * θ i`, and `F`, `G` in R12
    play `rscore (rope θ _ q) (rope θ _ k)` and `rscore (rope θ _ q) k`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin p → ℂ` | p complex numbers: a vector of 2p reals, stored as p pairs |
| `cexp z` | `Complex.exp z`, the complex exponential (you type `exp` under `open Complex`) |
| `I` | the imaginary unit, `I * I = -1` |
| `cexp (↑x * I)` | the unit complex number at angle `x` (`cos x + sin x * I`): multiplying by it turns by `x` |
| `↑(↑m * θ i)` | the integer `m` cast to ℝ, times `θ i`, and the real product cast to ℂ |
| `(starRingEnd ℂ) z` | the complex conjugate `conj z` (flips the sign of the imaginary part) |
| `S.re` | the real part of the complex number `S` |
| `‖z‖` | the modulus (length) of `z`; `‖z‖ ^ 2 = (re z)² + (im z)²` |
| `∀ x ∈ univ, f x = g x` | one equation per index; `univ` is the finset of all indices |
| `a✝ : i ∈ univ` | the unnamed fact left by `intro i _` |
| `case e_a` | the name `congr` gives the goal about the arguments |

---

## Part 1 · `rscore_rope_relative`

Statement: `rscore (rope θ m q) (rope θ n k) = rscore (rope θ (m - n) q) k`. Turning the query by its position
`m` and the key by `n` gives the same score as turning only the query, by `m - n`.

### Opening the definitions and going to one coordinate

**R1 · `unfold pair spin`** changes the **goal**: each defined name is replaced by its body, and the body's
`fun i` is applied to the index, so `spin φ z i` becomes `z i * cexp (↑(φ i) * I)`. Placeholders:
`{ι : Type} [Fintype ι] (φ : ι → ℝ) (z w : ι → ℂ)`.

| Before | After |
|---|---|
| `⊢ P (pair (spin φ z) w)` | `⊢ P (∑ i, z i * cexp (↑(φ i) * I) * w i)` |

**R2 · `congr 1`** changes the **goal**: it strips one function application that both sides share. Here it is
`Complex.re`, so equal real parts follow from equal complex numbers. Placeholders: `(S T : ℂ)`.

| Before | After |
|---|---|
| `⊢ S.re = T.re` | `⊢ S = T` |

**R3 · `apply Finset.sum_congr rfl`**, then `intro i _`, changes the **goal and the context**. The lemma is
`Finset.sum_congr : s₁ = s₂ → (∀ x ∈ s₂, f x = g x) → s₁.sum f = s₂.sum g`; `rfl` says both sums run over
`univ`. Placeholders: `{ι : Type} [Fintype ι] (f g : ι → ℂ)`.

| Before | After `apply Finset.sum_congr rfl` | After `intro i _` |
|---|---|---|
| `⊢ ∑ i, f i = ∑ i, g i` | `⊢ ∀ x ∈ univ, f x = g x` | `i : ι, a✝ : i ∈ univ ⊢ f i = g i` |

### Conjugating a rotation

**R4 · `rw [map_mul]`** changes the **goal**. The lemma is `map_mul f x y : f (x * y) = f x * f y` for any map
`f` that respects multiplication; the conjugate `starRingEnd ℂ` is one. Placeholders: `(z w : ℂ)`.

| Before | After |
|---|---|
| `⊢ P ((starRingEnd ℂ) (z * w))` | `⊢ P ((starRingEnd ℂ) z * (starRingEnd ℂ) w)` |

**R5 · `rw [← Complex.exp_conj]`** changes the **goal**. The lemma is
`Complex.exp_conj x : cexp ((starRingEnd ℂ) x) = (starRingEnd ℂ) (cexp x)`, and `←` uses it right to left: the
conjugate moves inside the exponential. Placeholders: `(z : ℂ)`.

| Before | After |
|---|---|
| `⊢ P ((starRingEnd ℂ) (cexp z))` | `⊢ P (cexp ((starRingEnd ℂ) z))` |

**R6 · `rw [Complex.conj_ofReal]`** changes the **goal**: a real number cast to ℂ is its own conjugate,
`(starRingEnd ℂ) ↑r = ↑r`. Placeholders: `(r : ℝ)`.

| Before | After |
|---|---|
| `⊢ P ((starRingEnd ℂ) ↑r)` | `⊢ P ↑r` |

**R7 · `rw [Complex.conj_I]`** changes the **goal**: `(starRingEnd ℂ) I = -I`. Together, R4, R6 and R7 turn
`conj (↑x * I)` into `↑x * -I`: the conjugate of a turn by `x` is a turn by `-x`. Placeholders: none.

| Before | After |
|---|---|
| `⊢ P ((starRingEnd ℂ) I)` | `⊢ P (-I)` |

### Merging the two rotations

**R8 · `rw [mul_mul_mul_comm]`** changes the **goal**: `a * b * (c * d) = a * c * (b * d)`, which brings `b`
and `d` (here the two exponentials) next to each other. Placeholders: `(a b c d : ℂ)`.

| Before | After |
|---|---|
| `⊢ P (a * b * (c * d))` | `⊢ P (a * c * (b * d))` |

**R9 · `rw [← Complex.exp_add]`** changes the **goal**. The lemma is
`Complex.exp_add x y : cexp (x + y) = cexp x * cexp y`; right to left, two turns become one turn by the sum of
the angles. Placeholders: `(x y : ℂ)`.

| Before | After |
|---|---|
| `⊢ P (cexp x * cexp y)` | `⊢ P (cexp (x + y))` |

**R10 · `push_cast`** changes the **goal**: casts move inward until each sits on a single variable,
`↑(↑m * r) = ↑m * ↑r` and `↑(m - n) = ↑m - ↑n`. Then `ring_nf` (R11) can compare the two sides, treating
`↑m`, `↑(θ i)` and `I` as unknowns. Placeholders: `(m n : ℤ) (r : ℝ)`.

| Before | After |
|---|---|
| `⊢ P ↑(↑(m - n) * r)` | `⊢ P ((↑m - ↑n) * ↑r)` |

**R11 · `ring_nf`** **closes** the goal here. It puts both sides in ring normal form (TACTIC_STATES), and it
also normalizes the arguments of functions such as `cexp`, so `cexp (x + y)` and `cexp (y + x)` become the same
term. `ring` treats each `cexp (…)` as a fixed unknown: on such a goal it fails, falls back to `ring_nf` and
prints `Try this: ring_nf`. Placeholders: `(z w x y : ℂ)`.

| Before | After |
|---|---|
| `⊢ z * cexp (x + y) * w = w * z * cexp (y + x)` | no goals |

**W1: turn `z` by `a` and `w` by `b`; the product with the conjugate turns by `a - b`** (R4, R5, R4, R6, R7
in one `rw`, then R8, R9, then R10, and R11 closes the goal):

```lean-goal
⊢ z * cexp (↑a * I) * (starRingEnd ℂ) (w * cexp (↑b * I)) = z * (starRingEnd ℂ) w * cexp (↑(a - b) * I)
⊢ z * cexp (↑a * I) * ((starRingEnd ℂ) w * cexp (↑b * -I)) = z * (starRingEnd ℂ) w * cexp (↑(a - b) * I)
⊢ z * (starRingEnd ℂ) w * cexp (↑a * I + ↑b * -I) = z * (starRingEnd ℂ) w * cexp (↑(a - b) * I)
⊢ z * (starRingEnd ℂ) w * cexp (↑a * I + ↑b * -I) = z * (starRingEnd ℂ) w * cexp ((↑a - ↑b) * I)
```

In the exercise the right side is `q i * cexp (…) * (starRingEnd ℂ) (k i)`, with the exponential in the middle.
No reordering step is needed: R11 reorders the factors and normalizes the exponents in one go.

---

## Part 2 · `rscore_rope_shift`

Statement: `rscore (rope θ (m + s) q) (rope θ (n + s) k) = rscore (rope θ m q) (rope θ n k)`. Moving query and
key by the same `s` changes no score. Use Part 1 on both sides: each becomes a score at a difference, and the two
differences are equal.

**R12 · `rw [hF, hF]`** changes the **goal**. `hF : ∀ a b, F a b = G (a - b)` holds for every `a b`. Each
`rw [hF]` finds the first `F _ _` in the goal, fixes `a` and `b` there and rewrites that instance; the second
`rw [hF]` catches the other one. A theorem such as `rscore_rope_relative` is used the same way.
Placeholders: `(F : ℤ → ℤ → ℝ) (G : ℤ → ℝ) (a b c d : ℤ)`, `(P : ℝ → ℝ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (F a b) (F c d)` | `⊢ P (G (a - b)) (G (c - d))` |

**R13 · `rw [add_sub_add_right_eq_sub]`** changes the **goal**: `a + c - (b + c) = a - b`. When the goal then
has the same expression on both sides, `rw` closes it with `rfl`. Placeholders: `(a b c : ℤ)`.

| Before | After |
|---|---|
| `⊢ P (a + c - (b + c))` | `⊢ P (a - b)` |

**W3: a shift added on the LEFT** (R12, then `rw [add_sub_add_left_eq_sub]`, `c + a - (c + b) = a - b`, which
closes the goal):

```lean-goal
⊢ F (c + a) (c + b) = F a b
⊢ G (c + a - (c + b)) = G (a - b)
```

---

## Part 3 · `rope_sum_norm_sq`

Statement: `∑ i, ‖rope θ m q i‖ ^ 2 = ∑ i, ‖q i‖ ^ 2`. The squared length of the 2p-vector does not change. Go to
one coordinate with R3, open `rope` with R1, and use that a rotation has length 1.

**R14 · `rw [norm_mul]`** changes the **goal**: `‖z * w‖ = ‖z‖ * ‖w‖`. Placeholders: `(z w : ℂ)`.

| Before | After |
|---|---|
| `⊢ P ‖z * w‖` | `⊢ P (‖z‖ * ‖w‖)` |

**R15 · `rw [Complex.norm_exp_ofReal_mul_I]`** changes the **goal**: `‖cexp (↑x * I)‖ = 1` for real `x`. The
exponent must have exactly the shape `↑x * I`, which `rope` gives with `x = ↑m * θ i`. Placeholders: `(x : ℝ)`.

| Before | After |
|---|---|
| `⊢ P ‖cexp (↑x * I)‖` | `⊢ P 1` |

**R16 · `rw [mul_one]`** **closes** the goal here: `a * 1 = a`, and the goal becomes `a ^ 2 = a ^ 2`, which
`rw` closes with `rfl`. Placeholders: `(a : ℝ)`.

| Before | After |
|---|---|
| `⊢ (a * 1) ^ 2 = a ^ 2` | no goals |

**W2: turning every coordinate keeps the sum of moduli** (no square here; R3, R1, then R14, R15, R16 in one
`rw`, which closes the goal):

```lean-goal
⊢ ∑ i, ‖spin φ z i‖ = ∑ i, ‖z i‖
⊢ ∀ x ∈ univ, ‖spin φ z x‖ = ‖z x‖
⊢ ‖spin φ z i‖ = ‖z i‖
⊢ ‖z i * cexp (↑(φ i) * I)‖ = ‖z i‖
```

---

## Traps

- Plain `congr` (no number) at the `.re` step goes past the sum to `(fun i => …) = fun i => …`, and
  `apply Finset.sum_congr rfl` then fails to unify. Use `congr 1` (R2), or follow plain `congr` with `funext i`.
- `simp [rscore, rope]` makes things worse: it splits every product into real and imaginary parts and stops
  with `(cexp …).re` and `(cexp …).im` terms it cannot combine. `simp`, `grind` and `aesop` all fail here.
- `ring` does not close the last goal of Part 1 by itself. It treats `cexp (↑m * ↑(θ i) * I + ↑n * ↑(θ i) * -I)`
  and `cexp ((↑m - ↑n) * ↑(θ i) * I)` as two different unknowns, fails, falls back to `ring_nf` and prints
  `Try this: ring_nf`. Write `ring_nf` (R11), which normalizes inside `cexp` too.
- `ring_nf` cannot see through casts: before `push_cast` the exponents contain `↑(↑(m - n) * θ i)` and
  `↑(↑m * θ i)` as different unknowns, so `ring_nf` leaves the goal open. Run R10 first.
- `Complex.exp_conj` is stated as `cexp (conj x) = conj (cexp x)`. To move the conjugate inside, use it right to
  left: `rw [← Complex.exp_conj]` (R5).
- `rw [← Complex.exp_add]` (R9) needs the two exponentials side by side, `cexp x * cexp y`. Without R8 first it
  fails ("Did not find an occurrence of the pattern `cexp ?x * cexp ?y`").
- `map_mul` is needed twice in Part 1: once on `conj (k i * cexp …)` and once on `conj (↑x * I)`, which only
  appears after R5. With one `map_mul`, `rw [Complex.conj_ofReal]` fails ("Did not find an occurrence of the
  pattern `(starRingEnd ℂ) ↑?r`").

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| expose definitions | `unfold rscore rope` / `unfold rope` | R1 |
| `S.re = T.re` ← `S = T` | `congr 1` | R2 |
| equal sums ← equal terms | `apply Finset.sum_congr rfl`, then `intro i _` | R3 |
| `conj (z * w)` → `conj z * conj w` | `rw [map_mul]` | R4 |
| `conj (cexp z)` → `cexp (conj z)` | `rw [← Complex.exp_conj]` | R5 |
| `conj ↑r` → `↑r` | `rw [Complex.conj_ofReal]` | R6 |
| `conj I` → `-I` | `rw [Complex.conj_I]` | R7 |
| `a * b * (c * d)` → `a * c * (b * d)` | `rw [mul_mul_mul_comm]` | R8 |
| `cexp x * cexp y` → `cexp (x + y)` | `rw [← Complex.exp_add]` | R9 |
| casts onto single variables | `push_cast` | R10 |
| close a ring identity, normalizing inside `cexp` too | `ring_nf` | R11 |
| rewrite two instances of a `∀` theorem | `rw [thm, thm]` | R12 |
| `a + c - (b + c)` → `a - b` | `rw [add_sub_add_right_eq_sub]` | R13 |
| `‖z * w‖` → `‖z‖ * ‖w‖` | `rw [norm_mul]` | R14 |
| `‖cexp (↑x * I)‖` → `1` | `rw [Complex.norm_exp_ofReal_mul_I]` | R15 |
| `a * 1` → `a` | `rw [mul_one]` | R16 |
