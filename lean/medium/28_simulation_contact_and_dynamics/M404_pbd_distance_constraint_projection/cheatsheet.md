# M404 · Position-based dynamics: projecting a distance constraint: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** vectors in space with their length (norm),
equations between vectors (`match_scalars`, `module`), the norm of a multiple, and the question which factor
of a product is zero.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`.
- `G` and `Q` are any propositions that the step leaves alone.
- `E` is any real vector space with a norm. In the guide it is declared once, by
  `variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]`: the first bracket gives `+`, `-`, `0` and
  `‖·‖`, the second gives `c • a` for a real number `c`. The exercise's `V3` qualifies.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

In the exercise, replace the final `sorry` of a theorem by `by` and your tactics.

## Reading the goals

| You see | It means |
|---|---|
| `V3`, `EuclideanSpace ℝ (Fin 3)` | vectors in space with three real coordinates. You never need the coordinates |
| `p1`, `p2` | the positions of the two particles before the projection |
| `w1`, `w2` | the inverse masses: `1 / mass`, or 0 for a pinned particle |
| `L` | the rest length: the distance that the rod should have |
| `‖a‖` | the norm (Euclidean length) of the vector `a`; for a number, its absolute value |
| `c • a` | the number `c` times the vector `a`. `c • d • a` is `c • (d • a)` |
| `‖p1 - p2‖ - L` | the length error: `> 0` when the rod is stretched, `< 0` when it is compressed |
| `(1 / ‖p1 - p2‖) • (p1 - p2)` | the unit vector from particle 2 to particle 1 |
| `(pbd w1 w2 L p1 p2).1`, `.2` | the new position of particle 1, of particle 2 |

What the model leaves out: `pbd` is one projection of one rod. A PBD solver repeats it over many constraints,
and one projection can break another. `pbd` does not check `0 ≤ w1` or `0 ≤ w2`, which hold for real
particles; the theorems need only `0 < w1 + w2`. For `p1 = p2` the rod has no direction. Lean then computes
`1 / 0 = 0`, nothing moves, and the first theorem would be false for `L > 0`.

---

## Part 1 · `pbd_satisfies_constraint`

Statement: if the particles are at different points and at least one can move, then after one projection their
distance is exactly `L`. The proof has two halves: an equation between vectors, then its norm.

### A distance that is not 0

**R1 · `rw [norm_pos_iff]`** changes the **goal**. The lemma is `norm_pos_iff : 0 < ‖a‖ ↔ a ≠ 0`.
Placeholders: `(a : E)`.

| Before | After |
|---|---|
| `⊢ 0 < ‖a‖` | `⊢ a ≠ 0` |

**R2 · `rw [sub_ne_zero]`** changes the **goal**. The lemma is `sub_ne_zero : a - b ≠ 0 ↔ a ≠ b`.
Placeholders: `(a b : E)`.

| Before | After |
|---|---|
| `⊢ a - b ≠ 0` | `⊢ a ≠ b` |

### Equations between vectors

**R3 · `simp only [f]`** changes the **goal**: it replaces the name `f` by its body. It also substitutes a
`let` and computes `.1` and `.2` of a pair. Placeholders: `(t : ℝ) (a b : E)`, and `f` defined by
`def f (t : ℝ) (a b : E) : E × E := let s := t • a; (b - s, b + s)`.

| Before | After |
|---|---|
| `⊢ P (f t a b).1` | `⊢ P (b - t • a)` |

**R4 · `match_scalars`** changes the **goal list**: it compares the two sides of a vector equation, and gives
one equation between numbers for each vector in it. It leaves factors `* 1`, which the next tactic removes.
Placeholders: `(r s t : ℝ) (a b : E)`.

| Before | After |
|---|---|
| `⊢ r • a + s • b = t • (a + b)` | `⊢ r * 1 = t * 1`, `⊢ s * 1 = t * 1` |

**R5 · `field_simp`** changes the **goal**: it multiplies an equation out until no `/` is left, and cancels. It
has to know that each denominator is not 0; a hypothesis such as `0 < s` in the context is enough. The
denominator can also be a norm or a sum, given `0 < ‖a‖` or `0 < s + t`. Close a remaining polynomial
identity with `ring`. Placeholders: `(s x y : ℝ)`.

| Before | After |
|---|---|
| `hs : 0 < s ⊢ x / s = y` | `⊢ x = s * y` |
| `hs : 0 < s ⊢ x / s * s = x` | no goals |

**W1: R4, then R5.** To prove `a + (s / (s + t)) • (b - a) = (1 / (s + t)) • (t • a + s • b)` with
`hst : 0 < s + t`, two ways to write a weighted mean, `match_scalars` gives one goal for `a` and one for `b`:

```lean-goal
⊢ 1 + s / (s + t) * -1 = 1 / (s + t) * (t * 1)
⊢ s / (s + t) * 1 = 1 / (s + t) * (s * 1)
```

`all_goals field_simp` closes the second. In the first it leaves an identity for `ring`:

```lean-goal
⊢ s + t + -s = t
```

### The norm of a multiple

**R6 · `rw [norm_smul]`** changes the **goal**. The lemma is `norm_smul : ‖c • a‖ = ‖c‖ * ‖a‖`.
Placeholders: `(c : ℝ) (a : E)`.

| Before | After |
|---|---|
| `⊢ P ‖c • a‖` | `⊢ P (‖c‖ * ‖a‖)` |

**R7 · `rw [Real.norm_eq_abs]`** changes the **goal**. The lemma is `‖c‖ = |c|` for a real number `c`.
Placeholders: `(c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P ‖c‖` | `⊢ P \|c\|` |

**R8 · `rw [abs_of_nonneg hc]`** changes the **goal**. The lemma is `abs_of_nonneg : 0 ≤ c → |c| = c`. Instead
of `hc` you can write `(by positivity)` (R9). Placeholders: `(c : ℝ) (hc : 0 ≤ c)`.

| Before | After |
|---|---|
| `hc : 0 ≤ c ⊢ P \|c\|` | `⊢ P c` |

**R9 · `positivity`** **closes** `0 ≤ X`, `0 < X` and `X ≠ 0`. It reads `X` factor by factor, and takes the sign
of each factor from the context. Placeholders: `(s t : ℝ)`.

| Before | After |
|---|---|
| `hs : 0 < s, ht : 0 ≤ t ⊢ 0 ≤ t / s` | no goals |
| `hs : 0 < s ⊢ 1 / s ≠ 0` | no goals |

**W2: R6, R7, R8, then R5.** A nonzero vector divided by its length has length 1. With `ha : 0 < ‖a‖`:

```lean-goal
⊢ ‖(1 / ‖a‖) • a‖ = 1
⊢ ‖1 / ‖a‖‖ * ‖a‖ = 1
⊢ |1 / ‖a‖| * ‖a‖ = 1
⊢ 1 / ‖a‖ * ‖a‖ = 1
```

`field_simp` closes the last goal.

---

## Part 2 · `pbd_weighted_center`

Statement: `w2 • p1 + w1 • p2` does not change. For masses `m1 = 1 / w1` and `m2 = 1 / w2`, the usual center of
mass is `m1 • p1 + m2 • p2` divided by the total mass. Multiply that sum by `w1 * w2`: the weights become `w2`
and `w1`. This form has no division, so it also covers a pinned particle, whose mass is not a number.
Unfold with R3 first.

**R10 · `module`** **closes** an equation between vectors when the coefficients of each vector agree by `ring`.
Like `ring`, it treats `1 / s` as an unknown and uses no hypotheses. Placeholders: `(s t : ℝ) (a b : E)`.

| Before | After |
|---|---|
| `⊢ s • (a - t • b) + (s * t) • b = s • a` | no goals |

---

## Part 3 · `pbd_fixed_iff`

Statement: particle 1 keeps its position exactly when it is pinned (`w1 = 0`) or the rod already had length `L`.
You need `0 < ‖p1 - p2‖` again (R1, R2), and R3 to unfold.

### When is a vector expression 0?

**R11 · `rw [sub_eq_self]`** changes the **goal**. The lemma is `sub_eq_self : a - b = a ↔ b = 0`.
Placeholders: `(a b : E) (Q : Prop)`.

| Before | After |
|---|---|
| `⊢ a - b = a ↔ Q` | `⊢ b = 0 ↔ Q` |

**R12 · `rw [smul_eq_zero]`** changes the **goal**. The lemma is `smul_eq_zero : c • a = 0 ↔ c = 0 ∨ a = 0`.
For `c • d • a = 0` rewrite twice. Placeholders: `(c : ℝ) (a : E) (Q : Prop)`.

| Before | After |
|---|---|
| `⊢ c • a = 0 ↔ Q` | `⊢ c = 0 ∨ a = 0 ↔ Q` |

**R13 · `rw [sub_eq_zero]`** changes the **goal**. The lemma is `sub_eq_zero : a - b = 0 ↔ a = b`.
Placeholders: `(a b : E) (Q : Prop)`.

| Before | After |
|---|---|
| `⊢ a - b = 0 ↔ Q` | `⊢ a = b ↔ Q` |

### Cases

Split the `↔` with `constructor`: it gives the goals `→` and `←`.

**R14 · `rintro (h | h | h)`** changes the **goal list**: it assumes an `∨` and splits it, one goal per case.
For two cases write `rintro (h | h)`. Placeholders: `(A B C G : Prop)`.

| Before | After |
|---|---|
| `⊢ A ∨ B ∨ C → G` | `h : A ⊢ G`, `h : B ⊢ G`, `h : C ⊢ G` |

**R15 · `rw [mul_eq_zero] at h`, `rw [div_eq_zero_iff] at h`** changes the **context**. The lemmas are
`x * y = 0 ↔ x = 0 ∨ y = 0` and `x / y = 0 ↔ x = 0 ∨ y = 0`. The second has the case `y = 0` because Lean
defines `x / 0 = 0`. Placeholders: `(x y : ℝ) (G : Prop)`.

| Before | After |
|---|---|
| `h : x * y = 0 ⊢ G` | `h : x = 0 ∨ y = 0 ⊢ G` |
| `h : x / y = 0 ⊢ G` | `h : x = 0 ∨ y = 0 ⊢ G` |

**R16 · `rcases h with (h | h) | h`** changes the **goal list**: one goal per case. The brackets in the pattern
follow the brackets of `h`. Placeholders: `(A B C G : Prop)`.

| Before | After |
|---|---|
| `h : (A ∨ B) ∨ C ⊢ G` | `h : A ⊢ G`, `h : B ⊢ G`, `h : C ⊢ G` |

**R17 · `left`, `right`** changes the **goal**: `A ∨ B` becomes the side you will prove. For `A ∨ B ∨ C`, `left`
chooses `A` and `right` leaves `B ∨ C`. Placeholders: `(A B : Prop)`.

| Before | After `left` | After `right` |
|---|---|---|
| `⊢ A ∨ B` | `⊢ A` | `⊢ B` |

**R18 · `linarith`** **closes** a goal that is a linear combination of hypotheses. It also closes any goal when
the numeric hypotheses contradict each other. Placeholders: `(x y : ℝ) (G : Prop)`.

| Before | After |
|---|---|
| `h : x - y = 0 ⊢ x = y` | no goals |
| `hx : 0 < x, h : x = 0 ⊢ G` | no goals |

**R19 · `exact absurd h h'`** **closes** any goal when `h : A` and `h' : ¬A`. `a ≠ b` means `¬(a = b)`.
Placeholders: `(a b : E) (G : Prop)`.

| Before | After |
|---|---|
| `h : a = b, h' : a ≠ b ⊢ G` | no goals |

**W3: which factor is 0?** From `h : a - (s / t) • b = a`, with `ht : t ≠ 0` and `hb : b ≠ 0`, conclude `s = 0`.
R11, R12 and R15 work in a hypothesis too. The step is `rw [sub_eq_self, smul_eq_zero, div_eq_zero_iff] at h`:

| Before | After |
|---|---|
| `h : a - (s / t) • b = a ⊢ s = 0` | `h : (s = 0 ∨ t = 0) ∨ b = 0 ⊢ s = 0` |

R16 makes three goals: one is the claim, and the other two are contradictions (R19).

### The short route

The skeleton is the manual proof: you name each lemma and decide each case. `simp` can do all of it, if you
give it the facts that rule out the impossible cases. That is an accepted solution, but do the manual proof
first; it shows which facts are needed.

**W4: `simp` with chosen facts.** `simp` already knows R11, R12 and R15. It does not turn `a - b = 0` into
`a = b` for vectors: add `sub_eq_zero` (R13). To show `(s / t) • (a - b) = 0 ↔ s = 0` with `ht : 0 < t` and
`hab : a ≠ b`, `simp [sub_eq_zero]` lists the cases:

```lean-goal
⊢ (s = 0 ∨ t = 0) ∨ a = b ↔ s = 0
```

`simp [hab, ht.ne']` deletes `a = b` and `t = 0`, and closes the goal. `ht.ne'` is the fact `t ≠ 0`; `ht` alone
does not help, because `simp` does not get `t ≠ 0` from `0 < t`. One call with all three facts works too.

For the exercise, start with `simp [pbd]`, read which cases are left, and add the fact that deletes each one.

---

## Traps

- `field_simp` cannot cancel `‖p1 - p2‖` until `0 < ‖p1 - p2‖` is in the context. Without that fact it leaves
  the fractions, and `ring` then fails. `positivity` cannot prove the fact from `p1 ≠ p2`; use R1 and R2.
- `module` fails with `ring failed, ring expressions not equal` when the equation needs `s / s = 1`. Use
  `match_scalars`, then `field_simp`, then `ring`.
- After `match_scalars` there is one goal per vector. Write `all_goals field_simp`, or work on each goal with `·`.
- `‖c • a‖` is `‖c‖ * ‖a‖`, not `c * ‖a‖`. Removing the bars around `c` needs `0 ≤ c`, which is where
  `0 ≤ L` is used.
- Use `rw [div_eq_zero_iff] at h`, not `field_simp at h`, on `h : w1 / (w1 + w2) = 0`. `field_simp` turns it into
  `w1 = (w1 + w2) * 0`.
- A `have` belongs to one proof. Two theorems need `0 < ‖p1 - p2‖`: prove it twice, or as a lemma above both.
- `grind` and `try?` are banned: after `simp [pbd]`, `grind` finishes the third theorem without your naming a
  single fact. `simp` stays allowed, because you must find the facts yourself (W4). It does not help with the
  first theorem.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `0 < ‖a - b‖` from `a ≠ b` | `rw [norm_pos_iff, sub_ne_zero]` | R1, R2 |
| definition → formula, `let` and `.1` computed | `simp only [f]` | R3 |
| vector equation with `/` | `match_scalars`, `all_goals field_simp`, `all_goals ring` | R4, R5 |
| vector equation, no cancelling of `/` | `module` | R10 |
| norm of a multiple, `0 ≤ c` | `rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]` | R6–R8 |
| sign of a quotient, or `X ≠ 0` | `positivity` | R9 |
| `a - b = a` → `b = 0` | `rw [sub_eq_self]` | R11 |
| `c • a = 0` → which factor is 0 | `rw [smul_eq_zero]` | R12 |
| `a - b = 0` → `a = b` | `rw [sub_eq_zero]` | R13 |
| assume `A ∨ B ∨ C`, one goal per case | `rintro (h \| h \| h)` | R14 |
| `x * y = 0`, `x / y = 0` → which part is 0 | `rw [mul_eq_zero] at h`, `rw [div_eq_zero_iff] at h` | R15 |
| split `h : (A ∨ B) ∨ C` | `rcases h with (h \| h) \| h` | R16 |
| prove `A ∨ B` by proving one side | `left` or `right` | R17 |
| linear facts, or facts that contradict each other | `linarith` | R18 |
| `h : a = b` against `h' : a ≠ b` | `exact absurd h h'` | R19 |
| all the cases of a product at once | `simp [sub_eq_zero, hab, ht.ne']` | W4 |
