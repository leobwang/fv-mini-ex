# M378 · Log-odds occupancy updates commute and equal the batch posterior: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** finite products `∏`, `Real.log` with its
side conditions, folds over lists, and reordering a list (`List.Perm`).

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- `G` is a whole goal that the step leaves alone (`G : Prop`).
- `f`, `k`, `c : Fin n → ℝ` are `n` real numbers, as `a` and `b` are in the exercise.

## Reading the goals

| You see | It means |
|---|---|
| `π` | the prior probability, an ordinary variable here, not the number 3.14… |
| `a i`, `b i` | likelihoods of measurement `i`: if the cell is occupied, and if it is free |
| `∏ i, a i`, `∑ i, a i` | product and sum over all `i : Fin n`. They are `1` and `0` when `n = 0` |
| `∏ i, a i / b i` | the product of the quotients: `∏` and `∑` reach over `*` and `/` |
| `(∏ i, a i) / S` | the product divided by `S`; here the parentheses matter |
| `Real.log x` | natural logarithm; Lean sets `Real.log 0 = 0` |
| `List.ofFn fun i => (a i, b i)` | the list `[(a 0, b 0), (a 1, b 1), …]` |
| `m.1`, `m.2` | first and second part of a pair |
| `List.foldl f s l` | `l.foldl f s`: start at `s`, apply `f` with each element from left to right |
| `l.Perm t` | `l` is a reordering of `t`, repeated elements included; also printed `l ~ t` |
| `RightCommutative f` | `f (f s x) y = f (f s y) x` for all `s`, `x`, `y` |
| `i.succ` | the index `i + 1` in `Fin (n + 1)` |

---

## Part 1 · `logit_post`

Statement: the log-odds of the batch posterior are the prior log-odds plus $\sum_i \log(a_i / b_i)$. With
$A = \prod a_i$, $B = \prod b_i$, $S = \pi A + (1-\pi) B$, the posterior is $\pi A / S$ and its complement is
$(1-\pi) B / S$, so $S$ cancels in the odds. The log then turns products into sums.

### Facts about signs

**R1 · `have h : T := proof`** changes the **context**: it adds `h`. The goal stays the same. Placeholders:
`(T G : Prop)`. If you write it as `have h : T := by …`, indent the proof lines further than `have`.

| Before | After |
|---|---|
| `⊢ G` | `h : T ⊢ G` |

**R2 · `Finset.prod_pos`** changes the **context**. The lemma is `(∀ i ∈ s, 0 < f i) → 0 < ∏ i ∈ s, f i`. Its
argument takes an index `i` and a proof that `i` is in the index set, which `_` ignores. Placeholders:
`(f : Fin n → ℝ) (hf : ∀ i, 0 < f i)`.

| Before | After `have hF : 0 < ∏ i, f i := Finset.prod_pos fun i _ => hf i` |
|---|---|
| `⊢ G` | `hF : 0 < ∏ i, f i ⊢ G` |

**R3 · `positivity`** **closes** goals of the form `0 < e`, `0 ≤ e` or `e ≠ 0`. It reads the sign of `e` off
its parts, using hypotheses such as `hx : 0 < x`. Placeholders: `(x y z : ℝ)`, all positive. It closes

```lean-goal
⊢ 0 < x * y + z
```

For a difference `c - x`, it looks for the hypothesis `x < c` itself. So `hπ1 : π < 1` is enough for `1 - π`.
With `hx : x < c` in the context it closes

```lean-goal
⊢ 0 < c - x
```

### The odds

**R4 · `rw [Finset.prod_div_distrib]`** changes the **goal**: a product of quotients becomes a quotient of
products. Only the name of the bound variable changes from `i` to `x`. Placeholders: `(f k : Fin n → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∏ i, f i / k i)` | `⊢ P ((∏ x, f x) / ∏ x, k x)` |

**R5 · `simp only [D]`** changes the **goal**: it replaces a defined name by its body. Placeholders:
`(x y : ℝ)`, and `D` defined by `D x y := x / (x + 3 * y)`. `simp only [D] at h` does the same in a
hypothesis `h` (W3).

| Before | After |
|---|---|
| `⊢ P (D x y)` | `⊢ P (x / (x + 3 * y))` |

**R6 · `rw [one_sub_div hs.ne']`** changes the **goal**: `1 - _ / s` becomes one fraction. The lemma is
`b ≠ 0 → 1 - a / b = (b - a) / b`. For `hs : 0 < s`, `hs.ne'` is the proof of `s ≠ 0`. Placeholders:
`(x s : ℝ) (hs : 0 < s)`.

| Before | After |
|---|---|
| `⊢ P (1 - x / s)` | `⊢ P ((s - x) / s)` |

**R7 · `rw [add_sub_cancel_left]`** changes the **goal**. The lemma is `a + b - a = b`. Placeholders:
`(x y : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (x + y - x)` | `⊢ P y` |

**R8 · `field_simp`** changes the **goal**: it multiplies an equation out until no `/` is left. Every
denominator must be nonzero, which `field_simp` finds from facts such as `hs : s ≠ 0` or `hs : 0 < s`.
Placeholders: `(x s c : ℝ)`.

| Before | After |
|---|---|
| `hs : s ≠ 0 ⊢ x / s = c` | `⊢ x = s * c` |

If both sides then agree, it **closes** the goal. For `hy : 0 < y` and `hs : 0 < s` it closes

```lean-goal
⊢ x / s / (y / s) = x / y
```

### Logarithms

**R9 · `div_pos`** changes the **context**. The lemma is `0 < a → 0 < b → 0 < a / b`. To prove a `∀ i`, write
`fun i => …`. Placeholders: `(f k : Fin n → ℝ) (hf : ∀ i, 0 < f i) (hk : ∀ i, 0 < k i)`.

| Before | After `have hr : … := fun i => div_pos (hf i) (hk i)` |
|---|---|
| `⊢ G` | `hr : ∀ (i : Fin n), 0 < f i / k i ⊢ G` |

**R10 · `rw [Real.log_mul hx.ne' hy.ne']`** changes the **goal**. The lemma is
`x ≠ 0 → y ≠ 0 → Real.log (x * y) = Real.log x + Real.log y`. You can also pass `(by positivity)` for a side
condition. Placeholders: `(x y : ℝ) (hx : 0 < x) (hy : 0 < y)`.

| Before | After |
|---|---|
| `⊢ P (Real.log (x * y))` | `⊢ P (Real.log x + Real.log y)` |

**R11 · `rw [Real.log_prod fun i _ => (hf i).ne']`** changes the **goal**: the log of a product becomes a sum
of logs. The lemma is `(∀ x ∈ s, f x ≠ 0) → Real.log (∏ i ∈ s, f i) = ∑ i ∈ s, Real.log (f i)`. Placeholders:
`(f : Fin n → ℝ) (hf : ∀ i, 0 < f i)`.

| Before | After |
|---|---|
| `⊢ P (Real.log (∏ i, f i))` | `⊢ P (∑ i, Real.log (f i))` |

### Worked combination (not the exercise's objects)

**W1: a fraction inside a fraction.** For positive `x`, `y`: `hs : 0 < x + y` by R3, then R6, R7, and R8
closes the last goal:

```lean-goal
⊢ (1 - x / (x + y)) * (x + y) = y
⊢ (x + y - x) / (x + y) * (x + y) = y
⊢ y / (x + y) * (x + y) = y
```

---

## Part 2 · `foldl_upd`

Statement: folding `upd` over the measurements in any order `l`, from the prior log-odds, gives the log-odds
of the batch posterior. First reorder the list (R19), then compute one fold by induction (R14–R18). R1 and R5
return.

**R12 · `refine ⟨fun s x y => ?_⟩`** changes the **goal**: `RightCommutative f` is a structure with one field,
the equation. In one line: `have hc : RightCommutative f := ⟨fun s x y => by …⟩`. Placeholders:
`(f : β → α → β)`.

| Before | After |
|---|---|
| `⊢ RightCommutative f` | `s : β, x y : α ⊢ f (f s x) y = f (f s y) x` |

**R13 · `ring`** **closes** an equation that follows from the laws of commutative rings. A term such as a log or
a `∑` counts as one unknown. Over `ℝ` it also reads `x / y` as `x * y⁻¹`, but it does not cancel `y * y⁻¹`,
because that needs `y ≠ 0`. Placeholders: `(s x y : ℝ)`. It closes

```lean-goal
⊢ s + x + y = s + (y + x)
```

**R14 · `induction m with | zero => … | succ m ih => …`** changes the **goal list**: one goal for `0`, one for
`m + 1`. Keep `∀ s` in the goal (do not `intro s` first): then `ih` holds for every `s`. Placeholders:
`(Q : ℕ → ℝ → Prop) (m : ℕ)`.

| Before | After (case `zero`) | After (case `succ`) |
|---|---|---|
| `⊢ ∀ (s : ℝ), Q m s` | `⊢ ∀ (s : ℝ), Q 0 s` | `ih : ∀ (s : ℝ), Q m s ⊢ ∀ (s : ℝ), Q (m + 1) s` |

**R15 · `simp`** **closes** the empty case: `List.ofFn` over `Fin 0` is `[]`, folding `[]` gives the start
value, and the sum over `Fin 0` is `0`. Placeholders: `(f : ℝ → ℝ → ℝ) (c : Fin 0 → ℝ) (s : ℝ)`. It closes

```lean-goal
⊢ List.foldl f s (List.ofFn c) = s + ∑ i, c i
```

**R16 · `rw [List.ofFn_succ]`** changes the **goal**: a list of `n + 1` values becomes the first value and the
list of the others. Placeholders: `(c : Fin (n + 1) → α)`.

| Before | After |
|---|---|
| `⊢ P (List.ofFn c)` | `⊢ P (c 0 :: List.ofFn fun i => c i.succ)` |

**R17 · `rw [List.foldl_cons]`** changes the **goal**: the first element goes into the start value.
Placeholders: `(f : β → α → β) (s : β) (x : α) (t : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.foldl f s (x :: t))` | `⊢ P (List.foldl f (f s x) t)` |

**R18 · `rw [Fin.sum_univ_succ]`** changes the **goal**: the first term comes out of the sum. Placeholders:
`(c : Fin (n + 1) → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, c i)` | `⊢ P (c 0 + ∑ i, c i.succ)` |

**R19 · `rw [hl.foldl_eq]`** changes the **goal**: it replaces the list `l` by its reordering `t`. The lemma
`List.Perm.foldl_eq` needs `RightCommutative f`. That is a type class, so `rw` takes `hc` from the context and
you do not name it. Placeholders: `(f : β → α → β) (l t : List α) (hl : l.Perm t) (s : β)`.

| Before | After |
|---|---|
| `hc : RightCommutative f ⊢ P (List.foldl f s l)` | `⊢ P (List.foldl f s t)` |

**W2: a fold as a sum.** `dbl s x = s + 2 * x`. The step from `m` to `m + 1`, with
`ih : ∀ (c : Fin m → ℝ) (s : ℝ), List.foldl dbl s (List.ofFn c) = s + ∑ i, 2 * c i`, is R16, R17, `rw [ih]`,
R18, R5, and `ring` closes the last goal:

```lean-goal
⊢ List.foldl dbl s (List.ofFn c) = s + ∑ i, 2 * c i
⊢ List.foldl dbl s (c 0 :: List.ofFn fun i => c i.succ) = s + ∑ i, 2 * c i
⊢ List.foldl dbl (dbl s (c 0)) (List.ofFn fun i => c i.succ) = s + ∑ i, 2 * c i
⊢ dbl s (c 0) + ∑ i, 2 * c i.succ = s + ∑ i, 2 * c i
⊢ dbl s (c 0) + ∑ i, 2 * c i.succ = s + (2 * c 0 + ∑ i, 2 * c i.succ)
⊢ s + 2 * c 0 + ∑ i, 2 * c i.succ = s + (2 * c 0 + ∑ i, 2 * c i.succ)
```

---

## Part 3 · `clampUpd_not_comm`

Statement: `clampUpd` is not right-commutative, so R19 is not available for a clamped map. One
counterexample is enough. R1 and R5 return.

**R20 · `intro h`** changes the **goal and the context**: `¬ A` means `A → False`. Placeholders: `(A : Prop)`.

| Before | After |
|---|---|
| `⊢ ¬A` | `h : A ⊢ False` |

**R21 · `have h1 := h.right_comm s x y`** changes the **context**: it states the law for the three values you
choose. Put a negative number in parentheses. Placeholders: `(f : ℝ → ℝ → ℝ) (s x y : ℝ)`.

| Before | After |
|---|---|
| `h : RightCommutative f ⊢ G` | `h1 : f (f s x) y = f (f s y) x ⊢ G` |

**R22 · `norm_num at h`** changes the **context**: it evaluates the numbers in `h`, with `max` and `min`. If
`h` turns out false, it **closes** the goal, as here:

| Before | After |
|---|---|
| `h : max 1 (min 4 (2 + 7)) = 3 ⊢ False` | no goals |

**W3: a running average depends on the order.** `avg s x = (s + x) / 2`. The goal `¬RightCommutative avg`
becomes `False` by R20. Then R21 with `0 4 0`, and R5 `at h1`. R22 closes the goal, because the sides of `h1`
are `1` and `2`:

| After `have h1 := h.right_comm 0 4 0` | After `simp only [avg] at h1` |
|---|---|
| `h1 : avg (avg 0 4) 0 = avg (avg 0 0) 4 ⊢ False` | `h1 : ((0 + 4) / 2 + 0) / 2 = ((0 + 0) / 2 + 4) / 2 ⊢ False` |

---

## Traps

- Replace `sorry` with `by …` on its own line; leave the `-- END SPEC` line alone. A `by` typed on the marker
  line becomes part of the comment.
- `π * ∏ i, a i / S` parses as `π * ∏ i, (a i / S)`. Write `(π * ∏ i, a i) / S`, as the exercise does.
- `one_sub_div hs` with `hs : 0 < s` is a type mismatch: the lemma wants `s ≠ 0`, so write `hs.ne'`. The same
  holds for the side conditions of R10 and R11.
- `positivity` does not prove `0 < ∏ i, a i` from `∀ i, 0 < a i`. Use R2.
- `positivity` does not do arithmetic to find the sign of a difference: `x < 1` gives it `0 < 1 - x`, but not
  `0 < 2 - x`.
- `ring` does not close `x / s / (y / s) = x / y`: it does not know `s ≠ 0`. Use `field_simp`.
- If you skip R6 and R7, or only R7, `field_simp` stops at `B / (π * A + (1 - π) * B - π * A) = 1 / (1 - π)`
  (`A` and `B` are the two products): it cannot tell that this denominator is nonzero. `ring` does not close
  that goal. Do R7 there, then `field_simp` again.
- `rw [Real.log_prod]` without the argument leaves an extra goal
  `∀ x ∈ Finset.univ, a x / b x ≠ 0`.
- In `hf`, `intro s` before `induction m` fixes `s` in `ih`. Then `rw [ih]` fails with `Did not find an
  occurrence of the pattern`, because the goal starts at `upd s (c 0, d 0)`.
- `rw [hl.foldl_eq]` without `hc` in the context fails with `failed to synthesize instance of type class
  RightCommutative upd`.
- If `norm_num at h1` leaves `⊢ False` open, your numbers are no counterexample: with `0 1 (-1)` nothing is
  clamped and both orders agree.
- The likelihoods must be positive. Lean sets `Real.log 0 = 0`, so for `π = 1/2`, `a = (0, 1)`, `b = (1, 3)`
  the left side of (1) is `0` but the right side is `Real.log (1 / 3)`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| add a fact | `have h : T := by …` | R1 |
| `0 < ∏ i, f i` | `Finset.prod_pos fun i _ => hf i` | R2 |
| `0 < e` from positive parts | `positivity` | R3 |
| `0 < c - x` from `hx : x < c` in the context | `positivity` | R3 |
| `∏ (f / k) → (∏ f) / ∏ k` | `rw [Finset.prod_div_distrib]` | R4 |
| unfold definitions | `simp only [names]`, `simp only [names] at h` | R5 |
| `1 - x / s → (s - x) / s` | `rw [one_sub_div hs.ne']` | R6 |
| `x + y - x → y` | `rw [add_sub_cancel_left]` | R7 |
| identity of fractions | `field_simp` | R8 |
| `∀ i, 0 < f i / k i` | `fun i => div_pos (hf i) (hk i)` | R9 |
| `log (x * y) → log x + log y` | `rw [Real.log_mul hx.ne' hy.ne']` | R10 |
| `log (∏ f) → ∑ log f` | `rw [Real.log_prod fun i _ => (hf i).ne']` | R11 |
| prove `RightCommutative f` | `⟨fun s x y => by …⟩` | R12 |
| commutative-ring identity | `ring` | R13 |
| statement for every `m` | `induction m with \| zero => … \| succ m ih => …` | R14 |
| empty list, empty sum | `simp` | R15 |
| take the first measurement off | `rw [List.ofFn_succ, List.foldl_cons]` | R16, R17 |
| take the first term off a `∑` | `rw [Fin.sum_univ_succ]` | R18 |
| fold in another order | `rw [hl.foldl_eq]` | R19 |
| prove `¬ A` | `intro h` | R20 |
| use the law on chosen values | `have h1 := h.right_comm s x y` | R21 |
| a false numeric hypothesis | `norm_num at h` | R22 |
| see the state | infoview | |
