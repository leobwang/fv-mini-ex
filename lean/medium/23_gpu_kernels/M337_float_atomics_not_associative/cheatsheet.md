# M337 · Trap: float addition is not associative, so atomics are order-dependent: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (E001–E033), `norm_num`, and the topic's model of `atomicAdd` from M336: CTA `s`
(cooperative thread array, a CUDA thread block) adds its partial result `part s` to one accumulator, the
CTAs arriving in an order `order : List (Fin S)` that is a permutation of `List.finRange S`. Over ℤ that
order never matters. **New here:** a rounding model of floats over ℚ (`RoundsNearest`), why it breaks
associativity, evaluating a function known only through a hypothesis, and how to prove that a `∀`
statement is false (a counterexample) or that something exists (witnesses).

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`/`norm_num`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before
and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- `g : ℚ → ℚ` is a stand-in for a rounding function, and `hb` for the hypothesis that says how it
  rounds. The exercise's `fl` and `hfl : RoundsNearest 3 fl` take their place.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `fl x` | x rounded by `fl`, which you know only through `hfl` |
| `hfl : RoundsNearest 3 fl` | `fl` sends every x in a binade [2^e, 2^(e+1)) to the nearest 3-bit float, ties up |
| `facc fl part order` | the float accumulator after the CTAs `s` of `order`, from the left, each did `acc = fl (acc + part s)`, starting from 0 |
| `\|x\|` | the absolute value of x |
| `2 ^ e` with `e : ℤ` | an integer power, so `2 ^ (-3) = 1/8` |
| `round x` | the integer nearest to x, ties up (`round x = ⌊x + 1/2⌋`, ⌊y⌋ the greatest integer ≤ y) |
| `↑(round …)` | that integer cast back into ℚ |
| `-1 - ↑2 + 1` | the exponent e − p + 1 with p = 2 a natural number cast to ℤ |
| `¬P` | "P is false", defined as `P → False` |
| `∃ x n, A x n ∧ B x n` | there are x and n with both properties |
| `![a, b, c]` | the vector `Fin 3 → ℚ` with entries a, b, c at 0, 1, 2 |
| `List.finRange 3` | the list `[0, 1, 2]` of all `Fin 3`: every CTA, in index order |
| `l.Perm l'` | l' is a reordering of l: the same elements, each as often |
| `List.foldl f x [s₁, s₂]` | `f (f x s₁) s₂`: run `f` over the list from the left, starting with `x` |
| `8⁻¹` | `1/8`, as `simp` writes it; `norm_num` writes `1 / 8` |
| `case refine_1` | the first goal left by `refine ⟨…, ?_, ?_⟩` |

---

## Part 1 · `fadd_not_assoc`

Statement: for every `fl` with `hfl : RoundsNearest 3 fl`,
`¬ ∀ a b c : ℚ, fl (fl (a + b) + c) = fl (a + fl (b + c))`. Not every triple gives the same result when
summed in the two groupings. A proof names one triple where they differ and evaluates both sides.

**The float model.** Fix p, the number of significand bits (here p = 3). A nonzero rational x lies in
exactly one *binade* 2^e ≤ |x| < 2^(e+1), where the integer e is its exponent. Inside that binade the
floats are the multiples of the *spacing* 2^(e−p+1): for p = 3 and e = 0 (the binade [1, 2)) they are
1, 5/4, 3/2, 7/4. `RoundsNearest p fl` says that `fl x` is the float nearest to x, and a tie (x exactly
halfway between two floats) goes up, because Mathlib's `round x = ⌊x + 1/2⌋`. IEEE 754 sends ties to the
even neighbour instead; the counterexample of H2 still works there (it gives 1 against 5/4). There is no
overflow, no subnormal range and no infinity. A float `atomicAdd` computes `acc = fl (acc + part s)`: it
rounds after every add. The spec also defines one such `fl`, `flLog` (its exponent is `Int.log 2 |x|`),
and proves `flLog_rounds`, so the hypothesis can be met; but the theorems are about every such `fl`.

### A negation, and using a `∀` fact

**R1 · `intro hp`** on a goal `¬ P` changes the **goal and the context**: `¬ P` is `P → False`, so the
assumption `P` moves into the context and the goal becomes `False`. Placeholders: `(P : Prop)`.

| Before | After |
|---|---|
| `⊢ ¬P` | `hp : P ⊢ False` |

**R2 · `have h1 := h a b`** changes the **context**: it adds the instance of the `∀` fact `h` at the
values you give. The goal is unchanged. Placeholders: `(Q : ℚ → ℚ → Prop) (h : ∀ x y : ℚ, Q x y)`.

| Before | After |
|---|---|
| `h : ∀ (x y : ℚ), Q x y ⊢ P` | `h1 : Q 2 (1 / 3) ⊢ P` |

### Evaluating one rounded value (one fact `have v : fl q = r := by …`)

`fl` has no formula to unfold: it is a variable of the theorem. The one thing you know about it is
`hfl e x h1 h2 : fl x = ↑(round (x / 2 ^ (e - ↑3 + 1))) * 2 ^ (e - ↑3 + 1)`, where you supply e with
`h1 : 2 ^ e ≤ |x|` and `h2 : |x| < 2 ^ (e + 1)`. So one value takes one line: choose e, rewrite with `hfl`
(R3, its side goals by R4), then one `norm_num` evaluates `round` and the rest (R5, R6).

**R3 · `rw [hb e x]`**, with `hb` an equation that holds under hypotheses, changes the **goal list**:
the goal is rewritten, and each hypothesis of `hb` becomes a new goal after it. Placeholders:
`(g : ℚ → ℚ)` and `(hb : OnGrid g)`, where the guide's `def OnGrid g : Prop` is
`∀ (k : ℤ) (y : ℚ), 2 ^ k ≤ |y| → |y| < 2 ^ (k + 1) → g y = round (y / 2 ^ k) * 2 ^ k`; used with k = 0
and y = 3/2. Like `RoundsNearest`, `OnGrid` is a `def` whose body is a `∀`, so `hb 0 (3/2)` applies it
directly. Usually you write `rw [hb 0 _ (by norm_num) (by norm_num)]`: the `_` is
found from the goal, and the two `(by norm_num)` close the side goals on the spot (R4).

| Before | After |
|---|---|
| `⊢ P (g (3 / 2))` | `⊢ P (↑(round (3 / 2 / 2 ^ 0)) * 2 ^ 0)`, `⊢ 2 ^ 0 ≤ \|3 / 2\|`, `⊢ \|3 / 2\| < 2 ^ (0 + 1)` |

**R4 · `norm_num`** **closes** a binade bound for a numeral: it computes `2 ^ e` for `e : ℤ`, negative
exponents included, and `|q|`. Choose e as the exponent of q (`e = 0` for 1 ≤ q < 2, `e = -3` for
1/8 ≤ q < 1/4); with a wrong e one bound is false and `norm_num` fails on it.

| Before | After |
|---|---|
| `⊢ 2 ^ (-3) ≤ \|3 / 16\|` | ∅ |
| `⊢ \|3 / 16\| < 2 ^ (-3 + 1)` | ∅ |

**R5 · `norm_num`** changes the **goal**: it evaluates `round q` for a numeral q. A tie goes **up**,
because Mathlib defines rounding by `round_eq : round x = ⌊x + 1 / 2⌋`; so `round (7/2) = ⌊4⌋ = 4`.
Placeholders: `(P : ℤ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (round (7 / 2))` | `⊢ P 4` |

**R6 · `norm_num`** **closes** a numeral equation that contains `round q`, casts `↑` from ℤ to ℚ, and
integer powers `2 ^ e`. In the example, 4 · 2^(−1−2+1) = 4 · 2^(−2) = 1. This is the last step of a
value, after R3, and it does R5 on the way.

| Before | After |
|---|---|
| `⊢ ↑(round (7 / 2)) * 2 ^ (-1 - ↑2 + 1) = 1` | ∅ |

### Using the values

**R7 · `norm_num [h₁, h₂] at h`** changes the **context**, and can **close** the goal. It simplifies the
hypothesis `h` from the inside out: it computes the numerals in an argument (`1 + 1/2` → `3/2`), rewrites
with a fact `hᵢ` whose left side now matches (`g (3/2)` → `2`), computes the next sum, and so on. When
`h` becomes a false statement such as `3 / 2 = 5 / 4`, the goal is proved, whatever it was.
Placeholders: `(g : ℚ → ℚ) (h₁ : g (3/2) = 2) (h₂ : g (5/2) = 3)`.

| Before | After `norm_num [h₁] at h` | After `norm_num [h₂] at h` |
|---|---|---|
| `h : g (g (1 + 1 / 2) + 1 / 2) = 2 ⊢ False` | `h : g (5 / 2) = 2 ⊢ False` | ∅ |

### Worked combinations (W1–W3, on a 2-bit stand-in `g`)

**W1: one value.** A 2-bit format has spacing 2^(e−1), so in [1, 2) its floats are 1 and 3/2, and 5/4
is a tie. R3 with e = 0 and both side goals closed inline by R4, then one `norm_num` (R5, R6), which
computes round(5/2) = 3 and 3 · 1/2 = 3/2. In the exercise this is the proof after
`have v : fl q = r := by`:

```lean-goal
⊢ g (5 / 4) = 3 / 2
⊢ ↑(round (5 / 4 / 2 ^ (0 - 1))) * 2 ^ (0 - 1) = 3 / 2
```

**W2: a counterexample.** Rounding does not distribute over `+`: given the values of `g` at 1, 1/4 and
5/4, R1, then R2 at x = 1, y = 1/4, then R7 with all three values closes the goal.

```lean-goal
⊢ ¬∀ (x y : ℚ), g (x + y) = g x + g y
⊢ False
```

**W3: state the values at plain numerals.** `norm_num` computes `1 + 1/2` before it tries any fact, so
a fact `h₁ : g (1 + 1 / 2) = 2` never fires. `norm_num at h h₁` normalizes both, and then the fact
applies.

| Before | After `norm_num at h h₁` |
|---|---|
| `h₁ : g (1 + 1 / 2) = 2, h : g (g (1 + 1 / 2) + 1 / 2) = 2 ⊢ False` | `h : g (g (3 / 2) + 1 / 2) = 2, h₁ : g (3 / 2) = 2 ⊢ False` |

---

## Part 2 · `facc_order_dependent`

Statement: for every `fl` with `hfl : RoundsNearest 3 fl`, there are partial sums `part : Fin 3 → ℚ`
for 3 CTAs and an arrival order that is a permutation of `List.finRange 3 = [0, 1, 2]` for which the
float accumulator differs from the in-order one. First add your values as facts (R3–R6, as in Part 1),
including the ones that the first add `fl (0 + part s)` needs. Then give both witnesses, prove the
permutation, unfold the accumulator and evaluate it with your values (R7).

### Witnesses, vectors, lists

**R8 · `refine ⟨x, n, ?_, ?_⟩`** changes the **goal list**. On `∃ x n, A x n ∧ B x n` it fills in
the witnesses, one per `∃`, and leaves one goal per side of the `∧`. Placeholders:
`(A B : ℚ → ℕ → Prop)`, with witnesses 1/2 and 3.

| Before | After |
|---|---|
| `⊢ ∃ x n, A x n ∧ B x n` | `⊢ A (1 / 2) 3`, `⊢ B (1 / 2) 3` |

**R9 · `simp`** changes the **goal**: it reads an entry of a vector literal `![a, b, c]`, through the
lemmas `Matrix.cons_val_…`. Placeholders: `(a b c : ℚ)`.

| Before | After |
|---|---|
| `⊢ P (![a, b, c] 2)` | `⊢ P c` |

**R10 · `decide`** **closes** `l.Perm l'` for two explicit lists over `Fin n`: Lean checks it by
counting. It does not work for lists of rationals such as `[1, 1/8]`.

| Before | After |
|---|---|
| `⊢ [2, 0, 1].Perm (List.finRange 3)` | ∅ |

**R11 · `simp [List.finRange_succ]`** changes the **goal**: `List.finRange 3` becomes the explicit list.
The lemma `List.finRange_succ` splits off the first index; `simp` repeats it and tidies up.

| Before | After |
|---|---|
| `⊢ P (List.finRange 3)` | `⊢ P [0, 1, 2]` |

**R12 · `List.foldl_cons`, `List.foldl_nil`** change the **goal**: a fold over an explicit list becomes
nested calls, the first element innermost. `List.foldl_cons : List.foldl f x (s :: l) = List.foldl f (f x s) l`
and `List.foldl_nil : List.foldl f x [] = x`. Placeholders: `(f : ℚ → ℕ → ℚ) (x : ℚ)`. `simp` applies
both by itself, and with `[facc]` it first unfolds the accumulator.

| Before | After `simp only [List.foldl_cons, List.foldl_nil]` |
|---|---|
| `⊢ P (List.foldl f x [1, 2])` | `⊢ P (f (f x 1) 2)` |

### Worked combination (W4: order dependence without rounding)

**W4.** The running average `ema v order`, which does `acc = (acc + v s) / 2` for each s of `order`
starting from 0, depends on the arrival order even over ℚ. R8 with the order `[2, 0, 1]`, R10 for the
permutation, then one `simp [ema, List.finRange_succ]` does R11, R12 and R9, and `norm_num` finishes.
The states of the second goal:

```lean-goal
⊢ ema ![1, 2, 4] [2, 0, 1] ≠ ema ![1, 2, 4] (List.finRange 3)
⊢ ¬(4 / 2 + 1) / 2 + 2 = (2⁻¹ + 2) / 2 + 4
```

`simp` also cancels a common `/ 2` and writes `1/2` as `2⁻¹`. In Part 2, the values fire anyway,
because `norm_num` first rewrites `8⁻¹` back to `1 / 8`.

---

## Traps

- **The goal is a negation or an existence claim.** Do not try to prove the equation: produce the
  values. `simp` or `norm_num` on the Part 1 goal gives `∃ x x_1 x_2, ¬…`; that is fine too, and
  `refine ⟨1, 1/8, 1/8, ?_⟩` continues from there (to `¬fl (fl (1 + 1 / 8) + 1 / 8) = …`).
- **Most triples are counterexamples to nothing.** If a + b and b + c are both floats already, the two
  sides agree. You need a sum that must round, and in the first grouping its rounding error must not be
  undone later: a tie that rounds up is the easiest.
- **`fl` cannot be unfolded or computed.** It is a variable of the theorem, not the spec's `flLog`, so
  `simp`, `norm_num` and `decide` know nothing about `fl (9 / 8)`, whatever the witnesses. Every value
  comes from `hfl` with the exponent you read off (R3).
- **A wrong exponent e** makes one side goal false (`2 ^ 0 ≤ |1 / 4|`): that `(by norm_num)` reduces it
  to `False` and fails with "unsolved goals". Read the binade off q: e = 0 for [1, 2), −2 for [1/4, 1/2), −3 for [1/8, 1/4).
- **State each value at a plain numeral** (`fl (9/8)`, not `fl (1 + 1/8)`): `norm_num` computes the
  argument first (W3). It keeps fractions as `1 / 8` and so matches facts stated with `1/8`.
- **The accumulator starts at 0**, so the first add is `fl (0 + part s)`, which is `fl (part s)`
  after `simp`. Part 2 needs those values as well.
- **`decide` proves the permutation only for `Fin` lists.** On `List ℚ` it fails, because rational
  equality does not compute in the kernel. Here the order is a `List (Fin 3)`, so `decide` works.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `¬ ∀ …` | `intro h`, then use `h` at a counterexample | R1 |
| instantiate a `∀` fact | `have h1 := h a b c` | R2 |
| one value `fl q = r` | `have v : fl q = r := by rw [hfl e _ (by norm_num) (by norm_num)]; norm_num` | R3–R6, W1 |
| side goals `2 ^ e ≤ \|q\|`, `\|q\| < 2 ^ (e + 1)` | `(by norm_num)` | R4 |
| evaluate `round q` (ties up) | `norm_num` | R5 |
| evaluate `↑(round q) * 2 ^ e` | `norm_num` | R6 |
| evaluate a hypothesis with your values | `norm_num [v₁, v₂] at h` | R7, W2 |
| a value does not fire | state it at the normal form (`9/8`) | W3 |
| prove `∃ x y, A ∧ B` | `refine ⟨x, y, ?_, ?_⟩` | R8 |
| entry of `![a, b, c]` | `simp` | R9 |
| `[…].Perm (List.finRange 3)` | `decide` | R10 |
| `List.finRange 3` → `[0, 1, 2]` | `simp [List.finRange_succ]` | R11 |
| unfold a fold over a list | `simp [facc]` (uses `List.foldl_cons`, `List.foldl_nil`) | R12, W4 |
| see the state | infoview | |
