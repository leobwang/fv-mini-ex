# H199 · Welford and Chan: one-pass and parallel variance equal the two-pass formula: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), and M342: a loop as `List.foldl`, proved by induction with
the loop state kept general.
**New here:** a `structure` as a kernel's per-thread state (`W` with fields `n`, `mean`, `m2`), built with
`⟨…⟩` and compared field by field with `ext`; a representation predicate in sufficient statistics (count,
sum, sum of squares); inducting with both the state and a prefix generalized; splitting on the empty list
because Lean's `x / 0 = 0`; and `push_cast` and `field_simp` to turn the division algebra into `ring` goals.

**The kernel.** A LayerNorm statistics kernel gives each thread a slice of a row. Each thread runs
Welford's update (`push`) over its values, which needs one pass and no stored values. The threads' states
are then merged with Chan's formula (`chan`): first between lanes of a warp (`__shfl_xor_sync`), then across
warps through shared memory. Writing n = count, Welford keeps `mean` and `m2 = ∑ (x - mean)²` directly;
`m2 / n` is the population variance. Chan's merge of (n_a, mean_a, m2_a) and (n_b, mean_b, m2_b), with
`n = n_a + n_b` and `δ = mean_b - mean_a`, is `mean = (n_a/n)·mean_a + (n_b/n)·mean_b` and
`m2 = m2_a + m2_b + δ²·(n_a/n)·(n_b/n)·n`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`, `P : List ℝ → Prop`, …). The step changes only the part
  inside `P (…)`, wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{α β : Type}` are any types; `f : β → α → β` is a loop body
  (state and next element to new state).
- "no goals" means the tactic closed the goal.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `W`, `{ n := a, mean := b, m2 := c }` | the per-thread state; `⟨a, b, c⟩` in the source prints like this |
| `s.n`, `s.mean`, `s.m2` | the fields of the state `s` |
| `List.foldl push s xs` | the loop `t = s; for x in xs: t = push(t, x)`, returning the last `t` |
| `y :: ys`, `xs ++ [x]` | the list with first element `y`; the list `xs` with `x` appended at the end |
| `xs.sum`, `xs.length` | the sum and the number of elements of `xs` |
| `List.map (fun x => x ^ 2) xs` | the squares of the elements; `(List.map …).sum` is `∑ x²` over `xs` |
| `↑xs.length` | the length (a natural number) cast to `ℝ`; `↑(n + 1)` is the cast of a sum (R3 splits it) |
| `[].sum / ↑[].length` | `0 / 0`, which Lean defines to be `0` (R4) |
| `(↑xs.length)⁻¹` | `1 / xs.length`; left over when `field_simp` does not know `↑xs.length ≠ 0` |
| `if c then a else b` | the `chan` guard; `simp` removes it once it can decide `c` (R16) |
| `case pos`, `case neg` | the two goals of `by_cases`: the condition holds, or it does not |
| `case cons`, `case nil` | the two goals of an induction on a list |

---

## Part 1 · `two_pass` (milestone 1)

Statement: for any `c`, `∑ (x - c)² = ∑ x² - 2c·∑ x + n·c²` over `xs`, with `n = xs.length`. This is the
expansion that links the sufficient statistics to the two-pass sum. It is an induction on `xs` with `c` fixed.

**R1 · `induction xs with | nil => ?_ | cons y ys ih => ?_`** changes the **goal list and the context**: one
goal for `[]`, one for `y :: ys` with `ih`, the statement for `ys`. The `?_` arms leave both goals open.
Placeholders: `(P : List ℝ → Prop) (xs : List ℝ)`.

| Before | After |
|---|---|
| `xs : List ℝ ⊢ P xs` | `⊢ P []`, `ih : P ys ⊢ P (y :: ys)` |

**R2 · `simp only [List.map_cons, List.sum_cons, List.length_cons]`** changes the **goal**: one element comes
out. `map f (y :: ys) = f y :: map f ys`, `(y :: l).sum = y + l.sum`, `(y :: l).length = l.length + 1`. Put `ih`
in the same list: it fires once `sum_cons` has exposed the `ys` sum. Placeholders: `(f : ℝ → ℝ) (y : ℝ) (ys : List ℝ)`.

| Before | After |
|---|---|
| `⊢ P (List.map f (y :: ys)).sum (y :: ys).length` | `⊢ P (f y + (List.map f ys).sum) (ys.length + 1)` |

**R3 · `push_cast`** changes the **goal**: casts move inward, `↑(n + 1)` becomes `↑n + 1` (`Nat.cast_add`,
`Nat.cast_one`). `ring` treats `↑(n + 1)` as an unknown, so it needs this first. Placeholders: `(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P ↑(n + 1)` | `⊢ P (↑n + 1)` |

**R4 · `simp` on `[]`** changes the **goal**: every sum and length of `[]` is `0`, and `x / 0 = 0`
(`List.sum_nil`, `List.length_nil`, `Nat.cast_zero`, `div_zero`). This closes the `nil` case here and every
empty-list case below.

| Before | After |
|---|---|
| `⊢ P ([].sum / ↑[].length)` | `⊢ P 0` |

**W1 · a sum identity by induction** (guide W1): `∑ (2x + c) = 2·∑ x + n·c`. R1 with `simp` for `[]`, then
in the `cons` goal R2 with `ih`, R3, and `ring`:

```lean-goal
⊢ (List.map (fun x => 2 * x + c) (y :: ys)).sum = 2 * (y :: ys).sum + ↑(y :: ys).length * c
⊢ 2 * y + c + (2 * ys.sum + ↑ys.length * c) = 2 * (y + ys.sum) + ↑(ys.length + 1) * c
⊢ 2 * y + c + (2 * ys.sum + ↑ys.length * c) = 2 * (y + ys.sum) + (↑ys.length + 1) * c
```

---

## Part 2 · `push_rep` (milestone 2)

Statement: if `WRep s xs` (the state `s` has count `xs.length`, mean `xs.sum / xs.length` and
`m2 = ∑ x² - (∑ x)² / xs.length`), then `WRep (push s x) (xs ++ [x])`. One Welford step appends one value.

### Taking the hypothesis apart, splitting on `[]`

**R5 · `obtain ⟨h1, h2, h3⟩ := h`** changes the **context**: `h : A ∧ B ∧ C` becomes three hypotheses. It looks
through a definition, so `h : WRep s xs` works without unfolding. Placeholders: `Unit3 x := 0 ≤ x ∧ x ≤ 1 ∧ x ≠ 2`.

| Before | After |
|---|---|
| `h : Unit3 x ⊢ x ≤ 1` | `h1 : 0 ≤ x, h2 : x ≤ 1, h3 : x ≠ 2 ⊢ x ≤ 1` |

**R6 · `by_cases hne : xs = []`** changes the **goal list**: two goals, one with `hne : xs = []` and one with
`hne : ¬xs = []`. Placeholders: `(xs : List ℝ) (P : List ℝ → Prop)`.

| Before | After |
|---|---|
| `⊢ P xs` | `hne : xs = [] ⊢ P xs`, `hne : ¬xs = [] ⊢ P xs` |

**R7 · `subst hne`** changes the **context and the goal**: `hne : xs = []` is used up and `xs` becomes `[]`
everywhere, in the hypotheses too. Placeholders: `(xs : List ℝ) (a : ℝ)`.

| Before | After |
|---|---|
| `ha : a = xs.sum, hne : xs = [] ⊢ P xs a` | `ha : a = [].sum ⊢ P [] a` |

**R8 · `have hl : (xs.length : ℝ) ≠ 0 := by simpa using hne`** changes the **context**. `simpa` simplifies
the goal `¬↑xs.length = 0` (`Nat.cast_eq_zero`, `List.length_eq_zero_iff`) to `¬xs = []`, which is `hne`.
`field_simp` (R11) needs the fact in this form: about the real number `↑xs.length`.

| Before | After |
|---|---|
| `hne : ¬xs = [] ⊢ P` | `hl : ↑xs.length ≠ 0 ⊢ P` |

### What `simp [WRep, push, hn, hm, hq]` does

**R9 · `simp [d]` on a structure built with `⟨…⟩`** changes the **goal**: it unfolds `d` and reads each field
of the anonymous constructor, `(⟨a, b⟩ : S).f` → `a`. With `hn, hm, hq` in the list it then replaces `s.n`,
`s.mean`, `s.m2`. Placeholders: `Acc` with fields `cnt : ℕ`, `tot : ℝ`; `bump s x := ⟨s.cnt + 1, s.tot + x⟩`.

| Before | After |
|---|---|
| `⊢ P (bump s x).cnt (bump s x).tot` | `⊢ P (s.cnt + 1) (s.tot + x)` |

**R10 · `List.length_append`, `List.sum_append`, `List.map_append`** change the **goal**: the list `xs ++ [x]`
is split. `simp` applies them by itself, with `List.length_singleton`, `List.sum_singleton` and the casts.

| Before | After |
|---|---|
| `⊢ P (xs ++ [x]).sum ↑(xs ++ [x]).length` | `⊢ P (xs.sum + x) (↑xs.length + 1)` |

In the exercise the count conjunct `xs.length + 1 = xs.length + 1` closes, and the mean and m2 equations are
left, joined by `∧`: `constructor` splits them.

### Clearing denominators

**R11 · `field_simp`** changes the **goal**: it multiplies out every denominator it can prove nonzero, from a
hypothesis such as `hl : d ≠ 0` (it proves `↑n + 1 ≠ 0` by itself). It may close the goal; what is left is
for `ring`. Placeholders: `(a b c d : ℝ)`.

| Before | After |
|---|---|
| `hl : d ≠ 0 ⊢ a / d + b = c / d` | `⊢ a + d * b = c` |

**W2 · the average after one more value** (guide W2): `(avg (xs ++ [x]) - avg xs) * (n + 1) = x - avg xs`
with `avg xs = xs.sum / xs.length`. R6; the `[]` goal by R7 and `simp [avg]` (R4); then R8, `simp [avg]` (R10),
R11 and `ring`:

```lean-goal
⊢ (avg (xs ++ [x]) - avg xs) * (↑xs.length + 1) = x - avg xs
⊢ ((xs.sum + x) / (↑xs.length + 1) - xs.sum / ↑xs.length) * (↑xs.length + 1) = x - xs.sum / ↑xs.length
⊢ (xs.sum + x) * ↑xs.length - xs.sum * (↑xs.length + 1) = x * ↑xs.length - xs.sum
```

---

## Part 3 · `foldl_rep` (milestone 3)

Statement: if `WRep s pre`, then `WRep (xs.foldl push s) (pre ++ xs)`: running Welford over `xs` from a
state that represents `pre` gives a state that represents everything read.

**R12 · `induction xs generalizing s p with`** changes the **goal list and the context**: `generalizing`
takes `s` and `p` (and every hypothesis about them; the example has none) out of the context first, so `ih` starts with
`∀ (s : ℕ) (p : List ℕ)` and both come back in each case. Placeholders: `(Q : ℕ → List ℕ → List ℕ → Prop)`.

| Before | After |
|---|---|
| `s : ℕ, p : List ℕ ⊢ Q s p xs` | `s : ℕ, p : List ℕ ⊢ Q s p []`, `ih : ∀ (s : ℕ) (p : List ℕ), Q s p ys ⊢ Q s p (y :: ys)` |

In the exercise `ih` is `∀ (s : W) (pre : List ℝ), WRep s pre → …`: you apply it to the state after one
step, `push s y`, the prefix `pre ++ [y]`, and milestone 2 for the hypothesis.

**R13 · `List.foldl_nil`, `List.foldl_cons`** change the **goal**: `foldl f b [] = b` (no step) and
`foldl f b (a :: l) = foldl f (f b a) l` (run the first step). Placeholders:
`{α β : Type} (f : β → α → β) (b : β) (a : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.foldl f b []) (List.foldl f b (a :: l))` | `⊢ P b (List.foldl f (f b a) l)` |

**R14 · `List.append_nil`, `List.append_cons`** change the **goal**: `as ++ [] = as` and
`as ++ b :: bs = as ++ [b] ++ bs`, which regroups the prefix so `ih` (at `pre ++ [y]`) matches. Placeholders:
`{α : Type} (as bs : List α) (b : α)`.

| Before | After |
|---|---|
| `⊢ P (as ++ []) (as ++ b :: bs)` | `⊢ P as (as ++ [b] ++ bs)` |

**W3 · a (count, total) fold** (guide W3): `CRep s xs := s.cnt = xs.length ∧ s.tot = xs.sum` is kept by
`bump`. R12, the `nil` case by R13, R14 and `exact h`; in the `cons` case R13, R14, then `exact ih …`:

```lean-goal
⊢ CRep (List.foldl bump s (y :: ys)) (p ++ y :: ys)
⊢ CRep (List.foldl bump (bump s y) ys) (p ++ [y] ++ ys)
```

---

## Part 4 · `welford_rep` (milestone 4)

Statement: `WRep (welford xs) xs`. This is milestone 3 at the start state `⟨0, 0, 0⟩` and the prefix `[]`.

**R15 · `exact h` up to unfolding** closes the **goal** when `h` says the same thing once definitions are
unfolded: `total xs` is `xs.foldl (· + ·) 0`, and `[] ++ xs` computes to `xs`. No `rw` is needed. In the
exercise `welford xs` is `xs.foldl push ⟨0, 0, 0⟩`, and milestone 3's hypothesis `WRep ⟨0, 0, 0⟩ []` is
`by simp [WRep]` (R4, R9).

| Before | After |
|---|---|
| `h : Q (List.foldl (fun x1 x2 => x1 + x2) 0 xs) ([] ++ xs) ⊢ Q (total xs) xs` | no goals |

---

## Part 5 · `chan_rep` (milestone 5)

Statement: if `WRep a xs` and `WRep b ys`, then `WRep (chan a b) (xs ++ ys)`. Split on `xs = []` and on
`ys = []`: when a list is empty, its `xs.length` is a zero denominator, so `field_simp` cannot help there,
but `simp` evaluates everything (R4). When both are nonempty, R8 twice, `simp`, then R11 and `ring`.

**R16 · `simp [hx]` decides an `if`** and changes the **goal**: `if c then a else b` becomes `b` once `simp`
rewrites `c` to `False`. Here `xs.length + ys.length = 0` becomes `xs = [] ∧ ys = []` (`Nat.add_eq_zero`,
`List.length_eq_zero_iff`), and `hx : ¬xs = []` makes that `False`. `simp` uses a hypothesis only if you
list it. Placeholders: `(xs ys : List ℝ) (a b : ℝ)`.

| Before | After |
|---|---|
| `hx : ¬xs = [] ⊢ P (if xs.length + ys.length = 0 then a else b)` | `⊢ P b` |

In the cases with one empty list, the `¬ … = []` fact of the other list does the same job, and also lets
`simp` cancel `↑ys.length / ↑ys.length` to `1`. When both lists are nonempty, `field_simp` closes the mean
equation by itself; the m2 equation needs `ring` after it.

---

## Part 6 · `welford_two_pass`

Statement: `(welford xs).n = xs.length`, `(welford xs).mean = mu xs`, and
`(welford xs).m2 = ∑ (x - mu xs)²` over `xs`. The first two are milestone 4's `hn` and `hm`. For the third,
rewrite with `hq`, milestone 1 and `mu`, then `field_simp` (R11) and `ring`. No split on `xs = []` is needed
here: with S = `xs.sum` and n = `xs.length` the goal is `Σx² - S²/↑n = Σx² - 2·(S/↑n)·S + ↑n·(S/↑n)²`, which
holds at n = 0 too because `x / 0 = 0`. `field_simp` turns `↑n * (S / ↑n) ^ 2` into `S ^ 2 / ↑n` without any
`≠ 0` fact (that rewrite is also true at n = 0), and `ring` then treats `/ ↑n` as one atom. `ring` alone fails:
it sees `↑n * (↑n)⁻¹ ^ 2` and cannot cancel it.

**R17 · `rw [lemma]` whose left side is a `map` over `fun x => …`** changes the **goal**, but only at a sum
whose function has the lemma's shape. `sum_shift`'s left side is `(List.map (fun x => x + ?c) ?xs).sum`; the sum
over `fun x => x * 2` has another shape, so it is left alone. In the exercise, after `rw [hq]` the goal has two
sums of `map`s: the left one is over `fun x => x ^ 2`, the right one over `fun x => (x - mu xs) ^ 2`. Only the
right one fits `two_pass`'s pattern `(x - ?c) ^ 2`, so that is the one `rw [two_pass]` rewrites, with
`c := mu xs`. Placeholders: `(xs : List ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (List.map (fun x => x * 2) xs).sum (List.map (fun x => x + c) xs).sum` | `⊢ P (List.map (fun x => x * 2) xs).sum (xs.sum + ↑xs.length * c)` |

---

## Part 7 · `chan_welford`

Statement: `chan (welford xs) (welford ys) = welford (xs ++ ys)`. Milestone 5 (with milestone 4 twice) gives
the three fields of the left side; milestone 4 at `xs ++ ys` gives those of the right side. They agree, and
a structure is equal when its fields are.

**R18 · `ext` on a structure marked `@[ext]`** changes the **goal list**: `s = t` becomes one goal per
field. The spec's `@[ext]` attribute on `W` generates `W.ext`, which `ext` uses. Placeholders: `(s t : Acc)`.

| Before | After |
|---|---|
| `⊢ s = t` | `⊢ s.cnt = t.cnt`, `⊢ s.tot = t.tot` |

In each of the three goals, `rw` with the left side's equation and then the right side's: both sides become
the same expression in `xs ++ ys`, and the rewrite closes the goal.

---

## Traps

- **Inducting on the fold without `generalizing s pre`.** Then `ih` is about the start state and prefix
  only; `exact ih (push s y) (pre ++ [y]) …` fails with "Function expected at ih", because `ih` is no
  longer a `∀` (R12).
- **`field_simp` without the `≠ 0` fact.** It leaves `(↑xs.length)⁻¹` in the goal and `ring` then fails.
  Prove `hl : (xs.length : ℝ) ≠ 0` first (R8). It is false for `xs = []`, which is why push_rep and chan_rep
  start with `by_cases hx : xs = []` (R6). welford_two_pass needs no split (Part 6): its identity is true at
  length 0.
- **`WRep` must keep the divisions.** A multiplied-out form (`s.mean * xs.length = xs.sum`) says nothing
  about `s.mean` when `xs = []`, so `WRep` no longer determines the state there and the field-by-field
  argument of Part 7 breaks. With divisions, Lean's `x / 0 = 0` pins `mean` and `m2` to 0 on `[]`, which is
  what `welford []` is.
- **The `if` in `chan` stays** when `simp` is not given `hx`: the goal keeps
  `if xs = [] ∧ ys = [] then … else …` and `field_simp`/`ring` cannot go through it (R16).
- **Which sum `rw [two_pass]` hits.** It rewrites the right side's `∑ (x - mu xs)²`, not the left side's
  `∑ x²`: only the first has the pattern `(x - ?c) ^ 2` (R17). Rewrite `mu` after `two_pass`, or both at
  once in `rw [hq, two_pass, mu]`.
- **`rw [List.nil_append]` is not needed** before using milestone 3 at `[]`: `[] ++ xs` and `xs` are equal
  by definition, so `exact` takes the fact as it is (R15).
- `rw` already closes `x = x`, so a trailing `rfl` after `rw [h1, h1']` fails with "No goals".

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a list | `induction xs with \| nil => ?_ \| cons y ys ih => ?_` | R1 |
| one element out of `map`, `sum`, `length` | `simp only [List.map_cons, List.sum_cons, List.length_cons, ih]` | R2 |
| `↑(n + 1)` → `↑n + 1` | `push_cast` | R3 |
| sums and lengths of `[]`, `x / 0` | `simp` | R4 |
| split a `∧` hypothesis (also through a definition) | `obtain ⟨hn, hm, hq⟩ := h` | R5 |
| empty or not | `by_cases hx : xs = []` | R6 |
| replace `xs` by `[]` everywhere | `subst hx` | R7 |
| the denominator is nonzero | `have hl : (xs.length : ℝ) ≠ 0 := by simpa using hx` | R8 |
| unfold, read `⟨…⟩` fields, split `xs ++ [x]` | `simp [WRep, push, hn, hm, hq]` | R9, R10 |
| clear denominators | `field_simp`, then `ring` | R11 |
| fold invariant from any state and prefix | `induction xs generalizing s pre with` | R12 |
| run the first step / no step | `rw [List.foldl_cons]`, `rw [List.foldl_nil]` | R13 |
| `pre ++ y :: ys` → `pre ++ [y] ++ ys`; `pre ++ []` → `pre` | `rw [List.append_cons]`, `rw [List.append_nil]` | R14 |
| a fact that matches the goal up to unfolding | `exact h` (no `rw` first) | R15 |
| remove the `chan` guard | `simp [..., hx]` | R16 |
| rewrite the one sum of a given shape | `rw [hq, two_pass, mu]` | R17 |
| equal structures, field by field | `ext`, then `rw [h1, h1']` per field | R18 |
| see the state | infoview | |
