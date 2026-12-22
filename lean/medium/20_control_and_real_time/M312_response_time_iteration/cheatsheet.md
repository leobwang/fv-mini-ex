# M312 · Response-time analysis: the iteration terminates at the least fixed point: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): recursive functions, induction on `ℕ`, `∃`, and `omega` for linear
arithmetic. **New here:** the request-bound function of real-time scheduling, `Monotone`, comparing two finite
sums, and proving that something exists by showing that its absence is impossible.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ X` is a proof state: hypotheses `Γ`, goal `X`. A cell shows only the hypotheses that change.
- `G` is "the rest of your goal" (`G : ℕ → Prop`). The step changes only the part inside `G (…)`, wherever it
  sits in a larger goal.
- `A : Prop` is a statement that the step does not look into. `Q S : ℕ → Prop` are any properties of a number.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Ch j`, `Th j` | work per release and period of the higher-priority task `j : Fin m`, where `Fin m = {0, …, m - 1}` |
| `ceilDiv x (Th j)` | `⌈x / Th j⌉`: how often task `j` releases work in the slots `[0, x)` |
| `∑ j, f j` | the sum of `f j` over all `j : Fin m`; it is 0 when `m = 0` |
| `rbf C Ch Th x` | the work to be done in `[0, x)`: `C` plus all higher-priority work released there |
| `rbf C Ch Th F ≤ F` | the first `F` slots are enough for that work: `F` is a *pre-fixed point* of `rbf` |
| `R C Ch Th k` | the value of the iteration after `k` steps |
| `Monotone f` | `x ≤ y` implies `f x ≤ f y`, for all `x` and `y` |
| `∃ k ≤ F, …` | some `k` with `k ≤ F` and `…` |
| `a / b`, `a - b` on `ℕ` | division rounds down and `n / 0 = 0`; subtraction stops at 0 |
| `case zero`, `case succ` | the two goals of an induction: `0`, and `k + 1` |

An example: `C = 2`, and two higher-priority tasks with `Ch = 1, 2` and `Th = 4, 6`. The iteration gives
`2, 5, 6, 6, …`, so the response time is 6.

---

## Part 1 · `rbf_monotone`

Statement: `Monotone (rbf C Ch Th)`. A longer stretch of time never has less work in it.

### Opening the statement

**R1 · `intro x y h`** on `Monotone f` changes the **goal and the context**: `intro` sees the `∀` and the `→`
behind the name. Placeholders: `(f : ℕ → ℕ)`. `Monotone` works for any two ordered types; here both are `ℕ`.

| Before | After |
|---|---|
| `⊢ Monotone f` | `x y : ℕ, h : x ≤ y ⊢ f x ≤ f y` |

**R2 · `unfold D`** changes the **goal**: the defined name `D` and its arguments become its body. `unfold D E` opens
two names, and `unfold D at h` works in the hypothesis `h`. Placeholders: `(x : ℕ)`, and `fee` defined by
`def fee (x : ℕ) : ℕ := 7 + x / 30`.

| Before | After |
|---|---|
| `⊢ G (fee x)` | `⊢ G (7 + x / 30)` |

### Peeling off what both sides share

In R3, R5 and R6 the lemma is `b ≤ c → (b in some expression) ≤ (c in the same expression)`. `apply` uses it
backwards: the shared part disappears from the **goal**. Placeholders: `(a b c : ℕ)`.

**R3 · `apply Nat.add_le_add_left`** changes the **goal**: it drops the same left summand.

| Before | After |
|---|---|
| `⊢ a + b ≤ a + c` | `⊢ b ≤ c` |

**R4 · `apply Finset.sum_le_sum`, then `intro j hj`** changes the **goal and the context**: to compare two sums over
the same index, compare them term by term. `hj` says that `j` is one of the indices; for `j : Fin n` it carries no
information. Placeholders: `(n : ℕ) (u v : Fin n → ℕ)`.

| Before | After `apply` | After `intro j hj` |
|---|---|---|
| `⊢ ∑ j, u j ≤ ∑ j, v j` | `⊢ ∀ i ∈ Finset.univ, u i ≤ v i` | `j : Fin n, hj : j ∈ Finset.univ ⊢ u j ≤ v j` |

**R5 · `apply Nat.mul_le_mul_right`** changes the **goal**: it drops the same right factor.

| Before | After |
|---|---|
| `⊢ b * a ≤ c * a` | `⊢ b ≤ c` |

**R6 · `apply Nat.div_le_div_right`** changes the **goal**: it drops the same divisor. It holds for `a = 0` too.

| Before | After |
|---|---|
| `⊢ b / a ≤ c / a` | `⊢ b ≤ c` |

**R7 · `gcongr`** (generalized congruence) changes the **goal**: it does R3–R6 by itself, as deep as the two sides
agree. If the context already has what is left, it uses it and closes the goal. It does not open definitions, so do R2
first. Placeholders: `(a b c d : ℕ)`.

| Before | After |
|---|---|
| `⊢ a + b / d ≤ a + c / d` | `⊢ b ≤ c` |

### Worked combination

**W1.** `bill p x = 5 + ∑ j, (x + 2) / p j` is monotone: R1, R2, R3, R4, R6. The states after R2, after R4, and
before the final `omega`, which has `h : x ≤ y`:

```lean-goal
⊢ 5 + ∑ j, (x + 2) / p j ≤ 5 + ∑ j, (y + 2) / p j
⊢ (x + 2) / p j ≤ (y + 2) / p j
⊢ x + 2 ≤ y + 2
```

---

## Part 2 · `R_stays_below`

Statement: if `rbf C Ch Th F ≤ F`, then `R C Ch Th k ≤ F` for every `k`. No step of the iteration jumps over a
pre-fixed point.

**R8 · `induction k with | zero => … | succ k ih => …`** changes the **goal list and the context**: one goal for `0`,
one for `k + 1` with the induction hypothesis `ih` for `k`. The guide writes `=> ?_` to show both goals; in a proof, put
the tactics after each `=>`. Placeholders: `(Q : ℕ → Prop) (k : ℕ)`.

| Before | After: `zero` | After: `succ` |
|---|---|---|
| `⊢ Q k` | `⊢ Q 0` | `ih : Q k ⊢ Q (k + 1)` |

**R9 · `rw [f]`** for a recursive function `f` changes the **goal**: `f 0` or `f (k + 1)` becomes the right side of
its equation, one step only. `rw [f] at h` does it in `h`, and `rw [f] at h ⊢` in both. Placeholders: `(k : ℕ)`, and
`tank`, the water level after `k` hours: `tank 0 = 3`, `tank (k + 1) = tank k / 2 + 4`.

| Before | After |
|---|---|
| `⊢ G (tank (k + 1))` | `⊢ G (tank k / 2 + 4)` |
| `⊢ G (tank 0)` | `⊢ G 3` |

**R10 · `have h' := hf h`** changes the **context**. A proof `hf : Monotone f` is a function: give it `h : x ≤ y`, and
it returns `f x ≤ f y`. A theorem whose conclusion is `Monotone …` works the same way, after its own arguments:
`thm a b h`. Placeholders: `(f : ℕ → ℕ) (hf : Monotone f) (x y : ℕ)`.

| Before | After |
|---|---|
| `h : x ≤ y ⊢ A` | `h : x ≤ y, h' : f x ≤ f y ⊢ A` |

**R11 · `exact h1.trans h2`** **closes** the goal `a ≤ c` from `h1 : a ≤ b` and `h2 : b ≤ c`. Placeholders:
`(a b c : ℕ)`. `h1` may also be a term in parentheses, such as `(hf h).trans h2`.

| Before | After |
|---|---|
| `h1 : a ≤ b, h2 : b ≤ c ⊢ a ≤ c` | no goals |

### Worked combination

**W2: a bound that every step preserves.** `tank k ≤ 8` for all `k`, because `x / 2 + 4` is monotone in `x` and maps 8
to 8. After R8 and R9, the step is

```lean-goal
⊢ tank k / 2 + 4 ≤ 8
```

R10 at `ih : tank k ≤ 8` bounds the left side by `8 / 2 + 4`, and R11 chains that with `8 / 2 + 4 ≤ 8`.

---

## Part 3 · `R_stops_at_least_fixed_point`

Statement: if `rbf C Ch Th F ≤ F`, then some `k ≤ F` has `rbf C Ch Th (R C Ch Th k) = R C Ch Th k`, and this
`R C Ch Th k` is at most every `y` with `rbf C Ch Th y ≤ y`. The first half says that the loop of a response-time tool
ends within `F` steps. The second says that its answer is the least fixed point: a fixed point is one of those `y`.

**R12 · `by_contra hne`** changes the **goal and the context**: the goal becomes `False`, and its negation joins the
context. Use it when you cannot name the `k` of an `∃`. Placeholders: `(A : Prop)`.

| Before | After |
|---|---|
| `⊢ A` | `hne : ¬A ⊢ False` |

**R13 · `push Not at hne`** changes the **context**: it moves `¬` inward, through `∃` and `=`. Then `hne k hk`, with
`hk : k ≤ n`, is the fact for one `k`. Placeholders: `(f g : ℕ → ℕ) (n : ℕ)`.

| Before | After |
|---|---|
| `hne : ¬∃ k ≤ n, f k = g k ⊢ A` | `hne : ∀ k ≤ n, f k ≠ g k ⊢ A` |

**R14 · `obtain ⟨k, hk, h⟩ := hex`, then `refine ⟨k, hk, h, ?_⟩`** changes the **context**, then the **goal**. A proof of
`∃ k ≤ n, Q k` is a triple: the number, a proof of `k ≤ n`, a proof of `Q k`. `obtain` takes it apart, and `refine`
builds the next one, leaving `?_` as the goal. Placeholders: `(Q S : ℕ → Prop) (n : ℕ)`.

| Before | After `obtain` | After `refine` |
|---|---|---|
| `hex : ∃ k ≤ n, Q k ⊢ ∃ k ≤ n, Q k ∧ S k` | `k : ℕ, hk : k ≤ n, h : Q k ⊢ ∃ k ≤ n, Q k ∧ S k` | `k : ℕ, hk : k ≤ n, h : Q k ⊢ S k` |

### Worked combination

**W3: counting strict steps.** A battery level `b` never rises, and in each of the hours 0, …, 9 it changes. So after
`k ≤ 10` hours it has lost at least `k`. "Never rises" and "changes" together give a strict step, and on `ℕ` a strict
step is a step of at least 1. `omega` puts the three facts together:

| State before the final `omega` |
|---|
| `h1 : b k + k ≤ b 0, h2 : b (k + 1) ≤ b k, h3 : b (k + 1) ≠ b k ⊢ b (k + 1) + (k + 1) ≤ b 0` |

The bound `k ≤ 10` is inside the statement, as `∀ k, k ≤ 10 → …`. So `ih` is an implication, and `ih (by omega)`
gives its conclusion. The bound is 10, not 9: ten steps lead from hour 0 to hour 10.

---

## Traps

- `omega` does not open definitions. It treats `rbf C Ch Th F`, `R C Ch Th k` and a whole sum `∑ j, …` as unknown
  numbers. So `C ≤ F` does not follow from `hF` until `unfold rbf at hF`.
- For the same reason `R C Ch Th (k + 1)` and `rbf C Ch Th (R C Ch Th k)` are two different unknowns to `omega`, although
  they are equal by definition. In Part 3, bring all facts to one of the two forms with `rw [R]` first (R9).
- `apply Finset.sum_le_sum` fails while `C +` is still in front of the sums. Peel from the outside in.
- `rw [R]` needs a literal `0` or `… + 1`. On `R C Ch Th k` with a variable `k` it fails.
- `rw [R]` rewrites one application at a time. In a goal with `R C Ch Th 0` and `R C Ch Th (0 + 1)`, opening the
  second one brings back `R C Ch Th 0`, so removing every `R` takes three rewrites. Two are enough before
  `unfold rbf; omega`: the last `R C Ch Th 0` is then inside the sum, which `omega` treats as one unknown.
- The bound in step 2a holds for `k ≤ F + 1` only. For all `k` it is false: the iteration does stand still in the end.
  With a bound for `k ≤ F` only, there is no contradiction: `F ≤ R C Ch Th F ≤ F` is possible.
- `hF` is needed. With one higher-priority task `Ch = 1`, `Th = 1` and `C = 1`, `rbf x` is `x + 1`, and the iteration
  grows forever.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| start on `Monotone f` | `intro x y h` | R1 |
| open a definition (in `h`) | `unfold D` (`unfold D at h`) | R2 |
| `a + b ≤ a + c → b ≤ c` | `apply Nat.add_le_add_left` | R3 |
| compare two sums | `apply Finset.sum_le_sum; intro j hj` | R4 |
| `b * a ≤ c * a → b ≤ c` | `apply Nat.mul_le_mul_right` | R5 |
| `b / a ≤ c / a → b ≤ c` | `apply Nat.div_le_div_right` | R6 |
| all of these at once | `gcongr` | R7 |
| a fact for every `k` | `induction k with \| zero => … \| succ k ih => …` | R8 |
| one step of a recursive function | `rw [f]` / `rw [f] at h` | R9 |
| `x ≤ y → f x ≤ f y` | `hf h` | R10 |
| chain two `≤` | `h1.trans h2` | R11 |
| an `∃` whose witness you cannot name | `by_contra hne; push Not at hne` | R12, R13 |
| use an `∃`, build an `∃` | `obtain ⟨k, hk, h⟩ := hex` / `refine ⟨k, hk, h, ?_⟩` | R14 |
| linear arithmetic on `ℕ` | `omega` | |
