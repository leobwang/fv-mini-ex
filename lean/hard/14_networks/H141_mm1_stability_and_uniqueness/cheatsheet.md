# H141 · M/M/1 has a stationary law iff λ < μ, and it is geometric: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). E142 (the geometric law sums to 1) is a good warm-up, but its
lemmas are explained again here. **New here:** infinite series with `HasSum`, limits of sequences with `Tendsto`,
and the balance equations of a queue:

- An **M/M/1 queue** has one server. Packets arrive at random at rate `lam` and are served at rate `mu`, both in
  packets per second on average. The gaps between arrivals and the service times are exponentially distributed.
  (The names are `lam` and `mu` because `λ` is a Lean keyword.)
- The **state** is the number `n` of packets in the system, in service or waiting. An arrival moves the queue
  from `n` to `n + 1`. The end of a service moves it from `n + 1` to `n`.
- A **stationary law** `π` gives each state a probability that does not change over time. So for each state the
  rate of leaving equals the rate of entering. These are the **balance equations** (`Balance`). For example,
  state `n + 1` is left at rate `(lam + mu) * π (n + 1)`, and entered at rate `lam * π n + mu * π (n + 2)`.
- The **utilisation** is `ρ = lam / mu`. The code writes `lam / mu` everywhere.

Mathlib has no queueing library. The balance equations are the definition of "stationary" in this problem.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of the statement". The step changes only the part inside `P (…)`, wherever it sits.
  `G : Prop` is a goal that the step leaves alone.
- Placeholders are written as Lean binders: `(f : ℕ → ℝ)` is a sequence of reals, `(a b r : ℝ)` are reals.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `π n` | the probability of state `n`. Here `π` is a variable of type `ℕ → ℝ`, not the number 3.14… |
| `HasSum π 1` | the series `π 0 + π 1 + π 2 + …` converges to 1. It is a statement (`Prop`), not a number |
| `fun n => (lam / mu) ^ n * π 0` | the sequence whose `n`-th term is `(lam / mu) ^ n * π 0` |
| `(fun n => …) (n + 1)` | that sequence at `n + 1`, not yet evaluated. `exact` and `linarith` evaluate it by themselves |
| `fun x => 0` | the sequence with all terms 0. You may type it as `fun _ => 0` |
| `(1 - lam / mu)⁻¹` | the inverse `1 / (1 - lam / mu)`. In Mathlib `0⁻¹ = 0`, so cancelling needs `1 - lam / mu ≠ 0` |
| `Tendsto f atTop (𝓝 l)` | `f n` tends to `l` as `n` goes to infinity |
| `π (n + 1 + 1)` | `π (n + 2)`. Lean treats the two as equal |
| `¬lam < mu` | not `lam < mu`, which is `mu ≤ lam` |

---

## Part 1 · `cut` (milestone 1)

Statement: if `Balance lam mu π`, then `mu * π (n + 1) = lam * π n` for every `n`. Imagine a cut between the states
`n` and `n + 1`. The rate of crossing it upwards equals the rate of crossing it downwards.

**R1 · `obtain ⟨h0, hstep⟩ := h`** changes the **context**: a hypothesis made of parts is replaced by its parts.
`obtain` looks through a definition such as `Balance` or the guide's `Grows a`, which is
`a 0 = 1 ∧ ∀ n, a n ≤ a (n + 1)`. Three parts need three names, and `-` throws a part away.
Placeholders: `(a : ℕ → ℝ)`.

| Before | After |
|---|---|
| `h : Grows a ⊢ G` | `h0 : a 0 = 1, hstep : ∀ (n : ℕ), a n ≤ a (n + 1) ⊢ G` |

**R2 · `induction n with`** changes the **goal list**: one goal for `0`, and one for `n + 1` that has the
statement for `n` in its context as `ih`. Write the cases as `| zero => …` and `| succ n ih => …`.
Placeholders: `(Q : ℕ → Prop) (n : ℕ)`.

| Before | Case `zero` | Case `succ n ih` |
|---|---|---|
| `⊢ Q n` | `⊢ Q 0` | `ih : Q n ⊢ Q (n + 1)` |

**R3 · `exact h.symm`** **closes** the goal when `h` is the same equation with its sides swapped. `0 + 1` and `1`
count as equal here. Placeholders: `(x y : ℝ)`.

| Before | After |
|---|---|
| `h : x = y ⊢ y = x` | no goals |

**R4 · `linarith [h n]`** **closes** a goal that follows by adding multiples of the hypotheses and of the facts in
the brackets. It multiplies out first, and then a product such as `c * a 5` counts as one unknown. A hypothesis
`∀ n, …` is not used by itself: you name the case you need. Placeholders: `(a : ℕ → ℝ) (c : ℝ)`.

| Before | After `linarith [h 5]` |
|---|---|
| `h : ∀ (n : ℕ), (c + 1) * a n = a (n + 1), h0 : c * a 5 = 7 ⊢ a 6 = 7 + a 5` | no goals |

**W1 · from three neighbours to two** (guide W1). `Straight a` is
`a 1 = a 0 + 5 ∧ ∀ n, a (n + 2) + a n = 2 * a (n + 1)`. The claim is that neighbours always differ by 5. After R1
and R2, `exact h0` closes the case `zero`, and `linarith [hstep n]` closes the case `succ`.

---

## Part 2 · `closed_form` (milestone 2)

Statement: if `0 < mu` and `Balance lam mu π`, then `π n = (lam / mu) ^ n * π 0`. So one number, `π 0`, fixes the
whole law. Use R2, then the entries below.

**R5 · `rw [eq_div_iff hb.ne']`** changes the **goal**: a fraction on the right side becomes a product on the left.
The lemma is `eq_div_iff : c ≠ 0 → (a = b / c ↔ a * c = b)`. From `hb : 0 < b`, the term `hb.ne'` is a proof of
`b ≠ 0`. Placeholders: `(x a b : ℝ)`.

| Before | After |
|---|---|
| `hb : 0 < b ⊢ x = a / b` | `⊢ x * b = a` |

**R6 · `rw [pow_succ]`** changes the **goal**: one factor is split off a power. The lemma is
`pow_succ : a ^ (n + 1) = a ^ n * a`. Placeholders: `(r : ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (r ^ (n + 1))` | `⊢ P (r ^ n * r)` |

**R7 · `ring`** **closes** an equation whose sides differ only by the rules for `+`, `-`, `*`, `^`. It reads `a / b`
as `a * b⁻¹` with `b⁻¹` an unknown, so it can move a division around. It does not use hypotheses.
Placeholders: `(x y a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ a * (x * y) / b = x * (a / b) * y` | no goals |

---

## Part 3 · `geom_stationary` (milestone 3)

Statement: for `0 < lam` and `lam < mu`, the law `fun n => (1 - lam / mu) * (lam / mu) ^ n` is stationary. The
definition has three parts, and `Balance` has two, so there are four goals. R3, R4 and R6 are used again.
`hl.trans hlm` chains `0 < lam` and `lam < mu` to `0 < mu`.

**R8 · `have h := (div_pos ha hb).le`** changes the **context**. The lemma is
`div_pos : 0 < a → 0 < b → 0 < a / b`, and `.le` weakens `<` to `≤`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `ha : 0 < a, hb : 0 < b ⊢ G` | `h : 0 ≤ a / b ⊢ G` |

**R9 · `(div_lt_one hb).mpr h` and `(one_le_div hb).mpr h`** change the **context** (after `have h1 :=`). They
compare a fraction with 1: `div_lt_one : 0 < b → (a / b < 1 ↔ a < b)` and
`one_le_div : 0 < b → (1 ≤ a / b ↔ b ≤ a)`. `.mpr` uses an `↔` from right to left. Placeholders: `(a b c : ℝ)`.

| Before | After `have h1 := (div_lt_one hb).mpr h` | After `have h2 := (one_le_div hb).mpr h'` |
|---|---|---|
| `h : a < b, h' : b ≤ c ⊢ G` | `h1 : a / b < 1 ⊢ G` | `h2 : 1 ≤ c / b ⊢ G` |

**R10 · `field_simp`** changes the **goal**: it multiplies out the denominators and cancels common factors. It
**closes** the goal when both sides are then the same. It needs to know that the denominator is not 0;
`hb : 0 < b` in the context is enough. Placeholders: `(a b x : ℝ)`.

| Before | After |
|---|---|
| `hb : 0 < b ⊢ b * (x * (a / b)) = a * x` | no goals |

**R11 · `refine ⟨?_, ?_⟩`** changes the **goal list**: a definition with `∧` inside is split into one goal per part.
Like R1 it looks through the definition. `∧` nests to the right, so four parts need `⟨?_, ?_, ?_, ?_⟩`, also when
the last two come from an inner definition. Placeholders: `(a : ℕ → ℝ)`.

| Before | After |
|---|---|
| `⊢ Grows a` | `⊢ a 0 = 1`, `⊢ ∀ (n : ℕ), a n ≤ a (n + 1)` |

**R12 · `exact mul_nonneg hx (pow_nonneg hr n)`** **closes** a goal "a product is not negative". The lemmas are
`mul_nonneg : 0 ≤ a → 0 ≤ b → 0 ≤ a * b` and `pow_nonneg : 0 ≤ a → ∀ n, 0 ≤ a ^ n`. In place of `hx` you can write
`(by linarith)`. Placeholders: `(x r : ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `hx : 0 ≤ x, hr : 0 ≤ r ⊢ 0 ≤ x * r ^ n` | no goals |

**R13 · `have h := hasSum_geometric_of_lt_one h0 h1`** changes the **context**: it adds the geometric series
$\sum_n r^n = 1/(1-r)$. Placeholders: `(r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1)`.

| Before | After |
|---|---|
| `h0 : 0 ≤ r, h1 : r < 1 ⊢ G` | `h : HasSum (fun n => r ^ n) (1 - r)⁻¹ ⊢ G` |

**R14 · `have h := hf.mul_left c`** changes the **context**: every term, and the sum, is multiplied by `c` on the
left. The lemma is `HasSum.mul_left`. Placeholders: `(f : ℕ → ℝ) (s c : ℝ)`.

| Before | After |
|---|---|
| `hf : HasSum f s ⊢ G` | `h : HasSum (fun i => c * f i) (c * s) ⊢ G` |

**R15 · `rw [mul_inv_cancel₀ (by linarith)] at h`** changes the **context**: it rewrites inside `h`. The lemma is
`mul_inv_cancel₀ : a ≠ 0 → a * a⁻¹ = 1`. Here `linarith` proves `1 - r ≠ 0` from `hr`: it assumes `1 - r = 0` and
finds a contradiction. Type `₀` as `\0`. The second row proves the same `≠` as a named fact, with
`have hne : 1 - r ≠ 0 := by linarith`. R27 needs such a fact. Placeholders: `(r : ℝ)`.

| Before | After |
|---|---|
| `hr : r < 1, h : P ((1 - r) * (1 - r)⁻¹) ⊢ G` | `h : P 1 ⊢ G` |
| `hr : r < 1 ⊢ G` | `hne : 1 - r ≠ 0 ⊢ G` |

---

## Part 4 · `unstable` (milestone 4)

Statement: if `0 < mu` and `mu ≤ lam`, no stationary law exists. Every `π n` is at least `π 0`, and the terms of a
convergent series tend to 0. So `π 0 = 0`, then every `π n` is 0, and the sum cannot be 1. R9 is used again.
The lemma `mul_zero` is `a * 0 = 0`.

**R16 · `rintro ⟨x, hA, hB⟩`** changes the **goal and the context**. The goal `¬ ∃ x, …` means "from such an `x`,
prove `False`". `rintro` is `intro` followed by `obtain` (R1), and it looks through definitions too.
Placeholders: `(A B : ℝ → Prop)`.

| Before | After |
|---|---|
| `⊢ ¬∃ x, A x ∧ B x` | `hA : A x, hB : B x ⊢ False` |

**R17 · `le_mul_of_one_le_left`, `one_le_pow₀`** change the **goal**, or close it in one `exact`. The lemmas are
`le_mul_of_one_le_left : 0 ≤ b → 1 ≤ a → b ≤ a * b` and `one_le_pow₀ : 1 ≤ a → 1 ≤ a ^ n`. In one line:
`exact le_mul_of_one_le_left hx (one_le_pow₀ hr)`. Placeholders: `(r x : ℝ) (n : ℕ)`.

| Before | After `apply le_mul_of_one_le_left hx` | After `exact one_le_pow₀ hr` |
|---|---|---|
| `hx : 0 ≤ x, hr : 1 ≤ r ⊢ x ≤ r ^ n * x` | `⊢ 1 ≤ r ^ n` | no goals |

**R18 · `have h := hf.summable.tendsto_atTop_zero`** changes the **context**: the terms of a convergent series tend
to 0. `hf.summable` forgets the value of the sum, and `Summable.tendsto_atTop_zero` gives the limit.
Placeholders: `(f : ℕ → ℝ) (s : ℝ)`.

| Before | After |
|---|---|
| `hf : HasSum f s ⊢ G` | `h : Tendsto f atTop (𝓝 0) ⊢ G` |

**R19 · `have h := ge_of_tendsto' hlim hge`** changes the **context**: if all terms are at least `b`, the limit is
too. Mind the `'`: without it the lemma wants a weaker hypothesis of another form ("for all large `n`").
Placeholders: `(f : ℕ → ℝ) (l b : ℝ)`.

| Before | After |
|---|---|
| `hlim : Tendsto f atTop (𝓝 l), hge : ∀ (n : ℕ), b ≤ f n ⊢ G` | `h : b ≤ l ⊢ G` |

**R20 · `exact le_antisymm h1 h2`** **closes** an equation from the two inequalities. Placeholders: `(x y : ℝ)`.

| Before | After |
|---|---|
| `h1 : x ≤ y, h2 : y ≤ x ⊢ x = y` | no goals |

**R21 · `funext n`** changes the **goal and the context**: two functions are equal when they agree at every `n`.
Placeholders: `(f : ℕ → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ f = fun x => c` | `n : ℕ ⊢ f n = c` |

**R22 · `have h := h1.unique h2`** changes the **context**: a series has only one sum. The terms in `h1` and `h2`
must be the same. The lemma is `HasSum.unique`. With `hasSum_zero`, the series of zeros, it shows that a series of
zeros sums to 0. The equation `0 = 1` contradicts `zero_ne_one : 0 ≠ 1`, and `exact zero_ne_one h` then closes the
goal `False`. Placeholders: `(f : ℕ → ℝ) (s t : ℝ)`.

| Before | After |
|---|---|
| `h1 : HasSum f s, h2 : HasSum f t ⊢ G` | `h : s = t ⊢ G` |
| `h2 : HasSum (fun x => 0) s ⊢ G` | `h : 0 = s ⊢ G` |

**W2 · terms that stay at 2 or above have no finite sum** (guide W2). R16, then R18 inside R19, then `linarith`:

| Step | State after |
|---|---|
| `rintro ⟨s, hs⟩` | `hs : HasSum f s ⊢ False` |
| `have h := ge_of_tendsto' hs.summable.tendsto_atTop_zero hf` | `h : 2 ≤ 0 ⊢ False` |
| `linarith` | no goals |

---

## Part 5 · `mm1_stable_iff`

Statement: for positive rates, `(∃ π, IsStationary lam mu π) ↔ lam < mu`. Milestone 4 gives `→`, and milestone 3
gives `←`.

**R23 · `constructor`** changes the **goal list**: an `↔` becomes two implications. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R24 · `by_contra hn`, then `not_lt.mp hn`** changes the **goal and the context**. `by_contra` assumes that the goal
is false and asks for `False`. `not_lt : ¬a < b ↔ b ≤ a` turns the new hypothesis into an inequality.
Placeholders: `(x y : ℝ)`.

| Before | After `by_contra hn` | After `have h := not_lt.mp hn` |
|---|---|---|
| `⊢ x < y` | `hn : ¬x < y ⊢ False` | `h : y ≤ x ⊢ False` |

**R25 · `exact ⟨_, h⟩`** **closes** a goal `∃ x, A x` when `h : A t` for some `t`. The `_` lets Lean read the witness
`t` off `h`. Placeholders: `(A : ℝ → Prop)`.

| Before | After |
|---|---|
| `h : A 3 ⊢ ∃ x, A x` | no goals |

---

## Part 6 · `mm1_unique`

Statement: for `0 < lam` and `lam < mu`, a stationary `π` is `fun n => (1 - lam / mu) * (lam / mu) ^ n`. Milestone 2
leaves one unknown, `π 0`. Compute the sum of `π` in two ways to find it. R1, R8, R9, R13, R15, R21, R22 and R7 are
used again. The part `∀ n, 0 ≤ π n` of the hypothesis is not needed.

**R26 · `have h := hf.mul_right c`** changes the **context**: like R14, with `c` on the right.
Placeholders: `(f : ℕ → ℝ) (s c : ℝ)`.

| Before | After |
|---|---|
| `hf : HasSum f s ⊢ G` | `h : HasSum (fun i => f i * c) (s * c) ⊢ G` |

**R27 · `rw [eq_inv_mul_iff_mul_eq₀ hb] at h`** changes the **context**: it moves an inverse to the other side. The
lemma is `eq_inv_mul_iff_mul_eq₀ : b ≠ 0 → (a = b⁻¹ * c ↔ b * a = c)`. Prove `hb` first (R15, second row).
Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `hb : b ≠ 0, h : a = b⁻¹ * c ⊢ G` | `h : b * a = c ⊢ G` |

**R28 · `rw [hf]` with `hf : f = fun n => …`** changes the **goal** (or, with `at h`, the hypothesis `h`): the name `f`
is replaced by the whole function. If `f 0` occurs inside that function, it stays: `rw` replaces the old copies of
`f` once and does not touch the new ones. Placeholders: `(f u : ℕ → ℝ) (P : (ℕ → ℝ) → Prop)`.

| Before | After |
|---|---|
| `hf : f = fun n => u n + f 0 ⊢ P f` | `⊢ P fun n => u n + f 0` |

**W3 · finding a constant from a sum** (guide W3). The series `f` sums to 3, and with the constant `c` it sums to 6:

| Step | State after |
|---|---|
| `have h' := hf.mul_right c` | `h' : HasSum (fun i => f i * c) (3 * c) ⊢ c = 2` |
| `have he := h.unique h'` | `he : 6 = 3 * c ⊢ c = 2` |
| `linarith` | no goals |

---

## Traps

- **`rw` with milestone 2 and no `n`.** In `unstable`, step 2, the goal `π 0 ≤ π n` has two terms of the form `π _`.
  `rw [closed_form lam mu hm π hb]` takes the first one and gives `(lam / mu) ^ 0 * π 0 ≤ π n`. Give the last
  argument: `rw [closed_form lam mu hm π hb n]`.
- **`simp only [hπ]` loops.** The right side of `hπ : π = fun n => (lam / mu) ^ n * π 0` contains `π` again, and
  `simp` rewrites until nothing changes: "maximum recursion depth has been reached". The same happens with
  `simp only [closed_form lam mu hm π hb]`. Use `rw`, which rewrites once (R28).
- **`rw [hp0]` before `rw [hπ]`** in `mm1_unique`, step 6, fails with "Did not find an occurrence of the pattern
  `π 0`". The goal contains only the name `π` until `hπ` is used.
- **`hsum.unique hgeo` before `rw [hπ] at hsum`** fails with "Application type mismatch": the terms of the two series
  must be written the same way.
- **`linarith` directly on `he : 1 = (1 - lam / mu)⁻¹ * π 0`** fails with "linarith failed to find a contradiction".
  It cannot multiply by `1 - lam / mu`. Do R27 first.
- **`linarith [cut lam mu π hb n]` directly on `π (n + 1) = lam * π n / mu`** fails for the same reason: do R5 first.
- **`field_simp` without `pow_succ`** in `geom_stationary`, step 2, stops at
  `mu * (mu - lam) * (lam / mu) ^ (n + 1) = lam * (mu - lam) * (lam / mu) ^ n`. It does not split `^ (n + 1)` here.
  Do R6 first.
- **`positivity` for `0 ≤ (1 - lam / mu) * (lam / mu) ^ n`** fails when `h1 : lam / mu < 1` is not in the context:
  "failed to prove positivity/nonnegativity/nonzeroness". With `h1` it closes the goal, and so does R12.
- **`norm_num` for `1 - lam / mu ≠ 0`** stops at `¬1 - lam / mu = 0`. `linarith` with `h1 : lam / mu < 1` proves it.
- **`ring` on an equation between two `fun`s** (`mm1_unique`, step 6) prints "Try this: ring_nf" and "The `ring`
  tactic failed to close the goal". This is a message, not an error: `ring` then ran `ring_nf`, which works inside a
  `fun` and closed the goal. With `funext n` first (R21) there is no message.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| take a definition with `∧` apart | `obtain ⟨h0, hstep⟩ := h` | R1 |
| induction on `n` | `induction n with`, `\| zero => …`, `\| succ n ih => …` | R2 |
| swap the sides of `h` | `h.symm` | R3 |
| combine equations | `linarith [h n]` | R4 |
| `x = a / b` → `x * b = a` | `rw [eq_div_iff hb.ne']` | R5 |
| `r ^ (n + 1)` → `r ^ n * r` | `rw [pow_succ]` | R6 |
| same factors, other order | `ring` | R7 |
| `0 ≤ a / b` | `(div_pos ha hb).le` | R8 |
| `a / b < 1`, `1 ≤ a / b` | `(div_lt_one hb).mpr h`, `(one_le_div hb).mpr h` | R9 |
| cancel a denominator | `field_simp` | R10 |
| prove a definition with `∧` part by part | `refine ⟨?_, ?_, ?_, ?_⟩` | R11 |
| `0 ≤ x * r ^ n` | `mul_nonneg hx (pow_nonneg hr n)` | R12 |
| the series of `r ^ n` | `hasSum_geometric_of_lt_one h0 h1` | R13 |
| multiply a series by `c` | `hf.mul_left c`, `hf.mul_right c` | R14, R26 |
| `a * a⁻¹` → `1` inside `h` | `rw [mul_inv_cancel₀ (by linarith)] at h` | R15 |
| prove `¬ ∃ x, …` | `rintro ⟨x, hA, hB⟩` | R16 |
| `x ≤ r ^ n * x` | `le_mul_of_one_le_left hx (one_le_pow₀ hr)` | R17 |
| terms of a series tend to 0 | `hf.summable.tendsto_atTop_zero` | R18 |
| a lower bound passes to the limit | `ge_of_tendsto' hlim hge` | R19 |
| `=` from two `≤` | `le_antisymm h1 h2` | R20 |
| equation of functions → at one `n` | `funext n` | R21 |
| two sums of one series are equal | `h1.unique h2` | R22 |
| prove `A ↔ B` | `constructor` | R23 |
| assume the goal is false | `by_contra hn`, then `not_lt.mp hn` | R24 |
| give a witness that `h` names | `exact ⟨_, h⟩` | R25 |
| `1 - r ≠ 0` from `r < 1` | `have hne : 1 - r ≠ 0 := by linarith` | R15 |
| `a = b⁻¹ * c` → `b * a = c` | `rw [eq_inv_mul_iff_mul_eq₀ hb] at h` | R27 |
| put a formula in for `f` | `rw [hf]`, `rw [hf] at h` | R28 |
| see the state | infoview | |
