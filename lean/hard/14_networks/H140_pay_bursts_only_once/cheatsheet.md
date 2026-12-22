# H140 · Network calculus: tandem servers pay the burst only once: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `∀`, `∃`, `have`, `rw`, `obtain`. This problem builds on
[M235](../../../medium/14_networks/M235_rate_latency_backlog_delay/problem.lean) (one server). You can do it without
M235, but then milestone 3 is more work.
**New here:** two servers in a row, and the *min-plus convolution* of their promises. In Lean: a minimum over a finite
set (`Finset.inf'`), from both sides.

**The model.** Time is a clock counter. `A t`, `D₁ t` and `D₂ t` count all the data that has entered the first server,
passed from the first to the second, and left the second, up to time `t`.

- `Arrival A b r` bounds the traffic: a window of `n` cycles brings at most `b + r * n`. The burst `b` can come
  all at once.
- `rl R T` is a *service curve*, the function `β` in `Service`. Its value for `n` cycles is `R * max (n - T) 0`:
  nothing up to the latency `T`, and `R` per cycle after it.
- `Service A D β` says that the server keeps the promise `β`: for every `t` there is **some** `s ≤ t` such that
  everything that had arrived by `s` is out by `t`, and `β (t - s)` more. It does not say which `s`.
- `conv f g t` is the minimum of `f s + g (t - s)` over `s = 0, 1, …, t`. Somebody splits `t` cycles between the two
  servers, and you get the worst split. It is a convolution with `min` in place of the sum and `+` in place of the
  product, hence *min-plus*.

**What `Service` does not say.** For one server, you may think of `s` as the last time it was empty. For the pair, `s` is
the time that the first server names, and the pair need not be empty then. So `Service` is weaker than the promise
"whenever data has been waiting for `n` cycles, at least `β n` was delivered in them" (a *strict* service curve). Two
servers can both keep the strict promise while the pair breaks it. Example: `1/10` arrives at times 1, 3, 5, …, and each
server holds it for one cycle. Take `R₁ = R₂ = 1` and `T₁ = T₂ = 1`.

- Each server is empty every second cycle, so it never has data waiting for longer than its latency.
- The pair is never empty after time 0. From time 1 to 13 it delivers `6/10`, but `conv β₁ β₂ 12 = 10`.
- `Service A D₂ (conv β₁ β₂)` still holds, as `concat` says: for each `t`, some `s` close to `t` works.

**Why "only once".** The other way to bound the delay is to add up one bound per server. The first server delays data by
at most `T₁ + b / R₁`. But data piles up during the latency, so its output can be burstier than its input: the bound
for the output's burst is `b + r * T₁`. So the second bound is `T₂ + (b + r * T₁) / R₂`. The sum contains `b / R₁ + b / R₂`: the burst is paid at both servers.
`e2e_delay` has the single term `b / min R₁ R₂`. A burst that the slower server has spread out does not queue up
again at the faster one.

The theorems do not assume `0 ≤ b`, `0 ≤ r`, `0 ≤ T₁` or `0 ≤ T₂`. These hold for real servers, but the proofs do not
need them. `conv_rl` does need `0 ≤ R₁` and `0 ≤ R₂`.

## How to read an entry

Each entry is one tactic, one lemma or one proof term. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of the statement" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`.
- Placeholders are written as Lean binders. `G : Prop` is any goal: an entry with `⊢ G` on both sides changes only
  the context.
- Some entries use the guide's toy, a library's late fee and prices that change from day to day:
  - `fee p g n` is the fee after `n` days: the first `g` days are free, then each day costs `p`. It works like `rl`.
  - `Billed bill p g`: for every day `x` there is a day `k ≤ x` on which a book was borrowed, and `bill x` covers the
    fee since then. It works like `Service`.
  - `Slow m c`: a price `m` rises by at most `c` per day. It works like `Arrival`.
  - `Trails m q`: on every day `x`, `q x` is at least what `m` was on some day `k ≤ x`. Also like `Service`, but
    without a service curve.
  - `low m n` is the lowest price on the days `0, …, n`. It works like `conv`.
- "no goals" means the tactic closed the goal.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `↑t` | the natural number `t` cast into `ℝ` |
| `↑(t - s)` | subtraction in `ℕ` (it stops at 0), then the cast |
| `↑t - ↑s` | casts first, then subtraction in `ℝ` (it can be negative) |
| `β₂ (t - s - (u - s))` | the promise `β₂` for that many cycles; the subtraction is in `ℕ` |
| `rl R T (t - s)` | the value of the rate-latency curve for `t - s` cycles |
| `max x 0`, `min x y` | the larger, the smaller of two numbers |
| `range (n + 1)` | the finite set `0, 1, …, n` |
| `(range (n + 1)).inf' ⋯ f` | the minimum of `f k` over it; `⋯` hides the proof that the set is not empty |
| `fun s => f s + g (t - s)` | the function that maps `s` to `f s + g (t - s)` |
| `∃ s ≤ t, Q s` | there is an `s` with `s ≤ t` and `Q s` |
| `Monotone A` | `A k ≤ A n` whenever `k ≤ n` |

---

## Part 1 · `concat`

Statement: if the first server promises `β₁` and the second promises `β₂`, then the two together, from `A` to `D₂`,
promise `conv β₁ β₂`.

### Promises of the form `∀ x, ∃ k ≤ x, …`

**R1 · `obtain ⟨k, hk, hb⟩ := h x`** changes the **context**: it applies `h` to `x` and names the witness and the two
facts about it. Lean unfolds the definition in `h` by itself. In the same way, `intro t` works on a goal
`Service A D β`. Placeholders: `(bill : ℕ → ℝ) (p g : ℝ) (x : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `h : Billed bill p g ⊢ G` | `k : ℕ, hk : k ≤ x, hb : fee p g (x - k) ≤ bill x ⊢ G` |

**R2 · `refine ⟨k, hk, ?_⟩`** changes the **goal**: you name the witness and prove its bound, and `?_` stays as the goal.
Placeholders: `(Q : ℕ → Prop) (k x : ℕ)`.

| Before | After |
|---|---|
| `hk : k ≤ x ⊢ ∃ j ≤ x, Q j` | `⊢ Q k` |

**R3 · `hk.trans hj`** changes the **context** (with `have h1 := …`): it chains two `≤`. You can write it in the
middle of R2. Placeholders: `(k j x : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `hk : k ≤ j, hj : j ≤ x ⊢ G` | `h1 : k ≤ x ⊢ G` |

### A minimum is at most each of its entries

**R4 · `rw [Finset.mem_range]`** changes the **goal**: membership in `range n` becomes `k < n`. With `at h` it changes
the **context**. Placeholders: `(k n : ℕ)`.

| Before | After |
|---|---|
| `⊢ k ∈ range n` | `⊢ k < n` |
| `h : k ∈ range n ⊢ G` | `h : k < n ⊢ G` |

**R5 · `omega`** **closes** linear equations and inequalities in `ℕ`. It knows that subtraction stops at 0, so it needs
the hypotheses that say which number is larger. Placeholders: `(k j n : ℕ)`.

| Before | After |
|---|---|
| `hk : k ≤ j, hj : j ≤ n ⊢ n - j + (j - k) = n - k` | no goals |

**R6 · `Finset.inf'_le _ hk`** is a proof that the minimum over a set is at most the entry at `k`, for `hk : k ∈ …`. Write
the inequality you want in the `have`. Then Lean fills in the function (the `_`) and looks inside the definition of
`low` by itself. Placeholders: `(m : ℕ → ℝ) (k n : ℕ) (G : Prop)`.

| Before | After `have h1 : low m n ≤ m k := Finset.inf'_le _ hk` |
|---|---|
| `hk : k ∈ range (n + 1) ⊢ G` | `h1 : low m n ≤ m k ⊢ G` |

**R7 · `linarith`** **closes** an inequality that is a linear consequence of the hypotheses. It multiplies products out
first. After that, each of `a * x`, `m k`, `max x 0`, `low m n` counts as one unknown number. It does not know any
fact about these unknowns that is not in the context. Placeholders: `(a x y z : ℝ)`.

| Before | After |
|---|---|
| `h1 : a * (x - y) ≤ z, h2 : a * y ≤ 5 ⊢ a * x ≤ z + 5` | no goals |

### Worked combination

**W1: two promises in a row.** `Trails m q` and `Trails q v` give `Trails m v`. Start at the end: `h2` names a day `j`,
and `h1` is asked about that day, not about `x`.

| After `intro x` | After R1, R1 | After R2 with R3 |
|---|---|---|
| `⊢ ∃ k ≤ x, m k ≤ v x` | `hj : j ≤ x, hv : q j ≤ v x, hk : k ≤ j, hq : m k ≤ q j ⊢ ∃ k ≤ x, m k ≤ v x` | `⊢ m k ≤ v x` |

---

## Part 2 · `max_add_max`   (milestone 1)

Statement: `max (x + y) 0 ≤ max x 0 + max y 0` for real `x`, `y`. In `conv_rl`, `x` and `y` are the times that the two
servers have left after their latencies.

**R8 · `apply max_le`** changes the **goal list**: a maximum is at most `z` when both arguments are.
Placeholders: `(x y z : ℝ)`; every linear order qualifies.

| Before | After |
|---|---|
| `⊢ max x y ≤ z` | `⊢ x ≤ z`, `⊢ y ≤ z` |

**R9 · `le_max_left x y`** and **`le_max_right x y`** are proofs of `x ≤ max x y` and `y ≤ max x y`. Use them as
arguments of R10, R16, R17 and R23. Placeholders: `(x y : ℝ)`.

| Before | After the two `have`s |
|---|---|
| `⊢ G` | `h1 : x ≤ max x y, h2 : y ≤ max x y ⊢ G` |

**R10 · `add_le_add h1 h2`** adds two inequalities, and **`add_nonneg h1 h2`** says that a sum of two numbers `≥ 0` is
`≥ 0`. As a last step write `exact add_le_add … …`. Placeholders: `(a c x y : ℝ) (G : Prop)`.

| Before | After |
|---|---|
| `h1 : a ≤ x, h2 : c ≤ y ⊢ G` | `h : a + c ≤ x + y ⊢ G` |
| `h1 : 0 ≤ x, h2 : 0 ≤ y ⊢ G` | `h : 0 ≤ x + y ⊢ G` |

---

## Part 3 · `conv_rl`

Statement: at every `t`, the convolution of two rate-latency curves is at least the rate-latency curve with the
smaller rate and the sum of the latencies.

### Below a minimum; from cycle numbers to real numbers

**R11 · `unfold low`, then `apply Finset.le_inf'`** changes the **goal**: `z` is at most a minimum when it is at most
every entry. `apply` would find the minimum inside `low` by itself; `unfold` lets you see it first. Then `intro k hk`.
Placeholders: `(m : ℕ → ℝ) (n : ℕ) (z : ℝ)`.

| Before | After `unfold low` | After `apply Finset.le_inf'` | After `intro k hk` |
|---|---|---|---|
| `⊢ z ≤ low m n` | `⊢ z ≤ (range (n + 1)).inf' ⋯ m` | `⊢ ∀ b ∈ range (n + 1), z ≤ m b` | `hk : k ∈ range (n + 1) ⊢ z ≤ m k` |

**R12 · `simp only [fee]`** changes the **goal**: it replaces the defined name by its body, everywhere. With `at h` it
changes the **context**. Placeholders: `(p g y : ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (fee p g n)` | `⊢ P (p * max (↑n - g) 0)` |
| `h : fee p g n ≤ y ⊢ G` | `h : p * max (↑n - g) 0 ≤ y ⊢ G` |

**R13 · `rw [Nat.cast_sub hk]`** changes the **goal**, or with `at h` the **context**. The lemma is
`↑(n - k) = ↑n - ↑k` for `hk : k ≤ n`. It needs `hk` because subtraction in `ℕ` stops at 0. If you have `k < n + 1`
instead, write `(by omega)` for `hk`. Placeholders: `(n k : ℕ) (P : ℝ → Prop) (G : Prop)`.

| Before | After |
|---|---|
| `hk : k ≤ n, h : P ↑(n - k) ⊢ G` | `h : P (↑n - ↑k) ⊢ G` |
| `hk : k < n + 1 ⊢ P ↑(n - k)` | `⊢ P (↑n - ↑k)` |

**R14 · `have he : a = b := by ring`, then `rw [he]`** changes the **goal**: it writes an expression in the form that the
next lemma wants. The left side of `he` must be the text in the goal. Placeholders: `(x y z : ℝ) (P : ℝ → Prop)`.

| Before | After the `have` | After `rw [he]` |
|---|---|---|
| `⊢ P (x + y - z)` | `he : x + y - z = x + (y - z) ⊢ P (x + y - z)` | `⊢ P (x + (y - z))` |

### Inequalities with `min` and with products

**R15 · `min_le_left x y`**, **`min_le_right x y`** and **`le_min hx hy`** are proofs of `min x y ≤ x`, of `min x y ≤ y`, and of
`z ≤ min x y` from `hx : z ≤ x` and `hy : z ≤ y`. Placeholders: `(x y z : ℝ)`.

| Before | After the three `have`s |
|---|---|
| `hx : z ≤ x, hy : z ≤ y ⊢ G` | `h1 : min x y ≤ x, h2 : min x y ≤ y, h3 : z ≤ min x y ⊢ G` |

**R16 · `mul_le_mul_of_nonneg_left h ha`** changes the **context** (with `have h1 := …`): it multiplies the inequality
`h` by `a` **on the left**. `ha` must be `0 ≤ a`; from `ha : 0 < a` write `ha.le`. Placeholders: `(a x y : ℝ)`.

| Before | After |
|---|---|
| `h : x ≤ y, ha : 0 ≤ a ⊢ G` | `h1 : a * x ≤ a * y ⊢ G` |
| `h : x ≤ y, ha : 0 < a ⊢ G` | `h1 : a * x ≤ a * y ⊢ G` |

**R17 · `mul_le_mul_of_nonneg_right h hx`** changes the **context**: it multiplies `h` by `x` **on the right**. Use it to
replace a rate by a larger rate. Placeholders: `(a c x : ℝ)`.

| Before | After |
|---|---|
| `h : a ≤ c, hx : 0 ≤ x ⊢ G` | `h1 : a * x ≤ c * x ⊢ G` |

### Worked combinations

**W2: both directions of a minimum.** The lowest total of two prices is at least the sum of the two lowest prices. The
minimum on the right is attacked with R11, the two on the left with R6. `hm` and `hq` state R6 for all days, before
`unfold low at *` removes the name:

| Before | After `have hm`, `have hq` | After R11 |
|---|---|---|
| `⊢ low m n + low q n ≤ low (fun k => m k + q k) n` | `hm : ∀ k ∈ range (n + 1), low m n ≤ m k, hq : ∀ k ∈ range (n + 1), low q n ≤ q k ⊢ low m n + low q n ≤ low (fun k => m k + q k) n` | `hk : k ∈ range (n + 1) ⊢ (range (n + 1)).inf' ⋯ m + (range (n + 1)).inf' ⋯ q ≤ m k + q k` |

**W3: the smaller of two prices.** The same `max` stands on both sides, and only the price differs. That is R17, with
R15 as the inequality and `le_max_right` (R9) as the proof that the `max` is not negative:

| Before | After R12 | After R15, R9 → R17 |
|---|---|---|
| `⊢ fee (min p q) g n ≤ fee p g n` | `⊢ min p q * max (↑n - g) 0 ≤ p * max (↑n - g) 0` | `h1 : min p q * max (↑n - g) 0 ≤ p * max (↑n - g) 0 ⊢ min p q * max (↑n - g) 0 ≤ p * max (↑n - g) 0` |

---

## Part 4 · `service_mono`   (milestone 2)

Statement: if a server keeps the promise `β`, and `β' t ≤ β t` for every `t`, then it keeps the promise `β'`. The proof
is R1, R2, R18, R7.

**R18 · `have h1 := h k x hk`** changes the **context**: it applies a "for every" fact to your own arguments. Here they
are two days `k`, `x` and a proof of `k ≤ x`; for `hle : ∀ t, β' t ≤ β t` it is one number, `hle (t - s)`.
Placeholders: `(m : ℕ → ℝ) (c : ℝ) (k x : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `h : Slow m c, hk : k ≤ x ⊢ G` | `h1 : m x ≤ m k + c * (↑x - ↑k) ⊢ G` |

---

## Part 5 · `single_node_delay`   (milestone 3)

Statement: one server with latency `T` and rate `R ≥ r`, where `0 < R`. If the arrivals never decrease and have burst `b`
and rate `r`, then everything that has arrived by time `t` has left by time `t + τ`, for every whole number `τ` of cycles
with `T + b / R ≤ τ`. This is the theorem `delay` of M235.

### Removing a division

**R19 · `rw [mul_add, mul_div_cancel₀ c hp] at h`** changes the **context** in two steps. The lemmas are
`mul_add : a * (b + c) = a * b + a * c` and `mul_div_cancel₀ c hp : p * (c / p) = c`, for `hp : p ≠ 0`. From
`hp : 0 < p`, the proof of `p ≠ 0` is `hp.ne'`. Placeholders: `(p x c y : ℝ) (G : Prop)`.

| Before | After `rw [mul_add] at h` | After `rw [mul_div_cancel₀ c hp] at h` |
|---|---|---|
| `h : p * (x + c / p) ≤ y ⊢ G` | `h : p * x + p * (c / p) ≤ y ⊢ G` | `h : p * x + c ≤ y ⊢ G` |

| Before | After `have h1 := hp.ne'` |
|---|---|
| `hp : 0 < p ⊢ G` | `h1 : p ≠ 0 ⊢ G` |

### Two times, in either order

**R20 · `rw [Nat.cast_add] at h`** changes the **context**. The lemma is `↑(n + k) = ↑n + ↑k`; it needs no hypothesis.
Placeholders: `(n k : ℕ) (P : ℝ → Prop) (G : Prop)`.

| Before | After |
|---|---|
| `h : P ↑(n + k) ⊢ G` | `h : P (↑n + ↑k) ⊢ G` |

**R21 · `rcases le_total k n with h | h`** changes the **goal list**: the same goal twice, once for each order of `k`
and `n`. Placeholders: `(k n : ℕ) (G : Prop)`; every linear order qualifies.

| Before | After |
|---|---|
| `⊢ G` | `h : k ≤ n ⊢ G`, `h : n ≤ k ⊢ G` |

**R22 · `have h1 := hm h`** changes the **context**: a monotone function keeps `≤`. Placeholders:
`(m : ℕ → ℝ) (k n : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `hm : Monotone m, h : k ≤ n ⊢ G` | `h1 : m k ≤ m n ⊢ G` |

**R23 · `mul_nonneg ha hx`** changes the **context** (with `have h1 := …`): a product of two numbers `≥ 0` is `≥ 0`.
Placeholders: `(a x : ℝ) (G : Prop)`.

| Before | After |
|---|---|
| `ha : 0 ≤ a, hx : 0 ≤ x ⊢ G` | `h1 : 0 ≤ a * x ⊢ G` |

**R24 · `sub_nonneg.2 (Nat.cast_le.2 h)`** turns `h : k ≤ n` in `ℕ` into `0 ≤ ↑n - ↑k` in `ℝ`. The lemmas are
`sub_nonneg : 0 ≤ a - b ↔ b ≤ a` and `Nat.cast_le : ↑k ≤ ↑n ↔ k ≤ n`, and `.2` uses an `↔` from right to left. Write
the type out in the `have`: `have h1 : (0 : ℝ) ≤ n - k := …`. Placeholders: `(k n : ℕ)`.

| Before | After `apply sub_nonneg.2` | After `apply Nat.cast_le.2` |
|---|---|---|
| `h : k ≤ n ⊢ 0 ≤ ↑n - ↑k` | `⊢ ↑k ≤ ↑n` | `⊢ k ≤ n` |

### Worked combinations

**W4: from the definition to real numbers.** The bill is at least `p` for every day beyond the free ones. R1, R12 and
R13 turn the hypothesis into real numbers. R9 → R16 then bounds the `max` from below, so no case split is needed:

| After R1 | After R12, R13 | After R9 → R16 |
|---|---|---|
| `hb : fee p g (x - k) ≤ bill x ⊢ ∃ k, p * (↑x - ↑k - g) ≤ bill x` | `hb : p * max (↑x - ↑k - g) 0 ≤ bill x ⊢ ∃ k, p * (↑x - ↑k - g) ≤ bill x` | `h1 : p * (↑x - ↑k - g) ≤ p * max (↑x - ↑k - g) 0 ⊢ ∃ k, p * (↑x - ↑k - g) ≤ bill x` |

**W5: when does the fee reach a deposit `c`?** After `g` free days and `c / p` days at the price `p`. First remove the
division (R16 → R19), then bound the `max` from below (R9 → R16). `linarith` chains the two:

| Before | After R16 | After R19 |
|---|---|---|
| `hn : g + c / p ≤ ↑n ⊢ c ≤ fee p g n` | `h1 : p * (g + c / p) ≤ p * ↑n ⊢ c ≤ fee p g n` | `h1 : p * g + c ≤ p * ↑n ⊢ c ≤ fee p g n` |

---

## Part 6 · `e2e_delay`

Statement: under the hypotheses of `single_node_delay`, but with two servers, everything that has arrived at the first
server by time `t` has left the second by time `t + τ`, for every whole number `τ` of cycles with
`T₁ + T₂ + b / min R₁ R₂ ≤ τ`. The positive rate is now `min R₁ R₂`, and `r ≤ min R₁ R₂`. Only two small inequalities,
`0 ≤ R₁` and `0 ≤ R₂`, are left to prove: `concat`, `conv_rl` and milestones 2 and 3 fit together.

**R25 · `hp.le.trans h`** changes the **context**: from `0 < x` and `x ≤ y` you get `0 ≤ y`. `hp.le` is the proof of `0 ≤ x`,
and `.trans` is R3, here in `ℝ`: the first `≤` must end where the second starts. Placeholders: `(x y : ℝ) (G : Prop)`.

| Before | After |
|---|---|
| `hp : 0 < x, h : x ≤ y ⊢ G` | `h1 : 0 ≤ y ⊢ G` |

**R26 · a theorem as an argument of a theorem** changes the **context**. `use` wants a proof of "for all `n`, `B x n`", and
`lem` proves `B x n` for every `x` and `n`. Leave out the last argument: `lem x` is that proof. No `intro` and no `fun` is
needed. Placeholders: `(B : ℝ → ℕ → Prop) (C G : Prop) (x : ℝ)`.

| Before | After `have h1 := use (lem x)` |
|---|---|
| `use : (∀ (n : ℕ), B x n) → C, lem : ∀ (x : ℝ) (n : ℕ), B x n ⊢ G` | `h1 : C ⊢ G` |

In the exercise, `service_mono` wants `hle : ∀ t, β' t ≤ β t`, and the last argument of `conv_rl` is `t`.

---

## Traps

- A spec theorem ends in `:=`, and the hole is the `sorry` after `-- END SPEC`. Replace it by `by` and indented
  tactics. Without `by`, Lean says "Unknown identifier `intro`" (or whichever tactic comes first). The milestones
  already have their `by`.
- In `concat`, ask the first server about `u`, not about `t`. With `h₁ t` you get `s ≤ t` and `D₁ t`, which `hu` does
  not mention.
- `have hc := Finset.inf'_le _ hmem` without the statement fails with "typeclass instance problem is stuck": Lean cannot
  guess the function from its value. Write the inequality out (R6).
- State `hc` with `β₂ (t - s - (u - s))`, exactly as `conv` computes it. With `β₂ (t - u)` you get "Type mismatch". Clean
  up afterwards with `he`.
- Without `rw [he] at hc`, `linarith` fails: for it, `β₂ (t - s - (u - s))` and `β₂ (t - u)` are two unrelated unknowns.
- `rw [Nat.cast_sub (by omega)]` before `simp only [rl]` fails with "Did not find an occurrence of the pattern": the cast
  is inside the definition of `rl`. Before `rw [Finset.mem_range] at hs`, "omega could not prove the goal": it does not
  read `s ∈ range (t + 1)`.
- `rw [Nat.cast_sub]` without an argument leaves an extra goal `s ≤ t` for later.
- `linarith` does not look inside `max`. For it, `max (↑t - (T₁ + T₂)) 0` and `max (↑s - T₁ + (↑t - ↑s - T₂)) 0` are
  different unknowns, although the numbers are equal. That is why step 3 of `conv_rl` rewrites with `he`.
- "linarith failed to find a contradiction" means that a fact is missing from the list above the message. The products
  `min R₁ R₂ * max …`, `R₁ * max …` and `R₂ * max …` are unrelated unknowns until you state `h`, `h1` and `h2`. In
  place of these three facts, plain `nlinarith` fails too.
- R16 wants `0 ≤ R`; with `hR : 0 < R` write `hR.le`. `mul_div_cancel₀` wants `R ≠ 0`; `hR.ne` proves `0 ≠ R` and gives
  "Application type mismatch", so write `hR.ne'`.
- `hR.trans (min_le_left R₁ R₂)` proves `0 < R₁`, which is not the text `0 ≤ R₁`: "Type mismatch". Write `hR.le.trans …`.
- `conv_rl hR₁ hR₂ T₁ T₂ t` is a proof for one `t` only. `service_mono` wants all of them and answers "Application type
  mismatch". Leave out the `t` (R26).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| name the witness of a promise | `obtain ⟨u, hut, hu⟩ := h₂ t` | R1 |
| prove a promise | `intro t`, …, `refine ⟨s, hst, ?_⟩` | R1, R2 |
| chain two `≤` | `h1.trans h2` | R3 |
| `k ∈ range n` to `k < n` | `rw [Finset.mem_range]`, `rw [Finset.mem_range] at hs` | R4 |
| cycle numbers, ℕ subtraction | `omega` | R5 |
| a minimum `≤` one entry | `have hc : low m n ≤ m k := Finset.inf'_le _ hk` | R6 |
| `z ≤` a minimum | `unfold low`, `apply Finset.le_inf'`, `intro k hk` | R11 |
| finish with linear arithmetic | `linarith` | R7 |
| `max x y ≤ z` | `apply max_le` | R8 |
| `max` is at least each argument | `le_max_left x y`, `le_max_right x y` | R9 |
| add two inequalities | `add_le_add h1 h2`, `add_nonneg h1 h2` | R10 |
| unfold a definition | `simp only [f]`, `simp only [f] at h` | R12 |
| `↑(n - k)` → `↑n - ↑k` | `rw [Nat.cast_sub hk]` | R13 |
| `↑(n + k)` → `↑n + ↑k` | `rw [Nat.cast_add] at h` | R20 |
| rearrange an expression | `have he : a = b := by ring`, `rw [he]` | R14 |
| `min` is at most each argument | `min_le_left x y`, `min_le_right x y` | R15 |
| `z ≤ min x y` | `le_min hx hy` | R15 |
| `x ≤ y` to `a * x ≤ a * y` | `mul_le_mul_of_nonneg_left h ha` | R16 |
| `a ≤ c` to `a * x ≤ c * x` | `mul_le_mul_of_nonneg_right h hx` | R17 |
| apply a "for every" fact | `have ha := hA s t h` | R18 |
| `p * (x + c / p)` → `p * x + c` | `rw [mul_add, mul_div_cancel₀ c hp] at h` | R19 |
| `0 < p` to `0 ≤ p`, `p ≠ 0` | `hp.le`, `hp.ne'` | R16, R19 |
| split on the order of two times | `rcases le_total k n with h \| h` | R21 |
| a function that never decreases | `have h1 := hm h` | R22 |
| `0 ≤ a * x` | `mul_nonneg ha hx` | R23 |
| `k ≤ n` in `ℕ` to `0 ≤ ↑n - ↑k` in `ℝ` | `sub_nonneg.2 (Nat.cast_le.2 h)` | R24 |
| `0 < x`, `x ≤ y` to `0 ≤ y` | `hp.le.trans h` | R25 |
| plug one theorem into another | `use (lem x)` | R26 |
| see the state | infoview | |
