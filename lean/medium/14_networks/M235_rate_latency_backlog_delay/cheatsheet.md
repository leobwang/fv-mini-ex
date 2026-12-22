# M235 · Backlog and delay bounds for a rate-latency server: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `∀`, `∃`, `have`, `rw`, `obtain`.
**New here:** *network calculus*: worst-case bounds for a server from a bound on its arrivals and a promise about
its service. In Lean: casts `ℕ → ℝ`, inequalities between products, and `linarith`.

**The model.** Time is a clock counter. `A t` and `D t` count all the data that has arrived and departed up to
time `t`, so `A t - D t` is what is still inside (the *backlog*).

- `Arrival A b r` bounds the traffic: a window of `n` cycles brings at most `b + r * n`. The burst `b` can come
  all at once.
- `rl R T` is a *service curve*: a server that has had data waiting for `n` cycles has delivered at least
  `R * max (n - T) 0`. That is nothing up to the latency `T`, and `R` per cycle after it.
- `Service A D β` says that the server keeps the promise `β`. For every `t` there is a start time `s ≤ t` such that
  everything that had arrived by `s` is out, and `β (t - s)` more.

Both bounds can be read off a picture of `b + r * n` (arrivals) and `R * max (n - T) 0` (service). The backlog is
the vertical distance between the two curves, largest at `n = T`. The delay is the horizontal distance, largest at
`n = 0`: the latency `T`, plus the time `b / R` to serve the burst. Both use `r ≤ R`: otherwise the queue can grow
without bound.

The backlog bound cannot be improved. Take a whole number `T > 0`, arrivals `A 0 = 0` and `A t = b + r * t` after
that, and a server that sends `rl R T t` up to time `t`, but never more than has arrived:
`D t = min (A t) (rl R T t)`. At time `t = T` nothing has left yet, and exactly `b + r * T` is inside.

The theorems do not assume `0 ≤ b`, `0 ≤ T` or `D t ≤ A t`. These hold for a real server, but the proofs do not
need them.

## How to read an entry

Each entry is one tactic, one lemma or one proof term. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of the statement" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`.
- Placeholders are written as Lean binders. `G : Prop` is any goal: an entry with `⊢ G` on both sides changes only
  the context.
- Some entries use the guide's toy, a library's late fee. `fee p g n` is the fee after `n` days: the first `g` days
  are free, then each day costs `p`. `Billed bill p g` says that for every day `x` there is a day `k ≤ x` on which
  a book was borrowed, and `bill x` covers the fee since then. `Slow m c` says that a price `m` rises by at most
  `c` per day. In the exercise, `rl` works like `fee`, `Service` like `Billed`, and `Arrival` like `Slow`.
- "no goals" means the tactic closed the goal.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `A t`, `D t` | data that has arrived, departed up to time `t`; a real number |
| `↑t` | the natural number `t` cast into `ℝ` |
| `↑(t - s)` | subtraction in `ℕ` (it stops at 0), then the cast |
| `↑t - ↑s` | casts first, then subtraction in `ℝ` (it can be negative) |
| `rl R T (t - s)` | the service promised within `t - s` cycles |
| `max x 0` | the larger of `x` and `0` |
| `∃ s ≤ t, Q s` | there is an `s` with `s ≤ t` and `Q s` |
| `Monotone A` | `A k ≤ A n` whenever `k ≤ n` |

---

## Part 1 · `backlog`

Statement: if the arrivals have burst `b` and rate `r`, and the server has latency `T` and rate `R ≥ r`, then at
every time `t` at most `b + r * T` is inside the server.

### Using the definitions

**R1 · `obtain ⟨k, hk, hb⟩ := h x`** changes the **context**: it applies `h` to `x` and names the witness and the two
facts about it. Lean unfolds the definition in `h` by itself. Placeholders:
`(bill : ℕ → ℝ) (p g : ℝ) (x : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `h : Billed bill p g ⊢ G` | `k : ℕ, hk : k ≤ x, hb : fee p g (x - k) ≤ bill x ⊢ G` |

**R2 · `have h1 := h k x hk`** changes the **context**: it applies a "for every" fact to your own `k` and `x`.
Placeholders: `(m : ℕ → ℝ) (c : ℝ) (k x : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `h : Slow m c, hk : k ≤ x ⊢ G` | `h1 : m x ≤ m k + c * (↑x - ↑k) ⊢ G` |

**R3 · `simp only [fee] at h`** changes the **context**: it replaces the defined name inside `h` by its body. Without
`at h` it works on the goal. Placeholders: `(p g y : ℝ) (n : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `h : fee p g n ≤ y ⊢ G` | `h : p * max (↑n - g) 0 ≤ y ⊢ G` |

**R4 · `rw [Nat.cast_sub hk] at h`** changes the **context**. The lemma is `↑(n - k) = ↑n - ↑k` for `hk : k ≤ n`. It
needs `hk` because subtraction in `ℕ` stops at 0. Placeholders: `(n k : ℕ) (P : ℝ → Prop) (G : Prop)`.

| Before | After |
|---|---|
| `hk : k ≤ n, h : P ↑(n - k) ⊢ G` | `h : P (↑n - ↑k) ⊢ G` |

### Inequalities with `max` and with products

**R5 · `le_max_left x y`** and **`le_max_right x y`** are proofs of `x ≤ max x y` and `y ≤ max x y`. Use them as
arguments of R6, R7 and R13. Placeholders: `(x y : ℝ)`; every linear order qualifies.

| Before | After the two `have`s |
|---|---|
| `⊢ G` | `h1 : x ≤ max x y, h2 : y ≤ max x y ⊢ G` |

**R6 · `mul_le_mul_of_nonneg_left h ha`** changes the **context** (with `have h1 := …`): it multiplies the inequality
`h` by `a` **on the left**. `ha` must be `0 ≤ a`; from `ha : 0 < a` write `ha.le`. Placeholders: `(a x y : ℝ)`.

| Before | After |
|---|---|
| `h : x ≤ y, ha : 0 ≤ a ⊢ G` | `h1 : a * x ≤ a * y ⊢ G` |
| `h : x ≤ y, ha : 0 < a ⊢ G` | `h1 : a * x ≤ a * y ⊢ G` |

**R7 · `mul_le_mul_of_nonneg_right h hx`** changes the **context**: it multiplies `h` by `x` **on the right**. Use it to
replace a rate by a larger rate. Placeholders: `(a c x : ℝ)`.

| Before | After |
|---|---|
| `h : a ≤ c, hx : 0 ≤ x ⊢ G` | `h1 : a * x ≤ c * x ⊢ G` |

**R8 · `linarith`** **closes** an inequality that is a linear consequence of the hypotheses. It multiplies products out
first: `a * (x - y)` becomes `a * x - a * y`. After that, each of `a * x`, `a * y`, `m k` counts as one unknown number,
and so does the product `a * max x 0`. It does not know any fact about these unknowns that is not in the context.
Placeholders: `(a x y z : ℝ)`.

| Before | After |
|---|---|
| `h1 : a * (x - y) ≤ z, h2 : a * y ≤ 5 ⊢ a * x ≤ z + 5` | no goals |

### Worked combinations (on the library)

**W1: from the definition to real numbers.** The bill is at least `p` for every day beyond the free ones. R1, R3 and
R4 turn the hypothesis into real numbers. R5 → R6 then bounds the `max` from below, so no case split is needed:

| After R1 | After R3, R4 | After R5 → R6 |
|---|---|---|
| `hb : fee p g (x - k) ≤ bill x ⊢ ∃ k, p * (↑x - ↑k - g) ≤ bill x` | `hb : p * max (↑x - ↑k - g) 0 ≤ bill x ⊢ ∃ k, p * (↑x - ↑k - g) ≤ bill x` | `h1 : p * (↑x - ↑k - g) ≤ p * max (↑x - ↑k - g) 0 ⊢ ∃ k, p * (↑x - ↑k - g) ≤ bill x` |

`refine ⟨k, ?_⟩` gives the witness, and `linarith` chains the two inequalities.

**W2: a cheaper library never charges more.** The same `max` stands on both sides, and only the price differs. That is
R7, with `le_max_right` as the proof that the `max` is not negative:

| Before | After R3 | After R5 → R7 |
|---|---|---|
| `⊢ fee p g n ≤ fee q g n` | `⊢ p * max (↑n - g) 0 ≤ q * max (↑n - g) 0` | `h1 : p * max (↑n - g) 0 ≤ q * max (↑n - g) 0 ⊢ p * max (↑n - g) 0 ≤ q * max (↑n - g) 0` |

---

## Part 2 · `delay`

Statement: if in addition `0 < R` and the arrivals never decrease, then everything that has arrived by time `t` has
left by time `t + τ`, for every whole number `τ` of cycles with `T + b / R ≤ τ`.

### Removing a division

**R9 · `rw [mul_add, mul_div_cancel₀ c hp] at h`** changes the **context** in two steps. The lemmas are
`mul_add : a * (b + c) = a * b + a * c` and `mul_div_cancel₀ c hp : p * (c / p) = c`, for `hp : p ≠ 0`. From
`hp : 0 < p`, the proof of `p ≠ 0` is `hp.ne'`. Placeholders: `(p x c y : ℝ) (G : Prop)`.

| Before | After `rw [mul_add] at h` | After `rw [mul_div_cancel₀ c hp] at h` |
|---|---|---|
| `h : p * (x + c / p) ≤ y ⊢ G` | `h : p * x + p * (c / p) ≤ y ⊢ G` | `h : p * x + c ≤ y ⊢ G` |

| Before | After `have h1 := hp.ne'` |
|---|---|
| `hp : 0 < p ⊢ G` | `h1 : p ≠ 0 ⊢ G` |

### Two times, in either order

**R10 · `rw [Nat.cast_add] at h`** changes the **context**. The lemma is `↑(n + k) = ↑n + ↑k`; it needs no hypothesis.
Placeholders: `(n k : ℕ) (P : ℝ → Prop) (G : Prop)`.

| Before | After |
|---|---|
| `h : P ↑(n + k) ⊢ G` | `h : P (↑n + ↑k) ⊢ G` |

**R11 · `rcases le_total k n with h | h`** changes the **goal list**: the same goal twice, once for each order of `k`
and `n`. Placeholders: `(k n : ℕ) (G : Prop)`; every linear order qualifies.

| Before | After |
|---|---|
| `⊢ G` | `h : k ≤ n ⊢ G`, `h : n ≤ k ⊢ G` |

**R12 · `have h1 := hm h`** changes the **context**: a monotone function keeps `≤`. Placeholders:
`(m : ℕ → ℝ) (k n : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `hm : Monotone m, h : k ≤ n ⊢ G` | `h1 : m k ≤ m n ⊢ G` |

**R13 · `mul_nonneg ha hx`** changes the **context** (with `have h1 := …`): a product of two numbers `≥ 0` is `≥ 0`.
Placeholders: `(a x : ℝ) (G : Prop)`.

| Before | After |
|---|---|
| `ha : 0 ≤ a, hx : 0 ≤ x ⊢ G` | `h1 : 0 ≤ a * x ⊢ G` |

**R14 · `sub_nonneg.2 (Nat.cast_le.2 h)`** turns `h : k ≤ n` in `ℕ` into `0 ≤ ↑n - ↑k` in `ℝ`. The lemmas are
`sub_nonneg : 0 ≤ a - b ↔ b ≤ a` and `Nat.cast_le : ↑k ≤ ↑n ↔ k ≤ n`, and `.2` uses an `↔` from right to left. Write
the type out in the `have`: `have h1 : (0 : ℝ) ≤ n - k := …`. Placeholders: `(k n : ℕ)`.

| Before | After `apply sub_nonneg.2` | After `apply Nat.cast_le.2` |
|---|---|---|
| `h : k ≤ n ⊢ 0 ≤ ↑n - ↑k` | `⊢ ↑k ≤ ↑n` | `⊢ k ≤ n` |

### Worked combination

**W3: when does the fee reach a deposit `c`?** After `g` free days and `c / p` days at the price `p`. First remove the
division (R6 → R9), then bound the `max` from below (R5 → R6). `linarith` chains the two:

| Before | After R6 | After R9 |
|---|---|---|
| `hn : g + c / p ≤ ↑n ⊢ c ≤ fee p g n` | `h1 : p * (g + c / p) ≤ p * ↑n ⊢ c ≤ fee p g n` | `h1 : p * g + c ≤ p * ↑n ⊢ c ≤ fee p g n` |

| After R5 → R6 | After `simp only [fee]` |
|---|---|
| `h2 : p * (↑n - g) ≤ p * max (↑n - g) 0 ⊢ c ≤ fee p g n` | `⊢ c ≤ p * max (↑n - g) 0` |

---

## Traps

- A spec theorem ends in `:=`, and the hole is the `sorry` after `-- END SPEC`. Replace it by `by` and indented
  tactics. Without `by`, Lean says "Unknown identifier `obtain`" (or whichever tactic comes first).
- "linarith failed to find a contradiction" means that a fact is missing from the list below the message. Read the
  products in that list: `r * max …` and `R * max …` are two unrelated unknowns until you state `h2`.
- `rw [Nat.cast_sub hst] at hs` before `simp only [rl] at hs` fails with "Did not find an occurrence of the pattern
  `↑(t - s)`": the cast is inside the definition of `rl`.
- `rw [Nat.cast_sub] at hs` without `hst` leaves an extra goal `s ≤ t` for later. Give it `hst` at once.
- If `linarith` fails and `hs` contains `↑(t - s)` or `↑(t + τ)`, a cast has not been moved (R4, R10). For `linarith`,
  `↑(t + τ)` and `↑t + ↑τ` are different unknowns.
- `have hn : 0 ≤ t - s` without `(0 : ℝ)` speaks about subtraction in `ℕ`, where it is always true and useless. Using
  the proof of R14 for it gives "Type mismatch".
- `mul_div_cancel₀` wants `R ≠ 0`. `hR.ne` proves `0 ≠ R`, which gives "Application type mismatch"; write `hR.ne'`.
- R6 wants `0 ≤ R`. With `hR : 0 < R` in its place you get the same message; write `hR.le`.
- In `delay`, `hD t` says only what has left by time `t`. You need `hD (t + τ)`.
- `omega` does not work on real numbers.
- `nlinarith` multiplies hypotheses with each other. By itself it does not find the facts about `max`, but with
  `nlinarith [le_max_left ((t : ℝ) - s - T) 0, le_max_right ((t : ℝ) - s - T) 0]` it can replace steps 4 and 5 of `backlog`.
  Do the two products by hand once: they are the argument.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| name the witness of a promise | `obtain ⟨s, hst, hs⟩ := hD t` | R1 |
| apply a "for every" fact | `have ha := hA s t hst` | R2 |
| unfold a definition in `h` | `simp only [f] at h` | R3 |
| `↑(n - k)` → `↑n - ↑k` | `rw [Nat.cast_sub hk] at h` | R4 |
| `↑(n + k)` → `↑n + ↑k` | `rw [Nat.cast_add] at h` | R10 |
| `max` is at least each argument | `le_max_left x y`, `le_max_right x y` | R5 |
| `x ≤ y` to `a * x ≤ a * y` | `mul_le_mul_of_nonneg_left h ha` | R6 |
| `a ≤ c` to `a * x ≤ c * x` | `mul_le_mul_of_nonneg_right h hx` | R7 |
| `0 ≤ a * x` | `mul_nonneg ha hx` | R13 |
| `p * (x + c / p)` → `p * x + c` | `rw [mul_add, mul_div_cancel₀ c hp] at h` | R9 |
| `0 < p` to `0 ≤ p`, `p ≠ 0` | `hp.le`, `hp.ne'` | R6, R9 |
| split on the order of two times | `rcases le_total k n with h \| h` | R11 |
| a function that never decreases | `have h1 := hm h` | R12 |
| `k ≤ n` in `ℕ` to `0 ≤ ↑n - ↑k` in `ℝ` | `sub_nonneg.2 (Nat.cast_le.2 h)` | R14 |
| finish with linear arithmetic | `linarith` | R8 |
| see the state | infoview | |
