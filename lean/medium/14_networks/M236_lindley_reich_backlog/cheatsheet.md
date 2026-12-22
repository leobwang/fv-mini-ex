# M236 · Lindley's recursion and Reich's backlog formula: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `∀`, `∃`, `have`, `rw`, `intro`, induction on `ℕ`.
**New here:** the backlog of a queue as a recursive function, sums over a window of cycles (`Finset.Ico`), and
the maximum of a function over a finite set (`Finset.sup'`).

A queue starts empty. In cycle `t` the arrivals `a t` join it, and then up to `c` units of work are served. The
work left over is `max (backlog + a t - c) 0`: the server cannot serve work that is not there. This is Lindley's
recursion.

Reich's formula gives the same number without recursion. Take any start cycle `s ≤ t`. If the queue was busy from
`s` on, it served `c` in each of the cycles `s, …, t - 1`, and the window contributes
`∑ i ∈ Ico s t, (a i - c)` to the backlog. The formula says that the backlog is the largest of these sums. The
start that attains it is a cycle at whose beginning the queue was empty. An example with `c = 2`:

| Cycle `i` | 0 | 1 | 2 | 3 |
|---|---|---|---|---|
| arrivals `a i` | 5 | 0 | 0 | 4 |
| `a i - c` | 3 | -2 | -2 | 2 |
| backlog at the start of the cycle | 0 | 3 | 1 | 0 |

The backlog at the start of cycle 4 is `max (0 + 4 - 2) 0 = 2`. The window sums that end at 4 are 1, -2, 0, 2 and 0
for `s = 0, 1, 2, 3, 4`. Their maximum is 2, for `s = 3`, where the queue was empty.

The second theorem uses the formula. If every window brings at most a burst `b` plus `r` per cycle, as traffic
behind a token-bucket shaper does (a sender that may send at most `b + r * n` units in any `n` consecutive cycles),
and `r ≤ c`, then at most `b` units are carried over from one cycle to the next. This is the backlog at the start of a
cycle. During a cycle the queue can hold more, because the arrivals join before the service: in cycle 0 of the table
it holds 5 units, although the backlog there never exceeds 3.

The same mathematics is behind Kadane's algorithm (H018), where `cur` is the best sum of a segment that ends here,
and is also computed with `max 0 (… + x)`.

## How to read an entry

Each entry is one tactic, one lemma or one proof term. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℤ → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. The guide states the entries for the types of the exercise: numbers
  of cycles are in `ℕ`, amounts of work in `ℤ`.
- Some entries use the guide's toy: `x i` is the score of game `i`, and `best x n` is the best score of the games
  `0, …, n`, defined by `best x (n + 1) = max (best x n) (x (n + 1))`. In the exercise, `lindley a c` works like
  `best x`, and the sum over the window from `s` to `n` works like the score `x s`.
- "no goals" means the tactic closed the goal.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `lindley a c n` | the backlog at the start of cycle `n`, for arrivals `a` and service `c` |
| `Ico s n` | the set of the numbers `s, s + 1, …, n - 1`; empty if `n ≤ s` |
| `∑ i ∈ Ico s n, (a i - c)` | the sum over that window; the name `i` may be printed as `x` or `k` |
| `range (t + 1)` | the set of the numbers `0, 1, …, t` |
| `(range (t + 1)).sup' ⋯ fun s => f s` | the maximum of `f s` for `s` in that set; `⋯` hides the proof that the set is not empty |
| `∃ s ≤ n, Q s` | short for `∃ s, s ≤ n ∧ Q s` |
| `#(Ico s n)` | the number of elements of the set |
| `k • c` | `c` added `k` times, for `k : ℕ` |
| `↑t` | the natural number `t` cast into `ℤ` |
| `n✝` | an old variable that you can no longer name; ignore it |

---

## Part 1 · `reich`

Statement: the backlog at the start of cycle `t` equals the maximum, over all starts `s ≤ t`, of the sum of
`a i - c` over the window from `s` to `t`. "Equals the maximum" means two things: no window is larger (`above`),
and some window is equal (`attained`).

The third fact you need, that the backlog is never negative, is given: `lindley_nonneg a c n : 0 ≤ lindley a c n`.

### One step of the recursion

**R1 · `rw [best]`** changes the **goal**: it unfolds one step of a recursive function, and needs a visible `0` or
`n + 1` (Traps). In the exercise, write `rw [lindley]`. Placeholders: `(x : ℕ → ℤ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (best x (n + 1))` | `⊢ P (max (best x n) (x (n + 1)))` |

### No window beats the backlog

**R2 · `induction n, hsn using Nat.le_induction with | base => … | succ n hsn ih => …`** changes the **goal list**.
It is induction that starts at `s` instead of `0`: `hsn : s ≤ n` is used up, and in the step you get
`hsn : s ≤ n` back for the new `n`. Write the tactics for each case after its `=>`. (The guide writes `?_` there and
proves the cases afterwards, so that the infoview shows both goals at once.)
Placeholders: `(Q : ℕ → Prop) (s n : ℕ) (hsn : s ≤ n)`.

| Before | After |
|---|---|
| `hsn : s ≤ n ⊢ Q n` | `⊢ Q s`, `hsn : s ≤ n, ih : Q n ⊢ Q (n + 1)` |

**R3 · `rw [Finset.Ico_self, Finset.sum_empty]`** changes the **goal**: the window from `s` to `s` is empty, and an
empty sum is `0`. Placeholders: `(f : ℕ → ℤ) (s : ℕ)`.

| Before | After `Finset.Ico_self` | After `Finset.sum_empty` |
|---|---|---|
| `⊢ P (∑ i ∈ Ico s s, f i)` | `⊢ P (∑ i ∈ ∅, f i)` | `⊢ P 0` |

**R4 · `rw [Finset.sum_Ico_succ_top hsn]`** changes the **goal**: it splits off the last term. It needs
`hsn : s ≤ n`; without that, the window from `s` to `n + 1` could be empty and have no last term. Placeholders:
`(f : ℕ → ℤ) (s n : ℕ) (hsn : s ≤ n)`.

| Before | After |
|---|---|
| `hsn : s ≤ n ⊢ P (∑ i ∈ Ico s (n + 1), f i)` | `⊢ P (∑ k ∈ Ico s n, f k + f n)` |

**R5 · `apply le_max_of_le_left`** changes the **goal**: to be at most a maximum, it is enough to be at most its
left argument. `le_max_of_le_right` uses the right one. Placeholders: `(a b c : ℤ)`.

| Before | After |
|---|---|
| `⊢ a ≤ max b c` | `⊢ a ≤ b` |

**R6 · `linarith`** **closes** a linear `≤`, `<` or `=` that follows from the hypotheses. It treats a whole sum, or a
value such as `best x n`, as one unknown number. It multiplies out products first, so `p * (q - s)` and
`p * q - p * s` agree for it, but it never multiplies two hypotheses with each other. Placeholders:
`(f : ℕ → ℤ) (s n : ℕ) (y d p q u v : ℤ)`; in the second row `s` is in `ℤ` too.

| Before | After |
|---|---|
| `h : ∑ i ∈ Ico s n, f i ≤ y ⊢ ∑ i ∈ Ico s n, f i + (d - 1) ≤ y + d - 1` | no goals |
| `h1 : u ≤ v + p * (q - s), h2 : p * (q - s) ≤ 3 ⊢ u - 3 ≤ v` | no goals |

**R7 · `omega`** **closes** linear facts about `ℕ` and `ℤ`, casts such as `(n : ℤ)` included. Placeholders:
`(s n : ℕ)`.

| Before | After |
|---|---|
| `h : s < n + 1 ⊢ s ≤ n` | no goals |
| `h : s ≤ n ⊢ 0 ≤ ↑n - ↑s` | no goals |

`omega` also knows `max`, so in `above` it can do the work of R5 and R6 together.

### Some window equals the backlog

**R8 · `induction n with | zero => … | succ n ih => …`** changes the **goal list**: one goal for `0` and one for
`n + 1`, where `ih` is the claim for `n`. Placeholders: `(Q : ℕ → Prop) (n : ℕ)`.

| Before | After |
|---|---|
| `n : ℕ ⊢ Q n` | `⊢ Q 0`, `ih : Q n ⊢ Q (n + 1)` |

**R9 · `refine ⟨a, ?_, ?_⟩`** changes the **goal list**: you give the witness `a` of `∃ s ≤ n, Q s`, and prove
`a ≤ n` and `Q a`. A short proof can stand in place of a `?_`: `⟨a, by omega, ?_⟩`, or `⟨n, le_rfl, ?_⟩` if the
witness is `n` itself. Placeholders: `(Q : ℕ → Prop) (a n : ℕ)`.

| Before | After `refine ⟨a, ?_, ?_⟩` | After `refine ⟨n, le_rfl, ?_⟩` |
|---|---|---|
| `⊢ ∃ s ≤ n, Q s` | `⊢ a ≤ n`, `⊢ Q a` | `⊢ Q n` |

**R10 · `obtain ⟨s, hs, h⟩ := h0`** changes the **context**: it names the `s` that a hypothesis `∃ s ≤ n, Q s`
promises, and its two properties. After the `:=` you can also write a fact applied to a value, such as
`attained t`. Placeholders: `(Q : ℕ → Prop) (n : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `h0 : ∃ s ≤ n, Q s ⊢ G` | `s : ℕ, hs : s ≤ n, h : Q s ⊢ G` |

**R11 · `rcases le_total a b with h | h`** changes the **goal list**: the same goal twice, once with `h : a ≤ b` and
once with `h : b ≤ a`. Placeholders: `(a b : ℤ) (G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : a ≤ b ⊢ G`, `h : b ≤ a ⊢ G` |

**R12 · `rw [max_eq_left h]`** and **`rw [max_eq_right h]`** change the **goal**: a maximum becomes its larger
argument. `max_eq_left` needs `b ≤ a`, and `max_eq_right` needs `a ≤ b`. Placeholders: `(a b : ℤ)`.

| Before | After |
|---|---|
| `hba : b ≤ a ⊢ P (max a b)` | `⊢ P a` |
| `hab : a ≤ b ⊢ P (max a b)` | `⊢ P b` |

### The maximum over a finite set

**R13 · `apply le_antisymm`** changes the **goal list**: an equation becomes two inequalities. Placeholders:
`(a b : ℤ)`.

| Before | After |
|---|---|
| `⊢ a = b` | `⊢ a ≤ b`, `⊢ b ≤ a` |

**R14 · `rw [Finset.mem_range]`** changes the **goal**, and `rw [Finset.mem_range] at hs` changes the **context**:
membership in `range n` becomes `s < n`. Placeholders: `(s n : ℕ) (G : Prop)`.

| Before | After |
|---|---|
| `⊢ s ∈ range n` | `⊢ s < n` |
| `hs : s ∈ range n ⊢ G` | `hs : s < n ⊢ G` |

**R15 · `exact Finset.le_sup' f hk`** **closes** "one value is at most the maximum". `hk : k ∈ S` says which value.
In place of `f`, write the `fun` that stands in the goal (Traps). Placeholders:
`(S : Finset ℕ) (hS : S.Nonempty) (f : ℕ → ℤ) (k : ℕ)`.

| Before | After |
|---|---|
| `hk : k ∈ S ⊢ f k ≤ S.sup' hS f` | no goals |
| `hk : k ∈ S ⊢ f k + 1 ≤ S.sup' hS fun s => f s + 1` | no goals, with `exact Finset.le_sup' (fun s => f s + 1) hk` |

**R16 · `apply Finset.sup'_le`** changes the **goal**: a maximum is at most `y` when every value is. Then introduce
the element. Placeholders: `(S : Finset ℕ) (hS : S.Nonempty) (f : ℕ → ℤ) (y : ℤ)`.

| Before | After `apply Finset.sup'_le` | After `intro s hs` |
|---|---|---|
| `⊢ S.sup' hS f ≤ y` | `⊢ ∀ b ∈ S, f b ≤ y` | `hs : s ∈ S ⊢ f s ≤ y` |

### Worked combinations (on the scores)

**W1: no game beats the best score**, `x s ≤ best x n` for `s ≤ n`. Induction from `s` upwards (R2). The first case
is the guide's given fact `le_best_self`; in the exercise, `lindley_nonneg` has that role. The step unfolds the
recursion (R1) and takes the left argument of `max` (R5):

| Step, before R1 | After R1 | After R5 |
|---|---|---|
| `ih : x s ≤ best x n ⊢ x s ≤ best x (n + 1)` | `⊢ x s ≤ max (best x n) (x (n + 1))` | `⊢ x s ≤ best x n` |

**W2: some game has the best score.** Induction on `n` (R8). In the step, `ih` gives the best game so far (R10).
Compare its score with the new one (R11): keep the old game, or take game `n + 1` (R9), and evaluate the `max`
(R1, R12).

| Step, before R10 | After R10 |
|---|---|
| `ih : ∃ s ≤ n, best x n = x s ⊢ ∃ s ≤ n + 1, best x (n + 1) = x s` | `hs : s ≤ n, h : best x n = x s ⊢ ∃ s ≤ n + 1, best x (n + 1) = x s` |

**W3: an upper bound that is attained is the maximum.** `y` is an upper bound of the values `x s + 1` (`h1`), and
one of them equals `y` (`h2`). R13 gives two goals:

```lean-goal
⊢ y ≤ (range (n + 1)).sup' ⋯ fun s => x s + 1
⊢ ((range (n + 1)).sup' ⋯ fun s => x s + 1) ≤ y
```

For the first, take the `s` from `h2` (R10), rewrite `y` with it, prove `s ∈ range (n + 1)` (R14, R7), and use R15.
For the second, use R16 and R14:

| After R13, second goal | After R16 | After `intro s hs` and R14 |
|---|---|---|
| `⊢ ((range (n + 1)).sup' ⋯ fun s => x s + 1) ≤ y` | `⊢ ∀ b ∈ range (n + 1), x b + 1 ≤ y` | `hs : s < n + 1 ⊢ x s + 1 ≤ y` |

---

## Part 2 · `backlog_le`

Statement: if in every window from `s` to `t` at most `b + r * (t - s)` arrives, and `r ≤ c`, then the backlog is
never more than `b`. The hypothesis `0 ≤ b` is not needed: the empty window (`s = t`) already implies it.

By `reich`, it is enough to bound every window (R16, R14). A window of `t - s` cycles brings at most
`b + r * (t - s)` and is charged `c * (t - s)` for service. The difference is at most `b`, because `r ≤ c`.

**R17 · `rw [Finset.sum_sub_distrib]`** changes the **goal**: the sum of differences becomes a difference of sums.
Placeholders: `(S : Finset ℕ) (f g : ℕ → ℤ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i ∈ S, (f i - g i))` | `⊢ P (∑ x ∈ S, f x - ∑ x ∈ S, g x)` |

**R18 · `rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]`** changes the **goal**: the sum of a constant becomes the
number of terms times the constant. Placeholders: `(s n : ℕ) (d : ℤ)`.

| Before | After `Finset.sum_const` | After `Nat.card_Ico` | After `nsmul_eq_mul` |
|---|---|---|---|
| `⊢ P (∑ _i ∈ Ico s n, d)` | `⊢ P (#(Ico s n) • d)` | `⊢ P ((n - s) • d)` | `⊢ P (↑(n - s) * d)` |

**R19 · `rw [Nat.cast_sub hsn]`** changes the **goal**: the cast moves inside the subtraction. It needs
`hsn : s ≤ n`, because subtraction in `ℕ` stops at 0. Placeholders: `(s n : ℕ) (hsn : s ≤ n)`.

| Before | After |
|---|---|
| `hsn : s ≤ n ⊢ P ↑(n - s)` | `⊢ P (↑n - ↑s)` |

**R20 · `have h := mul_le_mul_of_nonneg_right hpq hl`** changes the **context**: it multiplies `hpq : p ≤ q` by a
number `l` with `hl : 0 ≤ l`. Here `l` is the length of the window; state `0 ≤ (t : ℤ) - s` first and prove it with
R7. Placeholders: `(p q l : ℤ) (G : Prop)`.

| Before | After |
|---|---|
| `hpq : p ≤ q, hl : 0 ≤ l ⊢ G` | `h : p * l ≤ q * l ⊢ G` |

### Worked combination

**W4: a constant in every term.** The terms `f i` add up to at most `7 * (↑n - ↑s) + 2`, and each term is lowered by
7. R17, R18 and R19 bring the goal to the numbers that `h` talks about, and R6 closes it:

```lean-goal
⊢ ∑ i ∈ Ico s n, (f i - 7) ≤ 2
⊢ ∑ x ∈ Ico s n, f x - ∑ x ∈ Ico s n, 7 ≤ 2
⊢ ∑ x ∈ Ico s n, f x - ↑(n - s) * 7 ≤ 2
⊢ ∑ x ∈ Ico s n, f x - (↑n - ↑s) * 7 ≤ 2
```

Here both constants are 7. In the exercise they are `r` and `c`, so R20 is needed before `linarith`.

---

## Traps

- A spec theorem ends in `:=`, and the hole is the `sorry` after `-- END SPEC`. Replace it with `by` and
  indented tactics.
- `rw [lindley]` on `lindley a c n` with a variable `n` fails with "Failed to rewrite using equation theorems for
  `lindley`". The recursion has equations for `0` and `n + 1` only. In the step of an induction (R2, R8) the
  argument is `n + 1`, and `rw` works.
- `exact Finset.le_sup' _ hmem` fails with "typeclass instance problem is stuck", and `apply Finset.le_sup'` with
  "could not unify the conclusion". Lean does not guess the function from its value at `s`. Write the function
  out: `Finset.le_sup' (fun s => …) hmem`.
- Plain `induction n` with `hsn : s ≤ n` in the context gives `ih : s ≤ n → …` and `hsn : s ≤ n + 1`. Then
  `Finset.sum_Ico_succ_top hsn` does not fit ("Did not find an occurrence of the pattern"). Use R2.
- `rw [Finset.sum_Ico_succ_top]` without its argument leaves an extra goal `s ≤ n` for later. So does
  `rw [Nat.cast_sub]`.
- `linarith` does not look inside `max`: on `… ≤ max (lindley a c n + a n - c) 0` it fails with "linarith failed to
  find a contradiction". Choose an argument first (R5, R12).
- `max_eq_left` and `max_eq_right` need the inequality in their own direction. With the wrong one, `rw` fails with
  "Did not find an occurrence of the pattern `max 0 (…)`": it looks for the arguments in the other order.
- At the end of `backlog_le`, `linarith` fails without `hrate`: it does not multiply `hrc` by the length of the
  window. (`nlinarith` does try such products, and works there with `hlen` alone.) `omega` fails even with `hrate`,
  because to it `r * l`, `c * l` and `l * c` are three different unknowns.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| state a fact to use later | `have above : ∀ s n, … := by` | TACTIC_STATES |
| the backlog is not negative | `exact lindley_nonneg a c s` | given |
| unfold one step of a recursion | `rw [f]` | R1 |
| induct from `s` upwards | `induction n, hsn using Nat.le_induction with`, then `\| base => …` and `\| succ n hsn ih => …` | R2 |
| a sum over an empty window | `rw [Finset.Ico_self, Finset.sum_empty]` | R3 |
| split off the last term | `rw [Finset.sum_Ico_succ_top hsn]` | R4 |
| `… ≤ max b c` through `b` | `apply le_max_of_le_left` | R5 |
| linear arithmetic with sums as unknowns | `linarith` | R6 |
| cycle numbers and their casts | `omega` | R7 |
| induct from 0 | `induction n with`, then `\| zero => …` and `\| succ n ih => …` | R8 |
| give the `s` for `∃ s ≤ n, …` | `refine ⟨s, by omega, ?_⟩` | R9 |
| use an `∃ s ≤ n, …` | `obtain ⟨s, hs, h⟩ := ih` | R10 |
| which number is larger? | `rcases le_total a b with h \| h` | R11 |
| evaluate a `max` | `rw [max_eq_left h]`, `rw [max_eq_right h]` | R12 |
| `=` from two `≤` | `apply le_antisymm` | R13 |
| `s ∈ range n` to `s < n` | `rw [Finset.mem_range]`, `rw [Finset.mem_range] at hs` | R14 |
| one value `≤` the maximum | `exact Finset.le_sup' (fun s => …) hmem` | R15 |
| the maximum `≤ y` | `apply Finset.sup'_le`, then `intro s hs` | R16 |
| split a sum of differences | `rw [Finset.sum_sub_distrib]` | R17 |
| the sum of a constant | `rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]` | R18 |
| `↑(n - s)` to `↑n - ↑s` | `rw [Nat.cast_sub hsn]` | R19 |
| multiply `p ≤ q` by `l ≥ 0` | `have h := mul_le_mul_of_nonneg_right hpq hl` | R20 |
| see the state | infoview | |
