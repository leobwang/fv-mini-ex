# M311 · Periodic tasks with U ≤ 1 pass the processor-demand test: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** counting with `Finset` (unions, disjoint
pieces, intervals), moving inequalities between `ℕ` and `ℚ`, and periodic tasks:

- Task `i` releases a *job* every `T i` slots. The job needs `C i` slots of work before the next release, so
  job `p` has the *window* `[p * T i, (p + 1) * T i)`.
- The *demand* of `[a, b)` is the work of all jobs whose window lies inside it. No scheduler can move that work
  out of `[a, b)`, so more demand than slots means a missed deadline.
- The *processor-demand test* asks for demand ≤ `b - a` on every interval. When it holds, EDF ("earliest deadline
  first": always run the released, unfinished job with the nearest deadline) meets every deadline. That is a
  separate theorem, not proved here: it is the hard problem
  [H182](../../../hard/20_control_and_real_time/H182_edf_meets_deadlines_under_the_demand_condition/problem.lean),
  which calls the test `DemandOK`. This exercise shows that periodic tasks with `U ≤ 1` pass the test. To combine
  the two, list the jobs as pairs (task, job number) and group the sum over jobs by task.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `G (…)` is "the rest of your goal". The step changes only the part inside `G (…)`, wherever it sits in a
  larger goal. A bare `G : Prop` is a goal that the step leaves alone.
- Placeholders are written as Lean binders, such as `(S : Finset ℕ)`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `{p ∈ Finset.range N \| q p}` | the finite set of `p < N` with property `q`; you write it `(Finset.range N).filter (fun p => q p)` |
| `S.card` | the number of elements of the finite set `S` |
| `Finset.Ico x y` | the finite set of `z` with `x ≤ z` and `z < y` |
| `S.biUnion f` | the union of the sets `f x`, for `x ∈ S` |
| `(↑S).PairwiseDisjoint f` | for different `x`, `y` in `S`, the sets `f x` and `f y` share no element. `↑S` is `S` as a `Set` |
| `Function.onFun Disjoint f x y` | `Disjoint (f x) (f y)` |
| `∑ x ∈ S, f x` | the sum over the finite set `S`; `∑ i, f i` is the sum over all of `Fin n` |
| `↑(T i)` | the natural number `T i` cast into `ℚ` |
| `↑(b - a)` | subtract in `ℕ` first (never below 0), then cast. Not the same as `↑b - ↑a` (W6) |

---

## Part 1 · `windows_fit`

Statement: `jobsIn T N i a b * T i ≤ b - a`. The counted windows of one task, `T i` slots each, fit into `[a, b)`.
Count the slots of all these windows together: once as (number of windows) × `T i`, once as a subset of `[a, b)`.

### Naming the counted set

**R1 · `unfold f`** changes the **goal**: a function applied to its arguments becomes its body. Placeholders:
`(m : ℕ)`, and `evensBelow`, defined in the guide as the number of even `k < m`.

| Before | After |
|---|---|
| `⊢ G (evensBelow m)` | `⊢ G {k ∈ Finset.range m \| k % 2 = 0}.card` |

**R2 · `set S := e with hS`** changes the **context and the goal**: it adds the name `S` with `hS : S = e`, and writes
`S` for every `e` it finds. Use `rw [hS] at …` to go back. Placeholders: `(m : ℕ) (G : Finset ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ G ({k ∈ Finset.range m \| 3 ≤ k})` | `hS : S = {k ∈ Finset.range m \| 3 ≤ k} ⊢ G S` |

### Windows that share no slot

**R3 · `intro x hx y hy hxy`, then `rw [Function.onFun]`** change the **context and the goal**: pairwise disjoint
means that any two different indices give disjoint sets. Placeholders: `(S : Finset ℕ) (f : ℕ → Finset ℕ)`.

| Before | After `intro` | After `rw` |
|---|---|---|
| `⊢ (↑S).PairwiseDisjoint f` | `hxy : x ≠ y ⊢ Function.onFun Disjoint f x y` | `⊢ Disjoint (f x) (f y)` |

**R4 · `rw [Finset.disjoint_left]`, then `intro z hs ht`** change the **goal and the context**: to show that two sets
are disjoint, take an element of both and find a contradiction. Placeholders: `(s t : Finset ℕ)`.

| Before | After `rw` | After `intro` |
|---|---|---|
| `⊢ Disjoint s t` | `⊢ ∀ ⦃a : ℕ⦄, a ∈ s → a ∉ t` | `hs : z ∈ s, ht : z ∈ t ⊢ False` |

**R5 · `rw [Finset.mem_Ico] at hz`** changes the **context**: membership in an interval becomes two inequalities.
Use `hz.1` and `hz.2` for the parts. Placeholders: `(x y z : ℕ)`.

| Before | After |
|---|---|
| `hz : z ∈ Finset.Ico x y ⊢ G` | `hz : x ≤ z ∧ z < y ⊢ G` |

**R6 · `apply lt_of_mul_lt_mul_right (a := c)`** changes the **goal list**: it puts a common right factor back on both
sides. The lemma is `x * c < y * c → 0 ≤ c → x < y`. The goal `x < y` does not mention `c`, so name it: `a` is the
lemma's own name for the factor. Without `(a := c)` the goals contain an unknown `?a`. As a term,
`lt_of_mul_lt_mul_right h (Nat.zero_le _)` needs no `(a := c)`, because Lean reads the factor from `h`. To get `h`
from `hx : x * c ≤ z` and `hy : z < y * c`, write `hx.trans_lt hy`. Placeholders: `(x y c : ℕ)`.

| Before | After |
|---|---|
| `⊢ x < y` | `⊢ x * c < y * c`, `⊢ 0 ≤ c` |

**R7 · `omega`** **closes** goals that follow from linear facts in the context, over `ℕ` and `ℤ`. It uses `≠`, `<`, `≤`,
`∧` and truncated subtraction. A product of two variables such as `p * T i` is not linear.

| Before | After |
|---|---|
| `hxy : x ≠ y, h1 : x < y + 1, h2 : y < x + 1 ⊢ False` | closed |

### Counting the union

**R8 · `rw [Finset.card_biUnion hd]`** changes the **goal**: the size of a union of disjoint pieces becomes the sum of
their sizes. `hd` is the fact from R3. Placeholders: `(S : Finset ℕ) (f : ℕ → Finset ℕ)`,
`(hd : (↑S).PairwiseDisjoint f)`.

| Before | After |
|---|---|
| `⊢ G (S.biUnion f).card` | `⊢ G (∑ u ∈ S, (f u).card)` |

**R9 · `Nat.card_Ico`** changes the **goal**: the interval `[x, y)` has `y - x` elements. Under a `∑` use
`simp only [Nat.card_Ico]`; outside, `rw` works too. Placeholders: `(S : Finset ℕ) (l r : ℕ → ℕ)`.

| Before | After |
|---|---|
| `⊢ G (∑ x ∈ S, (Finset.Ico (l x) (r x)).card)` | `⊢ G (∑ x ∈ S, (r x - l x))` |

**R10 · `Nat.add_mul`, `Nat.one_mul`, `Nat.add_sub_cancel_left`** change the **goal**: the length of one window
simplifies. Under a `∑`, give all three to one `simp only`. Placeholders: `(x c : ℕ)`.

| Before | After `Nat.add_mul` | After `Nat.one_mul` | After `Nat.add_sub_cancel_left` |
|---|---|---|---|
| `⊢ G ((x + 1) * c - x * c)` | `⊢ G (x * c + 1 * c - x * c)` | `⊢ G (x * c + c - x * c)` | `⊢ G c` |

**R11 · `rw [Finset.sum_const]`, then `rw [smul_eq_mul]`** change the **goal**: adding the same number once per element
is a product. `•` is repeated addition; on numbers it is `*`. Placeholders: `(S : Finset ℕ) (c : ℕ)`.

| Before | After `Finset.sum_const` | After `smul_eq_mul` |
|---|---|---|
| `⊢ G (∑ _x ∈ S, c)` | `⊢ G (S.card • c)` | `⊢ G (S.card * c)` |

### Comparing with `[a, b)`

**R12 · `rw [Finset.biUnion_subset]`** changes the **goal**: a union lies in `t` when every piece does. Continue with
`intro x hx`. Placeholders: `(S t : Finset ℕ) (f : ℕ → Finset ℕ)`.

| Before | After |
|---|---|
| `⊢ S.biUnion f ⊆ t` | `⊢ ∀ x ∈ S, f x ⊆ t` |

**R13 · `rw [Finset.mem_filter] at hx`** changes the **context**: an element of a filtered set is in the original set and
has the property. If the set has a name from R2, write `rw [hS, Finset.mem_filter] at hx`. Placeholders:
`(m x : ℕ) (q : ℕ → Prop) [DecidablePred q]` (the bracket says Lean can decide `q`; comparisons in `ℕ` qualify).

| Before | After |
|---|---|
| `hx : x ∈ Finset.filter q (Finset.range m) ⊢ G` | `hx : x ∈ Finset.range m ∧ q x ⊢ G` |

**R14 · `apply Finset.Ico_subset_Ico`** changes the **goal list**: compare the left ends and the right ends. As a term:
`Finset.Ico_subset_Ico hl hr`. Placeholders: `(x y x' y' : ℕ)`.

| Before | After |
|---|---|
| `⊢ Finset.Ico x y ⊆ Finset.Ico x' y'` | `⊢ x' ≤ x`, `⊢ y ≤ y'` |

**R15 · `have h := Finset.card_le_card hst`** changes the **context**: a subset has at most as many elements.
Placeholders: `(s t : Finset ℕ) (hst : s ⊆ t)`.

| Before | After |
|---|---|
| `hst : s ⊆ t ⊢ G` | `h : s.card ≤ t.card ⊢ G` |

### Worked combinations (W1–W3)

A shop is open on day `d` during the hours `[24 * d + 9, 24 * d + 17)`.

**W1: opening hours of different days do not overlap.** After R3, R4, R5, `omega` finishes, because 24 is a numeral.
With a variable factor, use R6 first.

| Before `omega` | After |
|---|---|
| `hde : d ≠ e, hd : 24 * d + 9 ≤ z ∧ z < 24 * d + 17, he : 24 * e + 9 ≤ z ∧ z < 24 * e + 17 ⊢ False` | closed |

**W2: the hours of all days in `S`, counted.** R8, then R9, then arithmetic, then R11:

```lean-goal
⊢ (S.biUnion fun d => Finset.Ico (24 * d + 9) (24 * d + 17)).card = S.card * 8
⊢ ∑ u ∈ S, (Finset.Ico (24 * u + 9) (24 * u + 17)).card = S.card * 8
⊢ ∑ x ∈ S, (24 * x + 17 - (24 * x + 9)) = S.card * 8
⊢ ∑ x ∈ S, (17 - 9) = S.card * 8
```

**W3: all these hours lie in one interval.** R12, `intro d hd`, R13, then R14 leaves two inequalities, which `omega` closes.

| Before R14 | After |
|---|---|
| `hd : d < 7 ∧ 2 ≤ d ⊢ Finset.Ico (24 * d + 9) (24 * d + 17) ⊆ Finset.Ico 48 168` | `⊢ 48 ≤ 24 * d + 9`, `⊢ 24 * d + 17 ≤ 168` |

---

## Part 2 · `demand_fits`

Statement: if `0 < T i` for every `i` and `utilization C T ≤ 1`, then `∑ i, jobsIn T N i a b * C i ≤ b - a`. The total
demand of `[a, b)` is at most its number of slots. Bound each task's demand by its share of the interval, then
add the shares. Fractions need `ℚ`, so prove everything there and cast back at the end.

**R16 · `exact_mod_cast h`** **closes** a goal that equals `h` once casts are moved around, from `ℕ` to `ℚ` or back. It
goes through `+`, `*`, `∑`, `≤` and `<`. To state a fact in `ℚ`, put the type once: `(x * y : ℚ) ≤ z`.
Placeholders: `(x y z : ℕ)`, `(f : Fin n → ℕ)`.

| Before | After |
|---|---|
| `h : x * y ≤ z ⊢ ↑x * ↑y ≤ ↑z` | closed |
| `h : ∑ i, ↑(f i) ≤ ↑z ⊢ ∑ i, f i ≤ z` | closed |

**R17 · `rw [div_mul_eq_mul_div]`** changes the **goal**: the division moves to the outside. Placeholders: `(x y z : ℚ)`.

| Before | After |
|---|---|
| `⊢ G (x / y * z)` | `⊢ G (x * z / y)` |

**R18 · `rw [le_div_iff₀ hy]`** changes the **goal**. The lemma is `0 < y → (x ≤ z / y ↔ x * y ≤ z)`. The right side must
be a single division, so use R17 first if needed. Placeholders: `(x y z : ℚ) (hy : 0 < y)`.

| Before | After |
|---|---|
| `⊢ x ≤ z / y` | `⊢ x * y ≤ z` |

**R19 · `mul_le_mul_of_nonneg_left h hc`, `mul_le_mul_of_nonneg_right h hc`** multiply `h : x ≤ y` by `c` with
`hc : 0 ≤ c`, on the left or on the right. With `have` they change the **context**. For a cast,
`hc` is `Nat.cast_nonneg _`. If your goal has the factors in another order, pass the product to
`linarith [mul_le_mul_of_nonneg_left h hc]`: it reorders factors by itself, but it does not find the
multiplication. Placeholders: `(x y : ℚ) (k : ℕ)`.

| Before | After |
|---|---|
| `h : x ≤ y ⊢ G` | `h1 : ↑k * x ≤ ↑k * y, h2 : x * ↑k ≤ y * ↑k ⊢ G` |

**R20 · `calc`** **closes** a goal by a chain of steps `=`, `≤`, `<`, each with its own proof. `_` stands for the previous
right side. Placeholders: `(x y z : ℚ)`.

| Before | After |
|---|---|
| `h1 : x ≤ y, h2 : y = z ⊢ x ≤ z` | closed |

**R21 · `apply Finset.sum_le_sum`** changes the **goal**: compare two sums term by term. As a term:
`Finset.sum_le_sum (fun i _ => h i)`. Placeholders: `(f g : Fin n → ℚ)`.

| Before | After | After `intro i hi` |
|---|---|---|
| `⊢ ∑ i, f i ≤ ∑ i, g i` | `⊢ ∀ i ∈ Finset.univ, f i ≤ g i` | `⊢ f i ≤ g i` |

**R22 · `rw [Finset.sum_mul]`** changes the **goal**: a factor on the right moves into the sum. `rw [← Finset.sum_mul]`
takes it out. Placeholders: `(f : Fin n → ℚ) (c : ℚ)`.

| Before | After |
|---|---|
| `⊢ G ((∑ i, f i) * c)` | `⊢ G (∑ i, f i * c)` |

### Worked combinations (W4–W6)

**W4: a bound in `ℕ`, used in `ℚ`.** `k` boxes of `w` kilograms weigh at most `m`, and each box costs `c`. After R16
(twice) and R18, one multiplication by `c` is missing (R19).

| After R16 | After R18 |
|---|---|
| `h' : ↑k * ↑w ≤ ↑m ⊢ ↑c * ↑k ≤ ↑c * ↑m / ↑w` | `⊢ ↑c * ↑k * ↑w ≤ ↑c * ↑m` |

**W5: shares of a budget.** If `spent i ≤ share i * m` for every `i` and the shares add up to at most `1 / 2`, a `calc`
proves `∑ i, spent i ≤ 1 / 2 * m`: R21, then R22, then R19.

**W6: where the cast sits.** `((3 - 5 : ℕ) : ℚ)` is `0`, but `(3 : ℚ) - 5` is `-2`.

---

## Traps

- Write the interval's length in `ℚ` as `((b - a : ℕ) : ℚ)`, or `(b - a : ℕ)` where a rational is expected. With
  `(b : ℚ) - a` you state something else, false when `b < a`, and `exact_mod_cast` cannot get back to the goal (W6).
- `omega` fails on `p * T i ≤ s` and `s < (q + 1) * T i` alone: it does not cancel a variable factor. Do R6 first.
- `rw [Nat.card_Ico]` fails under `∑ x ∈ S, …` ("Did not find an occurrence of the pattern"). Use `simp only`.
- After `set J := … with hJ`, a hypothesis `hp : p ∈ J` hides the filter. `rw [hJ, Finset.mem_filter] at hp` opens it.
- In `(J : Set ℕ).PairwiseDisjoint …` the type matters: `PairwiseDisjoint` is stated for `Set`, and `J` is a
  `Finset`. Plain `J.PairwiseDisjoint` gives "Invalid field `PairwiseDisjoint`".
- Where `0 < T i` is needed: a task with period 0 has empty windows, all at time 0, and `C i / 0 = 0` in Lean. Then
  `U ≤ 1` says nothing about it. `windows_fit` is true even then.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| open a definition | `unfold f` | R1 |
| name a set | `set S := e with hS` | R2 |
| pieces are disjoint | `intro x _ y _ hxy; rw [Function.onFun, Finset.disjoint_left]; intro z hs ht` | R3, R4 |
| `z ∈ [x, y)` → inequalities | `rw [Finset.mem_Ico] at hz` | R5 |
| cancel a factor in `<` | `lt_of_mul_lt_mul_right h (Nat.zero_le _)` | R6 |
| linear facts in `ℕ` | `omega` | R7 |
| size of a disjoint union | `rw [Finset.card_biUnion hd]` | R8 |
| size of an interval | `simp only [Nat.card_Ico]` | R9 |
| `(x + 1) * c - x * c → c` | `simp only [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]` | R10 |
| sum of a constant | `rw [Finset.sum_const, smul_eq_mul]` | R11 |
| union ⊆ interval | `rw [Finset.biUnion_subset]`, then `Finset.Ico_subset_Ico hl hr` | R12, R14 |
| what `x ∈ filter` says | `rw [Finset.mem_filter] at hx` | R13 |
| subset → sizes | `have h := Finset.card_le_card hst` | R15 |
| `ℕ` ↔ `ℚ` | `exact_mod_cast h` | R16 |
| `x / y * z` below a `≤` | `rw [div_mul_eq_mul_div, le_div_iff₀ hy]` | R17, R18 |
| multiply an inequality | `linarith [mul_le_mul_of_nonneg_left h hc]` | R19 |
| chain of steps | `calc` | R20 |
| compare sums | `Finset.sum_le_sum (fun i _ => h i)` | R21 |
| factor out of a sum | `rw [Finset.sum_mul]` | R22 |
| see the state | infoview | |
