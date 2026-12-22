# H184 · The Liu-Layland bound for two tasks under rate-monotonic: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). E164 (utilization) and E165 (counting slots) are a good warm-up.
**New here:** counting slots with quotient and remainder, inequalities with fractions, `min` and `√2`, and moving facts
from `ℕ` to `ℝ`. The scheduling words:

- Task 1 releases a *job* every `T1` slots, and the job needs `C1` slots. Task 2 has `T2` and `C2`. Each job is due when
  its task releases the next one.
- *Rate-monotonic* priority: the task with the shorter period always goes first. Here that is task 1, so it takes the
  first `C1` slots after each of its releases, and task 2 runs in the other slots.
- Model assumptions: one processor, whole slots, free switching, first release of both tasks at slot 0, `0 < T1`,
  `T1 ≤ T2` and `C1 ≤ T1`.
- **The first job is the worst case.** Task 2 waits longest when both tasks release a job at the same moment (the
  *critical instant* theorem of Liu and Layland). The problem uses this as a modeling assumption and does not prove it:
  the theorem speaks about the first job of task 2 only.
- The bound is *sufficient*. A pair of tasks with a larger utilization may still meet its deadlines.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `G (…)` is "the rest of your goal". The step changes only the part inside `G (…)`, wherever it sits in a
  larger goal. A bare `G : Prop` is a goal that the step leaves alone.
- Placeholders are written as Lean binders, such as `(u v : ℝ)`. `[DecidablePred q]` says Lean can decide `q`;
  comparisons of natural numbers qualify.
- An entry that shows `rw […]` on the goal also works on a hypothesis: `rw […] at h`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Finset.range n` | the finite set of numbers `0, …, n - 1` |
| `{s ∈ Finset.range n \| q s}` | the numbers below `n` with property `q`; you write it `(Finset.range n).filter (fun s => q s)` |
| `insert a s` | the set `s` with the element `a` added |
| `S.card` | the number of elements of the finite set `S` |
| `if b then x else y` | `x` when `b` holds, `y` when it does not |
| `t / T1`, `t % T1` with `t T1 : ℕ` | quotient rounded down, and remainder |
| `↑n` | the natural number `n` as a real number |
| `↑(T2 / T1)` | the rounded quotient, as a real number |
| `↑T2 / ↑T1` | the exact quotient of two real numbers; in general not `↑(T2 / T1)` |
| `√2` | `Real.sqrt 2` |
| `min u v` | the smaller of `u` and `v` |

---

## Part 1 · `owned_slots` (milestone 1)

Statement: task 1 owns `t / T1 * C1 + min C1 (t % T1)` of the slots below `t`. Add one slot at a time. The formula
changes in two different ways, depending on whether slot `t` is the last one of a period.

**R1 · `induction n with | zero => … | succ n ih => …`** changes the **goal list**: one goal for `0`, one for `n + 1`
with the hypothesis `ih` for `n`. Placeholders: `(G : ℕ → Prop) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ G n` | `⊢ G 0`, `ih : G n ⊢ G (n + 1)` |

**R2 · `rw [Finset.range_add_one]`** changes the **goal**: the last number is taken out of the range. Placeholders:
`(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ G (Finset.range (n + 1))` | `⊢ G (insert n (Finset.range n))` |

**R3 · `rw [Finset.filter_insert]`** changes the **goal**: the inserted element stays only if it passes the filter, so
an `if` appears. Placeholders: `(s : Finset ℕ) (a : ℕ) (q : ℕ → Prop) [DecidablePred q]`.

| Before | After |
|---|---|
| `⊢ G (Finset.filter q (insert a s))` | `⊢ G (if q a then insert a (Finset.filter q s) else Finset.filter q s)` |

**R4 · `split_ifs with h`** changes the **goal list and the context**: one goal per case. Several `if`s with the same
condition are split together. Placeholders: `(b : Prop) [Decidable b] (x y : ℕ)`.

| Before | After |
|---|---|
| `⊢ G (if b then x else y)` | `h : b ⊢ G x`, `h : ¬b ⊢ G y` |

**R5 · `rw [Finset.card_insert_of_notMem ha]`** changes the **goal**: a new element makes the set larger by one. The
lemma needs `ha : a ∉ s`. When `s` is a filtered `Finset.range a`, write `(by simp)` for it. Placeholders:
`(s : Finset ℕ) (a : ℕ)`.

| Before | After |
|---|---|
| `⊢ G (insert a s).card` | `⊢ G (s.card + 1)` |

**R6 · `have h1 := Nat.mod_lt n hd`, `have h2 := Nat.div_add_mod n d`** change the **context**: the two facts that
describe `/` and `%`. `Nat.div_add_mod' n d` is the second one with the product the other way round. Placeholders:
`(n d : ℕ) (hd : 0 < d)`.

| Before | After |
|---|---|
| `hd : 0 < d ⊢ G` | `h1 : n % d < d, h2 : d * (n / d) + n % d = n, h3 : n / d * d + n % d = n ⊢ G` |

**R7 · `by_cases h : b`** changes the **goal list and the context**: the same goal twice, once with `b` and once with
`¬b`. Placeholders: `(b : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : b ⊢ G`, `h : ¬b ⊢ G` |

**R8 · `rw [Nat.div_mod_unique hd]`** changes the **goal**: to show that the quotient is `u` and the remainder is `v`,
show that they add up to `n` and that `v` is below `d`. As a term: `(Nat.div_mod_unique hd).2 ⟨proof₁, proof₂⟩`.
To get both equations into the context, write `obtain ⟨hq, hr⟩ : … / … = … ∧ … % … = … := …`. Placeholders:
`(n d u v : ℕ) (hd : 0 < d)`.

| Before | After |
|---|---|
| `⊢ n / d = u ∧ n % d = v` | `⊢ v + d * u = n ∧ v < d` |

**R9 · `omega`** **closes** goals about `ℕ` made of `+`, `-`, `<`, `≤`, `=`, `min` and numbers. It also understands `/`
and `%` by a fixed number, such as `n / 3` and `n % 3`. A product of two variables, or a quotient or remainder by a
variable, is one unknown to it. It uses all hypotheses of this kind. Placeholders: `(a b u v : ℕ)`; in the second row
`(n : ℕ)`.

| Before | After |
|---|---|
| `h : a < b ⊢ u * v + min b a + 1 = u * v + min b (a + 1)` | closed |
| `h : n % 3 = 0 ⊢ n / 3 * 3 = n` | closed |

**W1: how many numbers below `n` are divisible by 3?** `threesBelow n = (n + 2) / 3`, by R1. In the step, R2 and R3 give
an `if` inside `.card`, R4 splits it, and R5 counts the new element:

```lean-goal
⊢ (if n % 3 = 0 then insert n ({a ∈ Finset.range n | a % 3 = 0}) else {a ∈ Finset.range n | a % 3 = 0}).card = (n + 1 + 2) / 3
⊢ (insert n ({a ∈ Finset.range n | a % 3 = 0})).card = (n + 1 + 2) / 3
⊢ {a ∈ Finset.range n | a % 3 = 0}.card + 1 = (n + 1 + 2) / 3
⊢ (n + 2) / 3 + 1 = (n + 1 + 2) / 3
```

**W2: quotient and remainder of `n + d`.** First R6 for `n`, then R8. The product must be opened before R9 can use it:

| After R8 | First part, after `rw [Nat.mul_add]` |
|---|---|
| `⊢ n % d + d * (n / d + 1) = n + d ∧ n % d < d` | `⊢ n % d + (d * (n / d) + d * 1) = n + d` |

---

## Part 2 · `free_slots` (milestone 2)

Statement: the slots of task 1 below `T2`, plus the free slots, are all `T2` slots. The free slots are those that *fail*
the test that milestone 1 counts.

**R10 · `rw [Finset.card_filter_add_card_filter_not]`, then `rw [Finset.card_range]`** change the **goal**: the elements
that pass a test and those that fail it are all elements, and `range n` has `n` of them. Placeholders:
`(n : ℕ) (q : ℕ → Prop) [DecidablePred q]`.

| Before | After the first `rw` | After the second |
|---|---|---|
| `⊢ G ((Finset.filter q (Finset.range n)).card + {a ∈ Finset.range n \| ¬q a}.card)` | `⊢ G (Finset.range n).card` | `⊢ G n` |

---

## Part 3 · `sqrt_bound` (milestone 3)

Statement: `2 * (√2 - 1) ≤ 1 - x * (1 - x) / (1 + x)` for `0 ≤ x`. The right side is the utilization of a completely full
processor in the worst case for a left-over part `x` of a period. Its smallest value over all `x` is the famous bound.

**R11 · `have hs : √a ^ 2 = a := Real.sq_sqrt ha`** changes the **context**. The lemma asks for `ha : 0 ≤ a`; for a
number write `(by norm_num)`. `linarith` and `nlinarith` know nothing else about `√a`. Placeholders: `(a : ℝ)`.

| Before | After |
|---|---|
| `ha : 0 ≤ a ⊢ G` | `hs : √a ^ 2 = a ⊢ G` |

**R12 · `linarith`** **closes** an inequality or an equation that follows from the hypotheses by adding them up with
number factors. With the goal `False` it looks for a contradiction among them. `linarith [e]` also uses the fact `e`.
Placeholders: `(u v w : ℝ)`.

| Before | After |
|---|---|
| `h1 : u ≤ v, h2 : v < w ⊢ 2 * u < 2 * w` | closed |
| `h1 : u ≤ v, h2 : v ≤ w, h3 : w < u ⊢ False` | closed |

**R13 · `rw [le_sub_comm]`** changes the **goal**: the left side and the subtracted part trade places. Placeholders:
`(u v w : ℝ)`.

| Before | After |
|---|---|
| `⊢ u ≤ v - w` | `⊢ w ≤ v - u` |

**R14 · `rw [div_le_iff₀ hw]`** changes the **goal**: multiply by the denominator. Placeholders:
`(u v w : ℝ) (hw : 0 < w)`.

| Before | After |
|---|---|
| `⊢ u / w ≤ v` | `⊢ u ≤ v * w` |

**R15 · `nlinarith [e₁, e₂]`** **closes** an inequality with products or squares. It multiplies facts together and then
works like `linarith`, but you should give it the fact that matters. Subtract the sides on paper and write the
difference as a square or as a product of two parts that are not negative. Then use:

- `sq_nonneg a : 0 ≤ a ^ 2`
- `mul_nonneg ha hb : 0 ≤ a * b` for `ha : 0 ≤ a` and `hb : 0 ≤ b`
- `sub_nonneg.2 h : 0 ≤ v - u` for `h : u ≤ v`

| Before | Closed by |
|---|---|
| `⊢ 2 * u * v ≤ u ^ 2 + v ^ 2` | `nlinarith [sq_nonneg (u - v)]` |
| `h : u ≤ v, hw : 0 ≤ w ⊢ w * u ≤ w * v` | `nlinarith [mul_nonneg hw (sub_nonneg.2 h)]` |

**W3: a bound with `√3`.** `(2 * √3 * y - 3) / y ≤ y` for `0 < y`. R11, then R14. On paper: right side minus left side is
`y ^ 2 - 2 * √3 * y + 3`, and because `3 = √3 ^ 2` this is `(y - √3) ^ 2`. So R15 with `sq_nonneg (y - √3)` closes it:

```lean-goal
⊢ (2 * √3 * y - 3) / y ≤ y
⊢ 2 * √3 * y - 3 ≤ y * y
```

---

## Part 4 · `share_bound` (milestone 4)

Statement: suppose the deadline of task 2 is `k + x` periods of task 1 away, with `1 ≤ k` whole periods. If task 2 used
every free slot, the utilization would be at least `1 - x * (1 - x) / (1 + x)`. The loss comes only from the last,
incomplete period: there task 1 takes `min c x`,
which is at least its share `c * x` when `0 ≤ c ≤ 1`. The milestone itself holds for every `c`.

**R16 · `rcases le_total u v with h | h`** changes the **goal list and the context**: two real numbers can always be
compared, in one direction or the other. Placeholders: `(u v : ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : u ≤ v ⊢ G`, `h : v ≤ u ⊢ G` |

**R17 · `rw [min_eq_left h]`, `rw [min_eq_right h]`** change the **goal**: a `min` becomes the smaller number.
Placeholders: `(u v : ℝ)`.

| Before | Rule | After |
|---|---|---|
| `huv : u ≤ v ⊢ G (min u v)` | `min_eq_left huv` | `⊢ G u` |
| `hvu : v ≤ u ⊢ G (min u v)` | `min_eq_right hvu` | `⊢ G v` |

**R18 · `field_simp`, then `ring`** change the **goal**: an equation of fractions becomes one without fractions, and
`ring` closes it. `field_simp` needs denominators that are not 0; a hypothesis `0 < w` is enough, and for a sum
such as `k + x` so are `1 ≤ k` and `0 ≤ x`. If `field_simp` closes
the goal by itself, leave `ring` out. Placeholders: `(u v w : ℝ) (hw : 0 < w)`.

| Before | After `field_simp` | After `ring` |
|---|---|---|
| `⊢ u + (v - w * u) / w = v / w` | `⊢ u * w + (v - u * w) = v` | closed |

**R19 · `apply div_le_div₀`** changes the **goal list**: a fraction grows when its top grows and its bottom shrinks. As a
term: `div_le_div₀ hc hac hd hdb`, in the order of the goals below. The top of the *larger* fraction must not be
negative. Placeholders: `(a b c d : ℝ)`.

| Before | After |
|---|---|
| `⊢ a / b ≤ c / d` | `⊢ 0 ≤ c`, `⊢ a ≤ c`, `⊢ 0 < d`, `⊢ d ≤ b` |

**W4: `u * v ≤ min u v` for two numbers in `[0, 1]`.** R16 gives two cases, R17 removes the `min`, and in each case the
difference is a product of two parts that are not negative (R15):

| Case | After R17 | On paper |
|---|---|---|
| `h : u ≤ v` | `⊢ u * v ≤ u` | `u - u * v = u * (1 - v)` |
| `h : v ≤ u` | `⊢ u * v ≤ v` | `v - u * v = v * (1 - u)` |

---

## Part 5 · `full_load` (milestone 5)

Statement: milestones 3 and 4 together, measured in slots and no longer in periods. `p` is the period of task 1, `c` its
work, `k * p + r` the deadline of task 2.

**R20 · `div_nonneg hu hw.le`, `(div_le_one hw).2 huw`** change the **context** (with `have`): if `u` is a part of `w`,
then `u / w` lies between 0 and 1. `hw.le` turns `0 < w` into `0 ≤ w`. Placeholders: `(u w : ℝ) (hw : 0 < w)`.

| Before | After |
|---|---|
| `hu : 0 ≤ u, huw : u ≤ w ⊢ G` | `h1 : 0 ≤ u / w, h2 : u / w ≤ 1 ⊢ G` |

**R21 · `have h := f (v := e) hu`** changes the **context**: it uses a theorem `f` and chooses its implicit argument `v`
by name. You need this when no argument in `( )` tells Lean what `v` is. Placeholders:
`(f : ∀ {u v : ℝ}, 0 ≤ u → q u v) (a b : ℝ) (ha : 0 ≤ a)`.

| Before | After `have h := f (v := b / 2) ha` |
|---|---|
| `ha : 0 ≤ a ⊢ G` | `h : q a (b / 2) ⊢ G` |

**R22 · `rw [min_div_div_right hw.le]`** changes the **goal**: a common denominator leaves the `min`. Do this before
`field_simp`. Placeholders: `(u v w : ℝ) (hw : 0 < w)`.

| Before | After |
|---|---|
| `⊢ G (min (u / w) (v / w))` | `⊢ G (min u v / w)` |

---

## Part 6 · `first_job_meets_deadline`

Statement: if `C1 / T1 + C2 / T2 ≤ 2 * (√2 - 1)`, then `C2 ≤ rmFree C1 T1 T2`. If `C2` were larger than the number of free
slots, the utilization would be larger than that of a full processor, and milestone 5 says how large that is.

**R23 · `by_contra h`, then `rw [not_le] at h`** change the **goal and the context**: assume the opposite of the goal and
look for a contradiction. Placeholders: `(a b : ℕ)`.

| Before | After `by_contra h` | After `rw [not_le] at h` |
|---|---|---|
| `⊢ a ≤ b` | `h : ¬a ≤ b ⊢ False` | `h : b < a ⊢ False` |

**R24 · `have h : (fact in ℝ) := by exact_mod_cast hn`** changes the **context**: a fact about natural numbers becomes
one about real numbers. The casts `↑` move over `+`, `*` and `min`, but **not** over `/` and `%`. So write
`((n / d : ℕ) : ℝ)` and `((n % d : ℕ) : ℝ)`. `by exact_mod_cast hn` also works as an argument of a theorem.
Two facts to use as `hn`: `Nat.zero_le n : 0 ≤ n`, and `Nat.div_pos hdn hd : 0 < n / d` for `hdn : d ≤ n` and `hd : 0 < d`
(in `ℕ`, `0 < q` and `1 ≤ q` say the same, and `exact_mod_cast` accepts one for the other).
Placeholders: `(n d m a : ℕ)`.

| Before | After |
|---|---|
| `hn : n / d * a + min a m = n ⊢ G` | `h : ↑(n / d) * ↑a + min ↑a ↑m = ↑n ⊢ G` |

**R25 · `rw [div_lt_div_iff_of_pos_right hw]`** changes the **goal**: a common positive denominator goes away. As a term,
in the other direction: `(div_lt_div_iff_of_pos_right hw).2 h`. Placeholders: `(u v w : ℝ) (hw : 0 < w)`.

| Before | After |
|---|---|
| `⊢ u / w < v / w` | `⊢ u < v` |

**W5: sharing a bill.** `m` people share a bill of `b` coins, and the share is at most `lim / m`, in `ℝ`. Then
`b ≤ lim` in `ℕ`. R23, then R24 and R25 to divide the opposite by `m`, then R12:

| After R23 | After R24 and R25 |
|---|---|
| `hbig : lim < b ⊢ False` | `hlt : ↑lim / ↑m < ↑b / ↑m ⊢ False` |

---

## Traps

- `(T2 / T1 : ℕ)` and `(T2 : ℝ) / T1` are different numbers. `((T2 / T1 : ℕ) : ℝ)` prints as `↑(T2 / T1)`; the other one
  prints as `↑T2 / ↑T1`. The milestones speak about the first.
- `omega` sees `T1 * (t / T1 + 1)` as one unknown that has nothing to do with `T1 * (t / T1)`. Open the product first with
  `rw [Nat.mul_add]` or `rw [Nat.add_mul]`.
- `Nat.div_mod_unique` wants the remainder first: `v + d * u = n`, not `d * u + v = n`.
- A plain `nlinarith` fails at the end of milestone 3 (`linarith failed to find a contradiction`). Do not add random
  facts. Find the square on paper.
- `rw [min_eq_left h]` needs `h : c ≤ x` in exactly this direction. In the other case use `min_eq_right`.
- `rw [hsplit] at h` needs the left side of `hsplit` to appear literally in `h`. For the slots left over, state the
  equation with the text that you see in `h`, and prove it by `linarith`.
- `linarith` treats `↑C2 / ↑T2` as one unknown. That is fine here, because the same fraction appears in every hypothesis.
- `C1 ≤ T1` is used only to count slots. The milestones about real numbers do not need `c ≤ p`. It is part of the model,
  but not an extra restriction: `hU` already implies it, because `C1 / T1 ≤ 2 * (√2 - 1) < 1`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction with both cases | `induction n with \| zero => … \| succ n ih => …` | R1 |
| take the last number out of a range | `rw [Finset.range_add_one]` | R2 |
| filter after `insert` | `rw [Finset.filter_insert]` | R3 |
| one goal per case of an `if` | `split_ifs with h` | R4 |
| count a new element | `rw [Finset.card_insert_of_notMem (by simp)]` | R5 |
| facts about `/` and `%` | `Nat.mod_lt n hd`, `Nat.div_add_mod n d`, `Nat.div_add_mod' n d` | R6 |
| `b` or `¬b` | `by_cases h : b` | R7 |
| compute quotient and remainder | `(Nat.div_mod_unique hd).2 ⟨_, _⟩` | R8 |
| linear goal over `ℕ` | `omega` | R9 |
| "yes" plus "no" is all | `rw [Finset.card_filter_add_card_filter_not, Finset.card_range]` | R10 |
| `√a ^ 2 = a` | `Real.sq_sqrt ha` | R11 |
| combine linear facts | `linarith` | R12 |
| `u ≤ v - w → w ≤ v - u` | `rw [le_sub_comm]` | R13 |
| remove a denominator | `rw [div_le_iff₀ hw]` | R14 |
| inequality with products | `nlinarith [sq_nonneg _]`, `nlinarith [mul_nonneg _ _]` | R15 |
| compare two real numbers | `rcases le_total u v with h \| h` | R16 |
| remove a `min` | `rw [min_eq_left h]`, `rw [min_eq_right h]` | R17 |
| equation of fractions | `field_simp`, then `ring` | R18 |
| compare two fractions | `div_le_div₀ hc hac hd hdb` | R19 |
| `u / w` is in `[0, 1]` | `div_nonneg hu hw.le`, `(div_le_one hw).2 huw` | R20 |
| choose an implicit argument | `f (v := e) hu` | R21 |
| `min (u / w) (v / w) → min u v / w` | `rw [min_div_div_right hw.le]` | R22 |
| assume the opposite | `by_contra h; rw [not_le] at h` | R23 |
| `ℕ` → `ℝ` | `by exact_mod_cast hn` | R24 |
| divide both sides by `w > 0` | `(div_lt_div_iff_of_pos_right hw).2 h` | R25 |
| see the state | infoview | |
