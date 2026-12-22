# H181 · No schedule beats utilization 1: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). E164 (utilization) and E165 (service under a schedule) are a good
warm-up. **New here:** counting slots with `Finset` (joining intervals, disjoint pieces), sums compared term by term,
exact division, and moving a sum from `ℕ` to `ℚ`. The scheduling words:

- Task `i` releases a *job* every `T i` slots. Job `p` needs `C i` slots inside its *window*
  `[p * T i, (p + 1) * T i)`. The end of the window is the job's *deadline*.
- A schedule is any function `sched : ℕ → Option (Fin n)`. It may switch tasks after every slot, stay idle, or know
  the future. The theorem holds for all of them.
- Model assumptions: one processor, whole slots, free switching, first release of every task at time 0, and
  `0 < T i`.
- This is the *necessary* direction: utilization at most 1 is needed for meeting all deadlines. That it is also enough
  (for the policy "earliest deadline first") is a different theorem.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `G (…)` is "the rest of your goal". The step changes only the part inside `G (…)`, wherever it sits in a
  larger goal. A bare `G : Prop` is a goal that the step leaves alone.
- Placeholders are written as Lean binders, such as `(s t : Finset ℕ)`. `[DecidablePred q]` says Lean can decide `q`;
  the equation `sched s = some i` qualifies.
- An entry that shows `rw […]` on the goal also works on a hypothesis: `rw […] at hw`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Finset.Ico a b` | the finite set of slots `s` with `a ≤ s` and `s < b` |
| `{s ∈ Finset.Ico a b \| q s}` | the slots of `[a, b)` with property `q`; you write it `(Finset.Ico a b).filter (fun s => q s)` |
| `S.card` | the number of elements of the finite set `S` |
| `∑ p ∈ Finset.range k, f p` | `f 0 + … + f (k - 1)` |
| `∑ i, f i`, `∏ i, f i` | the sum and the product over all `i : Fin n` |
| `Finset.univ.biUnion f` | the union of the sets `f i` over all `i : Fin n` |
| `Disjoint s t` | `s` and `t` share no element |
| `(↑Finset.univ).PairwiseDisjoint f` | for different `i`, `j`, the sets `f i` and `f j` share no element. `↑` turns a `Finset` into a `Set` |
| `Function.onFun Disjoint f i j` | `Disjoint (f i) (f j)` |
| `some i`, `none` | the two forms of an `Option`: task `i`, or idle |
| `d ∣ m` | `d` divides `m` |
| `N / T i` | in `ℕ`: division rounded down |
| `↑N / ↑(T i)` | in `ℚ`: exact division of the two casts |

The `∣` of `d ∣ m` is not the bar `|` on the keyboard. Type `\mid` in the editor.

---

## Part 1 · `windows_add` (milestone 1)

Statement: the slots that task `i` gets in the windows `0, …, k - 1`, added up, are the slots it gets in `[0, k * L)`.

**R1 · `induction k with | zero => ?_ | succ k ih => ?_`** changes the **goal list**: one goal for `0`, one for `k + 1`
with the hypothesis `ih` for `k`. In the exercise you may put the tactics right after each `=>`. Placeholders:
`(G : ℕ → Prop) (k : ℕ)`.

| Before | After |
|---|---|
| `⊢ G k` | `⊢ G 0`, `ih : G k ⊢ G (k + 1)` |

**R2 · `rw [Finset.sum_range_succ]`** changes the **goal**: the last term leaves the sum. Placeholders:
`(f : ℕ → ℕ) (k : ℕ)`.

| Before | After |
|---|---|
| `⊢ G (∑ x ∈ Finset.range (k + 1), f x)` | `⊢ G (∑ x ∈ Finset.range k, f x + f k)` |

**R3 · `unfold f`** changes the **goal**: a function applied to its arguments becomes its body. Placeholders:
`(a b : ℕ)`, and `evensIn`, defined in the guide as the number of even `x` in `[a, b)`.

| Before | After |
|---|---|
| `⊢ G (evensIn a b)` | `⊢ G {x ∈ Finset.Ico a b \| x % 2 = 0}.card` |

**R4 · `rw [← Finset.card_union_of_disjoint]`** changes the **goal list**. The lemma is
`Disjoint s t → (s ∪ t).card = s.card + t.card`. Right to left, two sizes become one, and the condition is a second
goal. Placeholders: `(s t : Finset ℕ)`.

| Before | After |
|---|---|
| `⊢ G (s.card + t.card)` | `⊢ G (s ∪ t).card`, `⊢ Disjoint s t` |

**R5 · `rw [← Finset.filter_union]`** changes the **goal**: two filters with the same condition become one.
Placeholders: `(s t : Finset ℕ) (q : ℕ → Prop) [DecidablePred q]`.

| Before | After |
|---|---|
| `⊢ G (Finset.filter q s ∪ Finset.filter q t)` | `⊢ G (Finset.filter q (s ∪ t))` |

**R6 · `rw [Finset.Ico_union_Ico_eq_Ico hab hbc]`** changes the **goal**: two intervals that meet at `b` become one.
Placeholders: `(a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c)`.

| Before | After |
|---|---|
| `⊢ G (Finset.Ico a b ∪ Finset.Ico b c)` | `⊢ G (Finset.Ico a c)` |

**R7 · `Nat.mul_le_mul_right c hxy`** is a proof of `x * c ≤ y * c` from `hxy : x ≤ y`. With `have` it changes the
**context**. `Nat.le_succ k` proves `k ≤ k + 1`, and `Nat.zero_le m` proves `0 ≤ m`. Placeholders: `(x y c : ℕ)`.

| Before | After |
|---|---|
| `hxy : x ≤ y ⊢ G` | `h : x * c ≤ y * c ⊢ G` |

**R8 · `apply Finset.disjoint_filter_filter`** changes the **goal**: if the whole sets are disjoint, so are their
filtered parts. Placeholders: `(s t : Finset ℕ) (q r : ℕ → Prop) [DecidablePred q] [DecidablePred r]`.

| Before | After |
|---|---|
| `⊢ Disjoint (Finset.filter q s) (Finset.filter r t)` | `⊢ Disjoint s t` |

**R9 · `exact Finset.Ico_disjoint_Ico_consecutive a b c`** **closes** the goal. No condition on `a`, `b`, `c` is needed.
Write `_ _ _` to let Lean find them. Placeholders: `(a b c : ℕ)`.

| Before | After |
|---|---|
| `⊢ Disjoint (Finset.Ico a b) (Finset.Ico b c)` | closed |

**W1: even numbers in `[0, a)` and in `[a, a + b)`.** R3, R4, then R5 and R6 for the first goal, R8 and R9 for the second:

```lean-goal
⊢ evensIn 0 a + evensIn a (a + b) = evensIn 0 (a + b)
⊢ {x ∈ Finset.Ico 0 a | x % 2 = 0}.card + {x ∈ Finset.Ico a (a + b) | x % 2 = 0}.card = {x ∈ Finset.Ico 0 (a + b) | x % 2 = 0}.card
```

---

## Part 2 · `slots_shared` (milestone 2)

Statement: all tasks together get at most `N` slots in `[0, N)`. The slots of the different tasks are disjoint sets, so
the sum of their sizes is the size of their union, and the union lies in `[0, N)`.

**R10 · `rw [← Finset.card_biUnion]`** changes the **goal list**: a sum of sizes becomes the size of one union. The
second goal asks that different indices give disjoint sets. Start it with `intro i _ j _ hij`, then
`rw [Function.onFun]`. Placeholders: `(f : Fin n → Finset ℕ)`.

| Before | After |
|---|---|
| `⊢ G (∑ i, (f i).card)` | `⊢ G (Finset.univ.biUnion f).card`, `⊢ (↑Finset.univ).PairwiseDisjoint f` |

| Second goal, after `intro i _ j _ hij` | After `rw [Function.onFun]` |
|---|---|
| `hij : i ≠ j ⊢ Function.onFun Disjoint f i j` | `⊢ Disjoint (f i) (f j)` |

**R11 · `rw [Finset.biUnion_subset]`** changes the **goal**: a union lies in `t` when every piece does. Continue with
`intro i _`. Placeholders: `(f : Fin n → Finset ℕ) (t : Finset ℕ)`.

| Before | After | After `intro i _` |
|---|---|---|
| `⊢ Finset.univ.biUnion f ⊆ t` | `⊢ ∀ x ∈ Finset.univ, f x ⊆ t` | `⊢ f i ⊆ t` |

**R12 · `exact Finset.filter_subset q s`** **closes** the goal: a filtered set is part of the set. Write `_ _` to let Lean
find the arguments. Placeholders: `(s : Finset ℕ) (q : ℕ → Prop) [DecidablePred q]`.

| Before | After |
|---|---|
| `⊢ Finset.filter q s ⊆ s` | closed |

**R13 · `have h := Finset.card_le_card hst`** changes the **context**: a subset has at most as many elements.
Placeholders: `(s t : Finset ℕ) (hst : s ⊆ t)`.

| Before | After |
|---|---|
| `hst : s ⊆ t ⊢ G` | `h : s.card ≤ t.card ⊢ G` |

**R14 · `rw [Nat.card_Ico, Nat.sub_zero]`** changes the **goal**: `[a, b)` has `b - a` elements, and `b - 0` is `b`.
Placeholders: `(b : ℕ)`.

| Before | After `Nat.card_Ico` | After `Nat.sub_zero` |
|---|---|---|
| `⊢ G (Finset.Ico 0 b).card` | `⊢ G (b - 0)` | `⊢ G b` |

**R15 · `rw [Finset.disjoint_filter]`, then `intro x _ hq hr`** change the **goal and the context**: two filters of the
same set are disjoint when no element passes both. Placeholders:
`(s : Finset ℕ) (q r : ℕ → Prop) [DecidablePred q] [DecidablePred r]`.

| Before | After `rw` | After `intro` |
|---|---|---|
| `⊢ Disjoint (Finset.filter q s) (Finset.filter r s)` | `⊢ ∀ x ∈ s, q x → ¬r x` | `hq : q x, hr : r x ⊢ False` |

**R16 · `have h := Option.some.inj hab`** changes the **context**: `some` can be removed from both sides of an equation.
Placeholders: `{α : Type} (a b : α)`.

| Before | After |
|---|---|
| `hab : some a = some b ⊢ G` | `h : a = b ⊢ G` |

**W2: weekdays.** Day `d` has the weekday `d % 7`. Counting the days of `[0, m)` once per weekday gives at most `m`.
First goal after R10: `hsub` (R11, R12), then R13, then R14 `at hle`. Second goal, after R15:

| After R15 | After `rw [hv] at hw` |
|---|---|
| `hvw : v ≠ w, hv : d % 7 = ↑v, hw : d % 7 = ↑w ⊢ False` | `hw : ↑v = ↑w ⊢ False` |

---

## Part 3 · `work_fits` (milestone 3)

Statement: if every period divides `N`, then `∑ i, N / T i * C i ≤ N`. Task `i` has `N / T i` windows in `[0, N)`, each
received at least `C i` slots, and all tasks together have only `N` slots.

**R17 · `calc`** **closes** a goal by a chain of steps `=` and `≤`, each with its own proof. `_` stands for the previous
right side. Placeholders: `(x y z : ℕ)`.

| Before | After |
|---|---|
| `h1 : x = y, h2 : y ≤ z ⊢ x ≤ z` | closed |

**R18 · `rw [Finset.sum_const, Finset.card_range, smul_eq_mul]`** changes the **goal**: adding `c` once for each of `k`
indices gives `k * c`. `•` is repeated addition; on numbers it is `*`. Placeholders: `(k c : ℕ)`.

| Before | After `Finset.sum_const` | After `Finset.card_range` | After `smul_eq_mul` |
|---|---|---|---|
| `⊢ G (∑ _x ∈ Finset.range k, c)` | `⊢ G ((Finset.range k).card • c)` | `⊢ G (k • c)` | `⊢ G (k * c)` |

**R19 · `apply Finset.sum_le_sum`** changes the **goal**: compare two sums term by term. As a term:
`Finset.sum_le_sum fun x _ => h x`. Two inequalities `h1 : x ≤ y`, `h2 : y ≤ z` chain as `h1.trans h2`.
Placeholders: `(s : Finset ℕ) (f g : ℕ → ℕ)`.

| Before | After | After `intro x hx` |
|---|---|---|
| `⊢ ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x` | `⊢ ∀ i ∈ s, f i ≤ g i` | `hx : x ∈ s ⊢ f x ≤ g x` |

**R20 · `rw [Nat.div_mul_cancel hd]`** changes the **goal**: dividing and multiplying by a divisor changes nothing.
Placeholders: `(d m : ℕ) (hd : d ∣ m)`.

| Before | After |
|---|---|
| `⊢ G (m / d * d)` | `⊢ G m` |

**W3: rent.** At least `c` coins come in every month, so `k` months bring at least `k * c`. A `calc` with two steps: the
product as a sum of a constant (R18), then R19.

---

## Part 4 · `cast_share` (milestone 4)

Statement: if `0 < t` and `t ∣ N`, then `↑(N / t * c) = ↑N * (↑c / ↑t)` in `ℚ`. The left side divides in `ℕ`, the right
side in `ℚ`.

**R21 · `rw [Nat.cast_mul]`, `rw [Nat.cast_sum]`** change the **goal**: the cast moves inside a product or a sum.
Placeholders: `(x y : ℕ)`, `(f : Fin n → ℕ)`, with the goal in `ℚ`.

| Before | After |
|---|---|
| `⊢ G ↑(x * y)` | `⊢ G (↑x * ↑y)` |
| `⊢ G ↑(∑ i, f i)` | `⊢ G (∑ x, ↑(f x))` |

**R22 · `rw [Nat.cast_div hdvd (Nat.cast_ne_zero.2 hd.ne')]`** changes the **goal**: the cast moves inside a division. The
lemma asks for `d ∣ m` and for `↑d ≠ 0` in `ℚ`. The second is built from `hd : 0 < d`: `hd.ne'` is `d ≠ 0`, and
`Nat.cast_ne_zero.2` casts it. Placeholders: `(d m : ℕ) (hd : 0 < d) (hdvd : d ∣ m)`.

| Before | After |
|---|---|
| `⊢ G ↑(m / d)` | `⊢ G (↑m / ↑d)` |

---

## Part 5 · `utilization_le_one`

Statement: if every job gets its `C i` slots inside its window, then `utilization C T ≤ 1`. Choose a stretch `[0, N)` to
which milestone 3 applies, cast the result to `ℚ`, and divide by `N`.

**R23 · `obtain ⟨x, hx, hy⟩ : ∃ x, q x ∧ r x := proof`** changes the **context**: it states that an object exists, proves
it, and gives you the object with its properties. A proof of `∃` is a tuple `⟨value, proof₁, proof₂⟩`. After this
step the value is forgotten, so later goals stay short. Placeholders: `(q r : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `x : ℕ, hx : q x, hy : r x ⊢ G` |

**R24 · `Nat.cast_le.2 h`, `Nat.cast_pos.2 h`** prove an inequality in `ℚ` from the same one in `ℕ`. With `have` and
the statement written out they change the **context**. Placeholders: `(x y : ℕ) (hxy : x ≤ y) (hy : 0 < y)`.

| Before | After |
|---|---|
| `hxy : x ≤ y, hy : 0 < y ⊢ G` | `h1 : ↑x ≤ ↑y, h2 : 0 < ↑y ⊢ G` |

**R25 · `rw [Finset.sum_congr rfl fun i _ => h i]`** changes the **goal**: it rewrites every term of a sum with an equation
that may mention the summation variable. Placeholders: `(f g : Fin n → ℚ) (c : ℚ) (h : ∀ i, f i = c * g i)`.

| Before | After |
|---|---|
| `⊢ G (∑ i, f i)` | `⊢ G (∑ i, c * g i)` |

**R26 · `rw [← Finset.mul_sum]`** changes the **goal**: a common left factor leaves the sum. Placeholders:
`(c : ℚ) (f : Fin n → ℚ)`.

| Before | After |
|---|---|
| `⊢ G (∑ i, c * f i)` | `⊢ G (c * ∑ i, f i)` |

**R27 · `refine le_of_mul_le_mul_left ?_ hc`** changes the **goal**: both sides get the factor `c` on the left.
Placeholders: `(x y c : ℚ) (hc : 0 < c)`. Lean reads `c` off `hc`, so write its type when you build it on the spot:
`(Nat.cast_pos.2 h : (0 : ℚ) < m)`.

| Before | After |
|---|---|
| `⊢ x ≤ y` | `⊢ c * x ≤ c * y` |

**R28 · `apply Finset.prod_pos`** changes the **goal**: a product is positive when every factor is. As a term:
`Finset.prod_pos fun i _ => h i`. Placeholders: `(f : Fin n → ℕ)`.

| Before | After | After `intro i _` |
|---|---|---|
| `⊢ 0 < ∏ i, f i` | `⊢ ∀ i ∈ Finset.univ, 0 < f i` | `⊢ 0 < f i` |

**R29 · `exact Finset.dvd_prod_of_mem f (Finset.mem_univ i)`** **closes** the goal: every factor divides the product.
Placeholders: `(f : Fin n → ℕ) (i : Fin n)`.

| Before | After |
|---|---|
| `⊢ f i ∣ ∏ j, f j` | closed |

**W4: sharing a bill.** Everybody pays `k` equal parts, `∑ i, k * pay i ≤ k * b` in `ℕ`. The claim is
`∑ i, ↑(pay i) ≤ ↑b` in `ℚ`. Cast (R24, R21), rewrite the terms (R25), take `k` out (R26), then R27:

| After R25 | After R26 | After R27 |
|---|---|---|
| `hq : ∑ i, ↑k * ↑(pay i) ≤ ↑k * ↑b ⊢ ∑ i, ↑(pay i) ≤ ↑b` | `hq : ↑k * ∑ i, ↑(pay i) ≤ ↑k * ↑b ⊢ ∑ i, ↑(pay i) ≤ ↑b` | `⊢ ↑k * ∑ i, ↑(pay i) ≤ ↑k * ↑b` |

**W5: a positive number that both `a` and `b` divide.** R23 with the statement `∃ m, 0 < m ∧ a ∣ m ∧ b ∣ m`:

| After R23 |
|---|
| `hm : 0 < m, h1 : a ∣ m, h2 : b ∣ m ⊢ G` |

---

## Traps

- Write the cast around the whole `ℕ` sum: `((∑ i, m / t i * a i : ℕ) : ℚ)`. Without `: ℕ`, Lean casts every number
  first and divides in `ℚ`: `((7 / 2 : ℕ) : ℚ)` is 3, but `(7 / 2 : ℚ)` is 3.5. Then `exact_mod_cast` reports a
  mismatch between `m / t i` and `↑m / ↑(t i)`.
- Under a `∑`, `rw [h]` with `h : ∀ i, f i = …` fails: "Did not find an occurrence of the pattern `f ?i`". Use R25.
- `rw [← Finset.mul_sum]` wants the common factor on the **left** of every term. On `∑ i, f i * c` it fails.
- `omega` does not prove `k * L ≤ (k + 1) * L`: a product of two variables is not linear. Use R7.
- `rw [Nat.cast_div]` without arguments works too, but leaves two more goals, `d ∣ m` and `↑d ≠ 0`.
- `rw [← …]` with R4 and R10 leaves the disjointness as the second goal. Use `·` for each of the two goals.
- After `intro i _ j _ hij`, `rw [Finset.disjoint_filter]` fails until `rw [Function.onFun]` has opened the goal (R10).
- `0 < T i` is needed for step 1 of the last theorem: a number that 0 divides is 0, and you cannot divide by it. It is a
  modeling assumption that keeps this proof short. The theorem is true without it: a period 0 gives an empty window, so
  `hmeet` forces `C i = 0`, and the term `0 / 0` is 0 in Lean.
- `try?` closes `cast_share` with `grind only [Rat.natCast_div]`. That is allowed, but it skips R21 and R22, the step from
  rounded to exact division. Do it by hand once.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction with both cases | `induction k with \| zero => … \| succ k ih => …` | R1 |
| last term out of a sum | `rw [Finset.sum_range_succ]` | R2 |
| open a definition | `unfold f` | R3 |
| two sizes → one union | `rw [← Finset.card_union_of_disjoint]` | R4 |
| two filters → one filter | `rw [← Finset.filter_union]` | R5 |
| two intervals → one interval | `rw [Finset.Ico_union_Ico_eq_Ico hab hbc]` | R6 |
| `x * c ≤ y * c` | `Nat.mul_le_mul_right c hxy` | R7 |
| consecutive filtered intervals are disjoint | `apply Finset.disjoint_filter_filter`, then `Finset.Ico_disjoint_Ico_consecutive _ _ _` | R8, R9 |
| a sum of sizes → one union | `rw [← Finset.card_biUnion]`, second goal: `intro i _ j _ hij; rw [Function.onFun]` | R10 |
| union ⊆ set | `rw [Finset.biUnion_subset]; intro i _`, then `Finset.filter_subset _ _` | R11, R12 |
| subset → sizes | `have h := Finset.card_le_card hst` | R13 |
| size of `[0, b)` | `rw [Nat.card_Ico, Nat.sub_zero]` | R14 |
| two conditions never hold together | `rw [Finset.disjoint_filter]; intro x _ hq hr` | R15 |
| `some a = some b → a = b` | `Option.some.inj hab` | R16 |
| chain of steps | `calc` | R17 |
| sum of a constant | `rw [Finset.sum_const, Finset.card_range, smul_eq_mul]` | R18 |
| compare sums | `Finset.sum_le_sum fun x _ => h x` | R19 |
| `m / d * d → m` | `rw [Nat.div_mul_cancel hd]` | R20 |
| cast into `*`, `∑` | `rw [Nat.cast_mul]`, `rw [Nat.cast_sum]` | R21 |
| cast into `/` | `rw [Nat.cast_div hdvd (Nat.cast_ne_zero.2 hd.ne')]` | R22 |
| state, prove and use `∃` | `obtain ⟨x, hx, hy⟩ : ∃ x, … := ⟨…⟩` | R23 |
| inequality `ℕ` → `ℚ` | `Nat.cast_le.2 h`, `Nat.cast_pos.2 h` | R24 |
| rewrite every term of a sum | `rw [Finset.sum_congr rfl fun i _ => h i]` | R25 |
| factor out of a sum | `rw [← Finset.mul_sum]` | R26 |
| multiply both sides by `c > 0` | `refine le_of_mul_le_mul_left ?_ hc` | R27 |
| a product is positive | `Finset.prod_pos fun i _ => h i` | R28 |
| a factor divides the product | `Finset.dvd_prod_of_mem f (Finset.mem_univ i)` | R29 |
| see the state | infoview | |
