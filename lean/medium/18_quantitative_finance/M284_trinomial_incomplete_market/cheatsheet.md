# M284 · Trinomial model: many risk-neutral measures, an interval of prices: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033),
[E156](../../../easy/E156_spot_an_arbitrage/problem.lean): the one-period market of topic 18 (`Market`,
`cost`, `value`, `IsArbitrage`, `NoArbitrage`), and
[M280](../M280_state_prices_imply_no_arbitrage/problem.lean): state-price vectors (`IsStatePrice`) and the
fact that one rules out arbitrage.

**New here:** a concrete market written with vector literals `![…]`, sums over `Fin 3`, equality of
functions on `Fin 3` checked entry by entry, `rfl` patterns that substitute a variable, equality of sets of
reals, and the open interval `Set.Ioo`. Finance notions:

- **Trinomial model:** one period, three states tomorrow (up, middle, down). Here the stock goes from 100 to
  120, 100 or 80, and a bond pays 1 for 1 (interest rate `r = 0`).
- **Risk-neutral measure** (equivalent martingale measure): probabilities `q ω > 0` with `∑ ω, q ω = 1`
  under which every asset's expected payoff, discounted, is its price today. With `r = 0` this is exactly a
  state-price vector: the bond's pricing equation is `1 = ∑ ω, q ω`, the stock's is
  `100 = ∑ ω, q ω * S1 ω`.
- **Complete vs incomplete market:** complete when every payoff can be built from the traded assets, and then
  the state-price vector is unique (M283). Two assets cannot span three states, so this market is incomplete,
  and part (1) shows a whole family `![t, 1 - 2 * t, t]` of risk-neutral measures.
- **Call option** with strike `K`: pays `callPayoff K s = max (s - K) 0` when the stock ends at `s`.
- **No-arbitrage price interval:** each risk-neutral `q` gives the call the price `∑ ω, q ω * payoff ω`, and
  at that price the call can be added to the market without an arbitrage (M280). In an incomplete market
  these prices fill an interval, here `(0, 10)`, instead of being one number.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`, or `P : Prop → Prop` around a statement). The step
  changes only the part inside `P (…)`, wherever it sits in a larger goal.
- Placeholders are written as Lean binders: `(A B : Prop)` are statements, `(f : Fin 3 → ℝ)` is a vector
  of three reals, `(S T : Set ℝ)` are sets of reals.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin 3`, `Fin 2` | the indices `{0, 1, 2}` (states) and `{0, 1}` (assets: 0 the bond, 1 the stock) |
| `q : Fin 3 → ℝ` | a candidate state-price vector: `q ω` for each state `ω` |
| `![a, b, c]` | the vector with entries `a, b, c` at `0, 1, 2`; `![a, b, c] 1 = b` (R5) |
| `trinomial.price i`, `trinomial.payoff i ω` | asset `i`'s price today and its payoff in state `ω` |
| `IsStatePrice trinomial q` | `(∀ ω, 0 < q ω) ∧ ∀ i, trinomial.price i = ∑ ω, q ω * trinomial.payoff i ω` |
| `S1 ω` | the stock's price tomorrow: `S1 = ![120, 100, 80]` |
| `callPayoff 100 (S1 ω)` | `max (S1 ω - 100) 0`: 20, 0, 0 in states 0, 1, 2 |
| `∑ ω, f ω` | `f 0 + f 1 + f 2` over `Fin 3` (R4) |
| `(fun i => i) ⟨1, ⋯⟩` | how `fin_cases` prints the index `1` (R10) |
| `{c \| Q c}` | the set of reals `c` with property `Q c` |
| `Set.Ioo a b` | the open interval `{c \| a < c ∧ c < b}` (R16) |
| `A ↔ B` | `A` if and only if `B`; `constructor` splits it (R1) |
| `case mp`, `case mpr` | the `→` and `←` goals of an `↔` |

---

## Part 1 · `trinomial_state_prices`

Statement: `q` is a state-price vector of the trinomial market exactly when `q = ![t, 1 - 2 * t, t]` for some
`0 < t < 1/2`. (→) the two pricing equations are two linear equations in three unknowns: they force
`q 0 = q 2` and `q 1 = 1 - 2 * q 0`, and `q 1 > 0` gives `q 0 < 1/2`. (←) check positivity and the two
pricing equations for the vector `![t, 1 - 2 * t, t]`.

### Splitting and unpacking

**R1 · `constructor`** changes the **goal list**: a goal `A ↔ B` becomes the two goals `A → B` (named `mp`)
and `B → A` (named `mpr`). On `A ∧ B` it gives `A` and `B`. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R2 · `rintro ⟨ha, hb⟩`** changes the **goal and the context**: a goal `A ∧ B → G` loses its premise, and
the two halves join the context. It sees through `IsStatePrice`, whose body is a conjunction.
Placeholders: `(A B G : Prop)`.

| Before | After |
|---|---|
| `⊢ A ∧ B → G` | `ha : A, hb : B ⊢ G` |

**R3 · `have h := hf a`** changes the **context**: it adds the instance of `hf : ∀ x, Q x` at `a`. With
`hprice : ∀ i, …`, `hprice 0` is the bond's pricing equation and `hprice 1` the stock's.
Placeholders: `{α : Type} (Q : α → Prop) (a : α)`.

| Before | After |
|---|---|
| `⊢ Q a` | `h : Q a ⊢ Q a` |

### Evaluating a concrete market

**R4 · `Fin.sum_univ_three`** changes the **goal**: `∑ i, f i = f 0 + f 1 + f 2` for `f : Fin 3 → ℝ`.
`simp` does **not** use it by itself: name it. Placeholders: `(f : Fin 3 → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i)` | `⊢ P (f 0 + f 1 + f 2)` |

**R5 · entries of `![a, b, c]`** change the **goal**: `![a, b, c] 0 = a`, `… 1 = b`, `… 2 = c`. `simp`
does this by itself, also for the indices `(fun i => i) ⟨1, ⋯⟩` that `fin_cases` prints.
Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (![a, b, c] 1)` | `⊢ P b` |

**R6 · `simp [D, l] at h`** changes the **context**: it simplifies the hypothesis `h` instead of the goal,
unfolding the definition `D` and using the lemma `l`. `simp … at h₁ h₂` treats both. Unfolding a concrete
structure also reads its fields: in the guide, `corner.tag 1` becomes `9`. In the exercise, name the market,
`S1` and R4. Without `at h`, `simp [D, l]` works on the goal instead (second row; Part 1 step 6 uses it that
way). Placeholders: `corner` (a guide-only concrete `Shop`), `(w : Fin 3 → ℝ)`.

| Before | After |
|---|---|
| `h : corner.tag 1 = ∑ s, w s * corner.ship 1 s ⊢ 9 = w 0 * 12 + w 1 * 9 + w 2 * 6` | `h : 9 = w 0 * 12 + w 1 * 9 + w 2 * 6 ⊢ 9 = w 0 * 12 + w 1 * 9 + w 2 * 6` |
| `⊢ corner.tag 1 = ∑ s, w s * corner.ship 1 s` | `⊢ 9 = w 0 * 12 + w 1 * 9 + w 2 * 6` |

**W1: both pricing equations of a concrete shop.** In the guide, `corner` sells good 0 (price 2, delivers 2)
and good 1 (price 9, delivers 12, 9 or 6). From `hp : ∀ k, corner.tag k = ∑ s, w s * corner.ship k s`:
`have h0 := hp 0`, `have h1 := hp 1` (R3), then `simp [corner, Fin.sum_univ_three] at h0 h1` (R6, R4),
and `linarith` closes the goal:

| Before `simp … at h0 h1` | After |
|---|---|
| `h0 : corner.tag 0 = ∑ s, w s * corner.ship 0 s, h1 : corner.tag 1 = ∑ s, w s * corner.ship 1 s ⊢ w 0 = w 2` | `h0 : 2 = w 0 * 2 + w 1 * 2 + w 2 * 2, h1 : 9 = w 0 * 12 + w 1 * 9 + w 2 * 6 ⊢ w 0 = w 2` |

**W2: without R4** the sum stays a sum:

| Before `simp [corner] at h1` | After |
|---|---|
| `h1 : corner.tag 1 = ∑ s, w s * corner.ship 1 s ⊢ w 0 = w 2` | `h1 : 9 = ∑ x, w x * ![12, 9, 6] x ⊢ w 0 = w 2` |

### Choosing a witness

**R7 · `refine ⟨w, hw, ?_, ?_⟩`** changes the **goal list**: it proves `∃ t, A t ∧ B t ∧ C t` with the
witness `w`, gives the proof `hw : A w` of the first part now, and leaves the other two parts as goals. In the
exercise the witness is `q 0` and its proof `hpos 0`. Second form: `refine ⟨w, ?_, ?_⟩` gives only the
witness and leaves both parts of `∃ t, A t ∧ B t` open (second row; Part 2 step 5 uses it with the witness
`![c / 20, 1 - 2 * (c / 20), c / 20]`). Placeholders: `(A B C : ℝ → Prop) (w : ℝ)`.

| Before | After |
|---|---|
| `⊢ ∃ t, A t ∧ B t ∧ C t` | `⊢ B w`, `⊢ C w` |
| `⊢ ∃ t, A t ∧ B t` | `⊢ A w`, `⊢ B w` |

**R8 · `linarith [h x]`** **closes** a goal `<`, `≤` or `=` that follows linearly from the hypotheses. It
does not instantiate a `∀` hypothesis, so pass the instance you need in brackets: here `hpos 1`, since
`q 1 > 0` is what bounds `q 0` by `1/2`. Placeholders: `(w : Fin 3 → ℝ) (hpos : ∀ s, 0 < w s)`.

| Before | After |
|---|---|
| `⊢ w 0 < 1` | no goal |

### Equal functions on `Fin 3`

**R9 · `funext i`** changes the **goal and the context**: two functions are equal when they agree at every
argument, so `f = g` becomes `f i = g i` for a new `i`. Placeholders: `(f g : Fin 3 → ℝ)`.

| Before | After |
|---|---|
| `⊢ f = g` | `i : Fin 3 ⊢ f i = g i` |

**R10 · `fin_cases i`** changes the **goal list**: `i : Fin 3` leaves the context and the goal is split into
one goal per value. Follow it with `all_goals simp` (R5) to read the entries. Placeholders:
`(P : Fin 3 → Prop) (i : Fin 3)`.

| Before | After |
|---|---|
| `i : Fin 3 ⊢ P i` | `⊢ P ((fun i => i) ⟨0, ⋯⟩)`, `⊢ P ((fun i => i) ⟨1, ⋯⟩)`, `⊢ P ((fun i => i) ⟨2, ⋯⟩)` |

**W3: a vector from two equations.** From `h1 : w 1 = 3 * w 0` and `h2 : w 2 + w 0 = 0`, prove
`w = ![w 0, 3 * w 0, -w 0]`: `funext i` (R9), `fin_cases i` (R10), then `all_goals simp` closes the goal for
`0` and leaves

```lean-goal
⊢ w 1 = 3 * w 0
⊢ w 2 = -w 0
```

which `all_goals linarith` (R8) closes.

### Substituting with `rfl`

**R11 · `rintro ⟨t, ht, rfl⟩`** changes the **goal and the context**: it unpacks `∃ t, A t ∧ f = e t`, and
the pattern `rfl` uses the equation to replace the variable `f` by `e t` everywhere. In the exercise the
pattern has four parts, `⟨t, ht0, ht1, rfl⟩`, and replaces `q` by `![t, 1 - 2 * t, t]`. Placeholders:
`(A : ℝ → Prop) (e : ℝ → Fin 3 → ℝ) (G : (Fin 3 → ℝ) → Prop) (f : Fin 3 → ℝ)`.

| Before | After |
|---|---|
| `⊢ (∃ t, A t ∧ f = e t) → G f` | `t : ℝ, ht : A t ⊢ G (e t)` |

**R12 · `refine ⟨fun ω => ?_, fun i => ?_⟩`** changes the **goal list**: the two `∀` parts of a
conjunction become two goals, each with its own variable. `refine` sees through `IsStatePrice`.
Placeholders: `(A : Fin 3 → Prop) (B : Fin 2 → Prop)`.

| Before | After |
|---|---|
| `⊢ (∀ (ω : Fin 3), A ω) ∧ ∀ (i : Fin 2), B i` | `ω : Fin 3 ⊢ A ω`, `i : Fin 2 ⊢ B i` |

---

## Part 2 · `call_price_interval`

Statement: the prices `∑ ω, q ω * callPayoff 100 (S1 ω)` given by the state-price vectors `q` of Part 1 are
exactly the reals in `(0, 10)`. The call pays 20 in the up state only, so under `![t, 1 - 2 * t, t]` it costs
`20 * t`; as `t` runs over `(0, 1/2)`, `20 * t` runs over `(0, 10)`. The proof uses Part 1 in both
directions.

### Evaluating `max` of numbers

**R13 · `norm_num`** changes the **goal**: it computes `max` of numerals (`max (10 - 3) 0 = 7`,
`max (2 - 5) 0 = 0`) and drops the terms that become `x * 0`. `simp` alone leaves `max (120 - 100) 0` as it
is. Placeholders: `(x : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (x * max (10 - 3) 0 + x * max (2 - 5) 0)` | `⊢ P (x * 7)` |

### Equal sets

**R14 · `ext c`** (lemma `Set.ext`) changes the **goal and the context**: two sets are equal when they have
the same members. Placeholders: `(S T : Set ℝ)`.

| Before | After |
|---|---|
| `⊢ S = T` | `c : ℝ ⊢ c ∈ S ↔ c ∈ T` |

**R15 · `Set.mem_setOf_eq`** changes the **goal**: `c ∈ {x | Q x}` is `Q c`. Placeholders:
`(Q : ℝ → Prop) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (c ∈ {x \| Q x})` | `⊢ P (Q c)` |

**R16 · `Set.mem_Ioo`** changes the **goal**: `c ∈ Set.Ioo a b ↔ a < c ∧ c < b`. Placeholders:
`(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (c ∈ Set.Ioo a b)` | `⊢ P (a < c ∧ c < b)` |

### Using an earlier theorem

**R17 · `rw [hiff] at h`** changes the **context**: with `hiff : ∀ x, A x ↔ B x`, the hypothesis `h : A x`
becomes `h : B x`. A theorem proved earlier in the file, such as `trinomial_state_prices`, works the same way.
Without `at h` it rewrites the goal. Placeholders: `(A B : ℝ → Prop) (x : ℝ)`.

| Before | After |
|---|---|
| `h : A x ⊢ B x` | `h : B x ⊢ B x` |

**R18 · `obtain ⟨t, ht, rfl⟩ := h`** changes the **context**: as R11, but for a hypothesis already in the
context. `f` is replaced by `e t` everywhere. Placeholders as in R11.

| Before | After |
|---|---|
| `h : ∃ t, A t ∧ f = e t ⊢ G f` | `t : ℝ, ht : A t ⊢ G (e t)` |

**R19 · `rw [hf]` with `hf : ∀ t, F t = g t`** changes the **goal**: `rw` finds the value of `t` by matching
`F ?t` in the goal. In the exercise, `rw [hcall]` matches `![?t, 1 - 2 * ?t, ?t]`, also when `?t` is
`c / 20`. Placeholders: `(F g : ℝ → ℝ) (a : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (F a)` | `⊢ P (g a)` |

**R20 · `exact ⟨w, by tac, by tac, rfl⟩`** **closes** an `∃ t, A t ∧ B t ∧ f = e t` in one term: the
witness, a `by` proof for each inequality, and `rfl` for an equation whose two sides are the same once `t` is
`w`. Placeholders: `(x : ℝ)`, `hx : 0 < x`.

| Before | After |
|---|---|
| `⊢ ∃ t, 0 < t ∧ t < x + 1 ∧ ![x, 2 * x] = ![t, 2 * t]` | no goal |

**W4: a set described by a parameter is an interval.** In the guide,
`{x | ∃ s, (0 < s ∧ s < 2) ∧ x = 3 * s} = Set.Ioo 0 6`: `ext c` (R14),
`rw [Set.mem_setOf_eq, Set.mem_Ioo]` (R15, R16), `constructor` (R1); then (→) `rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩`
(R11) and `constructor <;> linarith`, (←) `rintro ⟨h0, h1⟩` and
`exact ⟨c / 3, ⟨by linarith, by linarith⟩, by ring⟩` (R20).

---

## Traps

- `grind` and `try?` are banned: after a `simp` that unfolds everything, `grind` solves Part 1's linear
  system in one step, which skips the lesson.
- `simp [trinomial, S1] at hb hs` without `Fin.sum_univ_three` leaves the sums `∑ x, q x` (W2), and
  `linarith` cannot see inside a sum. Without `S1` it leaves `S1 0`, `S1 1`, `S1 2` unevaluated.
- `linarith` does not use `hpos : ∀ ω, 0 < q ω` by itself: `t < 1/2` needs `linarith [hpos 1]` (R8).
- After `fin_cases i`, a bare `ring` (or `linarith`) works on the first goal only. Write `all_goals ring`,
  or chain with `<;>`.
- In `hcall`, `simp [Fin.sum_univ_three, callPayoff, S1]` leaves `max (120 - 100) 0`, and `ring` cannot
  evaluate a `max`: run `norm_num` (R13) first. `norm_num [Fin.sum_univ_three, callPayoff, S1]` alone is no
  better: it leaves the entry `![t, 1 - 2 * t, t] 2` unread. Use `simp`, then `norm_num`, then `ring`.
- `rw [trinomial_state_prices]` cannot rewrite inside `∃ q, …` in the goal: it reports that it did not find
  the pattern. Unpack the `∃` first (R11), then rewrite the hypothesis `hq` (R17).
- In (←) of Part 2, the witness `![c / 20, 1 - 2 * (c / 20), c / 20]` must be written in exactly the shape
  `![t, 1 - 2 * t, t]` with `t := c / 20`, so that `rfl` (R20) and `rw [hcall]` (R19) match it.
- `hcall` is stated for every `t`, with `∀ t : ℝ`: Part 2 uses it at `t` and at `c / 20`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| split `A ↔ B` or `A ∧ B` | `constructor` | R1 |
| unpack `A ∧ B` (or `IsStatePrice`) on intro | `rintro ⟨ha, hb⟩` | R2 |
| one instance of `hf : ∀ i, …` | `have h := hf 0` | R3 |
| sum over `Fin 3` | `Fin.sum_univ_three` | R4 |
| read `![a, b, c] i` | `simp` | R5 |
| evaluate a pricing equation | `simp [trinomial, S1, Fin.sum_univ_three] at hb hs` (or on the goal: no `at`) | R6, W1 |
| witness plus some proofs now | `refine ⟨q 0, hpos 0, ?_, ?_⟩` | R7 |
| witness only, all parts open | `refine ⟨w, ?_, ?_⟩` | R7 |
| linear (in)equality | `linarith [hpos 1]` | R8 |
| equality of vectors | `funext i`, `fin_cases i`, `all_goals simp`, `all_goals linarith` | R9, R10, W3 |
| unpack and substitute | `rintro ⟨t, ht0, ht1, rfl⟩` / `obtain ⟨…, rfl⟩ := h` | R11, R18 |
| split `(∀ ω, …) ∧ ∀ i, …` | `refine ⟨fun ω => ?_, fun i => ?_⟩` | R12 |
| evaluate `max (120 - 100) 0` | `norm_num` | R13 |
| equality of sets | `ext c` | R14 |
| `c ∈ {x \| Q x}`, `c ∈ Set.Ioo a b` | `rw [Set.mem_setOf_eq, Set.mem_Ioo]` | R15, R16 |
| use an earlier `↔` theorem on a hypothesis | `rw [trinomial_state_prices] at hq` | R17 |
| rewrite with a `∀` equation | `rw [hcall]` | R19 |
| prove an `∃ … ∧ …` in one term | `exact ⟨c / 20, by linarith, by linarith, rfl⟩` | R20 |
| see the state | infoview | |
