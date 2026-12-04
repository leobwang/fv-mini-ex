# H160 · PAC learning a finite hypothesis class: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `intro`/`apply` (E003), `obtain` (E005,
E007), `rcases` (E006) and `calc` (E020); `linarith` (E035), `positivity` (E037), set `ext` (E040),
`gcongr` (E044), `subst` and `rw … at` (E050), `exact_mod_cast` (E063); `prob_compl_eq_one_sub`,
`measure_mono` and `prob_le_one` (E095); the union bound for two sets and `nsmul_eq_mul` (M080);
`Measure.pi` and `Finset.prod_const` (M101).
**New here:** the probability of an event about `m` iid draws (`Measure.pi_pi` on a box
`Set.univ.pi`); the finite union bound `measure_biUnion_finset_le` with `Finset.filter`; truncated
subtraction in `ℝ≥0∞`; `1 - ε ≤ exp (-ε)` and the exp/log rules that solve for the sample size; and
moving a real bound into `ℝ≥0∞` with `ENNReal.ofReal`.

Why it matters: this is the basic PAC (probably approximately correct) bound for a finite hypothesis
class in the realizable case. A learner that outputs any hypothesis consistent with the sample is
`ε`-accurate with probability at least `1 - δ` once `m ≥ (log H.card + log (1 / δ)) / ε`. The proof is a
union bound over the bad hypotheses, each surviving `m` independent tests with probability at most
`(1 - ε) ^ m`.

The objects, all frozen in the spec:

- `X` is the space of inputs, `[MeasurableSpace X]`, and `μ : Measure X` with `[IsProbabilityMeasure μ]`
  is the data distribution.
- `c : X → Bool` is the target concept; `H : Finset (X → Bool)` is a finite class of hypotheses;
  `hH : ∀ h ∈ H, MeasurableSet {x | h x = c x}`.
- `err μ c h = μ {x | h x ≠ c x}` is the true error of `h`, a value in `ℝ≥0∞`.
- A sample is `S : Fin m → X`. Its law is `Measure.pi (fun _ : Fin m => μ)`: the `m` coordinates are
  independent and each has law `μ`. The prose below writes `Pm` for this law; `Pm` is shorthand, not a
  Lean name (the infoview shows `(Measure.pi fun x => μ)`).
- `H.card` (also written `Finset.card H`) is the number of elements of the finset `H`.
- `Bad μ c H ε = {S | ∃ h ∈ H, ε < err μ c h ∧ ∀ i, h (S i) = c (S i)}`: some hypothesis with error
  above `ε` agrees with `c` on the whole sample, so a consistent learner might pick it.
- The theorems: (A) `prob_bad_le_card_mul_pow`, (B) `sample_size_suffices`, (C) `pac_guarantee`.
- Milestones (yours to prove, change or skip): `consistent_measure`, `agree_le`, `bad_subset` for (A);
  `one_sub_pow_le_exp` for (B); `ofReal_bound` for (C).

The guide's objects play these roles. `ν : Measure α` with `[IsProbabilityMeasure ν]` stands for
`μ : Measure X`. A set `A : Set α` (or `{x | f x = g x}` with `f g : α → Bool`) stands for the agreement
set `{x | h x = c x}`, and `F : Fin k → α` for the sample `S : Fin m → X`. A finset `s : Finset β` with a
filter `q` and sets `T b` stands for `H`, the test `ε < err μ c h` and the events
`{S | ∀ i, h (S i) = c (S i)}`. The real placeholders map as follows: `d` is `δ`; in R20 and R23 `x` is
`ε` and `y` is `↑m`; in R21 `a b` are `1 - ε` and `Real.exp (-ε)`; in R22 `x` is `-ε`, and in R22 and
R23 `a` is `(1 - ε) ^ m`; in R24–R26 `x y` are exponents such as `Real.log ↑n` and `-(ε * ↑m)`, and in R25
`x` is `↑n` or `δ`; in R28 `a / c ≤ b` is `hm` (`a` is `Real.log ↑n + Real.log (1 / δ)`, `c` is `ε`,
`b` is `↑m`); in R31–R33 `p q` are `↑n` and `(1 - ε) ^ m`, then `1 - ε`, then `1` and `ε`. Every tactic
behaves the same way on both.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`, `have`, `exact` or `apply`. It says what changes
(**goal**, **context**, or **goal list**), lists the placeholders with their types, then shows the proof
state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : ℝ≥0∞ → Prop` or `P : ℝ → Prop`). The step changes only the part
  inside `P (…)`, wherever it sits. `G : Prop` is any goal; an entry that only adds a hypothesis shows
  the new hypothesis and leaves `⊢ G` alone, and `g : … → G` only finishes the example.
- "no goals" means the tactic closed the goal.
- Placeholders are written as Lean binders. `{α : Type} [MeasurableSpace α]` is any type with a
  σ-algebra (its measurable sets); `ℝ`, `Fin n` and `Bool` have one.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `ℝ≥0∞` | `ENNReal`, the numbers in `[0, ∞]`; measures take values here. Needs `open scoped ENNReal` to type |
| `μ s` | the measure (here: probability) of the set `s` |
| `(Measure.pi fun x => μ) E` | the probability of the event `E` about a sample `S : Fin m → X` of `m` iid draws from `μ` |
| `Set.univ.pi fun x => A` | the box of all `F` with `F i ∈ A` for every `i` |
| `{x \| p x}`, `sᶜ` | the set where `p` holds; the complement of `s` |
| `⋃ b ∈ s, T b` | the union of the sets `T b` over `b ∈ s` (a finset) |
| `{h ∈ H \| ε < err μ c h}` | `Finset.filter (fun h => ε < err μ c h) H`: the hypotheses with error above `ε`. With a variable predicate it prints `Finset.filter q s` |
| `s.card`, `↑s.card` | the number of elements of `s`, and that number cast into `ℝ≥0∞` or `ℝ` |
| `n • a` | `a + … + a`, `n` times; `nsmul_eq_mul` turns it into `↑n * a` |
| `1 - a` in `ℝ≥0∞` | truncated subtraction: `0` when `a ≥ 1` |
| `Real.exp x`, `Real.log x` | `e ^ x` and the natural log; `Real.log 0 = 0` |
| `ENNReal.ofReal p` | the real `p` as an element of `ℝ≥0∞` (negative `p` become `0`) |
| `↑m`, `↑n` | a natural number cast to `ℝ` (or `ℝ≥0∞`) |
| `n > 0` | the same as `0 < n`; R29's second case prints this way |
| `i_2` | Lean's rename of a bound `i` when the outer `∃ i` takes the name |

---

## Part 1 · `consistent_measure` (milestone)

Statement: `Pm {S | ∀ i, h (S i) = c (S i)} = μ {x | h x = c x} ^ m`. One fixed hypothesis agrees with
`c` at all `m` draws with probability `(probability of agreeing once) ^ m`, because the draws are
independent. Write the event as a box (R1), apply the box rule (R2), and turn the product into a power
(R3, R4).

**R1 · `ext F`, then `simp`** **closes** the set equality. `ext F` (E040) turns `s = t` into
`F ∈ s ↔ F ∈ t`; `simp` uses `Set.mem_univ_pi : F ∈ Set.univ.pi t ↔ ∀ i, F i ∈ t i` and
`Set.mem_setOf_eq`. Placeholders: `{k : ℕ} (A : Set α)`.

| Before | After `ext F` | After `simp` |
|---|---|---|
| `⊢ {F \| ∀ (i : Fin k), F i ∈ A} = Set.univ.pi fun x => A` | `⊢ F ∈ {F \| ∀ (i : Fin k), F i ∈ A} ↔ F ∈ Set.univ.pi fun x => A` | no goals |

**R2 · `rw [Measure.pi_pi]`** changes the **goal**. The lemma is
`Measure.pi_pi : Measure.pi μ (Set.univ.pi s) = ∏ i, μ i (s i)`: a product measure gives a box the
product of the factors' measures. It needs no measurability. Placeholders:
`{k : ℕ} (ν : Measure α) [IsProbabilityMeasure ν] (A : Set α)`.

| Before | After |
|---|---|
| `⊢ P ((Measure.pi fun x => ν) (Set.univ.pi fun x => A))` | `⊢ P (∏ i, ν A)` |

**R3 · `rw [Finset.prod_const]`** changes the **goal**: `∏ _i ∈ s, a = a ^ s.card` (M101).
Placeholders: `{k : ℕ} (a : ℝ≥0∞)`.

| Before | After |
|---|---|
| `⊢ P (∏ _i, a)` | `⊢ P (a ^ Finset.univ.card)` |

**R4 · `rw [Finset.card_univ]`, then `rw [Fintype.card_fin]`** change the **goal**: the number of
elements of `Fin k` is `k`. Placeholders: `{k : ℕ} (a : ℝ≥0∞)`.

| Before | After `Finset.card_univ` | After `Fintype.card_fin` |
|---|---|---|
| `⊢ P (a ^ Finset.univ.card)` | `⊢ P (a ^ Fintype.card (Fin k))` | `⊢ P (a ^ k)` |

**W1: a box of three draws.** `have e` by R1, then one `rw [e, Measure.pi_pi, Finset.prod_const,
Finset.card_univ, Fintype.card_fin]` (R2–R4) closes the goal:

| Before | After `have e : … := by ext F; simp` |
|---|---|
| `⊢ (Measure.pi fun x => ν) {F \| ∀ (i : Fin 3), F i ∈ A} = ν A ^ 3` | `e : {F \| ∀ (i : Fin 3), F i ∈ A} = Set.univ.pi fun x => A ⊢ (Measure.pi fun x => ν) {F \| ∀ (i : Fin 3), F i ∈ A} = ν A ^ 3` |

---

## Part 2 · `agree_le` (milestone)

Statement: `ε < err μ c h → μ {x | h x = c x} ≤ 1 - ε`. A hypothesis with error above `ε` agrees with
`c` on one draw with probability at most `1 - ε`. First prove `e : err μ c h = 1 - μ {x | h x = c x}`
(R5, R6), then a two-step `calc` (R9): cancel `1 - (1 - a)` (R7) and subtract the smaller `ε` (R8).

**R5 · `rw [← prob_compl_eq_one_sub hA]`** changes the **goal**. The lemma (E095) is
`prob_compl_eq_one_sub : MeasurableSet s → μ sᶜ = 1 - μ s`; right to left it turns `1 - ν A` back into
the measure of the complement. This is where measurability (`hH`, `hm`) is used. Placeholders:
`(ν : Measure α) [IsProbabilityMeasure ν] (A : Set α) (hA : MeasurableSet A)`.

| Before | After |
|---|---|
| `⊢ P (1 - ν A)` | `⊢ P (ν Aᶜ)` |

**R6 · `rfl`** **closes** `ν {x | f x = g x}ᶜ = ν {x | f x ≠ g x}`. `Sᶜ` is by definition
`{x | x ∉ S}`, and `a ≠ b` is by definition `¬ a = b`, so both sides are the same term. In the exercise
the goal after R5 is `err μ c h = μ {x | h x = c x}ᶜ`, and `rfl` also unfolds `err`. Placeholders:
`(ν : Measure α) (f g : α → Bool)`.

| Before | After |
|---|---|
| `⊢ ν {x \| f x = g x}ᶜ = ν {x \| f x ≠ g x}` | no goals |

**R7 · `rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]`** changes the **goal**. The lemma is
`ENNReal.sub_sub_cancel : a ≠ ∞ → b ≤ a → a - (a - b) = b`. Subtraction in `ℝ≥0∞` is truncated, so the
cancellation needs `b ≤ a`; `prob_le_one : μ s ≤ 1` (E095) gives it. `ENNReal.one_ne_top : 1 ≠ ∞`.
Placeholders: `(ν : Measure α) [IsProbabilityMeasure ν] (A : Set α)`.

| Before | After |
|---|---|
| `⊢ P (1 - (1 - ν A))` | `⊢ P (ν A)` |

**R8 · `tsub_le_tsub_left hab c`** **closes** `c - b ≤ c - a` from `hab : a ≤ b`: subtracting more
gives less. `hlt.le` turns `hlt : a < b` into `a ≤ b`. Placeholders: `(a b c : ℝ≥0∞)`.

| Before | After `exact tsub_le_tsub_left hlt.le c` |
|---|---|
| `hlt : a < b ⊢ c - b ≤ c - a` | no goals |

**R9 · `calc`** **closes** `a ≤ c` from a chain of steps (E020). Each step is `_ = e := proof` or
`_ ≤ e := proof`, and `_` is the right side of the step above; mixing `=` and `≤` gives `≤`. A proof
written `by …` goes on the next lines, indented under its step. Placeholders: `(a b c : ℝ≥0∞)`.

| Before | After |
|---|---|
| `h1 : a = b, h2 : b ≤ c ⊢ a ≤ c` | no goals |

**W2: from `ε ≤ ν Aᶜ` (not `<`) to `ν A ≤ 1 - ε`.** R5 forwards (`rw [prob_compl_eq_one_sub hA] at hε`),
then a `calc`: `ν A = 1 - (1 - ν A)` by R7, and `_ ≤ 1 - ε` by R8 with `hε` itself (no `.le`).

| Before | After `rw [prob_compl_eq_one_sub hA] at hε` |
|---|---|
| `hε : ε ≤ ν Aᶜ ⊢ ν A ≤ 1 - ε` | `hε : ε ≤ 1 - ν A ⊢ ν A ≤ 1 - ε` |

---

## Part 3 · `bad_subset` (milestone)

Statement: `Bad μ c H ε ⊆ ⋃ h ∈ H.filter (fun h => ε < err μ c h), {S | ∀ i, h (S i) = c (S i)}`.
A bad sample has a witness `h`, and that `h` is one of the filtered hypotheses. Take the sample and the
witness (R10, R11), turn the union into `∃` (R12), and give the witness (R13).

**R10 · `intro F hF`** changes the **goal and the context**: `s ⊆ t` means `∀ F, F ∈ s → F ∈ t`.
Placeholders: `(s t : Set α)`.

| Before | After |
|---|---|
| `⊢ s ⊆ t` | `F : α, hF : F ∈ s ⊢ F ∈ t` |

**R11 · `obtain ⟨b, hb, h1, h2⟩ := hF`** changes the **context**. Membership in `{F | p F}` is by
definition `p F`, so `obtain` takes the `∃` and the `∧` apart without a rewrite. `∃ b ∈ s, …` is
`∃ b, b ∈ s ∧ …`, hence four names. The same holds in reverse: to prove `S ∈ {S | ∀ i, …}`, give the
`∀ i, …` proof directly. Placeholders: `{β : Type} (s : Finset β) (Q : β → Prop) (R : β → α → Prop) (F : α)`.

| Before | After |
|---|---|
| `hF : F ∈ {F \| ∃ b ∈ s, Q b ∧ R b F} ⊢ G` | `b : β, hb : b ∈ s, h1 : Q b, h2 : R b F ⊢ G` |
| `h : ∀ (i : Fin k), F i ∈ A ⊢ F ∈ {F \| ∀ (i : Fin k), F i ∈ A}` | no goals (`exact h`) |

**R12 · `simp only [Set.mem_iUnion]`** changes the **goal**. `⋃ b ∈ s, T b` is two nested unions (over
`b`, then over proofs of `b ∈ s`), so membership becomes two nested `∃`; the anonymous constructor
`⟨b, hb, hF⟩` fills both. Lean renames the bound variable to `i`. Placeholders:
`{β : Type} (s : Finset β) (T : β → Set α) (F : α) (P : Prop → Prop)`.

| Before | After |
|---|---|
| `⊢ P (F ∈ ⋃ b ∈ s, T b)` | `⊢ P (∃ i, ∃ (_ : i ∈ s), F ∈ T i)` |

**R13 · `Finset.mem_filter`** is the lemma `a ∈ Finset.filter q s ↔ a ∈ s ∧ q a`. Prove membership with
`Finset.mem_filter.mpr ⟨ha, hq⟩`; read it with `rw [Finset.mem_filter] at hh`, which changes the
**context**. Placeholders: `{β : Type} (s : Finset β) (q : β → Prop) [DecidablePred q] (a : β)`
(`DecidablePred q`: Lean can compute `q`; the exercise's filter has it by classical logic).

| Before | After |
|---|---|
| `⊢ a ∈ Finset.filter q s` | no goals (`exact Finset.mem_filter.mpr ⟨ha, hq⟩`) |
| `hh : a ∈ Finset.filter q s ⊢ G` | `hh : a ∈ s ∧ q a ⊢ G` (`rw [Finset.mem_filter] at hh`) |

In the exercise, after R12 the goal is
`∃ i, ∃ (_ : i ∈ {h ∈ H | ε < err μ c h}), S ∈ {S | ∀ (i_2 : Fin m), i (S i_2) = c (S i_2)}`, and
`exact ⟨h, Finset.mem_filter.mpr ⟨hH, hε⟩, hc⟩` closes it.

---

## Part 4 · `prob_bad_le_card_mul_pow` (A)

Statement: `Pm (Bad μ c H ε) ≤ ↑H.card * (1 - ε) ^ m`, for every `ε : ℝ≥0∞`. Prove the three milestones
first. Then one `calc` (R9) with four steps: the subset (R15 with `bad_subset`), the union bound (R16),
each term at most `(1 - ε) ^ m` (R17, then `consistent_measure`, `agree_le` and R21), and fewer bad
hypotheses than hypotheses (R18, R19, R14).

**R14 · `Finset.filter_subset q s`** **closes** `Finset.filter q s ⊆ s`. Placeholders:
`{β : Type} (s : Finset β) (q : β → Prop) [DecidablePred q]`.

| Before | After |
|---|---|
| `⊢ Finset.filter q s ⊆ s` | no goals |

**R15 · `measure_mono hst`** **closes** `ν s ≤ ν t` from `hst : s ⊆ t` (E095). As a `calc` step:
`_ ≤ Pm (⋃ …) := measure_mono (bad_subset μ c H ε)`. Placeholders: `(ν : Measure α) (s t : Set α)`.

| Before | After |
|---|---|
| `hst : s ⊆ t ⊢ ν s ≤ ν t` | no goals |

**R16 · `measure_biUnion_finset_le s T`** **closes** `ν (⋃ b ∈ s, T b) ≤ ∑ b ∈ s, ν (T b)`: the union
bound for finitely many sets, with no measurability needed (M080 proved the two-set case by hand).
Placeholders: `{β : Type} (ν : Measure α) (s : Finset β) (T : β → Set α)`.

| Before | After |
|---|---|
| `⊢ ν (⋃ b ∈ s, T b) ≤ ∑ b ∈ s, ν (T b)` | no goals |

**R17 · `apply Finset.sum_le_card_nsmul`** changes the **goal**. The lemma is
`Finset.sum_le_card_nsmul s f n : (∀ x ∈ s, f x ≤ n) → s.sum f ≤ s.card • n`: if every term is at most
`r`, the sum is at most `s.card` copies of `r`. Placeholders:
`{β : Type} (s : Finset β) (f : β → ℝ≥0∞) (r : ℝ≥0∞)`.

| Before | After |
|---|---|
| `⊢ ∑ b ∈ s, f b ≤ s.card • r` | `⊢ ∀ x ∈ s, f x ≤ r` |

In the exercise the goal becomes
`∀ x ∈ {h ∈ H | ε < err μ c h}, (Measure.pi fun x => μ) {S | ∀ (i : Fin m), x (S i) = c (S i)} ≤ (1 - ε) ^ m`.
After `intro h hh` and R13 on `hh`, `rw [consistent_measure]` leaves
`μ {x | h x = c x} ^ m ≤ (1 - ε) ^ m`, which is R21 applied to `agree_le`.

**R18 · `rw [nsmul_eq_mul]`** changes the **goal**: `n • a = ↑n * a` (M080). Placeholders:
`(n : ℕ) (a : ℝ≥0∞)`.

| Before | After |
|---|---|
| `⊢ P (n • a)` | `⊢ P (↑n * a)` |

**R19 · `gcongr`** changes the **goal**. On `↑(Finset.filter q s).card * a ≤ ↑s.card * a` it strips the
common factor `a`, then keeps going through the cast and through `Finset.card` (a smaller finset has
fewer elements), down to `⊆`. If `h : s' ⊆ s` is already a hypothesis, `gcongr` uses it and closes the
goal itself. Placeholders: `{β : Type} (s : Finset β) (q : β → Prop) [DecidablePred q] (a : ℝ≥0∞)`.

| Before | After |
|---|---|
| `⊢ ↑(Finset.filter q s).card * a ≤ ↑s.card * a` | `⊢ Finset.filter q s ⊆ s` |

**W3: the union bound with every set of measure at most `r`.** A three-step `calc`: R16, then R17 and
`exact hT`, then R18 closes `_ = ↑s.card * r`.

| Before |
|---|
| `hT : ∀ b ∈ s, ν (T b) ≤ r ⊢ ν (⋃ b ∈ s, T b) ≤ ↑s.card * r` |

---

## Part 5 · `one_sub_pow_le_exp` (milestone)

Statement: `ε ≤ 1 → (1 - ε) ^ m ≤ Real.exp (-(ε * ↑m))`. Take `1 - ε ≤ exp (-ε)` (R20), raise both
sides to the power `m` (R21; the base is `≥ 0` because `ε ≤ 1`), turn the power of `exp` into `exp` of a
product (R22), and match the exponent with a `ring` identity (R23).

**R20 · `Real.one_sub_le_exp_neg x`** is a **term** that adds to the **context**:
`1 - x ≤ Real.exp (-x)` for every real `x` (the tangent line of `e^{-x}` at `0` lies below it).
Placeholders: `(x : ℝ)`.

| Before | After `have h := Real.one_sub_le_exp_neg x` |
|---|---|
| `⊢ G` | `h : 1 - x ≤ Real.exp (-x) ⊢ G` |

**R21 · `pow_le_pow_left₀ ha hab n`** is a **term**: `0 ≤ a → a ≤ b → a ^ n ≤ b ^ n`. Raising to a power
keeps `≤` only for a nonnegative base, hence `ha`. In `ℝ≥0∞` every element is `≥ 0`, and `zero_le`
(no arguments) proves it. The old name `pow_le_pow_left` no longer exists. Placeholders:
`(a b : ℝ) (n : ℕ)`, or `(a b : ℝ≥0∞)`.

| Before | After `have h := pow_le_pow_left₀ ha hab n` |
|---|---|
| `ha : 0 ≤ a, hab : a ≤ b ⊢ G` | `h : a ^ n ≤ b ^ n ⊢ G` |
| `hab : a ≤ b ⊢ a ^ n ≤ b ^ n` | no goals (`exact pow_le_pow_left₀ zero_le hab n`, in `ℝ≥0∞`) |

**R22 · `rw [← Real.exp_nat_mul] at h`** changes the **context**. The lemma is
`Real.exp_nat_mul : Real.exp (↑n * x) = Real.exp x ^ n`; right to left, in `h`. Placeholders:
`(x a : ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `h : a ≤ Real.exp x ^ n ⊢ G` | `h : a ≤ Real.exp (↑n * x) ⊢ G` |

**R23 · `rwa [show -(x * y) = y * -x by ring]`** changes the **goal** and **closes** it. `show e₁ = e₂ by
ring` builds the identity on the spot; `rw` rewrites the goal with it, and `rwa` then finishes with a
hypothesis that now matches exactly. Placeholders: `(x y a : ℝ)`.

| Before | After |
|---|---|
| `h : a ≤ Real.exp (y * -x) ⊢ a ≤ Real.exp (-(x * y))` | no goals |

---

## Part 6 · `sample_size_suffices` (B)

Statement: for `0 < ε < 1`, `0 < δ` and `(Real.log ↑n + Real.log (1 / δ)) / ε ≤ ↑m`,
`↑n * (1 - ε) ^ m ≤ δ`. Prove `one_sub_pow_le_exp` first. Split on `n = 0` (R29). For `n > 0`, clear the
division in `hm` (R28) and apply the log rules to it (R27), then a four-step `calc` (R9):
`(1 - ε) ^ m ≤ exp (-(ε m))` under the factor `↑n` (R30), `↑n * exp (-(ε m)) = exp (log ↑n - ε m)`
(R24, R25), compare exponents (R26, then `linarith`), and `exp (log δ) = δ` (R25).

**R24 · `rw [Real.exp_add]`** changes the **goal**: `Real.exp (x + y) = Real.exp x * Real.exp y`.
Write `rw [sub_eq_add_neg]` first to turn `a - b` into `a + -b`. Placeholders: `(x y : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (Real.exp (x + y))` | `⊢ P (Real.exp x * Real.exp y)` |

**R25 · `rw [Real.exp_log hx]`** changes the **goal**: `0 < x → Real.exp (Real.log x) = x`. Without
`0 < x` it is false (`Real.log 0 = 0`), so for `↑n` you need `hn' : (0 : ℝ) < ↑n` from
`exact_mod_cast hn` (E063). Placeholders: `(x : ℝ) (hx : 0 < x)`.

| Before | After |
|---|---|
| `⊢ P (Real.exp (Real.log x))` | `⊢ P x` |

**R26 · `rw [Real.exp_le_exp]`** changes the **goal**: `Real.exp x ≤ Real.exp y ↔ x ≤ y`. Placeholders:
`(x y : ℝ)`.

| Before | After |
|---|---|
| `⊢ Real.exp x ≤ Real.exp y` | `⊢ x ≤ y` |

**R27 · `rw [one_div] at h`, then `rw [Real.log_inv] at h`** change the **context**: `1 / d = d⁻¹` and
`Real.log d⁻¹ = -Real.log d`. Placeholders: `(d a : ℝ)`.

| Before | After `one_div` | After `Real.log_inv` |
|---|---|---|
| `h : a ≤ Real.log (1 / d) ⊢ G` | `h : a ≤ Real.log d⁻¹ ⊢ G` | `h : a ≤ -Real.log d ⊢ G` |

**R28 · `(div_le_iff₀ hc).mp h`** is a **term** that adds to the **context**:
`div_le_iff₀ : 0 < c → (a / c ≤ b ↔ a ≤ b * c)`, and `.mp` uses the `→` direction. Placeholders:
`(a b c : ℝ) (hc : 0 < c)`.

| Before | After `have h' := (div_le_iff₀ hc).mp h` |
|---|---|
| `h : a / c ≤ b ⊢ G` | `h' : a ≤ b * c ⊢ G` |

**R29 · `rcases Nat.eq_zero_or_pos n with hn | hn`** changes the **goal list**:
`Nat.eq_zero_or_pos n : n = 0 ∨ n > 0`. With `n = 0` (an empty class), `subst hn` and `simp` leave
`0 ≤ δ`, which `linarith` closes from `hδ`. Placeholders: `(n : ℕ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P n` | `hn : n = 0 ⊢ P n`, `hn : n > 0 ⊢ P n` |

**R30 · `gcongr`** changes the **goal**: `↑n * a ≤ ↑n * b` → `a ≤ b`. It proves `0 ≤ ↑n` itself. If
`a ≤ b` is already a hypothesis it closes the goal; otherwise the goal `a ≤ b` is left for you.
Placeholders: `(n : ℕ) (a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ ↑n * a ≤ ↑n * b` | `⊢ a ≤ b` |

**W4: two hypotheses instead of `n`.** R28, R27, then a `calc`: `2 * Real.exp (-(ε * ↑m)) =
Real.exp (Real.log 2 - ε * ↑m)` by `sub_eq_add_neg`, R24 and R25 (`0 < 2` by `norm_num`); R26 and
`linarith`; R25.

| Before | After R28 | After R27 |
|---|---|---|
| `hm : (Real.log 2 + Real.log (1 / δ)) / ε ≤ ↑m ⊢ 2 * Real.exp (-(ε * ↑m)) ≤ δ` | `hm' : Real.log 2 + Real.log (1 / δ) ≤ ↑m * ε ⊢ 2 * Real.exp (-(ε * ↑m)) ≤ δ` | `hm' : Real.log 2 + -Real.log δ ≤ ↑m * ε ⊢ 2 * Real.exp (-(ε * ↑m)) ≤ δ` |

---

## Part 7 · `ofReal_bound` (milestone)

Statement: `0 ≤ ε ≤ 1 → ↑n * (1 - ENNReal.ofReal ε) ^ m = ENNReal.ofReal (↑n * (1 - ε) ^ m)`. One `rw`
chain on the right side, from the outside in: R31, R32, R33, R34. The last rewrite closes the goal.

**R31 · `rw [ENNReal.ofReal_mul hp]`** changes the **goal**:
`0 ≤ p → ENNReal.ofReal (p * q) = ENNReal.ofReal p * ENNReal.ofReal q`. `(by positivity)` proves
`0 ≤ ↑n`. Placeholders: `(p q : ℝ) (hp : 0 ≤ p)`.

| Before | After |
|---|---|
| `⊢ P (ENNReal.ofReal (p * q))` | `⊢ P (ENNReal.ofReal p * ENNReal.ofReal q)` |

**R32 · `rw [ENNReal.ofReal_pow hp]`** changes the **goal**:
`0 ≤ p → ENNReal.ofReal (p ^ n) = ENNReal.ofReal p ^ n`. For `p = 1 - ε`, `(by linarith)` proves it.
Placeholders: `(p : ℝ) (n : ℕ) (hp : 0 ≤ p)`.

| Before | After |
|---|---|
| `⊢ P (ENNReal.ofReal (p ^ n))` | `⊢ P (ENNReal.ofReal p ^ n)` |

**R33 · `rw [ENNReal.ofReal_sub p hq]`** changes the **goal**:
`0 ≤ q → ENNReal.ofReal (p - q) = ENNReal.ofReal p - ENNReal.ofReal q` (the right side is truncated
subtraction in `ℝ≥0∞`). Placeholders: `(p q : ℝ) (hq : 0 ≤ q)`.

| Before | After |
|---|---|
| `⊢ P (ENNReal.ofReal (p - q))` | `⊢ P (ENNReal.ofReal p - ENNReal.ofReal q)` |

**R34 · `rw [ENNReal.ofReal_one]`, then `rw [ENNReal.ofReal_natCast]`** change the **goal**:
`ENNReal.ofReal 1 = 1` and `ENNReal.ofReal ↑n = ↑n`. Placeholders: `(n : ℕ)`, with
`P : ℝ≥0∞ → ℝ≥0∞ → Prop`.

| Before | After `ofReal_one` | After `ofReal_natCast` |
|---|---|---|
| `⊢ P (ENNReal.ofReal 1) (ENNReal.ofReal ↑n)` | `⊢ P 1 (ENNReal.ofReal ↑n)` | `⊢ P 1 ↑n` |

**W5: the transfer without the factor `n`.** `rw [ENNReal.ofReal_pow (by linarith),
ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one]` (R32, R33, R34) closes:

```lean-goal
⊢ (1 - ENNReal.ofReal ε) ^ m = ENNReal.ofReal ((1 - ε) ^ m)
```

---

## Part 8 · `pac_guarantee` (C)

Statement: with `0 < ε < 1`, `0 < δ` and `(Real.log ↑H.card + Real.log (1 / δ)) / ε ≤ ↑m`,
`Pm (Bad μ c H (ENNReal.ofReal ε)) ≤ ENNReal.ofReal δ`. Use the theorems above in a three-step `calc`
(R9): (A) at `ENNReal.ofReal ε`, then `ofReal_bound` with `n = H.card`, then (B) moved into `ℝ≥0∞`
by R35.

**R35 · `ENNReal.ofReal_le_ofReal h`** **closes** `ENNReal.ofReal p ≤ ENNReal.ofReal q` from
`h : p ≤ q`. Placeholders: `(p q : ℝ)`.

| Before | After |
|---|---|
| `h : p ≤ q ⊢ ENNReal.ofReal p ≤ ENNReal.ofReal q` | no goals |

---

## Traps

- Subtraction in `ℝ≥0∞` is truncated: `linarith` and `ring` do not work there. Use the named lemmas
  (`ENNReal.sub_sub_cancel`, `tsub_le_tsub_left`), each with its side condition (R7, R8).
- `prob_compl_eq_one_sub` needs `MeasurableSet` of the set whose complement you take. `hH` gives it for
  the agreement set `{x | h x = c x}`, so take the complement of that set (R5), not of the error set.
- After R5 the goal mentions `{x | h x = c x}ᶜ`, not `{x | h x ≠ c x}`; they are equal by definition and
  `rfl` closes it (R6).
- `pow_le_pow_left` no longer exists; write `pow_le_pow_left₀` (R21).
- `Real.exp_log` needs `0 < x`. With `n = 0`, `Real.log 0 = 0` and the rule fails; that is why (B) splits
  on `n = 0` first (R29). The `n = 0` case is not vacuous: `0 * … ≤ δ` still needs `hδ`.
- `rw [Real.exp_nat_mul]` without `←` looks for `Real.exp (↑n * x)`, which `h` does not contain (R22).
- `gcongr` goes deeper than one step: on the last `calc` step of (A) it goes all the way to
  `{h ∈ H | ε < err μ c h} ⊆ H` (R19).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the agreement event is a box | `ext S` then `simp` | R1 |
| measure of a box | `rw [Measure.pi_pi]` | R2 |
| `∏ _i, a → a ^ Finset.univ.card → a ^ m` | `rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]` | R3, R4 |
| `1 - μ A → μ Aᶜ` | `rw [← prob_compl_eq_one_sub hA]` | R5 |
| `{x \| f x = g x}ᶜ` is `{x \| f x ≠ g x}` | `rfl` | R6 |
| `1 - (1 - μ A) → μ A` | `rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]` | R7 |
| `c - b ≤ c - a` from `a < b` | `tsub_le_tsub_left hlt.le c` | R8 |
| a chain of `=` and `≤` | `calc a = b := … _ ≤ c := …` | R9 |
| start a subset proof | `intro S hS` | R10 |
| take a bad sample apart | `obtain ⟨h, hH, hε, hc⟩ := hS` | R11 |
| union membership → `∃` | `simp only [Set.mem_iUnion]` | R12 |
| filter membership | `Finset.mem_filter.mpr ⟨hH, hε⟩`, `rw [Finset.mem_filter] at hh` | R13 |
| `filter ⊆` the finset | `Finset.filter_subset _ _` | R14 |
| `ν s ≤ ν t` from `s ⊆ t` | `measure_mono hst` | R15 |
| the finite union bound | `measure_biUnion_finset_le _ _` | R16 |
| sum ≤ card • bound | `apply Finset.sum_le_card_nsmul` | R17 |
| `n • a → ↑n * a` | `rw [nsmul_eq_mul]` | R18 |
| `↑B.card * a ≤ ↑H.card * a` → `B ⊆ H` | `gcongr` | R19 |
| `1 - ε ≤ exp (-ε)` | `Real.one_sub_le_exp_neg ε` | R20 |
| raise `a ≤ b` to the power `m` | `pow_le_pow_left₀ ha hab m` (`zero_le` in `ℝ≥0∞`) | R21 |
| `exp x ^ n → exp (↑n * x)` in `h` | `rw [← Real.exp_nat_mul] at h` | R22 |
| match an exponent and close | `rwa [show -(ε * m) = m * -ε by ring]` | R23 |
| `exp (x + y) → exp x * exp y` | `rw [sub_eq_add_neg, Real.exp_add]` | R24 |
| `exp (log x) → x` | `rw [Real.exp_log hx]` | R25 |
| `exp x ≤ exp y → x ≤ y` | `rw [Real.exp_le_exp]` | R26 |
| `log (1 / δ) → -log δ` in `h` | `rw [one_div, Real.log_inv] at h` | R27 |
| clear a division in `a / ε ≤ b` | `(div_le_iff₀ hε).mp hm` | R28 |
| split `n = 0` / `n > 0` | `rcases Nat.eq_zero_or_pos n with hn \| hn` | R29 |
| drop a common factor `↑n` | `gcongr` | R30 |
| `ofReal (p * q)`, `ofReal (p ^ m)`, `ofReal (p - q)` | `rw [ENNReal.ofReal_mul hp, ENNReal.ofReal_pow hp, ENNReal.ofReal_sub _ hq]` | R31–R33 |
| `ofReal 1`, `ofReal ↑n` | `rw [ENNReal.ofReal_one, ENNReal.ofReal_natCast]` | R34 |
| move `p ≤ q` into `ℝ≥0∞` | `ENNReal.ofReal_le_ofReal h` | R35 |
| see the state | infoview | |
