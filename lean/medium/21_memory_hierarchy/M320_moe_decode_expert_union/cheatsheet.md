# M320 · MoE decode reads the union of routed experts: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033, in particular `calc`, `intro` and `obtain`), E166 (the
roofline model) and M319 (`kTime`, and the `calc` that bounds a quotient by a `max`; R15–R21 here
repeat M319's R2–R7 and R9). **New here:** finite sets (`Finset`): the set of all elements `Finset.univ`, unions of a
family `s.biUnion t`, sizes `s.card` and the three size bounds `card_le_card`, `card_biUnion_le`,
`card_le_univ`; elements of `Fin n`; and moving a natural-number inequality into `ℝ`
(`Nat.cast_le`).

**The model.** A machine has peak compute `P` (flop/s) and memory bandwidth `β` (byte/s). A kernel that
does `F` flops and moves `Q` bytes takes `kTime P β F Q = max (F / P) (Q / β)` seconds (M319): compute
and transfer overlap, the slower one sets the time. All quantities are real numbers, never floats.

A **mixture-of-experts (MoE)** layer has `E` experts, the feed-forward blocks numbered `0, …, E - 1`
(the type `Fin E`), each `e` bytes of weights, plus `shared` bytes (attention, embeddings, a shared
expert) that every token uses. A router sends each token to `topK` of the experts. One **decode
step** for a batch of `b` tokens (one per sequence) routes token `t : Fin b` to the set
`route t : Finset (Fin E)`. The step reads the shared bytes once and **each expert that at least one
token needs, once**: the read set is the union `readSet route = ⋃ₜ route t`. So the step moves
`shared + |readSet route| * e` bytes, and does `2 * A * b` flops (`A` active parameters per token).
KV-cache bytes are left out of this model. Throughput is `b / moeStepTime`.

- Part 1: `topK ≤ |readSet route| ≤ min (b * topK) E`. One token alone needs `topK` experts; the
  whole batch needs at most `b * topK`, and never more than all `E`.
- Part 2, the **active-parameter bound**: tokens/s ≤ `β * b / (shared + topK * e)`. However the
  tokens are routed, a step cannot go faster than reading one token's experts. The theorem assumes
  `0 < b` only so that Part 1 applies; at `b = 0` both sides are `0`.
- Part 3, **dense equivalence**: once the batch is large enough that every expert is some token's
  choice, the step reads all `E` experts, and its throughput is exactly that of a dense layer of
  `shared + E * e` bytes, `b / kTime P β (2 * A * b) (shared + E * e)`. With Part 2's `calc` this
  gives the dense bound tokens/s ≤ `β * b / (shared + E * e)`. At large batch an MoE saves flops but
  no bandwidth.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`, `apply`, `have` or `exact`. It says what changes
(**goal**, **context**, or **goal list**), lists the placeholders with their types, then shows the
proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` in an entry is "the rest of your goal" (`P : ℝ → Prop`), **not** the peak `P` of the exercise.
  The step changes only the part inside `P (…)`, wherever it sits in a larger goal.
- `G : Prop` is a goal the entry leaves alone (the entry adds a hypothesis), and `g` a hypothesis
  that finishes the example once the new fact is there.
- "closes" means the tactic leaves no goal.
- `{α : Type}`, `{ι : Type}` are any types. `[DecidableEq α]` asks that equality on `α` can be
  decided, which unions of finite sets need (`Fin n`, `ℕ` qualify). `[Fintype α]` asks that `α` be a
  finite type (`Fin n`). `[LinearOrder α]` asks that any two elements compare (`ℕ`, `ℝ`).
- The guide's `pair i = {i, i + 3}` and `single i = {i}` (families indexed by `Fin 3`) play the role
  of `route`; E166's `perUnit x n = x / n` and `capped c x = min c (x + 1)` play the nested
  definitions.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `P`, `β` | peak compute (flop/s) and memory bandwidth (byte/s) of the machine |
| `b`, `E`, `topK` | batch size (tokens per step), number of experts, experts per token |
| `shared`, `e`, `A` | bytes every token uses, bytes per expert, active parameters per token |
| `Fin n` | the numbers `0, …, n - 1`; `⟨0, hb⟩` is the element `0`, which needs `hb : 0 < b` |
| `Finset α` | a finite set of elements of `α` |
| `route t` | the experts token `t` is sent to |
| `Finset.univ` | the set of all elements of a finite type, e.g. all `b` tokens or all `E` experts |
| `s.biUnion t` | the union of the sets `t a` over `a ∈ s`; `Finset.univ.biUnion route` is the read set |
| `s.card` | the number of elements of `s` |
| `Fintype.card (Fin n)` | the number of elements of the type `Fin n`, which is `n` (R11) |
| `∑ a, f a` | the sum over all `a` of the finite type: `∑ a ∈ Finset.univ, f a` |
| `∃ a ∈ s, Q a` | there is an `a` with `a ∈ s` and `Q a` |
| `↑b`, `↑topK`, `↑(readSet route).card` | a natural number cast into `ℝ` |
| `min x y`, `max x y` | the smaller, the larger of the two |
| `case left`, `case right` | the two sides of an `∧` after `constructor` |
| `case right.h₁`, `case h₂` | the two goals of `apply le_min` inside the `right` goal of `constructor` (Lean prefixes only the first) |
| `case calc_1`, … | the steps of a `calc` written with `?_` |

---

## Part 1 · `readSet_card`

Statement: if `0 < b` and every token is routed to exactly `topK` experts (`hk`), then
`topK ≤ (readSet route).card ∧ (readSet route).card ≤ min (b * topK) E`. After `rw [readSet]` (R1)
the read set shows as `Finset.univ.biUnion route`. Split the `∧` with `constructor`, the `min` with
R2, and prove each of the three bounds with one size lemma put into the context by `have h := …`,
one rewrite of `h`, and `exact h`.

**R1 · `rw [D₁, D₂]`** changes the **goal**: each defined name, applied to all its arguments, is replaced
by its body, outermost first. An inner name only appears after the outer one is unfolded. Placeholders:
`(y c x : ℝ)`, with the guide's `perUnit` and `capped`.

| Before | After `rw [perUnit, capped]` |
|---|---|
| `⊢ P (perUnit y (capped c x))` | `⊢ P (y / min c (x + 1))` |

**R2 · `apply le_min`** changes the **goal list**. The lemma is `le_min : a ≤ b → a ≤ c → a ≤ min b c`:
to be below a minimum, be below both. Placeholders: `(a b c : ℕ)`.

| Before | After |
|---|---|
| `⊢ a ≤ min b c` | `⊢ a ≤ b`, `⊢ a ≤ c` |

### The lower bound: one token's experts

**R3 · `Finset.mem_univ x`** **closes** `x ∈ Finset.univ`: every element of a finite type is in
`Finset.univ`. Placeholders: `(n : ℕ) (x : Fin n)`.

| Before | After |
|---|---|
| `⊢ x ∈ Finset.univ` | closes |

**R4 · `⟨0, hn⟩ : Fin n`** builds the element `0` of `Fin n`. An element of `Fin n` is a number with a
proof that it is below `n`; `Fin 0` is empty, so writing `0` alone fails. Placeholders:
`(n : ℕ) (hn : 0 < n)`, `(P : Fin n → Prop)`.

| Before | After `exact h ⟨0, hn⟩` |
|---|---|
| `h : ∀ (i : Fin n), P i ⊢ P ⟨0, hn⟩` | closes |

**R5 · `Finset.subset_biUnion_of_mem t ha`** changes the **context**. The lemma is
`Finset.subset_biUnion_of_mem t : a ∈ s → t a ⊆ s.biUnion t`: a member of the family lies inside the
union. Placeholders: `{ι α : Type} [DecidableEq α] (s : Finset ι) (t : ι → Finset α) (a : ι)` and
`ha : a ∈ s`.

| Before | After `have h := Finset.subset_biUnion_of_mem t ha` |
|---|---|
| `⊢ G` | `h : t a ⊆ s.biUnion t ⊢ G` |

**R6 · `Finset.card_le_card hst`** changes the **context**. The lemma is
`Finset.card_le_card : s ⊆ t → s.card ≤ t.card`: a subset has at most as many elements. Placeholders:
`{α : Type} (s t : Finset α)` and `hst : s ⊆ t`. R3 → R5 → R6 nest into one term:
`Finset.card_le_card (Finset.subset_biUnion_of_mem t (Finset.mem_univ a))`.

| Before | After `have h := Finset.card_le_card hst` |
|---|---|
| `⊢ G` | `h : s.card ≤ t.card ⊢ G` |

**R7 · `rw [hf] at h`** changes the **context**: with `hf : ∀ i, f i = c`, the first `f a` in `h` becomes
`c` (`rw` picks the `i` by itself). Without `at h` it rewrites the goal. Placeholders:
`{ι : Type} (f : ι → ℕ) (c m : ℕ) (a : ι)`.

| Before | After |
|---|---|
| `h : f a ≤ m ⊢ c ≤ m` | `h : c ≤ m ⊢ c ≤ m` |

**W1 · the union of the three `pair`s has at least 2 elements** (guide W1). `have h :=` with
R3 → R5 → R6 on index `0`, then R7 with `hp : ∀ i, (pair i).card = 2`:

| Before | After `have h := …` | After `rw [hp] at h` |
|---|---|---|
| `⊢ 2 ≤ (Finset.univ.biUnion pair).card` | `h : (pair 0).card ≤ (Finset.univ.biUnion pair).card ⊢ 2 ≤ (Finset.univ.biUnion pair).card` | `h : 2 ≤ (Finset.univ.biUnion pair).card ⊢ 2 ≤ (Finset.univ.biUnion pair).card` |

In the exercise the index is `⟨0, hb⟩` (R4), since `Fin b` has no `0` of its own.

### The two upper bounds

**R8 · `Finset.card_biUnion_le`** changes the **context**. The lemma is
`Finset.card_biUnion_le : (s.biUnion t).card ≤ ∑ a ∈ s, (t a).card`: a union has at most the sum of
the sizes (fewer when sets overlap). Its `s` and `t` are implicit, so `have` must be told which union:
`have h := Finset.card_biUnion_le (s := s) (t := t)`. Placeholders:
`{ι α : Type} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)`.

| Before | After |
|---|---|
| `⊢ G` | `h : (s.biUnion t).card ≤ ∑ a ∈ s, (t a).card ⊢ G` |

**R9 · `simp [hf] at h`** changes the **context**: with `hf : ∀ i, f i = c`, a sum over all of `Fin n`
becomes `n * c`. `simp` rewrites every `f i` to `c` and then knows that a sum of `n` copies of `c` is
`n * c` (`Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`, `smul_eq_mul`). Placeholders:
`(n c m : ℕ) (f : Fin n → ℕ)`.

| Before | After |
|---|---|
| `h : m ≤ ∑ i, f i ⊢ m ≤ n * c` | `h : m ≤ n * c ⊢ m ≤ n * c` |

**W2 · at most `3 * 2` elements** (guide W2). R8 with `(s := Finset.univ) (t := pair)`, then R9 with
`hp`; `simp` also computes `3 * 2`:

| Before | After R8 | After R9 |
|---|---|---|
| `⊢ (Finset.univ.biUnion pair).card ≤ 6` | `h : (Finset.univ.biUnion pair).card ≤ ∑ a, (pair a).card ⊢ (Finset.univ.biUnion pair).card ≤ 6` | `h : (Finset.univ.biUnion pair).card ≤ 6 ⊢ (Finset.univ.biUnion pair).card ≤ 6` |

**R10 · `Finset.card_le_univ s`** changes the **context**. The lemma is
`Finset.card_le_univ s : s.card ≤ Fintype.card α`: no set has more elements than its type.
Placeholders: `{α : Type} [Fintype α] (s : Finset α)`.

| Before | After `have h := Finset.card_le_univ s` |
|---|---|
| `⊢ G` | `h : s.card ≤ Fintype.card α ⊢ G` |

For `s : Finset (Fin n)`, the one lemma `card_finset_fin_le s : s.card ≤ n` does R10 and R11 at once
(`exact?` finds it); the exercise's SKELETON uses R10, R11 because R11 comes back in Part 3.

**R11 · `rw [Fintype.card_fin] at h`** changes the **context**. The lemma is
`Fintype.card_fin : Fintype.card (Fin n) = n`. Placeholders: `(n m : ℕ)`.

| Before | After |
|---|---|
| `h : m ≤ Fintype.card (Fin n) ⊢ m ≤ n` | `h : m ≤ n ⊢ m ≤ n` |

---

## Part 2 · `tokensPerSec_le_active`

Statement: for `0 < b` and positive `β, shared, e`,
`moeTokensPerSec P β A shared e route ≤ β * ↑b / (shared + ↑topK * e)`. (`hb` is there for Part 1's
`(readSet_card route hb hk).1`; the bound itself also holds at `b = 0`.) First move Part 1's
`topK ≤ (readSet route).card` into `ℝ` and multiply it by `e` (R12–R14). Then unfold (R1, order
`moeTokensPerSec, moeStepTime, kTime`) and run M319's argument with one more step at the end: the goal is
`↑b / max (2 * A * ↑b / P) ((shared + ↑(readSet route).card * e) / β) ≤ β * ↑b / (shared + ↑topK * e)`.

### From ℕ to ℝ

**R12 · `Nat.cast_le.mpr h`** **closes** `↑m ≤ ↑n` (in `ℝ`) from `h : m ≤ n` (in `ℕ`). The lemma is
`Nat.cast_le : (↑m : ℝ) ≤ ↑n ↔ m ≤ n`, and `.mpr` reads it right to left. `exact_mod_cast h` does the
same. To get the ℕ fact from Part 1, take the first half of the `∧`: `(readSet_card route hb hk).1`.
Placeholders: `(m n : ℕ)`.

| Before | After |
|---|---|
| `h : m ≤ n ⊢ ↑m ≤ ↑n` | closes |

**R13 · `hx.le`** **closes** `0 ≤ x` from `hx : 0 < x`. It is `LT.lt.le : a < b → a ≤ b`, called on the
proof `hx` with a dot. Placeholders: `(x : ℝ)`.

| Before | After |
|---|---|
| `⊢ 0 ≤ x` | closes |

**R14 · `mul_le_mul_of_nonneg_right hab hc`** changes the **context**. The lemma is
`mul_le_mul_of_nonneg_right : a ≤ b → 0 ≤ c → a * c ≤ b * c`: multiply both sides on the right by a
nonnegative factor. Both proofs must be about the same type: `hab` must already be the `ℝ` fact
(R12), or Lean reports "Application type mismatch". Placeholders: `(a b c : ℝ)`.

| Before | After `have h := mul_le_mul_of_nonneg_right hab hc` |
|---|---|
| `⊢ G` | `h : a * c ≤ b * c ⊢ G` |

**W3 · a cast bound, scaled** (guide W3): `a + ↑m * c ≤ a + ↑n * c` from `hmn : m ≤ n` (ℕ) and
`hc : 0 < c`. R12 gives `hcast`, R14 with R13 gives `h`, and `linarith` (R21) closes:

| Before | After R12 | After R14 |
|---|---|---|
| `⊢ a + ↑m * c ≤ a + ↑n * c` | `hcast : ↑m ≤ ↑n ⊢ a + ↑m * c ≤ a + ↑n * c` | `h : ↑m * c ≤ ↑n * c ⊢ a + ↑m * c ≤ a + ↑n * c` |

### Comparing quotients (M319's entries)

**R15 · `calc _ ≤ m := ?_` / `_ = n := ?_` / `_ ≤ c := ?_`** changes the **goal list**: the goal
`a ≤ c` becomes one goal per step through middle terms you choose. The first `_` stands for the goal's
left side. Each `?_` becomes a goal (`case calc_1`, …); you can also put the proof right there.
Placeholders: `(a m n c : ℝ)`.

| Before | After |
|---|---|
| `⊢ a ≤ c` | `⊢ a ≤ m`, `⊢ m = n`, `⊢ n ≤ c` |

**R16 · `apply div_le_div_of_nonneg_left`** changes the **goal list**. The lemma is
`div_le_div_of_nonneg_left : 0 ≤ a → 0 < c → c ≤ b → a / b ≤ a / c`: with a nonnegative numerator, a
larger denominator gives a smaller quotient. As a term, `div_le_div_of_nonneg_left p₁ p₂ p₃`; with
`apply … p₁ p₂` only the third goal is left. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ a / b ≤ a / c` | `⊢ 0 ≤ a`, `⊢ 0 < c`, `⊢ c ≤ b` |

**R17 · `positivity`** **closes** `0 < e` or `0 ≤ e` where `e` is built with `+`, `*`, `/` from numerals,
casts `↑n` of natural numbers (always `≥ 0`) and variables it knows to be positive from hypotheses
such as `hx : 0 < x`. Inside a term, write `(by positivity)`. Placeholders: `(x y : ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `hx : 0 < x, hy : 0 < y ⊢ 0 < (x + ↑n * y) / y` | closes |

**R18 · `le_max_right a b`** **closes** `b ≤ max a b`; `le_max_right _ _` reads `a` and `b` off the
goal. Placeholders: `{α : Type} [LinearOrder α] (a b : α)`.

| Before | After |
|---|---|
| `⊢ b ≤ max a b` | closes |

**R19 · `rw [div_div_eq_mul_div]`** changes the **goal**. The lemma is
`div_div_eq_mul_div : a / (b / c) = a * c / b`. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a / (b / c))` | `⊢ P (a * c / b)` |

**R20 · `rw [mul_comm (n : ℝ) x]`** changes the **goal**: only the product `↑n * x` becomes `x * ↑n`.
With `n : ℕ`, write the cast: `mul_comm n x` makes Lean read the product in `ℕ`, and `x : ℝ` does not
fit ("Application type mismatch"). Placeholders: `(n : ℕ) (x : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (↑n * x)` | `⊢ P (x * ↑n)` |

**R21 · `linarith`** **closes** a goal that adds up from the hypotheses (`≤`, `<`, `=` over `ℝ`). A
product such as `↑m * c` is one unknown to it, matched against the same product in a hypothesis; it
never multiplies a hypothesis by `c` itself, which is why R14 comes first. Placeholders: `(a m n c : ℝ)`.

| Before | After |
|---|---|
| `h : m * c ≤ n * c ⊢ a + m * c ≤ a + n * c` | closes |

**W5 · a quotient by a `max`, through two middle terms** (guide W5): `y / max a ((b + d) / 2) ≤ 2 * y / b`
for `0 < y`, `0 < b`, `0 ≤ d`. Here `y` plays the batch, `b + d` the bytes read and `b` the smaller
byte count. The `calc` (R15) leaves the three goals below: the first is R16 with R17, R17, R18; the
second R19 then `rw [mul_comm y 2]`; the third R16 with R17, R17, then R21 on `b ≤ b + d`.

```lean-goal
⊢ y / max a ((b + d) / 2) ≤ y / ((b + d) / 2)
⊢ y / ((b + d) / 2) = 2 * y / (b + d)
⊢ 2 * y / (b + d) ≤ 2 * y / b
```

---

## Part 3 · `tokensPerSec_le_dense`

Statement: if every expert is in some token's set (`hcov : ∀ x, ∃ t, x ∈ route t`), then
`moeTokensPerSec P β A shared e route = ↑b / kTime P β (2 * A * ↑b) (shared + ↑E * e)`. First prove
`hall : readSet route = Finset.univ` (R22, `intro x`, `obtain ⟨t, ht⟩ := hcov x`, R1, R23, R24). Then
`rw [moeTokensPerSec, moeStepTime, hall, Finset.card_univ, Fintype.card_fin]` (R1, R25, R11) makes
both sides the same, and `rw` closes the goal by itself. `kTime` stays folded: it is the same on both
sides.

**R22 · `apply Finset.eq_univ_of_forall`** changes the **goal**. The lemma is
`Finset.eq_univ_of_forall : (∀ x, x ∈ s) → s = Finset.univ`: a set that contains every element is
`Finset.univ`. Placeholders: `{α : Type} [Fintype α] (s : Finset α)`.

| Before | After |
|---|---|
| `h : ∀ (x : α), x ∈ s ⊢ s = Finset.univ` | `h : ∀ (x : α), x ∈ s ⊢ ∀ (x : α), x ∈ s` |

**R23 · `rw [Finset.mem_biUnion]`** changes the **goal**. The lemma is
`Finset.mem_biUnion : x ∈ s.biUnion t ↔ ∃ a ∈ s, x ∈ t a`: to be in the union is to be in some
member. The goal must show `biUnion`: unfold `readSet` first (R1). Placeholders:
`{ι α : Type} [DecidableEq α] (s : Finset ι) (t : ι → Finset α) (x : α)`.

| Before | After |
|---|---|
| `⊢ x ∈ s.biUnion t` | `⊢ ∃ a ∈ s, x ∈ t a` |

**R24 · `exact ⟨a, ha, hq⟩`** **closes** `∃ i ∈ s, Q i`. That statement is `∃ i, i ∈ s ∧ Q i`, so the
anonymous constructor takes three parts: the witness, its membership, the property. Placeholders:
`{ι : Type} (s : Finset ι) (Q : ι → Prop) (a : ι)`, with `ha : a ∈ s`, `hq : Q a`.

| Before | After |
|---|---|
| `⊢ ∃ i ∈ s, Q i` | closes |

**R25 · `rw [Finset.card_univ]`** changes the **goal**. The lemma is
`Finset.card_univ : Finset.univ.card = Fintype.card α`. Follow it with R11 (`rw [Fintype.card_fin]`,
here on the goal) when `α` is `Fin n`. Placeholders: `(n : ℕ)`, `(P : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P Finset.univ.card` | `⊢ P (Fintype.card (Fin n))` |

**W4 · the one-element sets cover `Fin 3`** (guide W4): `Finset.univ.biUnion single = Finset.univ`.
R22, `intro x`, R23, then `exact ⟨x, Finset.mem_univ x, by simp [single]⟩` (R24 with R3):

```lean-goal
⊢ Finset.univ.biUnion single = Finset.univ
⊢ ∀ (x : Fin 3), x ∈ Finset.univ.biUnion single
⊢ x ∈ Finset.univ.biUnion single
⊢ ∃ a ∈ Finset.univ, x ∈ single a
```

---

## Traps

- `Finset.mem_univ 0` with `0 : Fin b` fails: "failed to synthesize instance of type class
  OfNat (Fin b) 0". `Fin b` might be empty. Name token 0 as `⟨0, hb⟩` (R4).
- `rw [hk]` on the goal of the first bound fails ("Did not find an occurrence of the pattern
  (route ?t).card"): the goal only mentions the union. Put the subset fact in the context first and
  rewrite there, `rw [hk] at h` (R7).
- `have h := Finset.card_biUnion_le` without `(s := …) (t := …)` fails ("typeclass instance problem is
  stuck"): Lean does not know which union you mean.
- `simp at h` without `[hk]` makes no progress on `∑ a, (route a).card`: `simp` cannot sum the sizes
  until it knows each is `topK`.
- `mul_le_mul_of_nonneg_right` on Part 1's ℕ fact and `he.le` fails ("Application type mismatch"):
  cast the ℕ fact into `ℝ` first (R12), then multiply (R14).
- In Part 2's last step, `linarith` fails with only `hU` in the context: it would have to multiply `hU`
  by `e`. Have `hQ` (R14) there first. (`nlinarith` finds the product by itself.)
- `rw [mul_comm b β]` fails ("Application type mismatch"): `b` is a natural number. Write
  `rw [mul_comm (b : ℝ) β]` (R20).
- `rw [moeTokensPerSec, hall]` fails ("Did not find an occurrence of the pattern readSet route"):
  `readSet route` is inside `moeStepTime`. Unfold `moeStepTime` before `hall`. Likewise
  `rw [moeTokensPerSec, kTime]` fails ("Failed to rewrite using equation theorems for `kTime`"):
  unfold outermost first.
- `rw [moeTokensPerSec, moeStepTime, hall]` without `Finset.card_univ, Fintype.card_fin` leaves
  "unsolved goals" `↑b / kTime P β (2 * A * ↑b) (shared + ↑Finset.univ.card * e) = ↑b / kTime P β
  (2 * A * ↑b) (shared + ↑E * e)`: `rw` closes only goals whose two sides are the same up to
  `rfl`, and `Finset.univ.card` is not `E` that way. Count it (R25, R11).
- `rw [Finset.mem_biUnion]` on `x ∈ readSet route` fails: unfold `readSet` first (R1).
- `simp`, `simp_all`, `aesop`, `grind`, `norm_num`, `decide`, `omega`, `linarith`, `nlinarith`,
  `positivity`, `fun_prop`, `exact?` and `try?` close none of the three theorems, also after the
  definitions are unfolded.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold definitions, outermost first | `rw [moeTokensPerSec, moeStepTime, kTime]`, `rw [readSet]` | R1 |
| `a ≤ min b c` | `apply le_min` | R2 |
| `x ∈ Finset.univ` | `Finset.mem_univ x` | R3 |
| element `0` of `Fin n` | `⟨0, hn⟩` with `hn : 0 < n` | R4 |
| a member lies in the union | `Finset.subset_biUnion_of_mem t ha` | R5 |
| subset → fewer elements | `Finset.card_le_card hst` | R6 |
| use `∀ i, f i = c` in a hypothesis | `rw [hf] at h` | R7 |
| union ≤ sum of sizes | `have h := Finset.card_biUnion_le (s := s) (t := t)` | R8 |
| sum of a constant over `Fin n` | `simp [hf] at h` → `n * c` | R9 |
| set ≤ its type | `Finset.card_le_univ s` | R10 |
| `Fintype.card (Fin n) → n` | `rw [Fintype.card_fin]` (`at h`) | R11 |
| ℕ inequality into ℝ | `Nat.cast_le.mpr h` or `exact_mod_cast h` | R12 |
| `0 ≤ x` from `0 < x` | `hx.le` | R13 |
| multiply `a ≤ b` by `0 ≤ c` | `mul_le_mul_of_nonneg_right hab hc` | R14 |
| `a ≤ c` through middle terms | `calc _ ≤ m := …` / `_ = n := …` / `_ ≤ c := …` | R15 |
| `a / b ≤ a / c` from `c ≤ b` | `div_le_div_of_nonneg_left p₁ p₂ p₃` | R16 |
| `0 < e` for a positive expression | `positivity`, inside a term `(by positivity)` | R17 |
| `x ≤ max _ x` | `le_max_right _ _` | R18 |
| `a / (b / c) → a * c / b` | `rw [div_div_eq_mul_div]` | R19 |
| swap `↑n * x` | `rw [mul_comm (n : ℝ) x]` | R20 |
| linear arithmetic | `linarith` | R21 |
| `s = Finset.univ` | `apply Finset.eq_univ_of_forall` | R22 |
| membership in a union | `rw [Finset.mem_biUnion]` | R23 |
| `∃ a ∈ s, Q a` | `exact ⟨a, ha, hq⟩` | R24 |
| `Finset.univ.card → Fintype.card α` | `rw [Finset.card_univ]` | R25 |
| first half of an `∧` | `h.1` | Part 2 |
| see the state | infoview | |
