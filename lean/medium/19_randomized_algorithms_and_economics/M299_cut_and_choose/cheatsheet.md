# M299 · Cut-and-choose: the median cut is the cutter's guarantee: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `intro`, `exact` and `have`. To start a
proof, replace `sorry` with `by` and write the tactics indented below it.
**New here:** the intermediate value theorem, images of sets, a structure whose fields are proofs,
`split_ifs` in a hypothesis, and the fair-division conventions:

- **The cake** is the interval `[0,1]`, and a cut at `x` makes the pieces `[0,x]` and `[x,1]`.
- **A valuation** `V : Val` bundles the function `V.F` with four facts about it: `V.cont` (continuous
  on `[0,1]`), `V.mono` (monotone there, so no part of the cake has negative worth), `V.zero`
  (`V.F 0 = 0`) and `V.one` (`V.F 1 = 1`). `V.F x` is the worth of `[0,x]`, so `[x,1]` is worth
  `1 - V.F x`. Players may value the same piece differently.
- **The median** of `A` is a cut `x` with `A.F x = 1 / 2`: to her, both pieces are worth the same.
- **A guarantee** is a share that `A` gets against *every* chooser. In Lean it is a `∀` over `B : Val`.
- **Proportional** means that each of the two players gets at least `1/2` by their own valuation.
  **Envy-free** means that nobody prefers the other's piece. With two players these coincide, since the
  two pieces are worth 1 together: yours is worth at least `1/2` exactly when it is worth at least as
  much as the other.

The proofs do not need `V.mono`. It is there because a valuation without it would not describe a cake.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal or hypothesis.
- When a step changes the context, the goal is a placeholder `G : Prop` that stays the same.
- The guide's `shipping c x = if c ≤ x then 0 else 5` (shipping costs 5, and is free for an order `x`
  of at least `c`) plays the role of `shares`. Its structure `Tank`, with a function `level` and a
  proof `start : level 0 = 7`, plays the role of `Val`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Set.Icc a b` | the closed interval `[a,b]`; `y ∈ Set.Icc a b` means `a ≤ y ∧ y ≤ b` |
| `f '' S` | the image of `S` under `f`: all values `f x` with `x ∈ S` |
| `S ⊆ T` | every element of `S` is in `T` |
| `∃ x ∈ S, Q x` | some `x` satisfies both `x ∈ S` and `Q x` |
| `A.F x` | the worth of the piece `[0,x]` to `A` |
| `(shares A B x).1`, `(shares A B x).2` | what the cutter `A` gets, and what the chooser `B` gets, each by their own valuation |
| `(s, t).1`, `(s, t).2` | `s` and `t`, the two parts of a pair, not yet simplified |
| `¬1 - B.F x ≤ B.F x` | `1 - B.F x ≤ B.F x` is false. `¬` applies to the whole comparison |
| `case pos`, `case neg` | the goal where the condition of the `if` holds, and the one where it fails |

---

## Part 1 · `cut_exists`

Statement: `∃ x ∈ Set.Icc (0 : ℝ) 1, A.F x = 1 / 2`. Every cutter has a median inside the cake.

**R1 · `have h := intermediate_value_Icc hab hf`** changes the **context**: it adds the intermediate
value theorem for `f` on `[a,b]`. The lemma says `Set.Icc (f a) (f b) ⊆ f '' Set.Icc a b`: every number
between `f a` and `f b` is a value of `f` on `[a,b]`. Placeholders: `(a b : ℝ) (f : ℝ → ℝ)`, with
`hab : a ≤ b` and `hf : ContinuousOn f (Set.Icc a b)`. For `0 ≤ 1`, `hab` can be `zero_le_one`; for
other numerals, `(by norm_num)`.

| Before | After |
|---|---|
| `⊢ G` | `h : Set.Icc (f a) (f b) ⊆ f '' Set.Icc a b ⊢ G` |

**R2 · `rw [T.start] at h`** changes the **context**: a field of a structure that is an equation can be
used like any other equation, and here it rewrites `h` from left to right. Placeholders:
`(T : Tank) (P : ℝ → Prop)`, where `T.start : T.level 0 = 7`. Several fields go in one list,
`rw [e₁, e₂] at h`.

| Before | After |
|---|---|
| `h : P (T.level 0) ⊢ G` | `h : P 7 ⊢ G` |

**R3 · `constructor` on `y ∈ Set.Icc a b`** changes the **goal list**: one goal becomes the two bounds.
Placeholders: `(a b y : ℝ)`. With numerals, `constructor <;> norm_num` proves both.

| Before | After |
|---|---|
| `⊢ y ∈ Set.Icc a b` | `⊢ a ≤ y`, `⊢ y ≤ b` |

**R4 · `have h1 := h hy`** changes the **context**: an inclusion `h : S ⊆ T` acts as a function that
takes a proof of `y ∈ S` and returns a proof of `y ∈ T`. Placeholders: `(S T : Set ℝ) (y : ℝ)`.

| Before | After |
|---|---|
| `h : S ⊆ T, hy : y ∈ S ⊢ G` | `h1 : y ∈ T ⊢ G` |

**R5 · `rw [Set.mem_image] at h`** changes the **context**: membership in an image becomes the `∃` that
defines it. The lemma is `Set.mem_image f S y : y ∈ f '' S ↔ ∃ x ∈ S, f x = y`. Placeholders:
`(S : Set ℝ) (f : ℝ → ℝ) (y : ℝ)`. This step is optional: both forms are the same by definition, so
`exact h` accepts either. It lets you see that `h` is the goal.

| Before | After |
|---|---|
| `h : y ∈ f '' S ⊢ G` | `h : ∃ x ∈ S, f x = y ⊢ G` |

**W1 · a temperature that crosses 0** (guide W1): `temp` is continuous, is `-1` at 2 o'clock and `3` at
5 o'clock, so it is `0` in between. R1 → R2 → R3 → R4 → R5.

| After | State |
|---|---|
| R1 | `h : Set.Icc (temp 2) (temp 5) ⊆ temp '' Set.Icc 2 5 ⊢ ∃ t ∈ Set.Icc 2 5, temp t = 0` |
| R2 | `h : Set.Icc (-1) 3 ⊆ temp '' Set.Icc 2 5 ⊢ ∃ t ∈ Set.Icc 2 5, temp t = 0` |
| R3 | `hy : 0 ∈ Set.Icc (-1) 3 ⊢ ∃ t ∈ Set.Icc 2 5, temp t = 0` |
| R4 | `h1 : 0 ∈ temp '' Set.Icc 2 5 ⊢ ∃ t ∈ Set.Icc 2 5, temp t = 0` |
| R5 | `h1 : ∃ x ∈ Set.Icc 2 5, temp x = 0 ⊢ ∃ t ∈ Set.Icc 2 5, temp t = 0` |

---

## Part 2 · `chooser_proportional`

Statement: `1 / 2 ≤ (shares A B x).2`. Wherever `A` cuts, the chooser gets at least half by his own
valuation, because he takes the piece that is worth more to him.

**R6 · `unfold D`** changes the **goal**: the defined name `D` is replaced by its body. `unfold D at h`
does the same in the hypothesis `h` (**context**). Placeholders: `(c x : ℝ) (P : ℝ → Prop)`, with the
guide's `shipping`.

| Before | After |
|---|---|
| `⊢ P (shipping c x)` | `⊢ P (if c ≤ x then 0 else 5)` |
| `h : P (shipping c x) ⊢ G` | `h : P (if c ≤ x then 0 else 5) ⊢ G` |

**R7 · `split_ifs with h`** changes the **goal list and the context**: one goal becomes two. In the
first the condition holds and the `if` is replaced by its `then` value. In the second the condition
fails and the `if` is replaced by its `else` value. Placeholders: `(a b s t : ℝ) (P : ℝ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (if a ≤ b then s else t)` | `h : a ≤ b ⊢ P s`, `h : ¬a ≤ b ⊢ P t` |

**R8 · `linarith`** **closes** a goal that is a linear `≤`, `<` or `=` following from the hypotheses. It
reads `¬a ≤ b` as `b < a`, and `(s, t).1` and `(s, t).2` as `s` and `t`. It proves an equation by
proving `≤` in both directions. Placeholders: `(a b s : ℝ)`.

| Goal | Closed by |
|---|---|
| `h : ¬a ≤ b ⊢ 0 ≤ (a - b, s).1` | `linarith` |
| `h₁ : a ≤ b, h₂ : 0 ≤ (s, a - b).2 ⊢ a = b` | `linarith` |

---

## Part 3 · `median_cut_iff`

Statement: `(∀ B : Val, 1 / 2 ≤ (shares A B x).1) ↔ A.F x = 1 / 2`. The cut `x` gives `A` at least half
against every chooser exactly when it is at her median. So the median cut is her best cautious choice:
any other cut leaves her with less than half against some chooser.

**R9 · `constructor` on `A ↔ B`** changes the **goal list**: one goal becomes the two directions, first
`→`, then `←`. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R10 · `have h1 := h a`** changes the **context**: a fact about every `y : α` is used for one value `a`
that you choose. Placeholders: `{α : Type} (Q : α → Prop) (a : α)`. `α` can be any type; in the exercise
it is the structure `Val`, so the chosen value is a whole valuation.

| Before | After |
|---|---|
| `h : ∀ (y : α), Q y ⊢ G` | `h1 : Q a ⊢ G` |

The logic does not tell you which `a` to take. Look for the value where `h a` says the most.

**R11 · `split_ifs at h with hc`** changes the **goal list and the context**: as R7, but the `if` sits in
the hypothesis `h`. The goal `G` stays the same and must be proved in both cases. Placeholders:
`(a b s t : ℝ) (P : ℝ → Prop)`.

| Before | After |
|---|---|
| `h : P (if a ≤ b then s else t) ⊢ G` | `hc : a ≤ b, h : P s ⊢ G`, `hc : ¬a ≤ b, h : P t ⊢ G` |

**W2 · a budget for every shipping threshold** (guide W2): if `m` covers shipping under every threshold
`c`, then `5 ≤ m`. The useful threshold is one that the order `x` misses, and `x + 1` is such a value.

| After | State |
|---|---|
| start | `h : ∀ (c : ℝ), shipping c x ≤ m ⊢ 5 ≤ m` |
| R10 with `x + 1` | `h1 : shipping (x + 1) x ≤ m ⊢ 5 ≤ m` |
| R6 at `h1` | `h1 : (if x + 1 ≤ x then 0 else 5) ≤ m ⊢ 5 ≤ m` |
| R11, first goal | `hc : x + 1 ≤ x, h1 : 0 ≤ m ⊢ 5 ≤ m` |
| R11, second goal | `hc : ¬x + 1 ≤ x, h1 : 5 ≤ m ⊢ 5 ≤ m` |

In the first goal `hc` is impossible, and `linarith` closes the goal from that contradiction.

**W3 · the converse** (guide W3): if `5 ≤ m`, then `m` covers shipping under every threshold.

| After | State |
|---|---|
| `intro c` | `h : 5 ≤ m ⊢ shipping c x ≤ m` |
| R6 | `h : 5 ≤ m ⊢ (if c ≤ x then 0 else 5) ≤ m` |
| R7, first goal | `h : 5 ≤ m, hc : c ≤ x ⊢ 0 ≤ m` |
| R7, second goal | `h : 5 ≤ m, hc : ¬c ≤ x ⊢ 5 ≤ m` |

---

## Traps

- In (→) of `median_cut_iff`, an arbitrary chooser is not enough. `linarith` then fails with "linarith
  failed to find a contradiction", because each case bounds `A.F x` from one side only. Decide which
  chooser is the worst for `A` before you write R10.
- `split_ifs at h` right after `unfold shares at h` fails with "no if-then-else conditions to split":
  the condition mentions the `B` that is still bound by the `∀`. Specialize first (R10).
- `split_ifs` before `unfold shares` fails with the same message: the `if` is hidden in the definition.
- `linarith` does not split an `if`. Without `split_ifs` it fails with "linarith failed to find a
  contradiction".
- `split_ifs; linarith` runs `linarith` on the first goal only. Use `split_ifs <;> linarith`.
- The inclusion `h : S ⊆ T` takes a *proof* of `y ∈ S`, not the number `y`: `h (1 / 2)` is a type
  mismatch.
- If you skip R2, `h` still expects a proof of `1 / 2 ∈ Set.Icc (A.F 0) (A.F 1)`, and a proof of
  `1 / 2 ∈ Set.Icc 0 1` does not fit.
- The field names need their owner: `A.zero`, not `zero` ("Unknown identifier").
- Write the type in `(1 / 2 : ℝ)` when you state a fact about it. In `ℕ`, `1 / 2` is `0`.
- `median_cut_iff` holds for every real `x`. A real cut lies in `[0,1]`, and outside it `A.F` has no
  meaning; `cut_exists` is what gives a median inside the cake.
- `grind` and `try?` are banned. After `unfold shares`, `grind` finds both proofs about `shares`,
  including the choice of the chooser, which is the point of the exercise.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| every value between `f a` and `f b` is reached | `have h := intermediate_value_Icc hab hf` | R1 |
| use an equation stored in a structure | `rw [T.start] at h` | R2 |
| a number lies in an interval | `constructor <;> norm_num` | R3 |
| apply `S ⊆ T` to a member of `S` | `have h1 := h hy` | R4 |
| membership in an image → `∃` | `rw [Set.mem_image] at h` | R5 |
| replace a definition by its body | `unfold D`, `unfold D at h` | R6 |
| split an `if` in the goal | `split_ifs with h` | R7 |
| linear inequality or equation | `linarith` | R8 |
| split `A ↔ B` | `constructor` | R9 |
| use a `∀` fact for one value | `have h1 := h a` | R10 |
| split an `if` in a hypothesis | `split_ifs at h with hc` | R11 |
| run a tactic on every goal `t` leaves | `t <;> linarith` | TACTIC_STATES |
| see the state | infoview | |
