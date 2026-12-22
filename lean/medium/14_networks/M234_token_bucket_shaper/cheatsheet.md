# M234 · A token-bucket shaper's output conforms to (b, r): cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `def`, `have`, `cases`, `induction`, `rw`, `omega`.
**New here:** sums over a window `Finset.Ico s t`, induction that starts at `s` instead of 0, and a claim that must
be made stronger before induction can prove it.

## The model in one paragraph

A bucket holds at most `b` tokens and starts full. In cycle `t` it holds `tok b r sent t` tokens, and the device
sends `sent t` packets, one token each. Then `r` tokens arrive, and whatever exceeds `b` is lost. An example with
`b = 4` and `r = 2`:

| Cycle `t` | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| tokens at the start, `tok b r sent t` | 4 | 3 | 4 | 4 | 2 |
| packets, `sent t` | 3 | 1 | 2 | 4 | … |

In the window of cycles 2 and 3 (`s = 2`, `t = 4`) the device sends 2 + 4 = 6 packets, and the bound is
4 + 2 · (4 − 2) = 8. After cycle 0 the level is 4 − 3 + 2 = 3. A burst of `b` packets at once
is allowed, but over a long window the average rate is at most a little above `r`. *Network calculus*, the theory of worst-case
delay and backlog in networks, takes this bound as its input.

## How to read an entry

Each entry is one tactic, or one lemma used with `rw` or `exact`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℕ → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- "no goals" means the tactic closed the goal.
- Entries that need a recursive function use the guide's cookie jar: `jar n ate t` is the number of cookies on
  day `t`. It starts at `n`, and `ate t` cookies are eaten on day `t`. In the exercise, `tok b r sent` plays this
  role; it also gets new tokens and has a maximum.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Finset.Ico s t` | the numbers `i` with `s ≤ i` and `i < t`: closed on the left, open on the right |
| `∑ i ∈ Finset.Ico s t, sent i` | the number of packets sent in cycles `s, …, t-1` |
| `∑ k ∈ Finset.Ico s t, sent k` | the same sum; after R8, Lean prints the summation variable as `k` |
| `∑ i ∈ Finset.Ico s t, sent i + tok b r sent t` | the sum, plus one bucket level: the `+` is outside the sum |
| `tok b r sent t` | the number of tokens at the start of cycle `t` |
| `t - s` | subtraction on ℕ, which stops at 0. Here `s ≤ t`, so it is the true length of the window |
| `min a b` | the smaller of `a` and `b` |
| `t✝` | the old `t`, which can no longer be named. It is left over from the induction; ignore it |

---

## Part 1 · `conforms`

Statement: if `sent t ≤ tok b r sent t` in every cycle, then for all `s ≤ t` the packets sent in cycles
`s, …, t-1` number at most `b + r * (t - s)`.

Why the statement needs help: suppose the total up to `t` is already close to the bound. Then few tokens can be
left at `t`, but the statement does not say so, and the induction step cannot rule out one more full burst. The
stronger fact `key` counts the tokens left at the end, so nothing is forgotten.

### The bucket never holds more than `b`

**R1 · `have h : ∀ x, T x := by …`** changes the **context**: it adds a fact that holds for every `x`. Start its
proof with `intro x`. Placeholders: `(T : ℕ → Prop) (G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : ∀ (x : ℕ), T x ⊢ G` |

**R2 · `cases t with`**, then `| zero => …` and `| succ t => …`, changes the **goal list**: one goal for 0, and
one for `t + 1`. There is no induction hypothesis, and `hb` does not need one. Placeholders: `(Q : ℕ → Prop) (t : ℕ)`.

| Before | After |
|---|---|
| `t : ℕ ⊢ Q t` | `⊢ Q 0`, `t : ℕ ⊢ Q (t + 1)` |

**R3 · `exact le_rfl`** **closes** a goal `a ≤ a`. It also works when one side only *computes* to the other, as
the first line of a recursive definition does. Placeholders: `(a n : ℕ) (ate : ℕ → ℕ)`.

| Before | After |
|---|---|
| `⊢ a ≤ a` | no goals |
| `⊢ jar n ate 0 ≤ n` | no goals |

**R4 · `rw [f]`** for a recursive function `f` changes the **goal**: `f (t + 1)` becomes the body of its `t + 1`
case, once. Placeholders: `(n : ℕ) (ate : ℕ → ℕ) (t : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (jar n ate (t + 1))` | `⊢ P (jar n ate t - ate t)` |

**R5 · `exact Nat.min_le_left _ _`** **closes** a goal `min a b ≤ a`. Each `_` is an argument that Lean finds.
Placeholders: `(a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ min a b ≤ a` | no goals |

### Induction on the end of the window

**R6 · `induction t, hst using Nat.le_induction with`**, then `| base => …` and `| succ t hst ih => …`, changes
the **goal list**: induction that starts at `s`. The first goal is the claim for `t = s`. The second is the step
from `t` to `t + 1`, with `hst : s ≤ t` and the induction hypothesis `ih`. Placeholders:
`(Q : ℕ → Prop) (s t : ℕ) (hst : s ≤ t)`.

| Before | After |
|---|---|
| `hst : s ≤ t ⊢ Q t` | `⊢ Q s`, `hst : s ≤ t, ih : Q t ⊢ Q (t + 1)` |

**R7 · the empty window.** `Finset.Ico_self` says `Finset.Ico s s = ∅`, and `Finset.sum_empty` says that a sum over
`∅` is 0. Both change the **goal**. `simp` applies them by itself, along with `s - s = 0`, so it **closes** the
whole base case. Placeholders: `(f : ℕ → ℕ) (s a c : ℕ)`.

| Before | After `rw [Finset.Ico_self]` | After `rw [Finset.sum_empty]` |
|---|---|---|
| `⊢ P (∑ i ∈ Finset.Ico s s, f i)` | `⊢ P (∑ i ∈ ∅, f i)` | `⊢ P 0` |

| Before | After `simp` |
|---|---|
| `⊢ ∑ i ∈ Finset.Ico s s, f i + a ≤ a + c * (s - s)` | no goals |

**R8 · `rw [Finset.sum_Ico_succ_top hst]`** changes the **goal**: a sum up to `t + 1` becomes the sum up to `t`
plus the last term. It needs `hst : s ≤ t`, so that `t` really is in the window. Placeholders:
`(f : ℕ → ℕ) (s t : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i ∈ Finset.Ico s (t + 1), f i)` | `⊢ P (∑ k ∈ Finset.Ico s t, f k + f t)` |

### The length of the window

**R9 · `rw [Nat.sub_add_comm hst]`** changes the **goal**. The lemma is `s ≤ t → t + 1 - s = t - s + 1` (stated for
any number in place of 1). Placeholders: `(s t : ℕ) (hst : s ≤ t)`.

| Before | After |
|---|---|
| `⊢ P (t + 1 - s)` | `⊢ P (t - s + 1)` |

**R10 · `rw [Nat.mul_add_one]`** changes the **goal**. The lemma is `c * (n + 1) = c * n + c`. Placeholders:
`(c n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (c * (n + 1))` | `⊢ P (c * n + c)` |

### Finishing

**R11 · `have hu := h a`** changes the **context**: from `h : ∀ x, T x` it takes the case `a`. `omega` does not
use a `∀` fact, so you must take out the case that you need. Placeholders: `(T : ℕ → Prop) (G : Prop) (a : ℕ)`.

| Before | After |
|---|---|
| `h : ∀ (x : ℕ), T x ⊢ G` | `h : ∀ (x : ℕ), T x, hu : T a ⊢ G` |

**R12 · `omega`** **closes** a goal about ℕ made of `+`, `-`, `min`, `≤`, `=` and multiplication by a numeral, using
the hypotheses in the context. Anything else counts as one unknown number: a sum, a function value such as `f a`,
or a product of variables such as `c * n`. The same unknown must be written the same way everywhere.
Placeholders: `(x u a c n : ℕ) (f : ℕ → ℕ)`.

| Before | After |
|---|---|
| `hu : u ≤ x ⊢ u + min c (x - u + a) ≤ x + a` | no goals |
| `h : f a ≤ c * n ⊢ f a + c ≤ c * n + c` | no goals |

### Worked combinations (W1–W2, on objects that are not the exercise's)

**W1: a stronger claim that counts what is left.** From day `s` on, nobody can eat more than the jar held on day
`s`, so the claim is `∑ i ∈ Finset.Ico s t, ate i ≤ jar n ate s`. The stronger fact `key` also counts the cookies
left on day `t`: `∑ i ∈ Finset.Ico s t, ate i + jar n ate t ≤ jar n ate s`. Below is the goal of its step, then the
goal after R8 and after R4. Then `have hu := h t` (R11) and `omega` (R12) close it. A last `omega` gets the claim
from `key`.

```lean-goal
⊢ ∑ i ∈ Finset.Ico s (t + 1), ate i + jar n ate (t + 1) ≤ jar n ate s
⊢ ∑ k ∈ Finset.Ico s t, ate k + ate t + jar n ate (t + 1) ≤ jar n ate s
⊢ ∑ k ∈ Finset.Ico s t, ate k + ate t + (jar n ate t - ate t) ≤ jar n ate s
```

**W2: a bound that grows with the window.** If every `f i ≤ c`, then the sum over the window is at most
`c * (t - s)`. This one needs no stronger claim. The step, then the goal after R8, R9 and R10:

```lean-goal
⊢ ∑ i ∈ Finset.Ico s (t + 1), f i ≤ c * (t + 1 - s)
⊢ ∑ k ∈ Finset.Ico s t, f k + f t ≤ c * (t + 1 - s)
⊢ ∑ k ∈ Finset.Ico s t, f k + f t ≤ c * (t - s + 1)
⊢ ∑ k ∈ Finset.Ico s t, f k + f t ≤ c * (t - s) + c
```

The exercise needs both ideas at once.

---

## Traps

- The spec theorem ends in `:=`, and the hole is the `sorry` after `-- END SPEC`. Replace it with `by` and
  indented tactics.
- Induction on the statement itself gets stuck in the step: `omega` reports "omega could not prove the goal",
  even with `hsent t` in the context. In its counterexample, `sent t` pushes the total over the bound: nothing in
  the context links the tokens left at `t` to the packets already sent. Prove `key` instead.
- Leave out `hsent t` and the last `omega` of the step fails. Its counterexample contains `g - h ≤ -1`, where `g`
  is the bucket level and `h` is `sent t`: more is sent than the bucket holds, so the ℕ subtraction stops at 0.
- Leave out R9 and R10 and the same `omega` fails: it treats `r * (t + 1 - s)` and `r * (t - s)` as two unrelated
  unknowns.
- Do R9 before R10. On `r * (t + 1 - s)`, `rw [Nat.mul_add_one]` fails with "Did not find an occurrence of the
  pattern".
- `rw [tok]` works on `tok b r sent (t + 1)`, but not on `tok b r sent t` with `t` a variable: "Failed to rewrite
  using equation theorems for `tok`". Split `t` first (R2).
- `omega` does not unfold `tok`, so it cannot prove `tok b r sent 0 ≤ b`. Use R3.
- Plain `induction t with` starts at 0. Its hypothesis is then `ih : s ≤ t → …`, and `hst : s ≤ t + 1` also allows
  the empty window `s = t + 1`, where R8 does not apply. R6 avoids this.
- `Finset.sum_range_succ` is the version of R8 for `Finset.range`, and does not match a sum over `Finset.Ico`.
- `rw [Finset.sum_Ico_succ_top]` without `hst` adds a side goal `s ≤ t`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact for every cycle | `have hb : ∀ t, … := by intro t; …` | R1 |
| cycle 0 and cycle `t + 1` | `cases t with`, then `\| zero => …`, `\| succ t => …` | R2 |
| `a ≤ a`, up to computation | `exact le_rfl` | R3 |
| unfold one step of a recursive function | `rw [tok]` | R4 |
| `min a b ≤ a` | `exact Nat.min_le_left _ _` | R5 |
| induction from `s` on | `induction t, hst using Nat.le_induction with`, then `\| base => …`, `\| succ t hst ih => …` | R6 |
| the empty window | `simp` | R7 |
| split off the last cycle | `rw [Finset.sum_Ico_succ_top hst]` | R8 |
| `t + 1 - s` → `t - s + 1` | `rw [Nat.sub_add_comm hst]` | R9 |
| `r * (n + 1)` → `r * n + r` | `rw [Nat.mul_add_one]` | R10 |
| one case of a `∀` fact | `have hu := hsent t` | R11 |
| linear facts with `-` and `min` | `omega` | R12 |
| see the state | infoview | |
