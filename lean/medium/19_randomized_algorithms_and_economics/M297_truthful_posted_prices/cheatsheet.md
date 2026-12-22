# M297 · Truthful payments are threshold prices: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033. E159 (the second-price auction with two bidders) is a good
warm-up for Part 1. **New here:** a definition that takes a decidable predicate as an argument, using a
`∀` hypothesis at values you choose, splitting an `if` inside a hypothesis, and these conventions:

- **A single-bidder mechanism** is an allocation rule `x : ℝ → Prop` (does the bid win?) and a payment
  rule `pay : ℝ → ℝ` (what does a winning bid pay?). Money is real-valued and may be negative.
- **Quasi-linear utility** is value minus payment for a winner, and `0` for a loser. The rule `pay` is
  never charged to a losing bid, so nothing can be said about `pay b` when `b < θ`.
- **Truthful** means: for every value `v` and every bid `b`, bidding `b` earns at most what bidding `v`
  earns.
- **Argument order** of `util x pay v b`: the two rules, then the value, then the bid.
- This is the one-bidder case of Myerson's payment identity: the allocation rule fixes what winners
  pay, and for a threshold rule that is the threshold.

**Holes:** replace `sorry` with `by`, and write the tactics indented below it.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`. In
  entries that act on a hypothesis, the goal is a plain `G : Prop`, because it does not change.
- The guide's own objects play the role of the exercise's. `cost free fee x` is the delivery cost of an
  order of size `x`: `0` if `free x` holds, otherwise `fee x`. `Flat free fee` says that no order costs
  more than another: `∀ x y, cost free fee x ≤ cost free fee y`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `fun b => θ ≤ b` | the allocation rule "a bid wins exactly when it is at least `θ`" |
| `fun x => θ` | the payment rule that always charges `θ` (you wrote `fun _ => θ`) |
| `[DecidablePred x]` | a way to decide `x b` for each `b`, which `if x b then … else …` needs. Lean finds it by itself |
| `util (fun b => θ ≤ b) pay v b` | the utility of a bidder with value `v` who bids `b` |
| `if θ ≤ b then v - pay b else 0` | the same utility after unfolding |
| `¬θ ≤ b` | `θ ≤ b` is false, that is `b < θ`. `¬` applies to the whole comparison |
| `case pos`, `case neg` | the goal where the last condition split is true, and the one where it is false |
| `h✝` | a hypothesis whose name you cannot type. `linarith` still uses it |

---

## Part 1 · `threshold_truthful`

Statement: `Truthful (fun b => θ ≤ b) (fun _ => θ)`. If bids of at least `θ` win and every winner pays
`θ`, then no bid earns more than bidding the true value. The bid decides only whether he wins, never
what he pays, and bidding `v` wins exactly when winning does not lose money.

**R1 · `intro x y`** changes the **goal and the context**: the variables of a `∀` move into the context,
under the names you give. It looks inside a defined Prop such as `Flat`, so no `unfold` is needed.
Placeholders: `(free : ℝ → Prop) [DecidablePred free] (fee : ℝ → ℝ)`.

| Before | After |
|---|---|
| `⊢ Flat free fee` | `x y : ℝ ⊢ cost free fee x ≤ cost free fee y` |

In the same way, `intro b hb` on a goal `∀ b, A b → B b` names the variable and then the hypothesis
`hb : A b`.

**R2 · `simp only [D]`** changes the **goal**: the defined name `D` is replaced by its body, at every
place it occurs, and the arguments are put in. Placeholders: `(c x : ℝ) (fee : ℝ → ℝ)`; the rule `free`
is `fun z => c ≤ z`, so `free x` becomes `c ≤ x`.

| Before | After |
|---|---|
| `⊢ P (cost (fun z => c ≤ z) fee x)` | `⊢ P (if c ≤ x then 0 else fee x)` |

**R3 · `split_ifs with hc`** changes the **goal list and the context**: one goal becomes two. In the
first, the condition holds and the `if` is replaced by its `then` value. In the second, the condition
fails and the `if` is replaced by its `else` value. Placeholders: `(a b s t : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (if a ≤ b then s else t)` | `hc : a ≤ b ⊢ P s`, `hc : ¬a ≤ b ⊢ P t` |

One call splits every `if` in the goal. Two `if`s with different conditions give four goals. Without
`with hc` the new hypotheses are called `h✝`, which is enough for `linarith`.

**R4 · `linarith`** **closes** a goal `≤`, `<`, `=` or `False` that follows from the context by linear
arithmetic. It treats terms such as `pay b` as unknown numbers. It reads `¬a ≤ b` as `b < a`, and it
closes any of these goals when the hypotheses contradict each other. Placeholders: `(a b s t : ℝ)`.

| Goal | Closed by |
|---|---|
| `h1 : a - t ≤ a - s ⊢ s ≤ t` | `linarith` |
| `h1 : s ≤ t, h2 : t ≤ s ⊢ s = t` | `linarith` |
| `h1 : a ≤ b, h2 : ¬a ≤ b ⊢ False` | `linarith` |

---

## Part 2 · `only_threshold`

Statement: if `Truthful (fun b => θ ≤ b) pay`, then `∀ b, θ ≤ b → pay b = θ`. Whatever the payment rule
is, truthfulness forces every winning bid to pay exactly `θ`.

The hypothesis `h` holds for every value and every bid. The proof consists of choosing the right pairs:
each `h v b` says "a bidder with value `v` does not gain by bidding `b`", and that is one inequality
about `pay`. R1 and R4 are used again.

**R5 · `have h1 := h a b`** changes the **context**: it adds the `∀` hypothesis `h` at the values you
choose. The goal stays the same. It works although `h` is stated with a defined name.
Placeholders: `(a b : ℝ) (h : Flat free fee)`.

| Before | After |
|---|---|
| `h : Flat free fee ⊢ G` | `h : Flat free fee, h1 : cost free fee a ≤ cost free fee b ⊢ G` |

**R6 · `simp only [D] at h1`** changes the **context**: R2, but inside the hypothesis `h1`.
Placeholders: `(c x m : ℝ) (fee : ℝ → ℝ)`.

| Before | After |
|---|---|
| `h1 : cost (fun z => c ≤ z) fee x ≤ m ⊢ G` | `h1 : (if c ≤ x then 0 else fee x) ≤ m ⊢ G` |

**R7 · `split_ifs at h1 with hc`** changes the **goal list and the context**: one goal becomes two, both
with the same `G`. They differ in `h1`, which has lost its `if`, and in the new hypothesis `hc`.
Placeholders: `(a b s t m : ℝ)`.

| Before | After |
|---|---|
| `h1 : (if a ≤ b then s else t) ≤ m ⊢ G` | `hc : a ≤ b, h1 : s ≤ m ⊢ G`, `hc : ¬a ≤ b, h1 : t ≤ m ⊢ G` |

Some of the goals describe cases that cannot happen. Their hypotheses contradict each other, and
`linarith` closes them too.

**R8 · `rw [if_pos hc] at h1`, `rw [if_neg hc] at h1`** change the **context**: they replace the `if` in
`h1` by one of its values, when you already know whether the condition holds. No extra goal appears. The
lemmas are `if_pos : c → (if c then s else t) = s` and `if_neg : ¬c → (if c then s else t) = t`.
Placeholders: `(a b s t m : ℝ)`.

| Step | Before | After |
|---|---|---|
| `rw [if_pos hc] at h1` | `hc : a ≤ b, h1 : (if a ≤ b then s else t) ≤ m ⊢ G` | `hc : a ≤ b, h1 : s ≤ m ⊢ G` |
| `rw [if_neg hc] at h1` | `hc : ¬a ≤ b, h1 : (if a ≤ b then s else t) ≤ m ⊢ G` | `hc : ¬a ≤ b, h1 : t ≤ m ⊢ G` |

With two `if`s in `h1`, give both facts: `rw [if_pos h₁, if_pos h₂] at h1`. R7 also works in this
situation, and leaves the impossible cases to `linarith`.

**R9 · `by_contra hc`** changes the **goal and the context**: the negation of the goal becomes a
hypothesis, and the goal becomes `False`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ a ≤ b` | `hc : ¬a ≤ b ⊢ False` |

For a goal `≤` or `<`, `linarith` negates the goal by itself, so R9 before a plain `linarith` is optional.
It is still useful to see `hc` while you look for the right value, and it is needed when an earlier step
uses `hc`, as in W2.

**R10 · `le_rfl`** is a proof of `a ≤ a`. Pass it where a lemma or hypothesis asks for one.
Placeholders: `(a : ℝ) (T : Prop) (h : a ≤ a → T)`; the step is `have h1 := h le_rfl`.

| Before | After |
|---|---|
| `h : a ≤ a → T ⊢ G` | `h : a ≤ a → T, h1 : T ⊢ G` |

### Worked combinations (W1, W2, on objects that are not the exercise's)

**W1: one well-chosen instance.** Orders of size at least `c` are free, and `h : Flat (fun z => c ≤ z) fee`
says that no order costs more than another. To show `fee x ≤ 0` for a small order `x < c`, compare `x`
with an order that is free, such as `c`: R5 with `h x c`, then R6.

| After | State |
|---|---|
| R5 | `h1 : cost (fun z => c ≤ z) fee x ≤ cost (fun z => c ≤ z) fee c ⊢ fee x ≤ 0` |
| R6 | `h1 : (if c ≤ x then 0 else fee x) ≤ if c ≤ c then 0 else fee c ⊢ fee x ≤ 0` |

R7 then leaves four goals, and R4 closes them all. Only the third can really happen:

| Goal after `split_ifs at h1 with hxc hcc hcc` | Closed by |
|---|---|
| `hx : x < c, hxc : c ≤ x, hcc : c ≤ c, h1 : 0 ≤ 0 ⊢ fee x ≤ 0` | `linarith`, from `hx` and `hxc` |
| `hx : x < c, hxc : c ≤ x, hcc : ¬c ≤ c, h1 : 0 ≤ fee c ⊢ fee x ≤ 0` | `linarith`, from `hx` and `hxc` |
| `hxc : ¬c ≤ x, hcc : c ≤ c, h1 : fee x ≤ 0 ⊢ fee x ≤ 0` | `linarith`, from `h1` |
| `hxc : ¬c ≤ x, hcc : ¬c ≤ c, h1 : fee x ≤ fee c ⊢ fee x ≤ 0` | `linarith`, from `hcc` |

**W2: contradiction with a number you choose.** `h : ∀ y, c < y → m ≤ y` says that `m` is at most every
number above `c`. To show `m ≤ c`, suppose not (R9). Then `c < m`, and a number strictly between them
breaks `h`. Here `h` also asks for a proof of `c < (c + m) / 2`, given as `(by linarith)`:

| After | State |
|---|---|
| R9 | `hc : ¬m ≤ c ⊢ False` |
| R5 | `hc : ¬m ≤ c, h1 : m ≤ (c + m) / 2 ⊢ False` |

R4 closes the last goal.

---

## Traps

- `h1` can be true and useless. If `linarith` fails after the split, read `h1` in the goal it stopped at:
  something like `θ - pay θ ≤ θ - pay θ` says nothing, so the value or the bid was a bad choice.
- `h v b` takes the **value first**. With the two swapped you get the opposite inequality.
- `split_ifs at h1` before `simp only [util] at h1` fails with "no if-then-else conditions to split": the
  `if`s are still hidden inside the definition. `rw [if_pos hb] at h1` fails there with "Did not find an
  occurrence of the pattern".
- `simp only [util]` without `at h1` works on the goal, and fails with "`simp` made no progress" if the
  goal has no `util`.
- `split_ifs at h1; linarith` runs `linarith` on the first goal only. Use `split_ifs at h1 <;> linarith`.
- `linarith` does not look inside an `if`. Without the split it fails with "linarith failed to find a
  contradiction".
- `by_contra hc` on an equation gives `hc : ¬pay b = θ`, which `linarith` cannot use. Prove two `≤`
  facts and let `linarith` combine them (R4, second row).
- `unfold util` works too, but leaves conditions such as `(fun b => θ ≤ b) b`. `simp only [util]` also
  puts the argument in, so you see `θ ≤ b`.
- `grind` and `try?` are banned: either finds the whole first proof, which is not the point. Neither
  proves the second theorem.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| move variables and hypotheses into the context | `intro v b` | R1 |
| replace the utility by its body, in the goal | `simp only [util]` | R2 |
| split every `if` in the goal and finish | `split_ifs <;> linarith` | R3, R4 |
| add an intermediate fact | `have low : T := by …` | TACTIC_STATES |
| use a `∀` hypothesis at chosen values | `have h1 := h a b` | R5 |
| replace the utility by its body, in `h1` | `simp only [util] at h1` | R6 |
| split every `if` in `h1` | `split_ifs at h1` | R7 |
| remove an `if` whose condition is known | `rw [if_pos hc] at h1` / `rw [if_neg hc] at h1` | R8 |
| assume the goal is false (optional before `linarith`) | `by_contra hc` | R9 |
| a proof of `a ≤ a` | `le_rfl` | R10 |
| a linear fact, an equation from two `≤`, a contradiction | `linarith` | R4 |
| see the state | infoview | |
