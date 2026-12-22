# M309 · Round robin: waiting is bounded by (n-1)·q: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): induction on `ℕ`, `∀`, `∃` and `∧`, `rw`.
**New here:** sums over `Finset.range`, remainders `k % n` with a variable `n`, and a schedule described by the
lengths of its turns.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ X` is a proof state: hypotheses `Γ`, goal `X`. A cell shows only the hypotheses that change.
- `G` is "the rest of your goal" (`G : ℕ → Prop`). The step changes only the part inside `G (…)`, wherever it
  sits in a larger goal.
- `A B D` are statements that the step does not look into: `Prop`, or `ℕ → Prop` when they are about a number.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `len k` | how many time slots turn `k` lasts; 0 means the turn is skipped |
| `q` | the quantum: no turn is longer (`hq : ∀ (k : ℕ), len k ≤ q`) |
| `∑ j ∈ Finset.range k, len j` | `len 0 + len 1 + … + len (k - 1)`: `Finset.range k` is `{0, …, k - 1}` |
| `S len k` | a name for that sum: the time at which turn `k` starts (R2) |
| `running len k t` | turn `k` is running at time `t`: `S len k ≤ t ∧ t < S len (k + 1)` (R2) |
| `k % n` | the remainder of `k` divided by `n`: the process that owns turn `k` |
| `i ≠ k0 % n` | turn `k0` belongs to another process, so `i` is waiting |
| `↑m`, `↑(m + 1)` | only in the error message of a failed `omega`: the natural number written as an integer. `omega` calculates in `ℤ`, and `↑` marks the step from `ℕ` to `ℤ`. The value is the same, so read `↑m` as `m`. The list after `where` says which unknown each letter `a`, `b`, … stands for |
| `n - 1` | subtraction on `ℕ`. `i < n` makes `n` at least 1, so nothing is cut off here |
| `case inl`, `case inr` | after a split of an "or": the left part holds, the right part holds |

---

## Part 1 · `start_le`

Statement: `S len (k + m) ≤ S len k + m * q`. From the start of turn `k`, the next `m` turns take at most `m * q`
slots.

### Induction and sums

**R1 · `induction b with | zero => … | succ b ih => …`** changes the **goal list and the context**: one goal for
`0`, one for `b + 1` with the induction hypothesis `ih`. Placeholders: `(A : ℕ → Prop) (b : ℕ)`.

| Before | After: `zero` | After: `succ` |
|---|---|---|
| `⊢ A b` | `⊢ A 0` | `ih : A b ⊢ A (b + 1)` |

**R2 · `unfold D`, `unfold D at ha`** change the **goal** or the **context**: the defined name `D` and its
arguments become its body. `rw` and `omega` do not look inside `D` by themselves; `obtain` does (R14). Placeholders: `(a b x : ℕ)
(A : Prop)`, and `between` defined by `def between (a b x : ℕ) : Prop := a ≤ x ∧ x < b`.

| Tactic | Before | After |
|---|---|---|
| `unfold between` | `⊢ between a b x` | `⊢ a ≤ x ∧ x < b` |
| `unfold between at ha` | `ha : between a b x ⊢ A` | `ha : a ≤ x ∧ x < b ⊢ A` |

**R3 · `rw [← Nat.add_assoc]`** changes the **goal**. The lemma is `a + b + c = a + (b + c)`, used right to left.
You need it before R4, which looks for the form `… + 1`. Placeholders: `(a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ G (a + (b + 1))` | `⊢ G (a + b + 1)` |

**R4 · `rw [Finset.sum_range_succ]`** changes the **goal**: the last term leaves the sum. Lean may
rename the summation variable (here `j` to `x`); the sum is the same. Placeholders: `(f : ℕ → ℕ) (b : ℕ)`.

| Before | After |
|---|---|
| `⊢ G (∑ j ∈ Finset.range (b + 1), f j)` | `⊢ G (∑ x ∈ Finset.range b, f x + f b)` |

**R5 · `have h3 := hall a`** changes the **context**: it adds a `∀` statement at one value `a`. A theorem works the
same way: `have h3 := thm a ha`, with its arguments in order. Placeholders: `(f : ℕ → ℕ) (a c : ℕ) (A : Prop)`.

| Before | After |
|---|---|
| `hall : ∀ (x : ℕ), f x ≤ c ⊢ A` | `h3 : f a ≤ c ⊢ A` |

### Arithmetic

**R6 · `rw [Nat.succ_mul]`** changes the **goal**: it multiplies out `(b + 1) * c`. Placeholders: `(b c : ℕ)`.

| Before | After |
|---|---|
| `⊢ G ((b + 1) * c)` | `⊢ G (b * c + c)` |

**R7 · `omega`** **closes** a goal that follows from linear equations and inequalities over `ℕ` or `ℤ` in the
context. Anything it cannot read, such as `f a`, a product `b * c` of two variables, or `a % b` with a variable
`b`, counts as an unknown number. It knows that `a - b` stops at 0. Placeholders: `(f : ℕ → ℕ) (a b c x : ℕ)`.

| Before | After |
|---|---|
| `h1 : x ≤ b * c, h2 : f a ≤ c ⊢ x + f a ≤ b * c + c` | no goal is left |
| `h1 : b ≤ a ⊢ b + (a - b) = a` | no goal is left |

### Worked combination (on objects that are not the exercise's)

**W1: a lower bound for a sum.** Someone who walks at least `c` km every day (`hc`) walks at least `b * c` km in `b`
days. After R1, `simp` closes the case 0. The other case:

| Step | State |
|---|---|
| start of `succ` | `ih : b * c ≤ ∑ j ∈ Finset.range b, km j ⊢ (b + 1) * c ≤ ∑ j ∈ Finset.range (b + 1), km j` |
| `rw [Finset.sum_range_succ]` (R4) | `⊢ (b + 1) * c ≤ ∑ x ∈ Finset.range b, km x + km b` |
| `have h3 := hc b` (R5) | `h3 : c ≤ km b ⊢ (b + 1) * c ≤ ∑ x ∈ Finset.range b, km x + km b` |
| `rw [Nat.succ_mul]` (R6) | `⊢ b * c + c ≤ ∑ x ∈ Finset.range b, km x + km b` |

Now `omega` closes it from `ih` and `h3` (R7). The whole sum counts as one unknown.

---

## Part 2 · `next_turn`

Statement: `∃ d, 1 ≤ d ∧ d ≤ n - 1 ∧ (k + d) % n = i`, given `i < n` and `i ≠ k % n`. If turn `k` is not a turn of
process `i`, then one of the next `n - 1` turns is.

**R8 · `have h3 : a % b < b := Nat.mod_lt a (by omega)`** changes the **context**: a remainder is smaller than the
divisor. The lemma asks for a proof of `b > 0`, and `omega` finds it from a fact such as `c < b`. Placeholders:
`(a b c : ℕ) (A : Prop)`.

| Before | After |
|---|---|
| `hc : c < b ⊢ A` | `h3 : a % b < b ⊢ A` |

**R9 · `rcases Nat.lt_or_gt_of_ne hab with h3 | h3`** changes the **goal list and the context**: two different
numbers are in one order or the other. Placeholders: `(a b : ℕ) (A : Prop)`.

| Before | After: `inl` | After: `inr` |
|---|---|---|
| `hab : a ≠ b ⊢ A` | `h3 : a < b ⊢ A` | `h3 : a > b ⊢ A` |

**R10 · `refine ⟨e, by omega, by omega, ?_⟩`** changes the **goal**: `e` is your witness for the `∃`, one entry per
`∧` part follows, and `?_` is what you prove next. A part you already have as `hp` is written `hp` in its place.
Placeholders: `(A : ℕ → Prop) (a : ℕ)`; the witness here is `a - 3`.

| Before | After |
|---|---|
| `ha : 4 ≤ a ⊢ ∃ x, 1 ≤ x ∧ x ≤ a ∧ A x` | `ha : 4 ≤ a ⊢ A (a - 3)` |

**R11 · `rw [← Nat.mod_add_mod]`** changes the **goal**. The lemma is `(a % c + b) % c = (a + b) % c`, used right to
left: before you add, you may replace `a` by its remainder. Placeholders: `(a b c : ℕ)`.

| Before | After |
|---|---|
| `⊢ G ((a + b) % c)` | `⊢ G ((a % c + b) % c)` |

**R12 · `rw [Nat.add_mod_right]`** changes the **goal**: one full circle does not change the remainder.
Placeholders: `(a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ G ((a + b) % b)` | `⊢ G (a % b)` |

**R13 · `rw [Nat.mod_eq_of_lt hab]`** changes the **goal**: a number below the divisor is its own remainder.
Placeholders: `(a b : ℕ) (hab : a < b)`.

| Before | After |
|---|---|
| `hab : a < b ⊢ G (a % b)` | `hab : a < b ⊢ G a` |

**W2: when is it the turn of compartment 0?** A pill box has `b` compartments in a circle, and compartment `a % b`
is used on day `a`. Within `b` days it is the turn of compartment 0. On paper: from compartment `a % b` there are
`b - a % b` steps to the end of the circle. In Lean, with `h3 : a % b < b` (R8):

| Step | State |
|---|---|
| start | `h3 : a % b < b ⊢ ∃ x, 1 ≤ x ∧ x ≤ b ∧ (a + x) % b = 0` |
| `refine ⟨b - a % b, by omega, by omega, ?_⟩` (R10) | `⊢ (a + (b - a % b)) % b = 0` |
| `rw [← Nat.mod_add_mod]` (R11) | `⊢ (a % b + (b - a % b)) % b = 0` |
| `have h4 : a % b + (b - a % b) = b := by omega` (R7) | `h4 : a % b + (b - a % b) = b ⊢ (a % b + (b - a % b)) % b = 0` |
| `rw [h4]` | `⊢ b % b = 0` |

`rw [Nat.mod_self]` closes the last goal. In the exercise, R12 and R13 take its place.

---

## Part 3 · `bounded_wait`

Statement: `∃ k1, k0 < k1 ∧ k1 % n = i ∧ S len k1 ≤ t + (n - 1) * q`, given that turn `k0` of another process is
running at time `t`. Some later turn `k1` belongs to process `i`, and it starts at most `(n - 1) * q` slots after `t`.

**R14 · `obtain ⟨…⟩ := e`** changes the **context**: it takes an `∧` or an `∃` apart. For an `∃`, the first name is
the number and the others are its properties. `e` may be a hypothesis or a theorem applied to its arguments.
It also opens a defined name such as `between` (R2) without `unfold`. Placeholders: `(A B D : Prop)` in the first
row, `(a b x : ℕ) (D : Prop)` in the second, `(A : ℕ → Prop) (B : ℕ → ℕ → Prop) (D : Prop)` in the third, with
`thm : ∀ a, A a → ∃ x, 1 ≤ x ∧ B a x`.

| Tactic | Before | After |
|---|---|---|
| `obtain ⟨h1, h2⟩ := hab` | `hab : A ∧ B ⊢ D` | `h1 : A, h2 : B ⊢ D` |
| `obtain ⟨h1, h2⟩ := ha` | `ha : between a b x ⊢ D` | `h1 : a ≤ x, h2 : x < b ⊢ D` |
| `obtain ⟨x, hx, hb⟩ := thm a ha` | `ha : A a ⊢ D` | `x : ℕ, hx : 1 ≤ x, hb : B a x ⊢ D` |

**R15 · `have h3 : a * c ≤ b * c := Nat.mul_le_mul_right c hab`** changes the **context**: it multiplies both sides
of `hab` by `c`. Placeholders: `(a b c : ℕ) (A : Prop)`.

| Before | After |
|---|---|
| `hab : a ≤ b ⊢ A` | `h3 : a * c ≤ b * c ⊢ A` |

**W3: `omega` with products.** From `h1 : cost ≤ a * c` and `h2 : a ≤ b` alone, `omega` cannot reach the goal: for it
`a * c` and `b * c` are two unrelated numbers. R15 gives the missing link, and then `omega` closes the goal:

| Step | State |
|---|---|
| start | `h1 : cost ≤ a * c, h2 : a ≤ b ⊢ cost ≤ b * c + 5` |
| `have h3 : a * c ≤ b * c := …` | `h1 : cost ≤ a * c, h3 : a * c ≤ b * c ⊢ cost ≤ b * c + 5` |

---

## Traps

- `rw [Finset.sum_range_succ]` fails with "Did not find an occurrence of the pattern" in two situations: the sum is
  still hidden behind the name `S` (R2), or the range ends in `k + (m + 1)` instead of `k + m + 1` (R3).
- `omega` cannot use `ih` while the goal contains `(m + 1) * q`. Its counterexample then lists `↑m * ↑q` and
  `↑(m + 1) * ↑q` as separate unknowns (R6). Read `↑m` as plain `m` (table *Reading the goals*).
- `omega` cannot finish a goal `(…) % n = i` when `n` is a variable, even if the inside is easy. Rewrite the
  remainder away first (R11–R13).
- Subtraction on `ℕ` stops at 0. If you give the witness `i - k % n` when `i < k % n`, it is 0, and the first
  `by omega` fails on `1 ≤ i - k % n`. Without `hr : k % n < n`, bounds on `k % n` fail as well (R8).
- `omega` does not look inside `running len k0 t`. Split it with `obtain` (R14) or open it with
  `unfold running at h` (R2) first; one of the two is enough.
- For the bound you need only the left half of `running`, `S len k0 ≤ t`. The right half says that `k0` is the turn
  running at `t`, and not an older one. An `h1` that you never use is fine.
- `n = 1` needs no special case: then `i = 0 = k % 1`, so `i ≠ k % n` cannot hold.
- The theorem bounds when the turn of `i` *starts*. If `i` is blocked, that turn has length 0.
- `induction m <;> grind [S, Finset.sum_range_succ]` closes Part 1 alone. Do it by hand once: Part 1 trains R3–R6.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a number | `induction b with \| zero => … \| succ b ih => …` | R1 |
| see inside a definition | `unfold D`, `unfold D at h` | R2 |
| `a + (b + 1)` → `a + b + 1` | `rw [← Nat.add_assoc]` | R3 |
| take the last term out of a sum | `rw [Finset.sum_range_succ]` | R4 |
| use a `∀` or a theorem at given values | `have h3 := hall a` | R5 |
| `(b + 1) * c` → `b * c + c` | `rw [Nat.succ_mul]` | R6 |
| arithmetic with `+`, `-`, `≤`, `<` on `ℕ` | `omega` | R7 |
| a remainder is below the divisor | `Nat.mod_lt a (by omega)` | R8 |
| two cases from `a ≠ b` | `rcases Nat.lt_or_gt_of_ne hab with h3 \| h3` | R9 |
| give the witness of an `∃` | `refine ⟨e, by omega, by omega, ?_⟩` | R10 |
| `(a + b) % c` → `(a % c + b) % c` | `rw [← Nat.mod_add_mod]` | R11 |
| `(a + b) % b` → `a % b` | `rw [Nat.add_mod_right]` | R12 |
| `a % b` → `a` when `a < b` | `rw [Nat.mod_eq_of_lt hab]` | R13 |
| take an `∧` or an `∃` apart | `obtain ⟨x, hx, hb⟩ := e` | R14 |
| multiply an inequality | `Nat.mul_le_mul_right c hab` | R15 |
| see the state | infoview | |
