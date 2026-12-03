# H154 · DDH fails mod p: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `intro`, `exact`, `have`, `obtain`, `rw`, `unfold`.
E150: `ZMod p` with `[Fact p.Prime]`, `pub g x = g ^ x`, `shared mine theirs = theirs ^ mine`, the
exponent law `pow_mul`, and rewriting with an earlier theorem one occurrence at a time.
**New here:** the *decisional Diffie-Hellman* (DDH) assumption and why it fails in the whole group
`(ZMod p)ˣ` of nonzero residues.
DDH says that nobody can tell a real Diffie-Hellman triple `(g^a, g^b, g^(ab))` from `(g^a, g^b, g^c)`
with a random `c`. In `ZMod p` the test "is it a square mod `p`?" (the *Legendre symbol*) reads off the
parity of the exponent, and the parity of `ab` follows from those of `a` and `b`. So DDH is false
there, and real protocols work in a subgroup of prime order, where this test carries no information.
Technically: Euler's criterion (`ZMod.euler_criterion`), the order of an element (`orderOf`),
divisibility and parity in `ℕ`, `omega`, and getting facts out of `[Fact p.Prime]`. Uses
`import Mathlib`.

The objects, all frozen in the spec:

- `p : ℕ` with `[Fact p.Prime]` and `hp : p ≠ 2`: `p` is an odd prime, so `ZMod p` (the integers
  mod `p`) is a field.
- `g : ZMod p` with `hg : orderOf g = p - 1`. `orderOf g` is the least `n > 0` with `g ^ n = 1`
  (or `0` if none exists). Order `p - 1` means the powers `g ^ 0, …, g ^ (p - 2)` are all the nonzero
  elements: `g` is a *generator*.
- `IsSquare x`: `x = r * r` for some `r : ZMod p` (`x` is a *quadratic residue*).
- `Even n`: `n = r + r` for some `r : ℕ`.
- `pub g x = g ^ x`, `shared mine theirs = theirs ^ mine` (as in E150).
- `D A B C`: `IsSquare C ↔ IsSquare A ∨ IsSquare B`, the distinguisher. It sees the two public values
  `A`, `B` and a candidate key `C`, and accepts when `C`'s squareness is what a real key would have.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`exact`/`have`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
  `∅` means the goal is closed.
- `P` and `G` are "the rest of your goal". The step changes only the part shown inside `P (…)`.
- Placeholders are written as Lean binders. `{M : Type}` is any type. A bracket such as `[Monoid M]`
  is a requirement on `M` (a *type class*); each entry says which familiar types meet it. `ZMod q`
  meets all of them here.
- Entries use the guide's own objects, **not** the exercise's. The prime is `q`, not `p`. W1 (3 is not
  a square mod 7) shows Euler's criterion on numbers; W2 (an element `x` of order 6) plays
  `euler_step`'s order chain; W3 plays the "`p` is odd" arithmetic of `sq_iff_even`; W4 (an `x` with
  `x ^ 3 = 1` is not `0`) plays `g_ne_zero`; `cube` (R18, W5) plays `pub` and `shared` for unfolding;
  `hf : ∀ n, F n ↔ G n` (R19) plays `sq_iff_even` as a rewrite rule.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `inst✝ : Fact (Nat.Prime p)` | the bracket `[Fact p.Prime]`: `p` is prime. It has no name; `(Fact.out : p.Prime)` gives it to you as a proof (R1) |
| `ZMod p` | the integers mod `p`: `{0, 1, …, p - 1}` with `+` and `*` taken mod `p` |
| `orderOf g` | the order of `g`: the least `n > 0` with `g ^ n = 1`, or `0` if there is none |
| `IsSquare x` | `∃ r, x = r * r` |
| `Even n`, `Odd n` | `∃ r, n = r + r`; `∃ m, n = 2 * m + 1` |
| `a ∣ b` | `a` divides `b` (typed `\mid`, not the bar `\|`) |
| `p / 2`, `p - 1` on `ℕ` | division rounding down, and subtraction stopping at `0`. For `p = 2k + 1` they are `k` and `2k` |
| `x ^ (p / 2) = 1` | Euler's criterion: for `x ≠ 0` this is `IsSquare x` (R9) |
| `P ¬Even n` | `P (¬Even n)`: Lean drops the parentheses around a `¬` argument |
| `¬(A ↔ B)` | the two statements differ: one holds and the other does not |
| `D (pub g a) (pub g b) C` | the distinguisher on the public values and candidate `C`; `unfold D` shows the `↔` |

---

## Part 1 · `g_ne_zero` (milestone)

Statement: a generator is not `0`. If `g = 0`, then `g ^ orderOf g = 1` reads `0 ^ (p - 1) = 1`, and
`0 ^ (p - 1) = 0` because `p - 1 ≠ 0`.

**R4 · `intro h0` on a `≠` goal** changes the **goal and the context**. `x ≠ y` is `x = y → False`, so
`intro` takes the equation as a hypothesis and the goal becomes `False`. Placeholders:
`{α : Type} (x y : α)`.

| Before | After |
|---|---|
| `⊢ x ≠ y` | `h0 : x = y ⊢ False` |

**R5 · `have h1 := pow_orderOf_eq_one x`** changes the **context**. The lemma is
`pow_orderOf_eq_one (x : M) : x ^ orderOf x = 1`. Placeholders: `{M : Type} [Monoid M] (x : M)` (`M`
has `*` and `1`; `ZMod q` qualifies).

| Before | After |
|---|---|
| `⊢ G` | `h1 : x ^ orderOf x = 1 ⊢ G` |

**R6 · `rw [h] at h1`** changes the **context**: it rewrites the hypothesis `h1` instead of the goal.
A list `rw [h, k, l] at h1` applies the rules in order, each to what the previous one left.
Placeholders: `{α : Type} (a b : α) (h : a = b) (P : α → Prop)`.

| Before | After |
|---|---|
| `h1 : P a ⊢ G` | `h1 : P b ⊢ G` |

**R7 · `rw [zero_pow]`** changes the **goal list**. The lemma is `zero_pow : n ≠ 0 → 0 ^ n = 0`: the
power is rewritten and the side condition `n ≠ 0` becomes a new goal, **after** the main one. Works
`at h1` too. Write `rw [zero_pow (by …)]` to close the side goal on the spot. Placeholders:
`{M₀ : Type} [MonoidWithZero M₀] (n : ℕ)` (`M₀` has `*`, `0`, `1` with `0 * a = 0`; `ZMod q` qualifies).

| Before | After |
|---|---|
| `⊢ P (0 ^ n)` | `⊢ P 0`, `⊢ n ≠ 0` |

**R8 · `exact zero_ne_one h1`** **closes** the goal. `zero_ne_one : 0 ≠ 1` holds in `ZMod q` for a
prime `q`, and a `≠` applied to an equation is a proof of `False`. (`one_ne_zero` wants `1 = 0`.)

| Before | After |
|---|---|
| `h1 : 0 = 1 ⊢ False` | ∅ |

**R1 · `have h2 := (Fact.out : q.Prime).two_le`** changes the **context**. `Fact.out` unpacks the
instance `[Fact q.Prime]` into a proof of `Nat.Prime q`; `.two_le` applies `Nat.Prime.two_le` to it.
`omega` (R3) needs this as a hypothesis: it does not know what "prime" means. Placeholders:
`{q : ℕ} [Fact q.Prime]`.

| Before | After |
|---|---|
| `⊢ G` | `h2 : 2 ≤ q ⊢ G` |

**R3 · `omega`** **closes** a goal of linear arithmetic over `ℕ` or `ℤ` from the hypotheses. It handles
`+`, truncated `-`, multiplication by a numeral, and `/`, `%` by a numeral. It does not open `Odd q`,
`q.Prime` or other definitions: put plain equations and inequalities in the context first (R1, R2).

| Before | After |
|---|---|
| `hk : q = 2 * k + 1 ⊢ q / 2 = k` | ∅ |

**W4: `x ^ 3 = 1` rules out `x = 0`** (R4, R6 with R7 inside, R8). After `intro h0`, the single line
`rw [h0, zero_pow (by norm_num)] at hx` turns `hx` into `0 = 1`:

```lean-goal
⊢ x ≠ 0
⊢ False
```

In the exercise the exponent is `orderOf g`, so `hg` must rewrite it **before** `h0` replaces `g`
(see Traps), and `zero_pow`'s side goal `p - 1 ≠ 0` needs R1 and R3.

---

## Part 2 · `euler_step` (milestone)

Statement: `IsSquare (g ^ n) ↔ p - 1 ∣ n * (p / 2)`. Squareness, via Euler, becomes "a power of `g` is
`1`", which the order turns into divisibility.

**R9 · `rw [ZMod.euler_criterion q hx]`** changes the **goal**. The lemma is
`ZMod.euler_criterion (q) [Fact q.Prime] {x : ZMod q} (hx : x ≠ 0) : IsSquare x ↔ x ^ (q / 2) = 1`
(Euler's criterion; `q / 2 = (q - 1) / 2` for odd `q`). The `x` is read off `hx`, so the argument
fixes which `IsSquare` is rewritten. Placeholders: `{q : ℕ} [Fact q.Prime] (x : ZMod q)`.

| Before | After |
|---|---|
| `hx : x ≠ 0 ⊢ P (IsSquare x)` | `⊢ P (x ^ (q / 2) = 1)` |

**R10 · `pow_ne_zero n hx`** is a proof of `x ^ n ≠ 0` from `hx : x ≠ 0` (a field has no zero
divisors). Use it as an argument: `ZMod.euler_criterion q (pow_ne_zero n hx)`. As a `have` it changes
the **context**. Placeholders: `{q : ℕ} [Fact q.Prime] (x : ZMod q) (n : ℕ)`.

| Before | After |
|---|---|
| `hx : x ≠ 0 ⊢ G` | `hn : x ^ n ≠ 0 ⊢ G` |

**R11 · `rw [← pow_mul]`** changes the **goal**. The lemma is `pow_mul : a ^ (m * n) = (a ^ m) ^ n`;
`←` merges a power of a power into one exponent. Placeholders: `{M : Type} [Monoid M] (a : M) (m n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P ((a ^ m) ^ n)` | `⊢ P (a ^ (m * n))` |

**R12 · `rw [← orderOf_dvd_iff_pow_eq_one]`** changes the **goal**. The lemma is
`orderOf_dvd_iff_pow_eq_one : orderOf x ∣ n ↔ x ^ n = 1`; right to left it turns an equation `= 1` into
a divisibility. Placeholders: `{M : Type} [Monoid M] (x : M) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (x ^ n = 1)` | `⊢ P (orderOf x ∣ n)` |

**W1: Euler on numbers.** `rw [ZMod.euler_criterion 7 (by decide)]` on `¬IsSquare 3` (in `ZMod 7`);
then `decide` computes `3 ^ 3 = 6 ≠ 1`:

```lean-goal
⊢ ¬IsSquare 3
⊢ ¬3 ^ (7 / 2) = 1
```

**W2: the order chain** for `x` with `hx : orderOf x = 6`: R11, R12, then `rw [hx]` (which closes the
goal, both sides now being equal):

```lean-goal
⊢ (x ^ m) ^ n = 1 ↔ 6 ∣ m * n
⊢ x ^ (m * n) = 1 ↔ 6 ∣ m * n
⊢ orderOf x ∣ m * n ↔ 6 ∣ m * n
```

---

## Part 3 · `parity` (milestone)

Statement: `0 < k → (2 * k ∣ n * k ↔ Even n)`. Cancel `k`, then `Even` is divisibility by 2.

**R13 · `rw [Nat.mul_dvd_mul_iff_right hc]`** changes the **goal**. The lemma is
`Nat.mul_dvd_mul_iff_right : 0 < c → (a * c ∣ b * c ↔ a ∣ b)`: the common factor is on the **right** of
both products. Placeholders: `(a b c : ℕ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `hc : 0 < c ⊢ P (a * c ∣ b * c)` | `⊢ P (a ∣ b)` |

**R14 · `rw [even_iff_two_dvd]`** changes the **goal**: `Even n ↔ 2 ∣ n`. When the goal becomes
`2 ∣ n ↔ 2 ∣ n`, `rw` closes it by itself. Placeholders: `(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (Even n)` | `⊢ P (2 ∣ n)` |

---

## Part 4 · `sq_iff_even`

Statement: `IsSquare (pub g n) ↔ Even n`. Write the odd prime as `p = 2k + 1`; then `p / 2 = k` and
`p - 1 = 2k`, and `euler_step` followed by `parity` gives the claim.

**R2 · `obtain ⟨k, hk⟩ := (Fact.out : q.Prime).odd_of_ne_two hq`** changes the **context**.
`Nat.Prime.odd_of_ne_two : q.Prime → q ≠ 2 → Odd q`, and `Odd q` is `∃ m, q = 2 * m + 1`, which
`obtain` takes apart into a number and its equation. Placeholders: `{q : ℕ} [Fact q.Prime] (hq : q ≠ 2)`.

| Before | After |
|---|---|
| `hq : q ≠ 2 ⊢ G` | `k : ℕ, hk : q = 2 * k + 1 ⊢ G` |

**R18 · `unfold d₁ d₂`** changes the **goal**: each named definition is replaced by its body (E150).
Placeholders: `cube y = y ^ 3` on `ZMod q`.

| Before | After |
|---|---|
| `⊢ P (cube y)` | `⊢ P (y ^ 3)` |

**W3: an odd prime, in numbers.** R2, then `omega` (R3) proves `q - 1 = 2 * (q / 2)`:

```lean-goal
⊢ q - 1 = 2 * (q / 2)
```

The same pattern gives the two facts `p / 2 = k` and `p - 1 = 2 * k` you rewrite with. `0 < k` (for
`parity`) also needs `2 ≤ p` from R1.

---

## Part 5 · `dh_square` (milestone)

Statement: `IsSquare (pub g (a * b)) ↔ IsSquare (pub g a) ∨ IsSquare (pub g b)`: the key's squareness is
determined by the two public values. This is the leak.

**R19 · `rw [hf]` with `hf : ∀ n, F n ↔ G n`** changes the **goal**, one occurrence per `rw`. The first
match fixes `n`, and only that instance is rewritten. `sq_iff_even hp g hg` is such an `hf` (with
`F n = IsSquare (pub g n)`, `G n = Even n`). Placeholders: `(F G : ℕ → Prop) (a b : ℕ)`.

| Before | After first `rw [hf]` | After second `rw [hf]` |
|---|---|---|
| `⊢ P (F a) (F b)` | `⊢ P (G a) (F b)` | `⊢ P (G a) (G b)` |

**R15 · `rw [Nat.even_mul]`** changes the **goal**: `Even (m * n) ↔ Even m ∨ Even n`.
Placeholders: `(m n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (Even (m * n))` | `⊢ P (Even m ∨ Even n)` |

---

## Part 6 · `D_accepts_dh`

Statement: `D (pub g a) (pub g b) (shared a (pub g b))`: the test accepts every real transcript. First
show that the shared key is `pub g (a * b)` (E150's `shared_key`, re-proved here since problems cannot
import each other), then it is `dh_square`.

**R20 · `rw [mul_comm]`** changes the **goal**: the first product found is swapped (E150).
Placeholders: `(m n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (m * n)` | `⊢ P (n * m)` |

**W5: unfold, merge, swap** on `cube` (R18, R11, R20); the last `rw` closes the goal:

```lean-goal
⊢ cube (y ^ n) = y ^ (3 * n)
⊢ (y ^ n) ^ 3 = y ^ (3 * n)
⊢ y ^ (n * 3) = y ^ (3 * n)
```

After `rw [hkey]`, `exact dh_square …` closes the goal: `exact` unfolds `D` by itself. `rw` does
not, which is why `D_rejects` starts with `unfold D`.

---

## Part 7 · `D_rejects`

Statement: `¬ D (pub g a) (pub g b) (pub g (a * b + 1))`: the test rejects a candidate key with the
wrong parity. Together with Part 6, `D` tells the real key from half of all candidates.

**R16 · `rw [Nat.even_add_one]`** changes the **goal**: `Even (n + 1) ↔ ¬Even n`. Placeholders: `(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (Even (n + 1))` | `⊢ P ¬Even n` |

**R17 · `exact not_iff_self`** **closes** `¬(¬A ↔ A)`: no statement is equivalent to its own negation.
The lemma is `not_iff_self : ¬(¬a ↔ a)` (mind the order: `iff_not_self` is `¬(a ↔ ¬a)`).
Placeholders: `(A : Prop)`.

| Before | After |
|---|---|
| `⊢ ¬(¬A ↔ A)` | ∅ |

---

## Traps

- **Order of rewrites in `g_ne_zero`.** `rw [h0, hg] at h1` fails: once `h0` has replaced `g` by `0`,
  `h1` reads `0 ^ orderOf 0 = 1` and there is no `orderOf g` left ("Did not find an occurrence of the
  pattern orderOf g"). Rewrite with `hg` first.
- **Directions.** After Euler the goal holds `(g ^ n) ^ (p / 2)`: `rw [pow_mul]` fails ("Did not find
  an occurrence of the pattern ?a ^ (?m * ?n)"); write `← pow_mul`. Likewise
  `rw [orderOf_dvd_iff_pow_eq_one]` fails on `g ^ (n * (p / 2)) = 1` (pattern `orderOf ?m ∣ ?n`); write
  `←`.
- **Definitions hide what `rw` looks for.** `rw [euler_step g hg]` on `IsSquare (pub g n)` fails ("Did
  not find an occurrence of the pattern IsSquare (g ^ ?n)"): `unfold pub` first. In `D_rejects`,
  `rw [sq_iff_even hp g hg]` on `¬D (pub g a) …` fails the same way (pattern `IsSquare (pub g ?n)`):
  `unfold D` first.
- **`omega` does not open `Odd`.** With only `h : Odd p` in context, `omega` fails on
  `p - 1 = 2 * (p / 2)` ("omega could not prove the goal": it sees `p` as an arbitrary number). Take `Odd p`
  apart with `obtain` (R2).
- **Left vs right.** `Nat.mul_dvd_mul_iff_left` wants `k * a ∣ k * b` and fails on `2 * k ∣ n * k`
  (pattern `k * ?m ∣ k * ?n` not found). The factor `k` is on the right: use `_right` (R13).
- **`zero_ne_one`, not `one_ne_zero`.** `exact one_ne_zero h1` with `h1 : 0 = 1` is a type mismatch
  ("expected to have type 1 = 0").
- **One `rw` per occurrence.** A single `rw [sq_iff_even hp g hg]` rewrites only the first
  `IsSquare (pub g _)` it meets (R19); the other two stay.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `x ≠ y` | `intro h0` | R4 |
| `x ^ orderOf x = 1` as a fact | `have h1 := pow_orderOf_eq_one …` | R5 |
| rewrite a hypothesis | `rw [h, …] at h1` | R6 |
| `0 ^ n` with `n ≠ 0` | `rw [zero_pow]` (side goal after) | R7 |
| `h1 : 0 = 1` closes anything | `exact zero_ne_one h1` | R8 |
| `2 ≤ q` from the prime instance | `(Fact.out : q.Prime).two_le` | R1 |
| `q = 2 * k + 1` from `q ≠ 2` | `obtain ⟨k, hk⟩ := (Fact.out : q.Prime).odd_of_ne_two …` | R2 |
| linear `ℕ` arithmetic with `/ 2`, `- 1` | `omega` | R3 |
| `IsSquare x` → `x ^ (q / 2) = 1` | `rw [ZMod.euler_criterion q (…)]` | R9 |
| `x ^ n ≠ 0` | `pow_ne_zero n …` | R10 |
| merge `(a ^ m) ^ n` | `rw [← pow_mul]` | R11 |
| `x ^ n = 1` → `orderOf x ∣ n` | `rw [← orderOf_dvd_iff_pow_eq_one]` | R12 |
| cancel a right factor in `∣` | `rw [Nat.mul_dvd_mul_iff_right …]` | R13 |
| `Even n` ↔ `2 ∣ n` | `rw [even_iff_two_dvd]` | R14 |
| parity of a product / successor | `rw [Nat.even_mul]` / `rw [Nat.even_add_one]` | R15, R16 |
| `¬(¬A ↔ A)` | `exact not_iff_self` | R17 |
| open a definition | `unfold …` | R18 |
| use an earlier theorem several times | `rw [thm …, thm …]`, one per occurrence | R19 |
| swap a product | `rw [mul_comm]` | R20 |
| see the state | infoview | |
