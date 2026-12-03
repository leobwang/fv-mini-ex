# E150 · Diffie-Hellman key agreement: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** Mathlib's `ZMod p` (the integers mod `p`) as
the group of a Diffie-Hellman exchange, powers `g ^ x` with natural-number exponents, `unfold`, the exponent
law `pow_mul`, and rewriting with an earlier theorem whose variables are filled in by the first match.
Topic 16's hard problems (DDH, Schnorr) use the same `ZMod p` and `g ^ x` notation.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`unfold`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{M : Type}` is any type. A bracket such as `[Monoid M]` is a
  requirement on `M` (a *type class*). Each entry says which familiar types meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `ZMod p` | the integers modulo `p`, i.e. `{0, 1, …, p - 1}` with `+` and `*` taken mod `p` |
| `Fact (Nat.Prime p)`, shown as `inst✝ : Fact (Nat.Prime p)` | the assumption "`p` is prime", passed as an instance; `✝` marks a hypothesis with no usable name. These proofs never use it; it fixes the setting of the topic |
| `g ^ x` with `x : ℕ` | `g` multiplied by itself `x` times in `ZMod p`. The exponent is a natural number and is never reduced mod `p` |
| `pub g x` | the public value `g ^ x` that a party with secret `x` sends |
| `shared mine theirs` | the key a party computes: the received value `theirs` raised to its own secret `mine` |
| `(g ^ b) ^ a` | Alice's key after unfolding: Bob's message `g ^ b` raised to Alice's secret `a` |
| `∀ (x : ℕ), f x = k x` | an equation with a variable `x`; `rw` with it picks `x` at the first match (R4) |

---

## Part 1 · `shared_key`

Statement: `shared a (pub g b) = g ^ (a * b)`. Alice raises Bob's message `g ^ b` to her secret `a`, and the
result is `g` to the product of both secrets.

**R1 · `unfold D₁ D₂`** changes the **goal**: every occurrence of each named definition is replaced by its
body, with the arguments filled in. List the outer name first (`unfold shared pub`): unfolding `shared` is
what exposes the `pub` inside. Placeholders: `{p : ℕ} (y : ZMod p)`, with `sq y = y ^ 2` and
`cube y = y ^ 3` defined in the guide.

| Before | After `unfold cube sq` |
|---|---|
| `⊢ P (cube (sq y))` | `⊢ P ((y ^ 2) ^ 3)` |

**R2 · `rw [← pow_mul]`** changes the **goal**. The lemma is `pow_mul : a ^ (m * n) = (a ^ m) ^ n`, and `←` uses
it right to left: a power of a power becomes one power whose exponent is the product, in the order the
exponents appear from the inside out. Placeholders: `{M : Type} [Monoid M] (a : M) (m n : ℕ)`. Here `M` has an
associative `*` with a `1`; `ZMod p`, `ℕ`, `ℤ`, `ℝ`, `ℂ` and square matrices qualify.

| Before | After |
|---|---|
| `⊢ P ((a ^ m) ^ n)` | `⊢ P (a ^ (m * n))` |

**R3 · `rw [mul_comm]`** changes the **goal**. The lemma is `mul_comm : a * b = b * a`. Without arguments,
`rw` swaps the first product it meets (and every other copy of that same product); `rw [mul_comm m n]` names
the product. After rewriting, `rw` tries `rfl`, so when both sides become identical the goal is closed.
Placeholders: `(m n : ℕ)`; `mul_comm` holds in every commutative structure (`ℕ`, `ℤ`, `ZMod p`, `ℝ`).

| Before | After |
|---|---|
| `⊢ P (m * n)` | `⊢ P (n * m)` |

**W1: R1, R2, R3 on `cube (y ^ n) = y ^ (3 * n)`.** The exponent comes out as `n * 3`, the reverse of the
right side; R3 swaps it and `rw` closes the goal:

```lean-goal
⊢ cube (y ^ n) = y ^ (3 * n)
⊢ (y ^ n) ^ 3 = y ^ (3 * n)
⊢ y ^ (n * 3) = y ^ (3 * n)
```

---

## Part 2 · `dh_agree`

Statement: `shared a (pub g b) = shared b (pub g a)`. Alice's key (Bob's message raised to `a`) equals Bob's
key (Alice's message raised to `b`). Part 1 already says what each side is, so use it instead of unfolding.

**R4 · `rw [hf]` with `hf : ∀ x, f x = k x`** changes the **goal**. `rw` finds the first place the left side
`f ?x` matches, fixes `x` there, and rewrites only that instance. A second `rw [hf]` rewrites the next one.
A theorem proved earlier in the file works the same way: `rw [shared_key]` fixes `a`, `b` and `g` at its
first match. Placeholders: `(f k : ℕ → ℕ) (a b : ℕ) (P : ℕ → ℕ → Prop)`.

| Before | After the first `rw [hf]` | After the second `rw [hf]` |
|---|---|---|
| `hf : ∀ (x : ℕ), f x = k x ⊢ P (f a) (f b)` | `⊢ P (k a) (f b)` | `⊢ P (k a) (k b)` |

**W2: W1 used twice as a rewrite rule.** The first `rw [cube_pow]` rewrites only `cube (y ^ m)`; the second
rewrites `cube (y ^ n)`, after which both sides agree and `rw` closes the goal:

```lean-goal
⊢ cube (y ^ m) * cube (y ^ n) = y ^ (3 * m) * y ^ (3 * n)
⊢ y ^ (3 * m) * cube (y ^ n) = y ^ (3 * m) * y ^ (3 * n)
```

In `dh_agree` the two rewrites leave the exponents `a * b` and `b * a`, so finish with R3.

---

## Traps

- **Direction of `pow_mul`.** `rw [pow_mul]` (left to right) does not merge the left side; it splits the right
  side `g ^ (a * b)` into `(g ^ a) ^ b`, leaving `(g ^ b) ^ a = (g ^ a) ^ b`, which is the same problem as
  before. Use `rw [← pow_mul]`.
- **`simp` does not merge exponents.** `simp [shared, pub]` unfolds and then stops at `(g ^ b) ^ a = g ^ (a * b)`;
  `pow_mul` is not a `simp` lemma. Name it in `rw`.
- **One `rw [shared_key]` rewrites one side.** Its variables are fixed at the first match, so the right side
  `shared b (pub g a)` is untouched. Write `shared_key` twice (R4).
- **Exponents are natural numbers.** `g ^ (a * b)` multiplies the secrets in `ℕ`, not in `ZMod p`. (In the
  multiplicative group mod `p` exponents only matter mod `p - 1`, by Fermat's little theorem.)
- `ring` also closes `shared_key` after `unfold`: it knows the exponent laws for variable exponents. The rewrite
  chain is the lesson here because later problems need `pow_mul` inside larger rewrites.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| open the definitions | `unfold shared pub` (outer name first) | R1 |
| `(a ^ m) ^ n` → `a ^ (m * n)` | `rw [← pow_mul]` | R2 |
| `a ^ (m * n)` → `(a ^ m) ^ n` | `rw [pow_mul]` | R2 |
| swap a product `m * n` | `rw [mul_comm]` or `rw [mul_comm m n]` | R3 |
| use an earlier theorem on both sides | `rw [thm, thm]` (one per occurrence) | R4 |
| a whole exponent identity after unfolding | `ring` | Traps |
| see the state | infoview | |
