# H155 · Schnorr special soundness: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). E150: `unfold`, `pow_mul`, `mul_comm`, and rewriting with
an earlier theorem. **New here:** exponents in `ZMod q` read through `.val`, reducing a power's exponent
mod the size of a finite group (`pow_mod_card`), rewriting inside hypotheses, cancelling in a commutative
group, inverses in the field `ZMod q`, and the order of an element (`orderOf`) with congruences
`j ≡ k [MOD n]`. The lesson: an identification protocol is a *proof of knowledge* when anyone who can
answer two different challenges for one commitment can compute the secret. For Schnorr, the extractor is
a single line of field arithmetic, and it returns the secret exactly once `g ≠ 1`.

The objects, all frozen in the spec:

- `G` is a finite commutative group written with `*` (`[CommGroup G] [Fintype G]`), and
  `hq : Fintype.card G = q` says it has `q` elements. `g : G` is the public base. `[Fact q.Prime]` says `q` is prime. `(ZMod 23)ˣ` has 22 elements, so it does not qualify;
  its subgroup of squares, with 11 elements, does.
- Exponents are `ZMod q`, the integers mod `q`. A prime `q` makes `ZMod q` a field, so `(c₁ - c₂)⁻¹` is a
  true inverse once `c₁ ≠ c₂`. `e.val : ℕ` is the representative of `e` in `[0, q)`. A group element can
  only be raised to a natural number, so every power is written `y ^ e.val`.
- The prover knows a secret `x : ZMod q` with public key `X = g ^ x.val`. It commits to `R = g ^ r.val`
  for a random nonce `r`, receives a challenge `c` and answers `s`.
- `verifies g X R c s`: the verifier's check `g ^ s.val = R * X ^ c.val` on the transcript `(R, c, s)` for
  the public key `X`.
- `respond x r c = r + c * x`: the honest prover's answer, from its secret `x` and nonce `r`.
- `extractor c₁ s₁ c₂ s₂ = (s₁ - s₂) * (c₁ - c₂)⁻¹`: the exponent computed from two accepted answers.
- The three theorems: `completeness` (an honest answer verifies), `extract` (two accepted answers with
  the same `R` and `c₁ ≠ c₂` give `X = g ^ (extractor c₁ s₁ c₂ s₂).val`), and `extract_secret` (if also
  `X = g ^ x.val` and `hg : g ≠ 1`, then `extractor c₁ s₁ c₂ s₂ = x`).
- Milestones (yours to prove, change or skip): `pow_mod_q`, `pow_val_add`, `pow_val_mul`, `difference`,
  `pow_val_inj`.

The guide's objects play these roles. `M` and `n` stand for `G` and `q`; in W1 the modulus is
`Fintype.card M` itself. `cube` and `twice` stand for the definitions you open (`verifies`, `respond`,
`extractor`). In W2, `u, t, v, w` stand for `g ^ (s₁ - s₂).val`, `X ^ (c₁ - c₂).val`, `R` and `X ^ c₂.val`.
In W3, `a - b` stands for `c₁ - c₂`. In W4, `y`, `n`, `j`, `k` stand for `g`, `q`, `a.val`, `b.val`.
Every tactic behaves the same way on both. (In a `⊢` cell, `Γ` means the hypotheses, not a labelling.)

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
  `∅` means the goal is closed. (In this exercise `G` is also the name of the group; in `Γ ⊢ G` it
  means "the goal".)
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever
  it sits in a larger goal. A hypothesis `h` in an entry only finishes the example.
- Placeholders are written as Lean binders. `{M : Type}` is any type. A bracket such as `[CommGroup M]` is
  a requirement on `M` (a *type class*). Each entry says which familiar types meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `ZMod q` | the integers mod `q`; a field when `q` is prime |
| `e.val`, `ZMod.val e` | the natural number in `[0, q)` that represents `e : ZMod q`. Lean prints `ZMod.val 1` for `(1 : ZMod q).val` |
| `y ^ k` with `k : ℕ` | `y * y * … * y` (`k` factors); `y ^ 0 = 1` |
| `k % q` | the remainder of `k` divided by `q` (natural numbers) |
| `Fintype.card G` | the number of elements of the finite type `G` |
| `e⁻¹` for `e : ZMod q` | the field inverse: `e * e⁻¹ = 1` when `e ≠ 0` |
| `inst✝ : Fact (Nat.Prime q)` | the assumption "`q` is prime"; `✝` marks a hypothesis with no usable name |
| `hq : Fintype.card G = q` | the group has `q` elements |
| `orderOf y` | the least `k > 0` with `y ^ k = 1` (the order of `y`) |
| `j ≡ k [MOD n]` | `j % n = k % n` (`Nat.ModEq`): `j` and `k` agree mod `n` |
| `↑j`, `↑a.val` | a natural number cast into `ZMod n` (the arrow is the cast) |
| `?b` | a metavariable: a hole Lean could not fill, and is waiting for (Traps) |

---

## Part 1 · `pow_mod_q` (MILESTONE)

Statement: `y ^ (n % q) = y ^ n`. In a group with `q` elements, `y ^ q = 1`, so a power only depends on its
exponent mod `q`. Mathlib states this for `Fintype.card G` (R1). `hq` lets you trade `q` back for
`Fintype.card G` (TACTIC_STATES, `rw [← h]`). That `rw` works here because `q` occurs in no type in
the goal. (Alternative for every milestone: `subst hq` first replaces `q` by `Fintype.card G` everywhere,
after which R1 applies directly; Traps.)

**R1 · `rw [pow_mod_card]`** changes the **goal**. The lemma is
`pow_mod_card : y ^ (k % Fintype.card M) = y ^ k`. Placeholders: `{M : Type} [Group M] [Fintype M] (y : M)
(k : ℕ)`. Every finite group qualifies, and a `[CommGroup M]` is a group. The modulus must be written
literally as `Fintype.card M`.

| Before | After |
|---|---|
| `⊢ P (y ^ (k % Fintype.card M))` | `⊢ P (y ^ k)` |

---

## Part 2 · `pow_val_add` (MILESTONE)

Statement: `y ^ (a + b).val = y ^ a.val * y ^ b.val`. The `.val` of a sum wraps around at `q` (R2), and
`pow_mod_q` removes the wrap-around. Then you have an ordinary power of a sum (R4).

**R2 · `rw [ZMod.val_add]`** changes the **goal**. The lemma is
`ZMod.val_add : (a + b).val = (a.val + b.val) % n`. Placeholders: `{n : ℕ} [NeZero n] (a b : ZMod n)`.
`NeZero n` means `n ≠ 0`, and a prime `n` provides it.

| Before | After |
|---|---|
| `⊢ P (a + b).val` | `⊢ P ((a.val + b.val) % n)` |

**R4 · `rw [pow_add]`** changes the **goal**. The lemma is `pow_add : y ^ (j + k) = y ^ j * y ^ k`.
Placeholders: `{M : Type} [Monoid M] (y : M) (j k : ℕ)`. Every group is a monoid.

| Before | After |
|---|---|
| `⊢ P (y ^ (j + k))` | `⊢ P (y ^ j * y ^ k)` |

**W1: the chain on the exponent `a + 1`, where the modulus is `Fintype.card M` itself.** R2, R1, R4, then
R15 and R16 (Part 6) for the `1`. In the exercise the modulus is `q`, so the R1 step is `pow_mod_q hq`.

```lean-goal
⊢ y ^ (a + 1).val = y ^ a.val * y
⊢ y ^ ((a.val + ZMod.val 1) % Fintype.card M) = y ^ a.val * y
⊢ y ^ (a.val + ZMod.val 1) = y ^ a.val * y
⊢ y ^ a.val * y ^ ZMod.val 1 = y ^ a.val * y
⊢ y ^ a.val * y ^ 1 = y ^ a.val * y
```

---

## Part 3 · `pow_val_mul` (MILESTONE)

Statement: `y ^ (a * b).val = (y ^ a.val) ^ b.val`. These are the same three steps as Part 2, with the
product lemmas.

**R3 · `rw [ZMod.val_mul]`** changes the **goal**. The lemma is
`ZMod.val_mul : (a * b).val = a.val * b.val % n`. Placeholders: `{n : ℕ} (a b : ZMod n)`.

| Before | After |
|---|---|
| `⊢ P (a * b).val` | `⊢ P (a.val * b.val % n)` |

**R5 · `rw [pow_mul]`** changes the **goal**. The lemma is `pow_mul : y ^ (j * k) = (y ^ j) ^ k`, the
same one as in E150. The order matters: the FIRST factor of the exponent becomes the inner power.
Placeholders: `{M : Type} [Monoid M] (y : M) (j k : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (y ^ (j * k))` | `⊢ P ((y ^ j) ^ k)` |

---

## Part 4 · `completeness`

Statement: `verifies g (g ^ x.val) (g ^ r.val) c (respond x r c)`, that is,
`g ^ (r + c * x).val = g ^ r.val * (g ^ x.val) ^ c.val`. Open the definitions, then rewrite with your two
milestones. Pass `hq` to them (`pow_val_add hq`), since `rw` cannot guess a hypothesis.

**R6 · `unfold d₁ d₂`** changes the **goal**: each defined name is replaced by its body. `rw` cannot see
inside a `def`, so open it first. Placeholders: the guide's `cube y := y ^ 3` and `twice a := a + a`.

| Before | After `unfold cube twice` |
|---|---|
| `⊢ P (cube (y ^ (twice a).val))` | `⊢ P ((y ^ (a + a).val) ^ 3)` |

**R7 · `rw [mul_comm a b]`** changes the **goal**. The lemma is `mul_comm : a * b = b * a`. With both
arguments given, only that product moves. A bare `rw [mul_comm]` swaps the first product it meets (Traps).
Placeholders: `{n : ℕ} (a b c d : ZMod n)`. Any commutative `*` works: `ℕ`, `ZMod n`, a `CommGroup`.

| Before | After |
|---|---|
| `⊢ P (c * d + a * b)` | `⊢ P (c * d + b * a)` |

---

## Part 5 · `difference` (MILESTONE)

Statement: from `h₁ : verifies g X R c₁ s₁` and `h₂ : verifies g X R c₂ s₂`, prove
`g ^ (s₁ - s₂).val = X ^ (c₁ - c₂).val`. On paper you divide the two equations and `R` cancels. In Lean
you instead split `s₁ = (s₁ - s₂) + s₂` and `c₁ = (c₁ - c₂) + c₂` inside `h₁`, substitute `h₂`, and cancel
the common factor.

**R8 · `unfold d at h`** changes the **context**: the defined name in the hypothesis `h` is replaced by
its body. `unfold d at h₁ h₂` opens both. Placeholders: `cube` as in R6, `(y z : M)`.

| Before | After |
|---|---|
| `h : cube y = z ⊢ y ^ 3 = z` | `h : y ^ 3 = z ⊢ y ^ 3 = z` |

**R9 · `rw [← sub_add_cancel a b] at h`** changes the **context**. The lemma is
`sub_add_cancel : a - b + b = a`. Right to left, it replaces every `a` in `h` by `a - b + b`, which is
how a difference gets into an exponent. Placeholders: `{A : Type} [AddGroup A] (a b : A)`. `ZMod n`, `ℤ`
and `ℝ` qualify.

| Before | After |
|---|---|
| `h : P a ⊢ P (a - b + b)` | `h : P (a - b + b) ⊢ P (a - b + b)` |

**R10 · `rw [h₂] at h₁`** changes the **context**: it rewrites the hypothesis `h₁` with the equation
`h₂`, the same way `rw [h₂]` rewrites the goal. Placeholders: `(x y : M) (h₂ : x = y)`.

| Before | After |
|---|---|
| `h₁ : P x ⊢ P y` | `h₁ : P y ⊢ P y` |

**R11 · `apply mul_right_cancel (b := w)`** changes the **goal**. The lemma is
`mul_right_cancel : a * b = c * b → a = c`. Applied to the goal `u = t`, it leaves `u * w = t * w`.
Its `b` appears only in the premise, so `apply` cannot guess it: name it with `(b := …)` (Traps).
Placeholders: `{M : Type} [CommGroup M] (u t w : M)`. Every group can cancel.

| Before | After |
|---|---|
| `⊢ u = t` | `⊢ u * w = t * w` |

**R12 · `rw [mul_left_comm]`** changes the **goal**. The lemma is `mul_left_comm : a * (b * c) = b * (a * c)`:
it swaps the first two factors of a right-nested product. Placeholders: `{M : Type} [CommGroup M] (a b c : M)`.

| Before | After |
|---|---|
| `⊢ P (a * (b * c))` | `⊢ P (b * (a * c))` |

**W2: cancel a common factor that sits in different places.** With
`h : u * (v * w) = v * (t * w)`, apply R11 with `b := v * w`, then `rw [h]`, then R12. `rw` closes the
last goal itself, by `rfl`.

```lean-goal
⊢ u = t
⊢ u * (v * w) = t * (v * w)
⊢ v * (t * w) = t * (v * w)
```

---

## Part 6 · `extract`

Statement: from `h₁`, `h₂` and `hc : c₁ ≠ c₂`, prove `X = g ^ (extractor c₁ s₁ c₂ s₂).val`. Write
`d = c₁ - c₂`. Then `g ^ ((s₁ - s₂) * d⁻¹).val = (g ^ (s₁ - s₂).val) ^ d⁻¹.val`, which is
`(X ^ d.val) ^ d⁻¹.val` by `difference`, and that is `X ^ (d * d⁻¹).val = X ^ (1 : ZMod q).val = X`.
The inverse exists because `d ≠ 0`.

**R13 · `rw [mul_inv_cancel₀ ha]`** changes the **goal**. The lemma is `mul_inv_cancel₀ : a ≠ 0 → a * a⁻¹ = 1`.
Pass the proof `ha` of `a ≠ 0`, or `rw` leaves `a ≠ 0` as a new goal. As a term, `mul_inv_cancel₀ ha` is a
proof of `a * a⁻¹ = 1`, so it also fits in a `have` (W3). Placeholders:
`{n : ℕ} [Fact n.Prime] (a : ZMod n) (ha : a ≠ 0)`. Any field qualifies, `ℚ` and `ℝ` included.

| Before | After |
|---|---|
| `⊢ P (a * a⁻¹)` | `⊢ P 1` |

**R14 · `sub_ne_zero.mpr hab`** changes the **context** when used in a `have`. The lemma is
`sub_ne_zero : a - b ≠ 0 ↔ a ≠ b`, and `.mpr` uses it right to left: a proof of `a ≠ b` becomes a proof of
`a - b ≠ 0`, ready for R13. Placeholders: `{n : ℕ} (a b : ZMod n) (hab : a ≠ b)`.

| Before | After `have hne : a - b ≠ 0 := sub_ne_zero.mpr hab` |
|---|---|
| `hab : a ≠ b ⊢ P` | `hne : a - b ≠ 0 ⊢ P` |

**R15 · `rw [ZMod.val_one]`** changes the **goal**. The lemma is `ZMod.val_one : (1 : ZMod n).val = 1`.
It needs the instance `Fact (1 < n)`, which a prime `n` supplies by itself. Placeholders: `{n : ℕ} [Fact n.Prime]`.

| Before | After |
|---|---|
| `⊢ P (ZMod.val 1)` | `⊢ P 1` |

**R16 · `rw [pow_one]`** changes the **goal**. The lemma is `pow_one : y ^ 1 = y`. Placeholders:
`{M : Type} [Monoid M] (y : M)`.

| Before | After |
|---|---|
| `⊢ P (y ^ 1)` | `⊢ P y` |

**W3: a nonzero exponent times its inverse.** From `hab : a ≠ b`, build `hne` (R14), then
`hd : (a - b) * (a - b)⁻¹ = 1` as the term `mul_inv_cancel₀ hne` (R13), then `rw [hd]`, R15 and R16. The
last `rw` closes the goal.

| Step | State after it |
|---|---|
| (start) | `hab : a ≠ b ⊢ y ^ ((a - b) * (a - b)⁻¹).val = y` |
| `have hne …` (R14) | `hne : a - b ≠ 0 ⊢ y ^ ((a - b) * (a - b)⁻¹).val = y` |
| `have hd …` (R13 as a term) | `hd : (a - b) * (a - b)⁻¹ = 1 ⊢ y ^ ((a - b) * (a - b)⁻¹).val = y` |
| `rw [hd]` | `⊢ y ^ ZMod.val 1 = y` |
| `rw [ZMod.val_one]` (R15) | `⊢ y ^ 1 = y` |
| `rw [pow_one]` (R16) | `∅` |

---

## Part 7 · `pow_val_inj` (MILESTONE)

Statement: from `hg : g ≠ 1` and `h : g ^ a.val = g ^ b.val`, prove `a = b`. Two different exponents in
`[0, q)` can give the same power only if `g` has order smaller than `q`. In a group of prime order `q`, the
order of `g` divides `q`, so it is `1` (then `g = 1`) or `q`. So: get `orderOf g = q` (R17, R18), turn `h`
into a congruence mod `q` (R19), and read it back in `ZMod q` (R20, R21).

**R17 · `rw [pow_card_eq_one]`** changes the **goal**. The lemma is `pow_card_eq_one : y ^ Fintype.card M = 1`:
every element of a finite group, raised to the group's size, is `1`. Placeholders:
`{M : Type} [Group M] [Fintype M] (y : M)`. In the exercise, the goal says `g ^ q`, so `rw [← hq]` first.

| Before | After |
|---|---|
| `⊢ P (y ^ Fintype.card M)` | `⊢ P 1` |

**R18 · `orderOf_eq_prime hp hy`** changes the **context** when used in a `have`. The lemma is
`orderOf_eq_prime : y ^ p = 1 → y ≠ 1 → orderOf y = p`, for a prime `p` (`[Fact p.Prime]`). Its first
argument must say `y ^ p = 1` with that same `p` (Traps). Placeholders:
`{M : Type} [Monoid M] {p : ℕ} [Fact p.Prime] (y : M) (hp : y ^ p = 1) (hy : y ≠ 1)`. Every group is a monoid.

| Before | After `have ho : orderOf y = p := orderOf_eq_prime hp hy` |
|---|---|
| `hp : y ^ p = 1, hy : y ≠ 1 ⊢ P` | `ho : orderOf y = p ⊢ P` |

**R19 · `rw [pow_eq_pow_iff_modEq] at h`** changes the **context**. The lemma is
`pow_eq_pow_iff_modEq : y ^ j = y ^ k ↔ j ≡ k [MOD orderOf y]`; `rw` with an `↔` replaces one statement by
the other. Placeholders: `{M : Type} [Group M] (y : M) (j k : ℕ)`. Every group qualifies (the lemma asks
for a `LeftCancelMonoid`).

| Before | After |
|---|---|
| `h : y ^ j = y ^ k ⊢ P` | `h : j ≡ k [MOD orderOf y] ⊢ P` |

**R20 · `rw [← ZMod.natCast_zmod_val a]`** changes the **goal**. The lemma is
`ZMod.natCast_zmod_val : ((a.val : ℕ) : ZMod n) = a`: casting the representative back gives `a`. Right to
left, it replaces `a` by the cast `↑a.val`. Name `a`: a bare `rw [← ZMod.natCast_zmod_val]` fails with
"Invalid rewrite argument: The pattern to be substituted is a metavariable".
Placeholders: `{n : ℕ} [NeZero n] (a : ZMod n)`; a prime `n` provides `NeZero n`.

| Before | After |
|---|---|
| `⊢ P a` | `⊢ P ↑a.val` |

**R21 · `exact (ZMod.natCast_eq_natCast_iff j k n).mpr h`** closes the **goal**. The lemma is
`ZMod.natCast_eq_natCast_iff : (j : ZMod n) = k ↔ j ≡ k [MOD n]`, and `.mpr` uses it right to left, as in
R14. Placeholders: `(j k n : ℕ) (h : j ≡ k [MOD n])`. `_ _ _` also works: Lean reads `j k n` off the goal.

| Before | After |
|---|---|
| `h : j ≡ k [MOD n] ⊢ ↑j = ↑k` | `∅` |

**W4: equal powers of an element of order `n` give equal casts.** With `ho : orderOf y = n`, apply R19 to
`h`, then `rw [ho] at h`, then R21.

| Step | State after it |
|---|---|
| (start) | `ho : orderOf y = n, h : y ^ j = y ^ k ⊢ ↑j = ↑k` |
| R19 at `h` | `h : j ≡ k [MOD orderOf y] ⊢ ↑j = ↑k` |
| `rw [ho] at h` | `h : j ≡ k [MOD n] ⊢ ↑j = ↑k` |
| R21 | `∅` |

---

## Part 8 · `extract_secret`

Statement: when the public key is `g ^ x.val` and `hg : g ≠ 1`, the extractor returns `x` itself:
`extractor c₁ s₁ c₂ s₂ = x`. `extract` gives `g ^ x.val = g ^ (extractor c₁ s₁ c₂ s₂).val`, and
`pow_val_inj` turns equal powers into equal exponents. No new entries: `apply pow_val_inj hq g hg` works the
way R11 does (the goal `e = x` becomes `g ^ e.val = g ^ x.val`), and `extract`, given all its arguments,
is an equation to `rw` with.

---

## Traps

- **`rw [← hq]` once `ZMod q` is in the goal.** In `pow_val_add`, after R2, `rw [← hq]` fails with "motive is
  not type correct". It would rewrite the `q` inside the types of `a b : ZMod q` as well. Go through the
  milestone (`rw [pow_mod_q hq]`), or start with `subst hq`, which replaces `q` by `Fintype.card G` in the
  goal AND in every hypothesis type at once: after it, `rw [ZMod.val_add, pow_mod_card, pow_add]` works.
  The same failure hits `rw [← hq] at h` in `pow_val_inj`; there, rewrite the goal `g ^ q = 1` instead.
- **`rw [pow_mod_card]` on `% q`** fails with "Did not find an occurrence of the pattern
  `?a ^ (?n % Fintype.card ?m.33)`". The goal says `q`, and only `hq` knows that this is `Fintype.card G`.
- **`simp [ZMod.val_add, pow_add]`** stops at `y ^ ((a.val + b.val) % q) = y ^ a.val * y ^ b.val`. It cannot
  drop the `% q`.
- **Rewriting before `unfold`.** In `completeness`, `rw [pow_val_add hq]` fails with "Did not find an
  occurrence of the pattern `?y ^ (?a + ?b).val`": the goal is still `verifies g (g ^ x.val) …`.
- **The factor order in `c * x`.** Without a swap, `rw [pow_val_add hq, pow_val_mul hq]` leaves
  `g ^ r.val * (g ^ c.val) ^ x.val = g ^ r.val * (g ^ x.val) ^ c.val`. A bare `mul_comm` swaps the GROUP
  product instead and leaves `(g ^ c.val) ^ x.val * g ^ r.val = g ^ r.val * (g ^ x.val) ^ c.val`. Write
  `mul_comm c x` (R7).
- **`rw [sub_add_cancel s₁ s₂] at h₁`** (left to right) fails: h₁ contains no `s₁ - s₂ + s₂` yet. Use `←` (R9).
- **`apply mul_right_cancel` without `(b := …)`** leaves two goals: `A * ?b = B * ?b`, and a goal `G` asking
  for the factor itself. Name the factor.
- **`simp at h`** on `h : A * (R * Y) = R * (B * Y)` makes no progress: it does not reorder the factors.
  (`simpa [mul_left_comm] using h` does close the goal. R11 and R12 are the step-by-step route.)
- **`ZMod.val_one` needs `Fact (1 < q)`.** Without a prime `q`, it fails with "failed to synthesize
  `Fact (1 < q)`". The spec's `[Fact q.Prime]` supplies it.
- **`rw [mul_inv_cancel₀]` with no argument** adds the side goal `c₁ - c₂ ≠ 0`. Build that fact with R14
  and pass it, as the SKELETON's `hd` does: `mul_inv_cancel₀ (sub_ne_zero.mpr hc)`.
- **`orderOf_eq_prime pow_card_eq_one hg`** fails with "Application type mismatch": `pow_card_eq_one` says
  `g ^ Fintype.card G = 1`, and R18 needs `g ^ q = 1` for the prime `q`. Prove `hgq : g ^ q = 1` first.
- **`rw [ho] at h` before R19** fails with "Did not find an occurrence of the pattern `orderOf g`": `h` is
  still `g ^ a.val = g ^ b.val`.
- **R21 without R20** fails with "Type mismatch": it proves `↑a.val = ↑b.val`, and the goal is `a = b`.
- **`apply pow_val_inj` with no arguments** fails with "failed to synthesize `Fintype ?G`": Lean cannot guess
  the group. Give it `hq g hg`.
- **`try?`** prints `Try these: [apply] grind only [ZMod.natCast_self]` and then fails with "(kernel)
  application type mismatch". The suggested line itself fails with "`grind` failed". Ignore it.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| exponent `% Fintype.card M` | `rw [pow_mod_card]` | R1 |
| `.val` of a sum / of a product | `rw [ZMod.val_add]` / `rw [ZMod.val_mul]` | R2, R3 |
| power of a sum / of a product | `rw [pow_add]` / `rw [pow_mul]` | R4, R5 |
| a milestone that needs `hq` | `rw [… hq]` | |
| open definitions in the goal | `unfold … …` | R6 |
| swap ONE product | `rw [mul_comm … …]` | R7 |
| open definitions in hypotheses | `unfold … at … …` | R8 |
| put a difference into an exponent | `rw [← sub_add_cancel … …] at …` | R9 |
| rewrite a hypothesis | `rw [h₂] at h₁` | R10 |
| cancel a right factor | `apply mul_right_cancel (b := …)` | R11 |
| swap the first two factors | `rw [mul_left_comm]` | R12 |
| `a * a⁻¹` in a field | `rw [mul_inv_cancel₀ …]` | R13 |
| `a ≠ b` → `a - b ≠ 0` | `sub_ne_zero.mpr …` | R14 |
| `(1 : ZMod q).val`, `y ^ 1` | `rw [ZMod.val_one, pow_one]` | R15, R16 |
| `y ^ Fintype.card M = 1` | `rw [pow_card_eq_one]` | R17 |
| the order of a `y ≠ 1` is the prime `p` | `orderOf_eq_prime … …` | R18 |
| equal powers → congruent exponents | `rw [pow_eq_pow_iff_modEq] at …` | R19 |
| `a` as the cast of its `.val` | `rw [← ZMod.natCast_zmod_val …]` | R20 |
| equal casts from a congruence | `(ZMod.natCast_eq_natCast_iff _ _ _).mpr …` | R21 |
| use a milestone backwards | `apply … hq …` | R11 |
| see the state | infoview | |
