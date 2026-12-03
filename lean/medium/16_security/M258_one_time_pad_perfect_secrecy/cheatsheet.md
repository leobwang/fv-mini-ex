# M258 · One-time pad perfect secrecy: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `intro`, `apply`, `exact`, `rw`, `·` to focus a goal.
E149: the one-time pad on bit vectors, `unfold`, and a chain of `rw` with cancellation lemmas. **New here:**
Mathlib's probability distributions `PMF` on a finite type, the uniform distribution, the image
distribution `PMF.map`, and *perfect secrecy*: the ciphertext distribution does not depend on the
message, so seeing the ciphertext tells the attacker nothing. Technically: proving two distributions
equal pointwise, collapsing a sum `∑'` to its single nonzero term, `if` branches, and cancellation in a
group that need not be commutative.

The objects, all frozen in the spec:

- `G` with `[AddGroup G] [Fintype G]`: a finite group written with `+`, `0` and `-`. Nothing says
  `a + b = b + a`.
- `enc k m = m + k`: the ciphertext of message `m` under key `k` (E149 used `m ^^^ k` on bit vectors).
- `PMF.uniformOfFintype G`: the uniform key, each of the `Fintype.card G` elements with probability
  `1 / Fintype.card G`.
- `PMF.map (fun k => enc k m) (PMF.uniformOfFintype G)`: the distribution of the ciphertext when the key
  is uniform and the message is `m`.
- `Fin n → ZMod 2`: n-bit strings. `ZMod 2` is `{0, 1}` with `1 + 1 = 0`, so `+` on strings is bitwise XOR.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
  `∅` means the goal is closed. (Here `G` in `Γ ⊢ G` means "the goal", while in the exercise `G` is
  the group; the cells never mix the two.)
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`.
- Entries use the guide's toy objects, **not** the exercise's: the doubling map `twice x = x + x` plays
  the role of `enc` for `unfold`; negation `fun k => -k` plays the role of `fun k => enc k m` in W1; and
  strings of digits mod 3, `Fin n → ZMod 3`, play the role of the bit strings in R13.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `PMF G` | a probability distribution on `G` (probability mass function); `p c` is the probability of `c` |
| `ENNReal`, `ℝ≥0∞` | the extended nonnegative reals `[0, ∞]`, where probabilities live |
| `(PMF.uniformOfFintype G) c` | the probability of `c` under the uniform distribution |
| `(PMF.map f p) c` | the probability that `f k = c` when `k` is drawn from `p` |
| `∑' (a : G), …` | the sum over every `a : G` (a `tsum`; here it is a finite sum) |
| `if c = enc a m then (PMF.uniformOfFintype G) a else 0` | the term of key `a`: it counts only if `a` encrypts `m` to `c` |
| `↑(Fintype.card G)` | the number of elements of `G`, cast into `ℝ≥0∞` |
| `x⁻¹` | `1 / x`; `(2 ^ n)⁻¹` is `2⁻ⁿ` |
| `b' ≠ -m + c` | `¬(b' = -m + c)`: `¬A` is `A → False` |
| `case hnc` | the side goal `¬…` that `rw [if_neg]` adds (R8) |
| `inst✝¹ : AddGroup G`, `inst✝ : Fintype G` | the unnamed instance hypotheses from `[AddGroup G] [Fintype G]` |
| `- -c` | `-(-c)` |

---

## Part 1 · `otp_uniform`

Statement: for every message `m`, the ciphertext `enc k m = m + k` of a uniform key `k` is itself
uniform. Pointwise: for every `c`, exactly one key, `k = -m + c`, gives `m + k = c`, so `c` has
probability `1 / |G|`.

### Equality of distributions, and the sum

**R1 · `ext c`** changes the **goal and the context**. It uses `PMF.ext`: two distributions are equal
when they give every point the same probability. Placeholders: `{α : Type} (p q : PMF α)`.

| Before | After |
|---|---|
| `⊢ p = q` | `c : α ⊢ p c = q c` |

**R2 · `rw [PMF.map_apply]`** changes the **goal**. The lemma is
`(PMF.map f p) b = ∑' a, if b = f a then p a else 0`: the probability of `b` is the total probability
of the inputs that `f` sends to `b`. It applies only to a value at a point, so use it after R1.
Placeholders: `{α β : Type} (f : α → β) (p : PMF α) (b : β)`.

| Before | After |
|---|---|
| `⊢ P ((PMF.map f p) b)` | `⊢ P (∑' (a : α), if b = f a then p a else 0)` |

**R3 · `rw [tsum_eq_single a]`** changes the **goal list**. The lemma is
`(∀ b' ≠ a, f b' = 0) → ∑' x, f x = f a`: if every term but the one at `a` is `0`, the sum is that one
term. `rw` replaces the sum and adds the premise as a second goal. Placeholders:
`{α : Type} (f : α → ENNReal) (a : α)`. You choose `a`: the one key whose term is not `0`.

| Before | After |
|---|---|
| `⊢ P (∑' (x : α), f x)` | `⊢ P (f a)`, `⊢ ∀ (b' : α), b' ≠ a → f b' = 0` |

Focus each of the two goals with `·`.

### The first goal: the one key that counts

**R4 · `unfold d`** changes the **goal**; **`unfold d at h`** changes the hypothesis `h`. Each replaces
the defined name `d` by its body. Placeholders: `{G : Type} [AddGroup G] (x y : G)` and the toy
`twice x = x + x`.

| Before | After |
|---|---|
| `⊢ P (twice x)` | `⊢ P (x + x)` |
| `hx : y = twice x ⊢ y = x + x` | `hx : y = x + x ⊢ y = x + x` |

**R5 · `rw [add_neg_cancel_left]`** changes the **goal**. The lemma is `a + (-a + b) = b`. It holds in
every group, commutative or not, because `-a` sits right next to `a`. Placeholders:
`{G : Type} [AddGroup G] (a b : G)`.

| Before | After |
|---|---|
| `⊢ P (a + (-a + b))` | `⊢ P b` |

**R7 · `rw [if_pos rfl]`** changes the **goal**: an `if` whose condition is `a = a` becomes its `then`
branch. `if_pos` needs a proof of the condition, and `rfl` proves `a = a`. Placeholders:
`{α β : Type} [DecidableEq α] (a : α) (x y : β)`. An `if` needs a decidable condition; in the exercise
that instance comes from `PMF.map_apply` (classical logic), so you never write it.

| Before | After |
|---|---|
| `⊢ P (if a = a then x else y)` | `⊢ P x` |

**R11 · `rw [PMF.uniformOfFintype_apply]`** changes the **goal**. The lemma is
`(PMF.uniformOfFintype α) a = (↑(Fintype.card α))⁻¹`. Placeholders: `{α : Type} [Fintype α] [Nonempty α]
(a b : α)` (a finite type with at least one element; a group has `0`, so Lean finds `Nonempty`).
One `rw` fixes `a` at its first match, so a goal with two points needs two `rw`s; after the second,
both sides are equal and `rw` closes the goal.

| Before | After the first `rw` | After the second |
|---|---|---|
| `⊢ (PMF.uniformOfFintype α) a = (PMF.uniformOfFintype α) b` | `⊢ (↑(Fintype.card α))⁻¹ = (PMF.uniformOfFintype α) b` | ∅ |

### The second goal: every other key contributes 0

**R9 · `intro`** changes the **context**. On `∀ b, b ≠ a → Q b` it names the point and the hypothesis.
On `¬p` it names a proof of `p`, because `¬p` is `p → False`. Placeholders: `{α : Type} (a : α)
(Q : α → Prop)`, `(p : Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ (b : α), b ≠ a → Q b` | `b : α, hb : b ≠ a ⊢ Q b` |
| `⊢ ¬p` | `hp : p ⊢ False` |

**R8 · `rw [if_neg]`** changes the **goal list**: an `if` becomes its `else` branch, and the side goal
`¬p` (case `hnc`) asks you to show the condition is false. Placeholders: `{β : Type} (p : Prop)
[Decidable p] (x y : β)`. In the exercise the `else` branch is `0`, so the main goal becomes `0 = 0`,
which `rw` closes by itself: only the side goal is left.

| Before | After |
|---|---|
| `⊢ P (if p then x else y)` | `⊢ P y`, `⊢ ¬p` |

**R10 · `apply hb`** with `hb : b ≠ a` changes the **goal**. `b ≠ a` is `b = a → False`, so on the goal
`False` it leaves `b = a` to prove. Placeholders: `{α : Type} (a b : α)`.

| Before | After |
|---|---|
| `hb : b ≠ a ⊢ False` | `hb : b ≠ a ⊢ b = a` |

**R6 · `rw [neg_add_cancel_left]`** changes the **goal**. The lemma is `-a + (a + b) = b`, the mirror of
R5. Placeholders: `{G : Type} [AddGroup G] (a b : G)`.

| Before | After |
|---|---|
| `⊢ P (-a + (a + b))` | `⊢ P b` |

### Worked combination W1 (negation, not the exercise's `enc`)

**W1.** `PMF.map (fun k => -k) (PMF.uniformOfFintype G) = PMF.uniformOfFintype G`. The one key that
negates to `c` is `-c`. After R1, R2 and `rw [tsum_eq_single (-c)]` (R3), the two goals are:

```lean-goal
⊢ (if c = - -c then (PMF.uniformOfFintype G) (-c) else 0) = (PMF.uniformOfFintype G) c
⊢ ∀ (b' : G), b' ≠ -c → (if c = -b' then (PMF.uniformOfFintype G) b' else 0) = 0
```

`rw [neg_neg, if_pos rfl]` (`neg_neg : - -a = a`, then R7) leaves the two uniform values, which R11
closes. In the second goal R9, R8, R9 and R10 lead to:

```lean-goal
⊢ ¬c = -k
⊢ False
⊢ k = -c
```

and `rw [h, neg_neg]` finishes. In the exercise the key is found by solving `m + k = c`, and the
cancellations are R5 and R6 instead of `neg_neg`.

---

## Part 2 · `otp_perfect`

Statement: messages `m₀` and `m₁` give the same ciphertext distribution. That is perfect secrecy: the
attacker's view does not depend on the message. Both sides are uniform by `otp_uniform`.

**R12 · `rw [thm]`** with a theorem proved earlier (in the guide, a hypothesis `hg : ∀ a, g a = z`)
changes the **goal**. The first match fixes the theorem's variables (here `a`), so only that side is
rewritten. A second `rw [thm]` matches the other side, and `rw` then closes `z = z`. Placeholders:
`{α β : Type} (g : α → β) (z : β) (a b : α)`.

| Before | After the first `rw [hg]` | After the second |
|---|---|---|
| `⊢ g a = g b` | `⊢ z = g b` | ∅ |

---

## Part 3 · `otp_bits_prob`

Statement: for n-bit strings, every ciphertext `c` has probability `2⁻ⁿ`, whatever the message `m`.
`otp_uniform` applies with `G := Fin n → ZMod 2` (R12: `rw` finds the instance by itself), and what is
left is the probability of `c` under the uniform distribution on bit strings.

**R13 · `simp`** **closes** the probability of one point under the uniform distribution on a concrete
finite type. It applies R11, counts the type, and moves the cast through the power. `simp?` reports
`simp only [PMF.uniformOfFintype_apply, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]`. Placeholders: `(n : ℕ)
(c : Fin n → ZMod 3)`, strings of `n` digits mod 3, of which there are `3 ^ n`.

| Before | After |
|---|---|
| `⊢ (PMF.uniformOfFintype (Fin n → ZMod 3)) c = (3 ^ n)⁻¹` | ∅ |

---

## Traps

- **The wrong key.** `G` need not be commutative, so `m + k = c` is solved by `k = -m + c`. With
  `tsum_eq_single (c - m)` the first goal becomes `c = m + (c - m)`, which is false in general, and
  `rw [add_neg_cancel_left]` fails: "Did not find an occurrence of the pattern ?a + (-?a + ?b)".
- **`abel` needs a commutative group.** On `k = -m + (m + k)` it fails with "`abel_nf` made no progress
  on the goal". Use R6.
- **`PMF.map_apply` before `ext`.** On `PMF.map … = PMF.uniformOfFintype G` the rewrite fails ("Did not
  find an occurrence of the pattern (PMF.map ?f ?p) ?b"): the lemma is about the probability of one
  point. Run R1 first.
- **`rw [if_pos]` without `rfl`** leaves the condition as an extra goal (`⊢ c = c`, case `hc`). Write
  `if_pos rfl`.
- **One `rw [otp_uniform]` in `otp_perfect`** rewrites only the left side and leaves
  `PMF.uniformOfFintype G = PMF.map (fun k => enc k m₁) (PMF.uniformOfFintype G)`. Rewrite twice (R12).
- **`rfl` on a uniform probability** such as `(PMF.uniformOfFintype (Fin n → ZMod 3)) c = (3 ^ n)⁻¹`
  fails ("is not definitionally equal"). Use R13.
- **Plain `simp` on `otp_bits_prob`** does not close it: `simp` does not know `otp_uniform`. Rewrite with
  it first (R12).
- **`try?` on `otp_bits_prob`** suggests `grind only [ZMod.natCast_self]`, which the kernel then rejects
  ("(kernel) application type mismatch"). A proof that only the elaborator accepts does not count.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| two distributions are equal | `ext c` | R1 |
| probability of a point under `PMF.map` | `rw [PMF.map_apply]` | R2 |
| keep the one nonzero term of `∑'` | `rw [tsum_eq_single …]` (the key that hits `c`), then `·` per goal | R3 |
| replace a defined name by its body | `unfold …` / `unfold … at h` | R4 |
| `a + (-a + b)` → `b` / `-a + (a + b)` → `b` | `rw [add_neg_cancel_left]` / `rw [neg_add_cancel_left]` | R5, R6 |
| take the `then` branch of `if a = a` | `rw [if_pos rfl]` | R7 |
| take the `else` branch, prove the condition false | `rw [if_neg]` | R8 |
| name a point and a hypothesis, or open a `¬` | `intro …` | R9 |
| goal `False` with `hb : b ≠ a` | `apply hb` | R10 |
| probability under the uniform distribution | `rw [PMF.uniformOfFintype_apply]` (once per point) | R11 |
| use an earlier theorem on both sides | `rw [thm, thm]` | R12 |
| uniform probability on a concrete type such as `Fin n → ZMod 3` | `simp` | R13 |
| see the state | infoview | |
