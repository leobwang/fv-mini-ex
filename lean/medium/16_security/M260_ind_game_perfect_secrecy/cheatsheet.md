# M260 · Perfect secrecy means every adversary guesses at chance: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `intro`, `exact`, `rw`, `simp`, `have`, `<;>`.
**New here:** Mathlib's probability distributions `PMF`, and *game-based security*: a cipher is secure
when no adversary does better than a coin flip in a guessing game. Technically: rewriting under a `fun`
with `simp only`, swapping two independent draws with `PMF.bind_comm`, dropping an unused draw with
`PMF.bind_const`, comparing distributions point by point, and the exact value of a uniform probability.

The objects, all frozen in the spec:

- `PMF α`: a probability distribution on `α`. Applied to a point, `p a` is the probability of `a`, a
  number in `ℝ≥0∞` (the extended nonnegative reals `[0, ∞]`, Mathlib's `ENNReal`).
- `p.bind f` (`PMF.bind p f`): draw `a` from `p`, then draw from the distribution `f a`. Nested binds
  are a sequence of draws, read left to right.
- `PMF.pure x`: the distribution that gives `x` with probability 1.
- `coin := PMF.uniformOfFintype Bool`: the fair bit, `1/2` on `false` and on `true`.
- `encD : M → PMF C`: the cipher's ciphertext distribution for each message (the key is drawn inside
  it). Perfect secrecy is `hps : ∀ a b, encD a = encD b`.
- `indGame encD m₀ m₁ A`: flip `b` from `coin`, draw a ciphertext `c` from `encD m₁` if `b`, else from
  `encD m₀`, and output `A c == b` (`true` when the adversary `A : C → Bool` guessed `b`). The adversary
  is any function; there is no bound on its computing power. A randomized adversary is a weighted average
  of deterministic ones, so it also wins with probability exactly `1/2`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
  `∅` means the goal is closed.
- `P` is "the rest of your goal". The step changes only the part shown inside `P (…)`.
- Entries use the guide's own objects, **not** the exercise's: the fair bit `fair` plays `coin`;
  `twoDraws p` (two samples from `p`) plays `indGame` for unfolding; a function `f` with
  `hf : ∀ x y, f x = f y` plays `encD` with `hps`; `g b` plays the argument
  `if b = true then m₁ else m₀`. Distributions `p`, `q` and a body `f a b` stand for the draws in the game.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `coin.bind fun b => …` | draw `b` from `coin`, then continue with `…` |
| `(encD m₀).bind fun c => …` | draw a ciphertext `c` from `encD m₀`, then continue |
| `if b = true then m₁ else m₀` | the spec's `if b then m₁ else m₀`: Lean shows a `Bool` condition as `b = true` |
| `A c == b` | `true` exactly when the guess `A c` equals `b` (Boolean equality) |
| `PMF.pure !b` | the sure outcome `not b` |
| `coin true`, `(p.bind f) b` | the probability of the outcome `true`, of the outcome `b` |
| `∑' (a : α), p a * (f a) b` | the sum over all `a` of `p a · (f a) b` (`∑'` is Mathlib's sum of a family, `tsum`) |
| `fun x => q` | a function that ignores its argument (Lean names an unused bound variable `x`) |
| `(↑(Fintype.card α))⁻¹` | `1 / (number of elements of α)`, the number cast into `ℝ≥0∞` |
| `2⁻¹` | `1/2` in `ℝ≥0∞` |
| `case false.true` | after `cases x <;> cases b`: the goal with `x := false`, `b := true` |
| `inst✝ : Nonempty α` | an unnamed type-class assumption from the statement (`[Nonempty α]`) |

---

## Part 1 · `ind_uniform`

Statement: if `hps : ∀ a b, encD a = encD b`, then for all messages `m₀ m₁` and every adversary `A`,
`indGame encD m₀ m₁ A = coin`: the game's outcome is a fair bit. The idea: once the ciphertext no longer
depends on `b`, draw it first; for a fixed ciphertext `c` the game is "the fixed guess `A c` against a fair
coin", which is fair whatever the guess is.

### The guess-of-a-coin fact `hg`: compare point by point

**R1 · `ext a`** changes the **goal and the context**. It uses `PMF.ext`: two distributions are equal when
every point has the same probability. Placeholders: `{α : Type} (p q : PMF α)`.

| Before | After |
|---|---|
| `⊢ p = q` | `a : α ⊢ p a = q a` |

**R2 · `cases x <;> cases y`** changes the **goal list and the context**. `x y : Bool` leave the context, and
there is one goal for each pair of values, named `case false.false`, …, `case true.true`. Placeholders:
`(P : Bool → Bool → Prop) (x y : Bool)`.

| Before | After |
|---|---|
| `⊢ P x y` | `⊢ P false false`, `⊢ P false true`, `⊢ P true false`, `⊢ P true true` |

**R3 · `PMF.bind_apply`** changes the **goal**: the probability of `b` after two draws is a sum over the first
draw, $(p \mathbin{\text{bind}} f)(b) = \sum_a p(a)\, f(a)(b)$. Placeholders:
`{α β : Type} (p : PMF α) (f : α → PMF β) (b : β)`.

| Before | After |
|---|---|
| `⊢ P ((p.bind f) b)` | `⊢ P (∑' (a : α), p a * (f a) b)` |

**R4 · `PMF.pure_apply`** changes the **goal**: the sure outcome `x` gives the point `y` probability `1` if
`y = x` and `0` otherwise. The lemma is `PMF.pure_apply (a a' : α) : (PMF.pure a) a' = if a' = a then 1 else 0`.
Placeholders: `{α : Type} (x y : α)`. (The guide writes `open Classical in` before the example only so that
`h` can mention that `if` for a type without decidable equality; you never need it in the exercise.)

| Before | After |
|---|---|
| `⊢ P ((PMF.pure x) y)` | `⊢ P (if y = x then 1 else 0)` |

**R5 · `simp [d]`** **closes** an equation between probabilities of distributions on `Bool` at concrete
points. It unfolds `d`, applies R3, R4 and R10 by itself, sums over the two values of `Bool`, and does the
arithmetic. It needs **concrete** Booleans: with a variable left it stops at an `if`
(Traps). Example: `(fair.bind fun b => PMF.pure !b) true = fair true` closes with `simp [fair]`.

W1 in the guide chains R1, R2, R5 on an adversary who sees the bit and always wins:

| Before | After `ext b` |
|---|---|
| `⊢ (fair.bind fun b => PMF.pure (b == b)) = PMF.pure true` | `⊢ (fair.bind fun b => PMF.pure (b == b)) b = (PMF.pure true) b` |

### The game itself

**R6 · `unfold d`** changes the **goal**: the defined name `d` is replaced by its body. Placeholders:
`{α : Type} (p : PMF α)`, `d := twoDraws`.

| Before | After |
|---|---|
| `⊢ P (twoDraws p)` | `⊢ P (p.bind fun a => p.bind fun b => PMF.pure (a, b))` |

**R7 · `simp only [hf _ a]`** changes the **goal**: it rewrites inside a `fun b => …`, where `rw` cannot.
`hf _ a` is `hf` with its second argument fixed to `a`, so it reads `f ?x = f a`; `simp` fills in `?x`
separately at every place it rewrites, even when that argument mentions the bound variable `b`. A
hypothesis `hq : ∀ x, F x = q` works the same way: `simp only [hq]` rewrites every `F …` under any `fun`.
Placeholders: `{α β : Type} (f : α → β) (g : Bool → α) (a : α)`.

| Before | After |
|---|---|
| `hf : ∀ (x y : α), f x = f y ⊢ P fun b => f (g b)` | `hf : ∀ (x y : α), f x = f y ⊢ P fun b => f a` |

**R8 · `rw [PMF.bind_comm]`** changes the **goal**: two draws that do not depend on each other can be done in
either order. The lemma is
`PMF.bind_comm (p : PMF α) (q : PMF β) (f : α → β → PMF γ) : (p.bind fun a => q.bind (f a)) = q.bind fun b => p.bind fun a => f a b`.
The second draw `q` must not mention `a`; if it does, `rw` finds no match (Traps). Placeholders:
`{α β γ : Type} (p : PMF α) (q : PMF β) (f : α → β → PMF γ)`.

| Before | After |
|---|---|
| `⊢ P (p.bind fun a => q.bind fun b => f a b)` | `⊢ P (q.bind fun b => p.bind fun a => f a b)` |

**R9 · `rw [PMF.bind_const]`** changes the **goal**: a draw whose result is never used can be dropped. The
lemma is `PMF.bind_const (p : PMF α) (q : PMF β) : (p.bind fun _ => q) = q`. Placeholders:
`{α β : Type} (p : PMF α) (q : PMF β)`.

| Before | After |
|---|---|
| `⊢ P (p.bind fun x => q)` | `⊢ P q` |

W2 in the guide chains R8, then R9 under a `fun` (with `simp only`, as in R7), then `PMF.bind_pure`
(`p.bind PMF.pure = p`):

```lean-goal
⊢ (p.bind fun x => q.bind fun b => PMF.pure b) = q
⊢ (q.bind fun b => p.bind fun a => PMF.pure b) = q
⊢ (q.bind fun b => PMF.pure b) = q
```

---

## Part 2 · `ind_win`

Statement: under the same `hps`, `indGame encD m₀ m₁ A true = 1 / 2`: the adversary wins with probability
exactly one half. Rewrite with `ind_uniform` first (TACTIC_STATES: `rw [h]`), giving it its arguments in
order; then the goal is the value of the fair bit at `true`. `rw [coin]` unfolds `coin`, as R6 does.
After that, one `simp` (R11) finishes: it applies R10 by itself, so you do not need to `rw` with it.

**R10 · `rw [PMF.uniformOfFintype_apply]`** changes the **goal**: every point of a uniform distribution has
probability `1 / (number of elements)`. The lemma is
`PMF.uniformOfFintype_apply (a : α) : (PMF.uniformOfFintype α) a = (↑(Fintype.card α))⁻¹`.
Placeholders: `{α : Type} [Fintype α] [Nonempty α] (a : α)`: `α` is finite and has an element, as `Bool`
and `Fin 3` do.

| Before | After |
|---|---|
| `⊢ P ((PMF.uniformOfFintype α) a)` | `⊢ P (↑(Fintype.card α))⁻¹` |

**R11 · `simp`** **closes** the number goal that R10 leaves, such as `(↑(Fintype.card (Fin 3)))⁻¹ = 1 / 3`.
`PMF.uniformOfFintype_apply` is a simp lemma, so `simp` also closes the goal before R10. It counts the type (`Fintype.card_bool : Fintype.card Bool = 2`, `Fintype.card_fin : Fintype.card (Fin n) = n`
are simp lemmas) and then matches the cast natural number with the numeral on the right.

W3 in the guide chains R10 and R11 on one face of a fair three-sided die:

```lean-goal
⊢ (PMF.uniformOfFintype (Fin 3)) 0 = 1 / 3
⊢ (↑(Fintype.card (Fin 3)))⁻¹ = 1 / 3
```

---

## Traps

- **`rw` cannot reach under `fun b => …`.** After unfolding, `rw [hps _ m₀]` fails with "Did not find an
  occurrence of the pattern `encD ?m…`": the argument `if b = true then m₁ else m₀` mentions the bound `b`.
  Use `simp only` (R7). The same goes for `hg`: `rw [hg]` finds no `coin.bind fun b => PMF.pure (?x == b)`
  inside `fun b => …`; `simp only [hg]` works.
- **Give `hps` its second argument.** `simp only [hps]` makes no progress: `hps` has the same shape on both
  sides, so `simp` will not choose a direction. `hps _ m₀` points every ciphertext distribution at `m₀`.
- **Do not rewrite `encD` itself.** With `h : encD = fun _ => encD m₀`, `simp only [h]` fails with
  "maximum recursion depth has been reached": the right side contains `encD` again.
- **Secrecy before swapping.** `rw [PMF.bind_comm]` straight after unfolding finds no match: the ciphertext
  draw `encD (if b = true then m₁ else m₀)` depends on the coin, so the draws cannot be swapped. That is
  exactly where perfect secrecy is used.
- **`PMF.bind_const` needs a draw that is really unused.** Before `simp only [hg]`, `rw [PMF.bind_const]`
  finds no `PMF.bind ?p fun x => ?q`.
- **Compare `hg`'s two sides point by point.** `cases x <;> simp [coin]` without `ext` leaves
  `((PMF.uniformOfFintype Bool).bind fun b => PMF.pure !b) = PMF.uniformOfFintype Bool` for `x = false`:
  `simp` does not prove equalities of distributions directly. **Split both Booleans.** After `ext b`,
  `simp [coin]` alone stops at `((if b = x then 2⁻¹ else 0) + if b = !x then 2⁻¹ else 0) = 2⁻¹`.
- **Bound names change after the swap.** After `rw [PMF.bind_comm]` the infoview shows the ciphertext draw
  first as `fun b => …` and the coin inside it as `fun a => …`: Lean reuses the name `b` for the
  ciphertext, so `b` no longer means the coin. The inner draw is the left side of `hg (A b)`.
- **`rw [ind_uniform]` without arguments** works but adds a second goal `⊢ ∀ (a b : M), encD a = encD b`
  (`case hps`): `rw` cannot guess a hypothesis. Pass `hps`, or close that goal with `exact hps`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact for every guess, proved before the main steps | `have hg : ∀ x : Bool, … := by` | TACTIC_STATES |
| equality of two distributions → one point | `ext a` | R1 |
| every combination of two Booleans | `cases x <;> cases y` | R2 |
| probabilities on `Bool` at concrete points | `simp [d]` (applies R3, R4, R10) | R5 |
| replace a name by its body | `unfold d` | R6 |
| rewrite under `fun b => …` | `simp only [hf _ a]`, `simp only [hq]` | R7 |
| swap two independent draws | `rw [PMF.bind_comm]` | R8 |
| drop a draw that is never used | `rw [PMF.bind_const]` | R9 |
| use the earlier theorem | `rw [ind_uniform …]`, arguments in order | TACTIC_STATES |
| probability of one point of a uniform distribution | `rw [PMF.uniformOfFintype_apply]` (or let `simp` do it) | R10 |
| count the type, then the numerals in `ℝ≥0∞` | `simp` | R11 |
| see the state | infoview | |
