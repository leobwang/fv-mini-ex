/- M260 | Perfect secrecy means every adversary guesses at chance | 15-20 min | PMF, PMF.bind, bind_comm, bind_const, rewriting under binders, Bool cases, IND game, mathlib
GOAL
  A `PMF α` is a probability distribution on `α`; `p.bind f` draws `a` from `p`, then draws from `f a`;
  `PMF.pure x` is the sure outcome `x`. A cipher gives each message `m : M` a ciphertext distribution
  `encD m : PMF C` (the random key is inside it). It is perfectly secret (`hps`) when every message has
  the same ciphertext distribution. The IND game flips a fair coin `b` (`coin`), encrypts `m₁` if `b`
  else `m₀`, shows the ciphertext `c` to an adversary `A : C → Bool` (any function at all), and outputs
  whether the guess was right (`A c == b`). Prove that under `hps` the game's outcome is itself a fair
  coin (`ind_uniform`), so every adversary wins with probability exactly `1 / 2` (`ind_win`).

GUIDE
  Entries R1–R11: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M260

-- BEGIN SPEC
noncomputable def coin : PMF Bool := PMF.uniformOfFintype Bool

noncomputable def indGame {M C : Type} (encD : M → PMF C) (m₀ m₁ : M) (A : C → Bool) : PMF Bool :=
  coin.bind fun b => (encD (if b then m₁ else m₀)).bind fun c => PMF.pure (A c == b)
-- END SPEC

/- SKELETON · ind_uniform
  1. First prove "guessing a fair coin": for EVERY fixed guess `x`, the outcome is fair,
       hg : ∀ x : Bool, (coin.bind fun b => PMF.pure (x == b)) = coin
     proof: `intro x`; compare the two distributions point by point:           R1
            split BOTH Booleans, `x` and the point:                            R2
            evaluate the four sums with `simp [coin]` (does R3, R4, R10):      R5
  2. Unfold the game:                                                          R6
  3. Use `hps` to replace every ciphertext distribution by the one for `m₀`.
     It sits under `fun b => …` and its argument mentions `b`, so `rw` cannot
     reach it:                                                                 R7
  4. The ciphertext draw no longer depends on the coin. Swap the two draws so
     the coin is drawn second, inside the ciphertext's `fun`:                  R8
     (Lean renames the bound variables: the ciphertext is now `b`, the coin `a`)
  5. The inner draw is now the left side of `hg (A b)`, still under a `fun`:   R7 with `hg`
  6. A draw whose result is never used disappears:                             R9
-/
-- BEGIN SPEC
theorem ind_uniform {M C : Type} (encD : M → PMF C) (hps : ∀ a b, encD a = encD b) (m₀ m₁ : M)
    (A : C → Bool) : indGame encD m₀ m₁ A = coin :=
-- END SPEC
  by
    have hg : ∀ x : Bool, (coin.bind fun b => PMF.pure (x == b)) = coin := by
      intro x
      ext b
      cases x <;> cases b <;> simp [coin]
    unfold indGame
    -- WHY: `rw [hps _ m₀]` fails here: `encD` sits under `fun b => …` and its argument mentions `b`.
    simp only [hps _ m₀]
    rw [PMF.bind_comm]
    simp only [hg]
    rw [PMF.bind_const]

/- SKELETON · ind_win
  1. Replace the game by `coin` with `ind_uniform`; pass `hps`, or `rw` asks you
     to prove it again as a second goal:                                       rw [h]
  2. Unfold `coin`:                                                            rw [coin]
  3. Evaluate the uniform distribution at `true`, count `Bool` and close the
     number goal in `ℝ≥0∞`; `simp` applies R10 by itself:                      R11
-/
-- BEGIN SPEC
theorem ind_win {M C : Type} (encD : M → PMF C) (hps : ∀ a b, encD a = encD b) (m₀ m₁ : M)
    (A : C → Bool) : indGame encD m₀ m₁ A true = 1 / 2 :=
-- END SPEC
  by
    rw [ind_uniform encD hps m₀ m₁ A]
    rw [coin]
    simp

end M260

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The game draws the coin first and the ciphertext second, and the ciphertext's distribution
    depends on the coin. Perfect secrecy removes that dependence: after it, the two draws are
    independent and can be swapped (R8). Then, for each fixed ciphertext `c`, the game is "guess a
    fair coin with the fixed guess `A c`", which is fair whatever the guess is.
H2. Prove `hg` first (point by point, both Booleans split, `simp [coin]`). Then: unfold `indGame`,
    `simp only [hps _ m₀]` (the `_` lets `simp` fill in each argument), `rw [PMF.bind_comm]`,
    `simp only [hg]`, and finish with `PMF.bind_const`.
H3. `hg`: `intro x; ext b; cases x <;> cases b <;> simp [coin]`.
    `ind_win`: `rw [ind_uniform encD hps m₀ m₁ A, coin]`, then `simp`.
-/
