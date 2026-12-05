/- M352 | No look-ahead: non-anticipating strategies and backtest PnL | 15-20 min | paths ℕ → E, dependent Fin prefixes, dite with default, funext, congr, Finset.sum_congr, Function.update, counterexample, mathlib
GOAL
  A market-data path `ω : ℕ → E` gives the event seen at each step `t` (`E` is any event type). A
  strategy `σ : (ℕ → E) → ℕ → A` chooses an action `σ ω t` of type `A` at step `t`. It has no
  look-ahead (is non-anticipating) if `σ ω t` depends only on `ω 0, …, ω t`. Prove: (1) that holds
  iff `σ` factors through the prefix `fun i : Fin (t + 1) => ω i`; (2) a non-anticipating position's
  backtest PnL up to step `T` depends only on `ω 0, …, ω T`; (3) holding the next price move,
  `peek ω t = ω (t + 1) - ω t`, is a strategy with look-ahead.

GUIDE
  Entries R1–R20: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M352

/- MODEL: a backtest audited for look-ahead.
  · Time is a step index `t : ℕ`. A path `ω : ℕ → E` is the whole data set: `ω t` is the event
    (tick, quote, bar) observed at step `t`.
  · A strategy is a function of the WHOLE path, `σ : (ℕ → E) → ℕ → A`, so the type allows peeking.
    "No look-ahead" is the property `NonAnticipating σ`: two paths that agree up to step `t` get the
    same action at step `t`. Part (1) shows it equals the type version, where the strategy at step
    `t` receives only the prefix `Fin (t + 1) → E` (steps `0, …, t`).
  · Prices are integer ticks: `price : E → ℤ` reads the mark from an event. Positions are signed
    integer lots `σ ω t : ℤ`; `σ ω t > 0` is long (bought), `< 0` short.
  · Backtest PnL: the position chosen at step `t` (after seeing `ω t`) is held from `t` to `t + 1`
    and earns `σ ω t * (price (ω (t + 1)) - price (ω t))`. `pnl` adds this up for `t < T`. Trades
    happen at the mark: no spread, fees or impact (the inventory term of M348 with every fill at the
    mid).
  · `peek` takes `E = ℤ` (the event is the price itself). No theorem here says anything is
    profitable.
-/

-- BEGIN SPEC
/-- No look-ahead: the action at step `t` depends only on the path up to step `t`. -/
def NonAnticipating {E A : Type} (σ : (ℕ → E) → ℕ → A) : Prop :=
  ∀ (ω ω' : ℕ → E) (t : ℕ), (∀ s ≤ t, ω s = ω' s) → σ ω t = σ ω' t

/-- Backtest PnL up to step `T`: hold `σ ω t` lots from step `t` to step `t + 1`, for `t < T`. -/
def pnl {E : Type} (price : E → ℤ) (σ : (ℕ → E) → ℕ → ℤ) (ω : ℕ → E) (T : ℕ) : ℤ :=
  ∑ t ∈ Finset.range T, σ ω t * (price (ω (t + 1)) - price (ω t))

/-- The look-ahead position: hold exactly the next price move. -/
def peek (ω : ℕ → ℤ) (t : ℕ) : ℤ := ω (t + 1) - ω t
-- END SPEC

/- SKELETON · nonAnticipating_iff   (replace `sorry` with `by`, then these steps)
  1. Split the `↔` into its two directions:                                            R1
  2. (→) intro h. Give the prefix strategy `f` now and prove its equation next:        R2
       f t p := σ (path that follows `p` up to step t, then `default`) t
     the path is a dependent `if`: when `hs : s ≤ t`, the index `⟨s, _⟩ : Fin (t + 1)`
     is legal (its bound `s < t + 1` by omega); otherwise `default`:                   R3, R4
     intro ω t. The goal `σ ω t = f t (fun i => ω ↑i)` is an instance of `h`:           R5
     Checkpoint: the goal is then
       `∀ s ≤ t, ω s = if hs : s ≤ t then (fun i => ω ↑i) ⟨s, ⋯⟩ else default`.
     intro s hs; the `if` takes its first branch, and the two sides are then equal:    R6
  3. (←) unpack the `∃`, then introduce ω ω' t and the agreement hypothesis:           R7
     rewrite both sides with the factorisation:                                       rw [hf ω t, hf ω' t]
     both sides apply `f t`; compare the prefixes, point by point:                     R8, R9
     Checkpoint: the goal is then `ω ↑i = ω' ↑i` with `i : Fin (t + 1)`.
     use the agreement hypothesis at `↑i`; omega knows `↑i < t + 1`:                   R10
-/
-- BEGIN SPEC
theorem nonAnticipating_iff {E A : Type} [Inhabited E] (σ : (ℕ → E) → ℕ → A) :
    NonAnticipating σ ↔
      ∃ f : (t : ℕ) → (Fin (t + 1) → E) → A, ∀ ω t, σ ω t = f t (fun i => ω i) :=
-- END SPEC
  by
    constructor
    · intro h
      -- WHY: `s ≤ t` is named `hs` so that the index `⟨s, _⟩ : Fin (t + 1)` can use it; past step
      -- `t` the extended path is `default`, which is why `[Inhabited E]` is needed.
      refine ⟨fun t p => σ (fun s => if hs : s ≤ t then p ⟨s, by omega⟩ else default) t, ?_⟩
      intro ω t
      apply h
      intro s hs
      rw [dif_pos hs]
    · rintro ⟨f, hf⟩ ω ω' t hagree
      rw [hf ω t, hf ω' t]
      congr 1
      funext i
      -- WHY: `i : Fin (t + 1)` carries `↑i < t + 1`, and omega uses that bound by itself.
      exact hagree i (by omega)

/- SKELETON · pnl_eq_of_agree   (replace `sorry` with `by`, then these steps)
  1. Unfold `pnl`; both sides are sums over `Finset.range T`:                          R11
  2. Compare the sums term by term:                                                   R12
     Checkpoint: the goal is then
       `∀ x ∈ Finset.range T, σ ω x * (price (ω (x + 1)) - price (ω x)) = σ ω' x * (…)`.
  3. intro t ht, and turn `ht : t ∈ Finset.range T` into `ht : t < T`:                  R13
  4. Rewrite three terms (any order):
       `σ ω t` with `hσ`, given agreement up to `t` (restricted from `h` by omega)     R14, R15
       `ω t` and `ω (t + 1)` with `h`, each side condition by omega                    R15
     The two sides are then identical and `rw` closes the goal.
-/
-- BEGIN SPEC
theorem pnl_eq_of_agree {E : Type} (price : E → ℤ) (σ : (ℕ → E) → ℕ → ℤ)
    (hσ : NonAnticipating σ) (ω ω' : ℕ → E) (T : ℕ) (h : ∀ s ≤ T, ω s = ω' s) :
    pnl price σ ω T = pnl price σ ω' T :=
-- END SPEC
  by
    unfold pnl
    refine Finset.sum_congr rfl ?_
    intro t ht
    rw [Finset.mem_range] at ht
    -- WHY: `hσ` needs agreement only up to `t`, which follows from agreement up to `T > t`.
    -- `h t` rewrites `ω t` but not `ω (t + 1)`, so the next price needs its own rewrite.
    rw [hσ ω ω' t (fun s hs => h s (by omega)), h t (by omega), h (t + 1) (by omega)]

/- SKELETON · peek_not_nonAnticipating   (replace `sorry` with `by`, then these steps)
  1. `¬ P` is `P → False`: intro h                                                     R16
  2. Use `h` on two paths that agree at step 0 and differ at step 1, at t = 0:          R17
       ω := fun _ => 0,   ω' := Function.update (fun _ => 0) 1 1   (1 at step 1, else 0)
     the agreement goal `0 = Function.update (fun x => 0) 1 1 s` with `hs : s ≤ 0`:
       intro s hs, then rewrite the update away (`s ≠ 1` by omega):                    R18
     Checkpoint: the context then has
       `h0 : peek (fun x => 0) 0 = peek (Function.update (fun x => 0) 1 1) 0`.
  3. Unfold `peek` in h0 and evaluate the updates; h0 becomes `0 = 1`, which is
     false, and that closes the goal:                                                 R19, R20
-/
-- BEGIN SPEC
theorem peek_not_nonAnticipating : ¬ NonAnticipating peek :=
-- END SPEC
  by
    intro h
    -- WHY: the two paths agree up to step 0, so `h` claims equal positions at step 0, but the
    -- next moves are 0 and 1.
    have h0 := h (fun _ => 0) (Function.update (fun _ => 0) 1 1) 0 (by
      intro s hs
      rw [Function.update_of_ne (by omega)])
    simp [peek] at h0

end M352

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (1) is "a function of the whole path that ignores the future" vs "a function of the prefix".
    For (→), build `f` from `σ` by extending the prefix to a full path (anything after step `t`).
    For (2), the sums have the same index set; compare their terms. For (3), find two paths that
    agree at step 0 but have different next moves.
H2. (→): `refine ⟨fun t p => σ (fun s => if hs : s ≤ t then p ⟨s, by omega⟩ else default) t, ?_⟩`
    (R2–R4), then `intro ω t; apply h` (R5) and `rw [dif_pos hs]` (R6). (←): `rintro` (R7), the
    two `hf` rewrites, `congr 1; funext i` (R8, R9). (2): `Finset.sum_congr rfl` (R12) and
    `Finset.mem_range` (R13). (3): `Function.update` with R18, then `simp` (R19, R20).
H3. (←): `rintro ⟨f, hf⟩ ω ω' t hagree; rw [hf ω t, hf ω' t]; congr 1; funext i;
    exact hagree i (by omega)`.
    (2): after `intro t ht; rw [Finset.mem_range] at ht`,
    `rw [hσ ω ω' t (fun s hs => h s (by omega)), h t (by omega), h (t + 1) (by omega)]`.
    (3): `have h0 := h (fun _ => 0) (Function.update (fun _ => 0) 1 1) 0 (by intro s hs;
    rw [Function.update_of_ne (by omega)])`, then `simp [peek] at h0`.
-/
