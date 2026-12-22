/- M235 | Backlog and delay bounds for a rate-latency server | 15-20 min | networks, network calculus, service curve, ℕ to ℝ casts, Nat.cast_sub, le_max_left, mul_le_mul_of_nonneg_left, linarith, mathlib
GOAL
  Data enters a server (a router port, say) and leaves it later. `A t` is the amount that has arrived up to time
  `t`, and `D t` the amount that has departed. In any window the arrivals are at most a burst `b` plus a rate `r`
  times the window's length. The server is a rate-latency server: it may first wait for a latency `T`, and then it
  serves at rate `R ≥ r`. Prove two bounds.
  `backlog`: the data still inside the server, `A t - D t`, is at most `b + r * T`.
  `delay`: if also `R > 0` and `A` never decreases (`Monotone A`), all data that arrived up to time `t` has left
  by time `t + τ`, for every whole number `τ ≥ T + b / R` of clock cycles.

GUIDE
  Entries R1–R14: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M235

/- MODEL: time is a clock counter `t : ℕ`. Amounts of data, rates and the latency are real numbers.
  · `A` and `D` are cumulative: they count everything since the start, not the traffic of one clock cycle.
  · A service curve `β` is a promise. `β n` is the amount the server delivers at least, within `n` cycles,
    while data is waiting. `Service` says: for every time `t` there is a time `s ≤ t` such that all data
    that had arrived by `s` is out by `t`, and `β (t - s)` more. (Think of `s` as the last time the server
    was empty; `s = t` if it is empty now.)
  · Only amounts are compared. `A t ≤ D (t + τ)` says that as much has left by `t + τ` as had arrived by `t`.
    If data leaves in the order in which it arrived, it is the same data.
  · A real server sends only what has arrived: `D t ≤ A t`. The model does not state this, and the proofs do
    not need it.
-/

-- BEGIN SPEC
-- In every window from `s` to `t`, at most `b + r * (t - s)` arrives: burst `b`, rate `r`.
def Arrival (A : ℕ → ℝ) (b r : ℝ) : Prop :=
  ∀ s t : ℕ, s ≤ t → A t - A s ≤ b + r * ((t : ℝ) - s)

-- The rate-latency curve: nothing for the first `T` cycles, then `R` per cycle.
noncomputable def rl (R T : ℝ) (t : ℕ) : ℝ := R * max ((t : ℝ) - T) 0

-- The server with arrivals `A` and departures `D` keeps the promise `β`.
def Service (A D : ℕ → ℝ) (β : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, ∃ s ≤ t, A s + β (t - s) ≤ D t
-- END SPEC

/- SKELETON · backlog
  In both theorems, replace the `sorry` after `-- END SPEC` by `by` and indented tactics.
  1. Take the server's promise for time `t`, and name its start time `s`:               R1
       checkpoint   hst : s ≤ t,   hs : A s + rl R T (t - s) ≤ D t
  2. Bound the arrivals from `s` to `t`:                                                R2
       ha : A t - A s ≤ b + r * (↑t - ↑s)
  3. Bring `hs` to the same real numbers: unfold the curve, then move the cast inward:  R3 → R4
       checkpoint   hs : A s + R * max (↑t - ↑s - T) 0 ≤ D t
  4. No case split on the `max` is needed. Compare `r` times the waiting time with what the server does, in
     two steps:
       h1 : r * (↑t - ↑s - T) ≤ r * max (↑t - ↑s - T) 0                                 R5 → R6
       h2 : r * max (↑t - ↑s - T) 0 ≤ R * max (↑t - ↑s - T) 0                           R5 → R7
  5. The rest is linear arithmetic:                                                     R8
-/
-- BEGIN SPEC
theorem backlog {A D : ℕ → ℝ} {b r R T : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R)
    (hA : Arrival A b r) (hD : Service A D (rl R T)) (t : ℕ) :
    A t - D t ≤ b + r * T :=
-- END SPEC
  by
    obtain ⟨s, hst, hs⟩ := hD t
    have ha := hA s t hst
    simp only [rl] at hs
    rw [Nat.cast_sub hst] at hs
    have h1 := mul_le_mul_of_nonneg_left (le_max_left ((t : ℝ) - s - T) 0) hr
    have h2 := mul_le_mul_of_nonneg_right hrR (le_max_right ((t : ℝ) - s - T) 0)
    linarith

/- SKELETON · delay
  1. Remove the division from `hτ`: multiply it by `R`, then simplify the left side:    R6 → R9
       hw : R * T + b ≤ R * ↑τ
  2. Take the server's promise for time `t + τ` and bring it to real numbers, as in `backlog`. There is one
     more cast to move, that of `t + τ`:                                                R1, R3 → R4 → R10
       checkpoint   hst : s ≤ t + τ,   hs : A s + R * max (↑t + ↑τ - ↑s - T) 0 ≤ D (t + τ)
  3. Now `s` can lie after `t` or before it. Split:                                     R11
     a. `h : t ≤ s`. All that had arrived by `t` had also arrived by `s`, and the service is not negative:
          h1 : A t ≤ A s                                                                R12
          h2 : 0 ≤ R * max (↑t + ↑τ - ↑s - T) 0                                         R5 → R13
          linear arithmetic                                                             R8
     b. `h : s ≤ t`. Bound the arrivals from `s` to `t`, and compare them with the service:
          ha : A t - A s ≤ b + r * (↑t - ↑s)                                            R2
          hn : (0 : ℝ) ≤ ↑t - ↑s                                                        R14
          h1 : r * (↑t - ↑s) ≤ R * (↑t - ↑s)                                            R7
          h2 : R * (↑t + ↑τ - ↑s - T) ≤ R * max (↑t + ↑τ - ↑s - T) 0                    R5 → R6
          linear arithmetic                                                             R8
-/
-- BEGIN SPEC
theorem delay {A D : ℕ → ℝ} {b r R T : ℝ} (hR : 0 < R) (hrR : r ≤ R) (hmono : Monotone A)
    (hA : Arrival A b r) (hD : Service A D (rl R T)) (t τ : ℕ) (hτ : T + b / R ≤ τ) :
    A t ≤ D (t + τ) :=
-- END SPEC
  by
    have hw := mul_le_mul_of_nonneg_left hτ hR.le
    rw [mul_add, mul_div_cancel₀ b hR.ne'] at hw
    obtain ⟨s, hst, hs⟩ := hD (t + τ)
    simp only [rl] at hs
    rw [Nat.cast_sub hst, Nat.cast_add] at hs
    -- WHY: the promise for `t + τ` may start at a time `s` after `t`; then `hA s t` does not apply.
    rcases le_total t s with h | h
    · have h1 := hmono h
      have h2 := mul_nonneg hR.le (le_max_right ((t : ℝ) + τ - s - T) 0)
      linarith
    · have ha := hA s t h
      have hn : (0 : ℝ) ≤ t - s := sub_nonneg.2 (Nat.cast_le.2 h)
      have h1 := mul_le_mul_of_nonneg_right hrR hn
      have h2 := mul_le_mul_of_nonneg_left (le_max_left ((t : ℝ) + τ - s - T) 0) hR.le
      linarith

end M235

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. From time `s` on, compare what came in with what went out. While the server waits (at most `T` cycles),
    data piles up at rate `r`. After that it leaves at rate `R ≥ r`, so the pile does not grow any more.
    For the delay, `b / R` is the time the server needs for the burst.
H2. `linarith` treats a product of two variables as one unknown, so it cannot use `r ≤ R` inside a product.
    You state each product inequality yourself: R6 multiplies an inequality by a number, R7 multiplies `r ≤ R`
    by a number that is not negative. About the `max` you need only that it is at least each of its two arguments
    (R5). For the delay, apply `hD` to `t + τ`, not to `t`.
H3. `backlog`: `obtain ⟨s, hst, hs⟩ := hD t`, `simp only [rl] at hs`, `rw [Nat.cast_sub hst] at hs`, then
    `have h1 := mul_le_mul_of_nonneg_left (le_max_left ((t : ℝ) - s - T) 0) hr` and
    `have h2 := mul_le_mul_of_nonneg_right hrR (le_max_right ((t : ℝ) - s - T) 0)`.
    `delay`: `have hw := mul_le_mul_of_nonneg_left hτ hR.le`, `rw [mul_add, mul_div_cancel₀ b hR.ne'] at hw`;
    later `rcases le_total t s with h | h`, and in the second case
    `have hn : (0 : ℝ) ≤ t - s := sub_nonneg.2 (Nat.cast_le.2 h)`.
-/
