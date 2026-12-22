/- H140 | Network calculus: tandem servers pay the burst only once | 1-1.5 h | networks, network calculus, service curve, min-plus convolution, Finset.inf', Finset.inf'_le, Finset.le_inf', ℕ subtraction, ℕ to ℝ casts, max, min, linarith, milestones, mathlib
GOAL
  Data passes through two servers in a row (a tandem), say two routers. `A t` is the amount that has arrived at the
  first server up to time `t`, `D₁ t` the amount that has left it and so entered the second server, and `D₂ t` the
  amount that has left the second. Server `i` may first wait for a latency `Tᵢ`, then it serves at rate `Rᵢ`.
  `concat`: together the two servers act like one server. If they promise `β₁` and `β₂`, the pair promises
  `conv β₁ β₂` (the min-plus convolution, defined below).
  `conv_rl`: for two rate-latency promises with rates `R₁, R₂ ≥ 0`, that is at least the promise with the smaller of
  the two rates and the sum of the latencies.
  `e2e_delay`: suppose `min R₁ R₂ > 0`, `A` never decreases (`Monotone A`), and arrivals have burst `b` and rate
  `r ≤ min R₁ R₂` (at most `b + r * n` in any `n` cycles). Then all data that arrived up to time `t` has left the
  second server by time `t + τ`, for every whole number `τ ≥ T₁ + T₂ + b / min R₁ R₂` of clock cycles. The burst `b`
  is paid once, not per server.

GUIDE
  Entries R1–R26: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Finset

namespace H140

/- MODEL: time is a clock counter `t : ℕ`. Amounts of data, rates and latencies are real numbers.
  · `A`, `D₁` and `D₂` are cumulative: they count everything since the start, not the traffic of one clock cycle.
  · A service curve `β` is a promise. `Service` says: for every time `t` there is SOME time `s ≤ t` such that all
    data that had arrived by `s` is out by `t`, and `β (t - s)` more. It does not say which `s`.
  · For one server, you may think of `s` as the last time it was empty (`s = t` if it is empty now). For the pair,
    `s` is the time that the first server names, and the pair need not be empty then. So do not read `Service` as
    "whenever data has been waiting for `n` cycles, at least `β n` was delivered in them". That is a stronger
    promise, and the pair can break it even if both servers keep it (example in cheatsheet.md).
  · Data moves from the first server to the second without delay, and nothing is lost or added on the way. That is why
    the same function `D₁` is the output of the first server and the input of the second.
  · `range (t + 1)` is the set `0, 1, …, t`, and `(range (t + 1)).inf' h f` is the minimum of `f s` over it. The
    argument `h` is a proof that the set is not empty.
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

-- The min-plus convolution: split `t` cycles into `s` for `f` and `t - s` for `g`, and take the worst split.
noncomputable def conv (f g : ℕ → ℝ) (t : ℕ) : ℝ :=
  (range (t + 1)).inf' nonempty_range_add_one (fun s => f s + g (t - s))
-- END SPEC

/- SKELETON · concat
  In the three spec theorems, replace the `sorry` after `-- END SPEC` by `by` and indented tactics.
  1. Take a time `t`. Ask the SECOND server for its time `u ≤ t`, then ask the first server
     about time `u`:                                                                      intro t, R1 twice
       checkpoint   hut : u ≤ t,   hu : D₁ u + β₂ (t - u) ≤ D₂ t
                    hsu : s ≤ u,   hs : A s + β₁ (u - s) ≤ D₁ u
  2. The time to name for the pair is `s`:                                                  R2 → R3
       checkpoint   ⊢ A s + conv β₁ β₂ (t - s) ≤ D₂ t
  3. `conv β₁ β₂ (t - s)` is a minimum over all splits of `t - s` cycles. The split that happened gives
     `u - s` cycles to the first server. Show that it is one of them, then use it:
       hmem : u - s ∈ range (t - s + 1)                                                   R4 → R5
       hc : conv β₁ β₂ (t - s) ≤ β₁ (u - s) + β₂ (t - s - (u - s))                        R6
  4. Clean up the ℕ subtraction and rewrite `hc` with it:
       he : t - s - (u - s) = t - u                                                       R5, rw [he] at hc
  5. The rest is linear arithmetic:                                                       R7
-/
-- BEGIN SPEC
theorem concat {A D₁ D₂ β₁ β₂ : ℕ → ℝ} (h₁ : Service A D₁ β₁) (h₂ : Service D₁ D₂ β₂) :
    Service A D₂ (conv β₁ β₂) :=
-- END SPEC
  by
    intro t
    -- WHY: start at the end. The first server is asked about `u`, a time that the second server names.
    obtain ⟨u, hut, hu⟩ := h₂ t
    obtain ⟨s, hsu, hs⟩ := h₁ u
    refine ⟨s, hsu.trans hut, ?_⟩
    have hmem : u - s ∈ range (t - s + 1) := by
      rw [Finset.mem_range]
      omega
    have hc : conv β₁ β₂ (t - s) ≤ β₁ (u - s) + β₂ (t - s - (u - s)) := Finset.inf'_le _ hmem
    have he : t - s - (u - s) = t - u := by omega
    rw [he] at hc
    linarith

/- SKELETON · max_add_max   (milestone 1: used by `conv_rl`)
  1. A maximum is at most `z` when both of its arguments are:                             R8
  2. `x + y`: add the two facts `x ≤ max x 0` and `y ≤ max y 0`:                          R9 → R10
  3. `0`: a sum of two numbers `≥ 0`:                                                     R9 → R10
-/
-- MILESTONE (optional: change or delete)
theorem max_add_max (x y : ℝ) : max (x + y) 0 ≤ max x 0 + max y 0 := by
  apply max_le
  · exact add_le_add (le_max_left x 0) (le_max_left y 0)
  · exact add_nonneg (le_max_right x 0) (le_max_right y 0)

/- SKELETON · conv_rl
  1. Unfold `conv`. A number is at most a minimum when it is at most every entry:         R11
     Take a split `s` and turn `hs` into an inequality:                                   intro s hs, R4
       checkpoint   hs : s < t + 1 ⊢ rl (min R₁ R₂) (T₁ + T₂) t ≤ rl R₁ T₁ s + rl R₂ T₂ (t - s)
  2. Unfold `rl` and move the cast inward:                                                R12 → R13
       checkpoint   ⊢ min R₁ R₂ * max (↑t - (T₁ + T₂)) 0 ≤ R₁ * max (↑s - T₁) 0 + R₂ * max (↑t - ↑s - T₂) 0
  3. Write the time beyond both latencies as a sum of the two servers' times:             R14, rw [he]
       he : (t : ℝ) - (T₁ + T₂) = ((s : ℝ) - T₁) + ((t : ℝ) - s - T₂)
  4. Three products. First milestone 1, multiplied by the smaller rate; then replace that rate by each
     server's own rate:
       h : min R₁ R₂ * max (↑s - T₁ + (↑t - ↑s - T₂)) 0 ≤
             min R₁ R₂ * (max (↑s - T₁) 0 + max (↑t - ↑s - T₂) 0)                         R15 → R16
       h1 : min R₁ R₂ * max (↑s - T₁) 0 ≤ R₁ * max (↑s - T₁) 0                            R15, R9 → R17
       h2 : min R₁ R₂ * max (↑t - ↑s - T₂) 0 ≤ R₂ * max (↑t - ↑s - T₂) 0                  R15, R9 → R17
  5. The rest is linear arithmetic:                                                       R7
-/
-- BEGIN SPEC
theorem conv_rl {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (T₁ T₂ : ℝ) (t : ℕ) :
    rl (min R₁ R₂) (T₁ + T₂) t ≤ conv (rl R₁ T₁) (rl R₂ T₂) t :=
-- END SPEC
  by
    unfold conv
    apply Finset.le_inf'
    intro s hs
    rw [Finset.mem_range] at hs
    simp only [rl]
    rw [Nat.cast_sub (by omega)]
    have he : (t : ℝ) - (T₁ + T₂) = ((s : ℝ) - T₁) + ((t : ℝ) - s - T₂) := by ring
    rw [he]
    have h := mul_le_mul_of_nonneg_left (max_add_max ((s : ℝ) - T₁) ((t : ℝ) - s - T₂)) (le_min hR₁ hR₂)
    have h1 := mul_le_mul_of_nonneg_right (min_le_left R₁ R₂) (le_max_right ((s : ℝ) - T₁) 0)
    have h2 := mul_le_mul_of_nonneg_right (min_le_right R₁ R₂) (le_max_right ((t : ℝ) - s - T₂) 0)
    linarith

/- SKELETON · service_mono   (milestone 2: used by `e2e_delay`)
  A server that keeps a promise also keeps every smaller promise.
  1. Take `t` and the time `s` the server names; the same `s` works:                      intro t, R1 → R2
  2. Compare the two promises for `t - s` cycles, then linear arithmetic:                 R18 → R7
-/
-- MILESTONE (optional: change or delete)
theorem service_mono {A D β β' : ℕ → ℝ} (h : Service A D β) (hle : ∀ t, β' t ≤ β t) :
    Service A D β' := by
  intro t
  obtain ⟨s, hst, hs⟩ := h t
  refine ⟨s, hst, ?_⟩
  have h1 := hle (t - s)
  linarith

/- SKELETON · single_node_delay   (milestone 3: used by `e2e_delay`)
  The delay bound for ONE rate-latency server. It is the theorem `delay` of M235; if you have solved that one, you
  may copy your proof.
  1. Remove the division from `hτ`: multiply it by `R`, then simplify the left side:      R16 → R19
       hw : R * T + b ≤ R * ↑τ
  2. Take the server's promise for time `t + τ`, unfold the curve and move the casts inward:
                                                                                          R1, R12 → R13 → R20
       checkpoint   hst : s ≤ t + τ,   hs : A s + R * max (↑t + ↑τ - ↑s - T) 0 ≤ D (t + τ)
  3. Now `s` can lie after `t` or before it. Split:                                       R21
     a. `h : t ≤ s`. All that had arrived by `t` had also arrived by `s`, and the service is not negative:
          h1 : A t ≤ A s                                                                  R22
          h2 : 0 ≤ R * max (↑t + ↑τ - ↑s - T) 0                                           R9 → R23
          linear arithmetic                                                               R7
     b. `h : s ≤ t`. Bound the arrivals from `s` to `t`, and compare them with the service:
          ha : A t - A s ≤ b + r * (↑t - ↑s)                                              R18
          hn : (0 : ℝ) ≤ ↑t - ↑s                                                          R24
          h1 : r * (↑t - ↑s) ≤ R * (↑t - ↑s)                                              R17
          h2 : R * (↑t + ↑τ - ↑s - T) ≤ R * max (↑t + ↑τ - ↑s - T) 0                      R9 → R16
          linear arithmetic                                                               R7
-/
-- MILESTONE (optional: change or delete)
theorem single_node_delay {A D : ℕ → ℝ} {b r R T : ℝ} (hR : 0 < R) (hrR : r ≤ R) (hmono : Monotone A)
    (hA : Arrival A b r) (hD : Service A D (rl R T)) (t τ : ℕ) (hτ : T + b / R ≤ τ) :
    A t ≤ D (t + τ) := by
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

/- SKELETON · e2e_delay
  Only two small inequalities are left (step 1). Then treat the two servers as one, and use the bound for one server.
  1. Both rates are at least the smaller one, which is positive:                          R15 → R25
       hR₁ : 0 ≤ R₁,   hR₂ : 0 ≤ R₂
  2. The pair is one rate-latency server:                                                 R26
       hS : Service A D₂ (rl (min R₁ R₂) (T₁ + T₂))
     `concat` gives the promise `conv …`; milestone 2 with `conv_rl` replaces it by the smaller `rl …`.
  3. Milestone 3, for this one server
-/
-- BEGIN SPEC
theorem e2e_delay {A D₁ D₂ : ℕ → ℝ} {b r R₁ R₂ T₁ T₂ : ℝ} (hR : 0 < min R₁ R₂) (hrR : r ≤ min R₁ R₂)
    (hmono : Monotone A) (hA : Arrival A b r)
    (h₁ : Service A D₁ (rl R₁ T₁)) (h₂ : Service D₁ D₂ (rl R₂ T₂))
    (t τ : ℕ) (hτ : T₁ + T₂ + b / min R₁ R₂ ≤ τ) :
    A t ≤ D₂ (t + τ) :=
-- END SPEC
  by
    have hR₁ : 0 ≤ R₁ := hR.le.trans (min_le_left R₁ R₂)
    have hR₂ : 0 ≤ R₂ := hR.le.trans (min_le_right R₁ R₂)
    have hS : Service A D₂ (rl (min R₁ R₂) (T₁ + T₂)) :=
      service_mono (concat h₁ h₂) (conv_rl hR₁ hR₂ T₁ T₂)
    exact single_node_delay hR hrR hmono hA hS t τ hτ

end H140

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Forget the second server's input: nobody needs to know how bursty `D₁` is. Follow the time backwards instead.
    The second server points from `t` back to `u`, and the first server points from `u` back to `s`. Between `s` and
    `t` the pair used one particular split of the cycles, and `conv` is the minimum over all splits.
H2. `concat`: apply `h₂` first, then `h₁` to the time you got (R1). The minimum is at most its entry at `u - s` (R6);
    `omega` does the ℕ subtraction (R5; W1 and W2 have the same two halves). `conv_rl`: R11 turns the minimum into
    one inequality per split; then write `↑t - (T₁ + T₂)` as a sum so that milestone 1 fits (W3). `e2e_delay`: feed
    `concat` and `conv_rl` to `service_mono`, and the result to `single_node_delay` (R26).
H3. `concat`: `have hc : conv β₁ β₂ (t - s) ≤ β₁ (u - s) + β₂ (t - s - (u - s)) := Finset.inf'_le _ hmem`.
    `conv_rl`: `unfold conv`, `apply Finset.le_inf'`; after `rw [he]`,
    `have h := mul_le_mul_of_nonneg_left (max_add_max ((s : ℝ) - T₁) ((t : ℝ) - s - T₂)) (le_min hR₁ hR₂)` and
    `have h1 := mul_le_mul_of_nonneg_right (min_le_left R₁ R₂) (le_max_right ((s : ℝ) - T₁) 0)`.
    `single_node_delay`: `have hw := mul_le_mul_of_nonneg_left hτ hR.le`,
    `rw [mul_add, mul_div_cancel₀ b hR.ne'] at hw`; later `rcases le_total t s with h | h`.
    `e2e_delay`: `hS` is `service_mono (concat h₁ h₂) (conv_rl hR₁ hR₂ T₁ T₂)`.
-/
