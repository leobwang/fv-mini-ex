/- H141 | M/M/1 has a stationary law iff λ < μ, and it is geometric | 45-75 min | networks, queueing, M/M/1, balance equations, recurrence, induction, HasSum, HasSum.unique, geometric series, Summable.tendsto_atTop_zero, ge_of_tendsto', mathlib
GOAL
  An M/M/1 queue has one server. Packets arrive at random at rate `lam` (packets per second, on average) and
  are served at rate `mu`. Both rates are positive. The state is the number `n` of packets in the system (in
  service or waiting behind it). A stationary law `π` gives every state `n` a probability `π n` that does not
  change over time. `IsStationary lam mu π` says this with the balance equations: in each state, the rate of
  leaving equals the rate of entering. `HasSum π 1` says that the infinite series `π 0 + π 1 + …` converges to 1.
  Prove two theorems:
  `mm1_stable_iff`: a stationary law exists exactly when `lam < mu` (arrivals slower than service).
  `mm1_unique`: for `lam < mu` it is the geometric law `(1 - ρ) * ρ ^ n`, with `ρ = lam / mu`, and no other.

GUIDE
  Entries R1–R28: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H141

-- BEGIN SPEC
-- The balance equations of the queue; `π n` is the probability that `n` packets are in the system.
-- Left side: the rate of leaving a state. Right side: the rate of entering it.
-- State 0 is left only by an arrival, and entered only from state 1, when a service ends.
-- State `n + 1` is left by an arrival or the end of a service. It is entered from `n` by an arrival,
-- and from `n + 2` by the end of a service.
def Balance (lam mu : ℝ) (π : ℕ → ℝ) : Prop :=
  lam * π 0 = mu * π 1 ∧ ∀ n, (lam + mu) * π (n + 1) = lam * π n + mu * π (n + 2)

-- A stationary law: no `π n` is negative, they sum to 1, and the balance equations hold.
def IsStationary (lam mu : ℝ) (π : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ π n) ∧ HasSum π 1 ∧ Balance lam mu π
-- END SPEC

/- SKELETON · cut   (milestone 1: used in milestone 2)
  Between the states `n` and `n + 1`, as many packets go up per second as go down.
  1. Take `hb` apart, BEFORE the induction:                                     R1
       h0 : lam * π 0 = mu * π 1
       hstep : ∀ n, (lam + mu) * π (n + 1) = lam * π n + mu * π (n + 2)
  2. Induction on `n`:                                                          R2
       zero: checkpoint ⊢ mu * π (0 + 1) = lam * π 0
             this is `h0` with its sides swapped:                               R3
       succ: checkpoint ih : mu * π (n + 1) = lam * π n
                        ⊢ mu * π (n + 1 + 1) = lam * π (n + 1)
             the balance equation of state `n + 1`, minus `ih`:                 R4
-/
-- MILESTONE (optional: change or delete)
theorem cut (lam mu : ℝ) (π : ℕ → ℝ) (hb : Balance lam mu π) (n : ℕ) :
    mu * π (n + 1) = lam * π n := by
  obtain ⟨h0, hstep⟩ := hb
  induction n with
  | zero => exact h0.symm
  | succ n ih => linarith [hstep n]

/- SKELETON · closed_form   (milestone 2: used in `unstable` and `mm1_unique`)
  1. Induction on `n`; `simp` closes the case `zero`:                           R2
  2. succ: milestone 1 gives `π (n + 1)` as a fraction:                         R5 → R4
       h : π (n + 1) = lam * π n / mu
  3. Rewrite with `h`, with `ih`, and split `^ (n + 1)`:                        rw [h, ih], R6
       checkpoint: ⊢ lam * ((lam / mu) ^ n * π 0) / mu = (lam / mu) ^ n * (lam / mu) * π 0
  4. The two sides differ only in the order of the factors:                     R7
-/
-- MILESTONE (optional: change or delete)
theorem closed_form (lam mu : ℝ) (hm : 0 < mu) (π : ℕ → ℝ) (hb : Balance lam mu π) (n : ℕ) :
    π n = (lam / mu) ^ n * π 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : π (n + 1) = lam * π n / mu := by
      rw [eq_div_iff hm.ne']
      linarith [cut lam mu π hb n]
    rw [h, ih, pow_succ]
    ring

/- SKELETON · geom_stationary   (milestone 3: used in `mm1_stable_iff`, direction ←)
  1. Three facts first:                                                         hl.trans hlm, R8, R9
       hm : 0 < mu      h0 : 0 ≤ lam / mu      h1 : lam / mu < 1
  2. The geometric law satisfies the equation of milestone 1. (Do not try to use milestone 1 here:
     it assumes `Balance`, which is not proved yet.)                            R6 → R10
       hc : ∀ n : ℕ, mu * ((1 - lam / mu) * (lam / mu) ^ (n + 1)) = lam * ((1 - lam / mu) * (lam / mu) ^ n)
  3. Split `IsStationary` into four goals:                                      R11
       not negative:  a product of two numbers that are not negative:           R12
       sum 1:         the geometric series times `1 - lam / mu`:                R13 → R14 → R15
       state 0:       `hc 0` with its sides swapped:                            R3
       state `n + 1`: add up `hc n` and `hc (n + 1)`:                           R4
-/
-- MILESTONE (optional: change or delete)
theorem geom_stationary (lam mu : ℝ) (hl : 0 < lam) (hlm : lam < mu) :
    IsStationary lam mu (fun n => (1 - lam / mu) * (lam / mu) ^ n) := by
  have hm : 0 < mu := hl.trans hlm
  have h0 : 0 ≤ lam / mu := (div_pos hl hm).le
  have h1 : lam / mu < 1 := (div_lt_one hm).mpr hlm
  have hc : ∀ n : ℕ, mu * ((1 - lam / mu) * (lam / mu) ^ (n + 1)) =
      lam * ((1 - lam / mu) * (lam / mu) ^ n) := by
    intro n
    rw [pow_succ]
    field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    exact mul_nonneg (by linarith) (pow_nonneg h0 n)
  · have h := (hasSum_geometric_of_lt_one h0 h1).mul_left (1 - lam / mu)
    rw [mul_inv_cancel₀ (by linarith)] at h
    exact h
  · exact (hc 0).symm
  · intro n
    linarith [hc n, hc (n + 1)]

/- SKELETON · unstable   (milestone 4: used in `mm1_stable_iff`, direction →)
  1. Assume a law and take it apart:                                            R16
       hpos : ∀ n, 0 ≤ π n     hsum : HasSum π 1     hb : Balance lam mu π
  2. The powers of `lam / mu` do not get smaller, so no `π n` is below `π 0`:
       h1 : 1 ≤ lam / mu                                                        R9
       hge : ∀ n, π 0 ≤ π n                    rw with milestone 2, then R17
     Give milestone 2 the number `n` as its last argument, or `rw` rewrites `π 0` instead (Traps).
       checkpoint: ⊢ π 0 ≤ (lam / mu) ^ n * π 0
  3. The terms of a convergent series tend to 0, so `π 0` cannot be positive:   R18 → R19
       hle : π 0 ≤ 0
     With `hpos 0` this gives `h0 : π 0 = 0`:                                   R20
  4. Then every term is 0 (milestone 2 again):                                  R21, rw, mul_zero
       hz : π = fun _ => 0
  5. So the series sums to 0 as well as to 1:                                   rw [hz] at hsum, R22
-/
-- MILESTONE (optional: change or delete)
theorem unstable (lam mu : ℝ) (hm : 0 < mu) (hml : mu ≤ lam) : ¬ ∃ π, IsStationary lam mu π := by
  rintro ⟨π, hpos, hsum, hb⟩
  have h1 : 1 ≤ lam / mu := (one_le_div hm).mpr hml
  have hge : ∀ n, π 0 ≤ π n := by
    intro n
    rw [closed_form lam mu hm π hb n]
    exact le_mul_of_one_le_left (hpos 0) (one_le_pow₀ h1)
  have hle : π 0 ≤ 0 := ge_of_tendsto' hsum.summable.tendsto_atTop_zero hge
  have h0 : π 0 = 0 := le_antisymm hle (hpos 0)
  have hz : π = fun _ => 0 := by
    funext n
    rw [closed_form lam mu hm π hb n, h0, mul_zero]
  rw [hz] at hsum
  exact zero_ne_one (hasSum_zero.unique hsum)

/- SKELETON · mm1_stable_iff
  Prove milestones 3 and 4 first (they need 1 and 2). Replace the `sorry` by `by` and indented tactics.
  1. Split `↔` into two implications:                                           R23
  2. →: a law exists. Suppose `lam < mu` is false; then milestone 4 applies:    R24
       checkpoint: h : ∃ π, IsStationary lam mu π,  hn : ¬lam < mu  ⊢ False
  3. ←: name the law; milestone 3 is the proof that it is stationary:           R25
-/
-- BEGIN SPEC
-- The queue has a stationary law exactly when packets arrive more slowly than they are served.
theorem mm1_stable_iff (lam mu : ℝ) (hl : 0 < lam) (hm : 0 < mu) :
    (∃ π, IsStationary lam mu π) ↔ lam < mu :=
-- END SPEC
  by
    constructor
    · intro h
      by_contra hn
      exact unstable lam mu hm (not_lt.mp hn) h
    · intro h
      exact ⟨_, geom_stationary lam mu hl h⟩

/- SKELETON · mm1_unique
  Prove milestone 2 first. Milestones 3 and 4 are not needed.
  1. Take `hs` apart, and get `hm`, `h0`, `h1` as in milestone 3:               R1, R8, R9
       hsum : HasSum π 1      hb : Balance lam mu π
  2. Milestone 2 as an equation between functions:                              R21
       hπ : π = fun n => (lam / mu) ^ n * π 0
  3. Only the number `π 0` is unknown. Sum the right side of `hπ` in a second way:   R13 → R26
       hgeo : HasSum (fun i => (lam / mu) ^ i * π 0) ((1 - lam / mu)⁻¹ * π 0)
  4. Rewrite `hsum` with `hπ`. Now `hsum` and `hgeo` have the same terms, so the sums are equal:
       he : 1 = (1 - lam / mu)⁻¹ * π 0                                          R28, R22
  5. Solve for `π 0`. First a fact that lets you move the inverse (from `h1`):  linarith, as in R15
       hne : 1 - lam / mu ≠ 0
     Then move the inverse in `he` to the other side, and finish:               R27 → R4
       hp0 : π 0 = 1 - lam / mu
  6. Rewrite the goal with `hπ`, then with `hp0`:                               R28, rw [hp0]
       checkpoint: ⊢ (fun n => (lam / mu) ^ n * (1 - lam / mu)) = fun n => (1 - lam / mu) * (lam / mu) ^ n
     Only the order of the factors differs. Compare the functions at one `n`:   R21 → R7
-/
-- BEGIN SPEC
-- Below the threshold there is one stationary law only: `n` packets with probability `(1 - ρ) * ρ ^ n`,
-- where `ρ = lam / mu` is the utilisation (the fraction of time the server is busy).
theorem mm1_unique (lam mu : ℝ) (hl : 0 < lam) (hlm : lam < mu) (π : ℕ → ℝ)
    (hs : IsStationary lam mu π) : π = fun n => (1 - lam / mu) * (lam / mu) ^ n :=
-- END SPEC
  by
    obtain ⟨-, hsum, hb⟩ := hs
    have hm : 0 < mu := hl.trans hlm
    have h0 : 0 ≤ lam / mu := (div_pos hl hm).le
    have h1 : lam / mu < 1 := (div_lt_one hm).mpr hlm
    have hπ : π = fun n => (lam / mu) ^ n * π 0 := by
      funext n
      exact closed_form lam mu hm π hb n
    have hgeo := (hasSum_geometric_of_lt_one h0 h1).mul_right (π 0)
    rw [hπ] at hsum
    have he := hsum.unique hgeo
    have hp0 : π 0 = 1 - lam / mu := by
      have hne : 1 - lam / mu ≠ 0 := by linarith
      rw [eq_inv_mul_iff_mul_eq₀ hne] at he
      linarith
    rw [hπ, hp0]
    funext n
    ring

end H141

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The balance equations link three neighbours `n`, `n + 1`, `n + 2`. Cut the queue between `n` and `n + 1`
    instead: the flow up equals the flow down. That links only two neighbours, so `π 0` fixes every `π n`.
    What is then left is one question: for which `π 0` is the sum equal to 1?
H2. `cut` is an induction whose step subtracts `ih` from a balance equation (R2, R4). `closed_form` is a second
    induction. For `lam < mu`, two sums of the same series give `π 0` (R13, R26, R22). For `mu ≤ lam`, every
    term is at least `π 0`, but the terms of a convergent series tend to 0 (R18, R19). So `π 0 = 0`, every term
    is 0, and the sum is 0 and not 1.
H3. `cut`, step: `linarith [hstep n]`.
    `closed_form`, step: `rw [eq_div_iff hm.ne']` and `linarith [cut lam mu π hb n]` prove `h` (R5, R4).
    `unstable`: `have hle : π 0 ≤ 0 := ge_of_tendsto' hsum.summable.tendsto_atTop_zero hge`, and at the end
      `exact zero_ne_one (hasSum_zero.unique hsum)`.
    `mm1_unique`: `have hgeo := (hasSum_geometric_of_lt_one h0 h1).mul_right (π 0)`, `rw [hπ] at hsum`,
      `have he := hsum.unique hgeo`, then `rw [eq_inv_mul_iff_mul_eq₀ hne] at he` with
      `hne : 1 - lam / mu ≠ 0`.
-/
