/- M308 | A watchdog timer fires exactly after W missed kicks | 15-20 min | induction generalizing, split_ifs, Nat subtraction, omega, traces, mathlib
GOAL
  A watchdog timer guards a processor. Healthy software sends it a kick (a "still alive" signal) from time to time.
  Time is cut into slots 0, 1, 2, …; `kick t = true` means that a kick arrives in slot `t`, and the trace `kick` is
  arbitrary. The counter `cnt kick t` is the timer's register at the start of slot `t`: a kick resets it to 0, a slot
  without a kick adds 1. The alarm is on at `t` when the register has reached the timeout `W`.
  Prove that the register does its job: (1) the alarm is on at `t` exactly when `W` slots have passed and the last
  `W` of them, the window `[t - W, t)`, had no kick; (2) if a kick in slot `k` is followed by `W` slots without one,
  the alarm is on at time `k + 1 + W` and at no time from `k + 1` up to then.
  Model: a kick takes effect at the end of its slot, the register never overflows, and `W = 0` means "always on".
BANNED: grind, try?

GUIDE
  Entries R1–R15: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M308

-- BEGIN SPEC
/-- the timer's register at the start of slot `t`: how many slots in a row, just before `t`, had no kick -/
def cnt (kick : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if kick t then 0 else cnt kick t + 1

/-- the alarm is on at time `t`: the register has reached the timeout `W` -/
def alarm (W : ℕ) (kick : ℕ → Bool) (t : ℕ) : Prop := W ≤ cnt kick t
-- END SPEC

/- SKELETON · alarm_iff_window
  1. Open `alarm`, so that the goal compares `W` with the register:              R1
  2. Induction on `t`. The step compares `cnt kick t` with a different width,
     so the induction hypothesis must hold for every width:                      R2
  3. Case 0: no slot has passed, and `simp` with the name of the counter
     closes it.                                                                  simp [cnt]
  4. Case t + 1: open one step of the counter, then split on the kick:           R3 → R4
     4a. Kick in slot `t` (the register is 0). State after R4:
           hk : kick t = true
           ⊢ W ≤ 0 ↔ W ≤ t + 1 ∧ ∀ (s : ℕ), t + 1 - W ≤ s → s < t + 1 → kick s = false
         Two directions:                                                         R6
         (the right side is an `∧`; in →, here and in 4b, do its arithmetic part first with R7)
         →  `W` is 0, so the window is empty:                                    R10 → R7 → R10 → R13
         ←  if `W` were not 0, the window would contain slot `t`:                R10 → R8 → R12 → R14
            (the case `W = 0` of R8 is arithmetic:                               R13)
     4b. No kick in slot `t`. First clean up `hk`:                               R5
           hk : kick t = false
           ⊢ W ≤ cnt kick t + 1 ↔ W ≤ t + 1 ∧ ∀ (s : ℕ), t + 1 - W ≤ s → s < t + 1 → kick s = false
         On paper: which bound on `cnt kick t` alone does the left side give?
         That bound is the width at which to use `ih`. Two directions:           R6
         →  get the shorter window from `ih`, then add slot `t` to it:           R10 → R11 → R7 → R10 → R8 → R9, R12
         ←  shorten the given window, feed it to `ih`, finish with arithmetic:   R10 → R11 → R13
-/
-- BEGIN SPEC
theorem alarm_iff_window (W : ℕ) (kick : ℕ → Bool) (t : ℕ) :
    alarm W kick t ↔ W ≤ t ∧ ∀ s, t - W ≤ s → s < t → kick s = false :=
-- END SPEC
  by
    unfold alarm
    induction t generalizing W with
    | zero => simp [cnt]
    | succ t ih =>
      rw [cnt]
      split_ifs with hk
      · constructor
        · intro h
          refine ⟨by omega, ?_⟩
          intro s hs1 hs2
          omega
        · rintro ⟨h1, h2⟩
          by_cases hW : W = 0
          · omega
          · have h3 := h2 t (by omega) (by omega)
            simp [hk] at h3
      · rw [Bool.not_eq_true] at hk
        -- WHY: `W - 1` is 0 when `W = 0`; `omega` knows this, so no separate case is needed.
        constructor
        · intro h
          obtain ⟨h1, h2⟩ := (ih (W - 1)).mp (by omega)
          refine ⟨by omega, ?_⟩
          intro s hs1 hs2
          by_cases hst : s = t
          · subst hst
            exact hk
          · exact h2 s (by omega) (by omega)
        · rintro ⟨h1, h2⟩
          have h3 := (ih (W - 1)).mpr ⟨by omega, fun s hs1 hs2 => h2 s (by omega) (by omega)⟩
          omega

/- SKELETON · alarm_after_W_misses
  Use the window, not the counter: no induction is needed.
  1. Split the two claims:                                                       constructor
  2. On at `k + 1 + W`: turn the alarm into its window. That is an `∧`: do the
     arithmetic part first, then check that every slot of the window is quiet:   R15 → R7 → R10 → R12
  3. Off before that: assume the alarm is on at such a `t`, and turn it into
     its window in the context:                                                  R10 → R15 → R11
     Which slot of that window had a kick? Look at it, and get a contradiction:  R12 → R14
-/
-- BEGIN SPEC
theorem alarm_after_W_misses (W : ℕ) (kick : ℕ → Bool) (k : ℕ) (hk : kick k = true)
    (quiet : ∀ s, k < s → s ≤ k + W → kick s = false) :
    alarm W kick (k + 1 + W) ∧ ∀ t, k < t → t < k + 1 + W → ¬ alarm W kick t :=
-- END SPEC
  by
    constructor
    · rw [alarm_iff_window]
      refine ⟨by omega, ?_⟩
      intro s hs1 hs2
      exact quiet s (by omega) (by omega)
    · intro t ht1 ht2 h
      rw [alarm_iff_window] at h
      obtain ⟨h1, h2⟩ := h
      have h3 := h2 k (by omega) (by omega)
      simp [hk] at h3

end M308

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The register changes by one per slot, and the window of width `W` that ends at `t + 1` is slot `t` plus a
    shorter window that ends at `t`. So one step of the counter matches one slot of the window (R2, R4).
H2. `induction t generalizing W` (R2), `rw [cnt]` (R3), `split_ifs` (R4). With a kick, only `W = 0` can hold on
    either side: split on it (R8) and look at slot `t` (R12, R14). Without one, use `ih` at the width one
    smaller (R11), and split `s = t` or `s < t` (R8). All index arithmetic is `omega` (R13).
    Second theorem: rewrite with the first; the slot to look at in step 3 is the one `hk` talks about.
H3. No kick, →: `obtain ⟨h1, h2⟩ := (ih (W - 1)).mp (by omega)`, then for a slot `s`: `by_cases hst : s = t`,
    `subst hst; exact hk`, and `exact h2 s (by omega) (by omega)`.
    No kick, ←: `have h3 := (ih (W - 1)).mpr ⟨by omega, fun s a b => h2 s (by omega) (by omega)⟩`, then `omega`.
    Second theorem, off: `have h3 := h2 k (by omega) (by omega)`, then `simp [hk] at h3`.
-/
