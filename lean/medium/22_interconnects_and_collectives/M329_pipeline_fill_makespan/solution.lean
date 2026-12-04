/- M329 | Pipeline fill: m microbatches on p stages need m + p − 1 cycles | 15-20 min | pipeline parallelism, GPipe fill and drain, makespan lower bound, pigeonhole, Finset.card_le_card_of_injOn, Set.InjOn, structure fields, by_contra!, induction, omega, mathlib
GOAL
  A forward pass runs microbatches `k < m` through pipeline stages `s < p` (m, p ≥ 1). A schedule
  `t k s : ℕ` is the cycle in which stage `s` starts microbatch `k`; every op takes one cycle, so it
  finishes at time `t k s + 1`. The links between consecutive stages are reliable and synchronous:
  an output finished at time c is usable from cycle c on. `Valid m p t`: a stage starts `k` only
  after the previous stage finished it (`dep`), and a stage never starts two microbatches in the
  same cycle (`oneAtATime`). Prove that every valid schedule has an op finishing at time `m + p − 1`
  or later, and that the diagonal schedule `diag k s = k + s` is valid and finishes every op by time
  `m + p − 1`: the bound is tight, and the makespan is exactly m + p − 1 cycles.

GUIDE
  Entries R1–R12: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M329

/- MODEL: GPipe-style pipeline parallelism (the forward pass of one batch), reduced to this subset.
  · Microbatches are `k < m` and stages are `s < p`, both natural numbers. A schedule is
    `t : ℕ → ℕ → ℕ`, read (microbatch, stage) ↦ start cycle; its values outside k < m, s < p are
    never used.
  · Links are the directed chain `stage s → stage s + 1`, reliable and synchronous. Every op takes
    one cycle: an op started in cycle c finishes at time c + 1, and its output is usable at the next
    stage from cycle c + 1 on. No crashes, no losses.
  · A stage STARTS microbatch k only after the previous stage FINISHES it (`dep`), and a stage runs
    AT MOST ONE op per cycle (`oneAtATime`: its start cycles are distinct).
  · The makespan is the last finish time, the largest `t k s + 1`. It is at least m + p − 1: m
    cycles of work at the last stage plus the p − 1 cycles of the pipeline bubble.
  · The only freedom is the start cycles `t`.
-/

-- BEGIN SPEC
structure Valid (m p : ℕ) (t : ℕ → ℕ → ℕ) : Prop where
  dep : ∀ k < m, ∀ s, s + 1 < p → t k s + 1 ≤ t k (s + 1)
  oneAtATime : ∀ s < p, Set.InjOn (fun k => t k s) (Finset.range m)

def diag (k s : ℕ) : ℕ := k + s
-- END SPEC

/- SKELETON · fill_lower_bound
  The spec ends in `:=` and the hole is the `sorry` on the line after `-- END SPEC`: replace it
  with `by` and indented tactics. Without `by`, Lean reads the first tactic as a term.
  Stage 0 alone is a pigeonhole: its m start cycles are distinct, so they cannot all lie below
  m − 1. The microbatch that starts that late at stage 0 is then one more cycle later at every
  further stage.
  1. Get that microbatch as a fact with its own proof:                                       R5
       obtain ⟨k, hk, h0⟩ : ∃ k < m, m - 1 ≤ t k 0 := by …
     a. assume the opposite, with the negation pushed:                                       R1
          checkpoint   h : ∀ k < m, t k 0 < m - 1 ⊢ False
     b. the stage-0 start cycles land in `range (m - 1)`, by `h`:                            R3
          hmaps : Set.MapsTo (fun k => t k 0) ↑(Finset.range m) ↑(Finset.range (m - 1))
     c. pigeonhole: its injectivity argument is the `oneAtATime` field at
        stage 0; then count both sides:                                              R2, R6, R4
          checkpoint   hc : m ≤ m - 1 ⊢ False
     d. finish with `hm`:                                                                    R8
  2. Chain the `dep` field along the stages, by induction on s:                      R7, R6, R8
       chain : ∀ s, s < p → t k 0 + s ≤ t k s
  3. Use microbatch k at the last stage p − 1:                                           R9, R8
-/
-- BEGIN SPEC
theorem fill_lower_bound (m p : ℕ) (hm : 1 ≤ m) (hp : 1 ≤ p) (t : ℕ → ℕ → ℕ)
    (ht : Valid m p t) : ∃ k < m, ∃ s < p, m + p - 1 ≤ t k s + 1 :=
-- END SPEC
  by
    obtain ⟨k, hk, h0⟩ : ∃ k < m, m - 1 ≤ t k 0 := by
      by_contra! h
      have hmaps : Set.MapsTo (fun k => t k 0) ↑(Finset.range m) ↑(Finset.range (m - 1)) := by
        intro k hk
        simp at hk ⊢
        exact h k hk
      -- WHY: `hmaps` fixes the target `range (m - 1)`. Passed as `?_` instead, the lemma's target
      -- is unknown ("don't know how to synthesize implicit argument `t`").
      have hc := Finset.card_le_card_of_injOn (fun k => t k 0) hmaps (ht.oneAtATime 0 (by omega))
      simp at hc
      omega
    have chain : ∀ s, s < p → t k 0 + s ≤ t k s := by
      intro s hs
      -- WHY: `hs` is carried into both cases, so `ih` asks for `j < p`, which follows from `j + 1 < p`.
      induction s with
      | zero => simp
      | succ j ih =>
        have h1 := ht.dep k hk j hs
        have h2 := ih (by omega)
        omega
    have := chain (p - 1) (by omega)
    exact ⟨k, hk, p - 1, by omega, by omega⟩

/- SKELETON · diag_tight
  Again replace the `sorry` with `by` and indented tactics.
  1. One goal per field of `Valid`, and one for the finish bound:                           R10
       checkpoint   ⊢ ∀ k < m, ∀ (s : ℕ), s + 1 < p → diag k s + 1 ≤ diag k (s + 1)
  2. `dep`: introduce, unfold `diag`, close:                                            R12, R8
  3. `oneAtATime`: introduce the two microbatches and their equal start cycles:             R11
     then unfold `diag` in that equation and close:                                     R12, R8
  4. The finish bound: introduce, unfold, close (`omega` alone fails on `diag k s`):    R12, R8
-/
-- BEGIN SPEC
theorem diag_tight (m p : ℕ) :
    Valid m p diag ∧ ∀ k < m, ∀ s < p, diag k s + 1 ≤ m + p - 1 :=
-- END SPEC
  by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro k _ s _
      simp only [diag]
      omega
    · intro s _ a _ b _ hab
      simp only [diag] at hab
      omega
    · intro k hk s hs
      -- WHY: `omega` sees `diag k s` as an unknown; unfold it first.
      simp only [diag]
      omega

end M329

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Look only at stage 0 first: m microbatches start there in m distinct cycles (`oneAtATime`), so
    one of them starts at cycle m − 1 or later. The pigeonhole is `Finset.card_le_card_of_injOn`
    (R2) from `range m` into `range (m - 1)`. Then follow that microbatch down the pipeline (`dep`).
H2. Inside `obtain … := by`: `by_contra! h` (R1), then prove `hmaps` (R3, with `h`), then
    `have hc := Finset.card_le_card_of_injOn (fun k => t k 0) hmaps (ht.oneAtATime 0 (by omega))`,
    `simp at hc` and `omega`. The chain: `intro s hs; induction s with …` (R7); in the step use
    `ht.dep k hk j hs`, `ih (by omega)` and `omega`.
H3. Finish with `have := chain (p - 1) (by omega)` and `exact ⟨k, hk, p - 1, by omega, by omega⟩`.
    `diag_tight`: `refine ⟨⟨?_, ?_⟩, ?_⟩`, then `intro … ; simp only [diag] (at hab) ; omega` in
    each goal (R11 for the `Set.InjOn` goal).
-/
