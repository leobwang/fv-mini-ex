/- M217 | Consistent cuts form a lattice | 15 min | distributed, event model, happens-before, consistent cut, Relation.TransGen, induction, lattice, Pi.sup_apply, Pi.inf_apply, lt_max_iff, lt_min_iff, omega, mathlib
GOAL
  To checkpoint a running system of `n` processes, you record a prefix of each process's events. Event
  `(p, k)` is the `k`-th event of process `p`, and `X.src f = some e` says that event `f` receives the
  message sent at event `e`. A cut is `c : Fin n → ℕ`: it records the first `c p` events of process `p`,
  so event `(p, k)` is inside the cut (`InCut c (p, k)`) when `k < c p`. The cut is consistent when no
  message is received inside it but sent outside it. Only then is it a global state the system could
  have been in, and so a state it can restart from. Prove:
  (1) a cut is consistent iff it is closed under happens-before (`HB X e f`: a chain of one or more
      local steps and messages leads from `e` to `f`): with an event it has everything before it;
  (2) if `c` and `d` are consistent, so are `c ⊔ d` (the larger count for each process) and `c ⊓ d` (the
      smaller count), so two checkpoints can be merged into a later or an earlier one.

GUIDE
  Entries R1–R15: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M217

-- BEGIN SPEC
-- Event `(p, k)` is the `k`-th event of process `p`; every process has infinitely many events.
abbrev Ev (n : ℕ) := Fin n × ℕ

-- An execution: `src f = some e` when event `f` receives the message sent at event `e` (`none` for
-- local and send events), and a time stamp that increases along each process and each message.
structure Exec (n : ℕ) where
  src : Ev n → Option (Ev n)
  time : Ev n → ℕ
  time_local : ∀ p k, time (p, k) < time (p, k + 1)
  time_msg : ∀ e f, src f = some e → time e < time f

-- One step of happens-before: the next event on the same process, or the receive of a message.
inductive Step {n : ℕ} (X : Exec n) : Ev n → Ev n → Prop
  | loc (p : Fin n) (k : ℕ) : Step X (p, k) (p, k + 1)
  | msg (e f : Ev n) (h : X.src f = some e) : Step X e f

-- Happens-before: a chain of one or more steps.
def HB {n : ℕ} (X : Exec n) : Ev n → Ev n → Prop := Relation.TransGen (Step X)
-- END SPEC

-- BEGIN SPEC
-- A cut `c` records the first `c p` events of each process `p`; event `(p, k)` is inside when `k < c p`.
def InCut {n : ℕ} (c : Fin n → ℕ) (e : Ev n) : Prop := e.2 < c e.1

-- Consistent: whenever a receive `f` is inside the cut, so is the matching send `e`.
def Consistent {n : ℕ} (X : Exec n) (c : Fin n → ℕ) : Prop :=
  ∀ e f, X.src f = some e → InCut c f → InCut c e
-- END SPEC

/- SKELETON · consistent_iff_hb_closed
  1. Split the `↔` into two directions:                                     R1
  2. First direction. Move its premise `Consistent X c` into the context:   R2
       hc : Consistent X c ⊢ ∀ (e f : Ev n), HB X e f → InCut c f → InCut c e
     Before you touch the chain, prove that ONE step cannot enter the cut
     from outside, as a fact `hstep`:                                       have … := by (W1)
       hstep : ∀ e f, Step X e f → InCut c f → InCut c e
     Look at which kind of step it is:                                      R2, R3
     Checkpoint: case `loc`, `⊢ InCut c (p, k)` with `hf : InCut c (p, k + 1)`;
                 case `msg`, `⊢ InCut c e` with `h : X.src f = some e`.
       local step: turn both memberships into inequalities                  R4 → R5
       message: this is what consistency (`hc`) says                        R6
  3. Then the chain, by induction on `HB X e f`:                            R2, R7
     Checkpoint: case `single`, one step `hs : Step X e b✝`;
                 case `tail`, a last step `hs : Step X b✝ c✝` and
                 `ih : InCut c b✝ → InCut c e`.
       one step: `hstep`                                                    R6
       longer chain: `ih` needs a proof that `b✝` is inside                 R8, R6
  4. Second direction. First introduce its premise, closure under `HB`,
     then the events and premises of `Consistent`:                          R2
       ⊢ InCut c e
     Use the closure premise on them; a message is a chain of one step:     R6, R9
-/
-- BEGIN SPEC
theorem consistent_iff_hb_closed {n : ℕ} (X : Exec n) (c : Fin n → ℕ) :
    Consistent X c ↔ ∀ e f, HB X e f → InCut c f → InCut c e :=
-- END SPEC
  by
    constructor
    · intro hc
      have hstep : ∀ e f, Step X e f → InCut c f → InCut c e := by
        intro e f hs hf
        cases hs with
        | loc p k =>
          simp only [InCut] at hf ⊢
          omega
        | msg _ _ h => exact hc e f h hf
      intro e f hef hf
      induction hef with
      | single hs => exact hstep _ _ hs hf
      -- WHY: `hf` is about the end of the chain, so `induction` made it a premise of `ih`.
      | tail _ hs ih => exact ih (hstep _ _ hs hf)
    · intro hcl e f hsrc hf
      exact hcl e f (Relation.TransGen.single (Step.msg e f hsrc)) hf

/- SKELETON · consistent_sup_inf
  No induction here, and you do not need the theorem above: work with `Consistent` itself.
  1. One goal for `c ⊔ d`, one for `c ⊓ d`:                                 constructor
  2. First goal. Introduce the events:                                      R2
       ⊢ InCut (c ⊔ d) e
     Open `InCut` in `hf` and in the goal, then evaluate `⊔` at a process:  R4 → R10
       ⊢ e.2 < max (c e.1) (d e.1)
     Below a maximum means below one of the two:                            R11
       ⊢ e.2 < c e.1 ∨ e.2 < d e.1
     Two cases, by the cut that has the receive. The same cut has the send: R13 → R14 → R6
  3. Second goal. The same start with `⊓`:                                  R2, R4 → R10
       ⊢ e.2 < min (c e.1) (d e.1)
     Below a minimum means below both, so both cuts have the receive:       R12 → R15, R6
-/
-- BEGIN SPEC
theorem consistent_sup_inf {n : ℕ} (X : Exec n) (c d : Fin n → ℕ)
    (hc : Consistent X c) (hd : Consistent X d) : Consistent X (c ⊔ d) ∧ Consistent X (c ⊓ d) :=
-- END SPEC
  by
    constructor
    · intro e f hsrc hf
      simp only [InCut] at hf ⊢
      rw [Pi.sup_apply, lt_max_iff] at hf ⊢
      rcases hf with h | h
      · left
        exact hc e f hsrc h
      · right
        exact hd e f hsrc h
    · intro e f hsrc hf
      simp only [InCut] at hf ⊢
      rw [Pi.inf_apply, lt_min_iff] at hf ⊢
      exact ⟨hc e f hsrc hf.1, hd e f hsrc hf.2⟩

end M217

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (1) Consistency speaks about one message, happens-before about a whole chain. First show that one
    step, local or message, cannot enter the cut from outside. Then walk along the chain.
    (2) An event is inside `c ⊔ d` when it is inside `c` or inside `d`; for `c ⊓ d`, inside both.
H2. (1) Prove `hstep` with `cases` on the step (R3): `omega` closes the local step once `InCut` is open
    (R4, R5), and the hypothesis `Consistent X c` closes the message step (R6). Then
    `induction … with | single … | tail …` on the chain (R7); `ih` is a function (R8). For the other
    direction, `Relation.TransGen.single` turns the message into a chain (R9).
    (2) `Pi.sup_apply` and `lt_max_iff` (R10, R11) give an `∨`, `Pi.inf_apply` and `lt_min_iff` (R10,
    R12) an `∧`.
H3. (1) `intro hc`, then
    `have hstep : ∀ e f, Step X e f → InCut c f → InCut c e := by intro e f hs hf; cases hs with …`.
    In case `tail _ hs ih`: `exact ih (hstep _ _ hs hf)`.
    Other direction: `intro hcl e f hsrc hf`, then
    `exact hcl e f (Relation.TransGen.single (Step.msg e f hsrc)) hf`.
    (2) `simp only [InCut] at hf ⊢`, then `rw [Pi.sup_apply, lt_max_iff] at hf ⊢` and
    `rcases hf with h | h`; the first case is `left; exact hc e f hsrc h`.
-/
