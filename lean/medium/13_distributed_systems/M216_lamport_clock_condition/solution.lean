/- M216 | Lamport clocks: the clock condition and its failed converse | 20 min | distributed, event model, happens-before, logical clock, inductive relation, Relation.TransGen, induction, cases, Option.elim, max, omega, structure instance, counterexample, mathlib
GOAL
  Computers in a network share no clock, so a Lamport clock orders events with counters. `Fin n` names the
  `n` processes; event `(p, k)` is the `k`-th event of process `p`. In an execution `X`, `X.src f = some e`
  says that event `f` receives the message sent at event `e` (`none`: `f` receives nothing). Happens-before,
  `HB X e f`, is a chain of one or more steps from `e` to `f`; a step goes to the next event of the same
  process, or from a send to its receive. The rule `IsLamport X L` numbers the events: `L e` is 1 more than
  the larger of the number of the previous event on the process and that of the event whose message arrives
  (0 for a missing event). Prove:
  (1) the clock condition: if `HB X e f`, then `L e < L f`. So sorting events by `L` never puts an effect
      before its cause;
  (2) the converse fails: in some execution `L e < L f`, but `e` and `f` are concurrent (neither happens
      before the other). So a protocol cannot read "`e` influenced `f`" off the two numbers.

GUIDE
  Entries R1–R15: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M216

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
-- The clock value of the previous event on the same process; 0 for the first event of a process.
def prevL {n : ℕ} (L : Ev n → ℕ) : Ev n → ℕ
  | (_, 0) => 0
  | (p, k + 1) => L (p, k)

-- Lamport's rule: take the larger of the previous value on this process and the value of the event
-- whose message arrives (0 if no message arrives), and add 1.
def IsLamport {n : ℕ} (X : Exec n) (L : Ev n → ℕ) : Prop :=
  ∀ e, L e = max (prevL L e) ((X.src e).elim 0 L) + 1
-- END SPEC

/- SKELETON · clock_condition
  1. First prove it for ONE step, as a lemma of your own, written just above the theorem:
       theorem step_lt {n : ℕ} (X : Exec n) (L : Ev n → ℕ) (hL : IsLamport X L) {e f : Ev n}
           (h : Step X e f) : L e < L f
     a. One goal per kind of step:                                                       R1
        Checkpoint: case loc `⊢ L (p, k) < L (p, k + 1)`,
        case msg `h : X.src f = some e ⊢ L e < L f`.
     b. In each case, add the clock rule for the LATER event:                            R2
     c. Case loc: evaluate `prevL`:                                                      R3
        Checkpoint: `hf : L (p, k + 1) = max (L (p, k)) ((X.src (p, k + 1)).elim 0 L) + 1`.
     d. Case msg: put the sender into the rule and evaluate `elim`:                      R4 → R5
        Checkpoint: `hf : L f = max (prevL L f) (L e) + 1`.
     e. Both cases end in linear arithmetic with a `max`:                                R6
  2. In the theorem, induct on the chain `h`:                                            R7
     Checkpoint: case single `hs : Step X e b✝ ⊢ L e < L b✝`,
     case tail `hs : Step X b✝ c✝, ih : L e < L b✝ ⊢ L e < L c✝`.
  3. Case single is your lemma. Case tail: join `ih` and your lemma:                     R8
-/
theorem step_lt {n : ℕ} (X : Exec n) (L : Ev n → ℕ) (hL : IsLamport X L) {e f : Ev n}
    (h : Step X e f) : L e < L f := by
  cases h with
  | loc p k =>
    have hf := hL (p, k + 1)
    simp only [prevL] at hf
    omega
  | msg _ _ h =>
    have hf := hL f
    rw [h, Option.elim_some] at hf
    omega

-- BEGIN SPEC
theorem clock_condition {n : ℕ} (X : Exec n) (L : Ev n → ℕ) (hL : IsLamport X L) {e f : Ev n}
    (h : HB X e f) : L e < L f :=
-- END SPEC
  by
    induction h with
    | single hs => exact step_lt X L hL hs
    | tail _ hs ih => exact lt_trans ih (step_lt X L hL hs)

/- SKELETON · clock_condition_converse_fails
  1. Above the theorem, define an execution `X₀ : Exec 2` in which no message is ever received. Any time
     stamp that grows along each process will do:                                        R9
  2. Show that some chains do not exist in `X₀`. Find a property that the two ends of every chain share,
     and prove `HB X₀ e f → (your property of e and f)` for ALL `e f : Ev 2`, as in the first theorem:
     a. a lemma for one step. A message step is impossible in `X₀`:                      R1, R10
        Checkpoint: case msg `h : X₀.src f = some e`. In case loc, both ends are explicit pairs
        `(p, k)` and `(p, k + 1)`: if your property is an equation, `rfl` closes it.
     b. a lemma for chains:                                                              R7
        Case single is the lemma of 2a. Case tail: join `ih` and the lemma of 2a. If your property is
        an equation, `rw [ih]` first turns the goal into the statement of 2a for the last step.
  3. In the theorem, give the execution, the clock and two events. With no messages the clock only counts
     the events of a process, `fun e => e.2 + 1`. Take the events `(0, 0)` and `(1, 1)`:  R11
     Checkpoint: four goals,
       ⊢ IsLamport X₀ fun e => e.2 + 1
       ⊢ (fun e => e.2 + 1) (0, 0) < (fun e => e.2 + 1) (1, 1)
       ⊢ ¬HB X₀ (0, 0) (1, 1)
       ⊢ ¬HB X₀ (1, 1) (0, 0)
  4. The clock rule: `intro` one event, split it into process and index, split the index into `0` and
     `k + 1`, then `simp` with the names of the definitions:                             R12 → R13 → simp
  5. The inequality between numbers:                                                     simp
  6. The two `¬` goals: assume the chain, apply the lemma of step 2, and refute what it says about
     these two events:                                                                   R14 → R15
-/
-- Two processes that never exchange a message.
def X₀ : Exec 2 where
  src _ := none
  time e := e.2
  time_local := by simp
  time_msg := by simp

theorem same_process_step {e f : Ev 2} (h : Step X₀ e f) : e.1 = f.1 := by
  cases h with
  | loc p k => rfl
  | msg _ _ h => simp [X₀] at h

-- WHY: general `e f`. `induction` rejects a chain between concrete events such as `(0, 0)`.
theorem same_process {e f : Ev 2} (h : HB X₀ e f) : e.1 = f.1 := by
  induction h with
  | single hs => exact same_process_step hs
  | tail _ hs ih =>
    rw [ih]
    exact same_process_step hs

-- BEGIN SPEC
theorem clock_condition_converse_fails :
    ∃ (X : Exec 2) (L : Ev 2 → ℕ) (e f : Ev 2),
      IsLamport X L ∧ L e < L f ∧ ¬ HB X e f ∧ ¬ HB X f e :=
-- END SPEC
  by
    refine ⟨X₀, fun e => e.2 + 1, (0, 0), (1, 1), ?_, ?_, ?_, ?_⟩
    · intro e
      obtain ⟨p, k⟩ := e
      cases k with
      | zero => simp [prevL, X₀]
      | succ k => simp [prevL, X₀]
    · simp
    · intro h
      have h₁ := same_process h
      simp at h₁
    · intro h
      have h₁ := same_process h
      simp at h₁

end M216

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (1) One step raises the clock, because the rule for the later event takes a `max` that includes the
    earlier event's number, then adds 1. A chain is a list of such steps. (2) If no message is ever
    received, how can a chain leave the process on which it started?
H2. (1) `cases h with | loc p k => … | msg _ _ h => …` (R1), then `have hf := hL (p, k + 1)` or
    `have hf := hL f` (R2). The chain is `induction h with | single hs => … | tail _ hs ih => …` (R7) with
    `lt_trans` (R8). (2) The property is `e.1 = f.1`: both ends are on the same process. In `X₀` a
    message step has the premise `none = some e`, which `simp [X₀] at h` refutes (R10). In case tail of the
    chain, `ih : e.1 = b✝.1`, so `rw [ih]` leaves `b✝.1 = c✝.1`, which is the one-step lemma for `hs`.
H3. (1) Case msg: `rw [h, Option.elim_some] at hf`, then `omega`. Case tail:
    `exact lt_trans ih (step_lt X L hL hs)`.
    (2) `refine ⟨X₀, fun e => e.2 + 1, (0, 0), (1, 1), ?_, ?_, ?_, ?_⟩`. First goal: `intro e`,
    `obtain ⟨p, k⟩ := e`, then `cases k with` and `simp [prevL, X₀]` in both cases. Last two goals:
    `intro h`, `have h₁ := same_process h`, `simp at h₁`, where
    `same_process {e f : Ev 2} (h : HB X₀ e f) : e.1 = f.1` is the lemma of step 2b.
-/
