/- M416 | Causal handlers keep the simulation clock monotone | 15-20 min | discrete-event simulation, List.Pairwise, induction on fuel, generalizing, strengthening, decide, mathlib [R64]
GOAL
  A discrete-event simulator keeps a queue of events (time, payload), sorted by time. `run` pops the head, records
  its time, and inserts the follow-up events that the handler `h` returns for it. `h` is causal when no follow-up is
  earlier than its cause. Prove: with a sorted queue and a causal `h`, the recorded times never decrease and the
  queue stays sorted; and find a sorted queue and a (non-causal) handler for which the recorded times do decrease.
  Not claimed: the order of events with equal times, and that no event is lost.

GUIDE
  Entries R1–R17: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M416

-- BEGIN SPEC
/-- The queue is sorted by time: every event is no later than the ones behind it. -/
def Sorted {Ev : Type} (q : List (ℕ × Ev)) : Prop :=
  q.Pairwise fun a b => a.1 ≤ b.1

/-- Insert `x` in front of the first event that is later than `x`. On a sorted queue, that is behind all events
with time `≤ x.1`, so equal times stay first in, first out. -/
def ins {Ev : Type} (x : ℕ × Ev) : List (ℕ × Ev) → List (ℕ × Ev)
  | [] => [x]
  | y :: q => if y.1 ≤ x.1 then y :: ins x q else x :: y :: q

/-- Insert the events of `xs` into `q` one after another, the head of `xs` first. -/
def insAll {Ev : Type} (q xs : List (ℕ × Ev)) : List (ℕ × Ev) :=
  xs.foldl (fun q x => ins x q) q

/-- A handler maps a processed event to its follow-up events (absolute times).
It is causal when no follow-up is earlier than the event that created it. -/
def Causal {Ev : Type} (h : ℕ × Ev → List (ℕ × Ev)) : Prop :=
  ∀ e, ∀ x ∈ h e, e.1 ≤ x.1

/-- The event loop, for at most `fuel` events (first argument after `h`).
Returns the times of the processed events, in order, and the queue that remains. -/
def run {Ev : Type} (h : ℕ × Ev → List (ℕ × Ev)) :
    ℕ → List (ℕ × Ev) → List ℕ × List (ℕ × Ev)
  | 0, q => ([], q)
  | _ + 1, [] => ([], [])
  | n + 1, e :: q =>
    (e.1 :: (run h n (insAll q (h e))).1, (run h n (insAll q (h e))).2)

/-- Given: the events of `ins x q` are `x` and the events of `q`. -/
theorem mem_ins {Ev : Type} (x y : ℕ × Ev) (q : List (ℕ × Ev)) :
    y ∈ ins x q ↔ y = x ∨ y ∈ q := by
  induction q with
  | nil => simp [ins]
  | cons z q ih =>
    rw [ins]
    split
    · rw [List.mem_cons, ih, List.mem_cons]; tauto
    · rw [List.mem_cons]

/-- Given: inserting into a sorted queue keeps it sorted. -/
theorem ins_sorted {Ev : Type} (x : ℕ × Ev) (q : List (ℕ × Ev)) (hq : Sorted q) :
    Sorted (ins x q) := by
  induction q with
  | nil => exact List.pairwise_singleton _ _
  | cons z q ih =>
    unfold Sorted at hq ih ⊢
    rw [List.pairwise_cons] at hq
    rw [ins]
    split
    · refine List.pairwise_cons.2 ⟨fun y hy => ?_, ih hq.2⟩
      rcases (mem_ins x y q).1 hy with rfl | hy
      · assumption
      · exact hq.1 y hy
    · refine List.pairwise_cons.2 ⟨fun y hy => ?_, List.pairwise_cons.2 hq⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · omega
      · have := hq.1 y hy
        omega
-- END SPEC

-- MILESTONE (optional: change or delete)
/-- `insAll` keeps the queue sorted, and adds nothing but the events of `xs`. -/
theorem insAll_facts {Ev : Type} (xs q : List (ℕ × Ev)) (hq : Sorted q) :
    Sorted (insAll q xs) ∧ ∀ y ∈ insAll q xs, y ∈ q ∨ y ∈ xs := by
  induction xs generalizing q with
  | nil => exact ⟨hq, fun y hy => Or.inl hy⟩
  | cons x xs ih =>
    -- WHY: `insAll q (x :: xs)` is `insAll (ins x q) xs` by definition, so the IH is used at `ins x q`.
    obtain ⟨h1, h2⟩ := ih (ins x q) (ins_sorted x q hq)
    refine ⟨h1, fun y hy => ?_⟩
    have h3 := h2 y hy
    rw [mem_ins] at h3
    rw [List.mem_cons]
    tauto

/-- The strengthened theorem: a lower bound `t` on the queue also bounds every recorded time. -/
theorem run_facts {Ev : Type} (h : ℕ × Ev → List (ℕ × Ev)) (hc : Causal h) (n t : ℕ)
    (q : List (ℕ × Ev)) (hq : Sorted q) (ht : ∀ y ∈ q, t ≤ y.1) :
    (∀ s ∈ (run h n q).1, t ≤ s) ∧
      (run h n q).1.Pairwise (· ≤ ·) ∧ Sorted (run h n q).2 := by
  induction n generalizing t q with
  | zero => exact ⟨by simp [run], List.Pairwise.nil, hq⟩
  | succ n ih =>
    cases q with
    | nil => exact ⟨by simp [run], List.Pairwise.nil, List.Pairwise.nil⟩
    | cons e q =>
      unfold Sorted at hq
      rw [List.pairwise_cons] at hq
      obtain ⟨hs, hm⟩ := insAll_facts (h e) q hq.2
      have hb : ∀ y ∈ insAll q (h e), e.1 ≤ y.1 := by
        intro y hy
        rcases hm y hy with hy | hy
        · exact hq.1 y hy
        · exact hc e y hy
      -- WHY: the bound is `e.1`, not `t`. With `t` the last goal, `e.1 ≤` every later time, is out of reach.
      obtain ⟨h1, h2, h3⟩ := ih e.1 (insAll q (h e)) hs hb
      have hte : t ≤ e.1 := ht e List.mem_cons_self
      rw [run]
      refine ⟨fun s hs => ?_, ?_, h3⟩
      · rw [List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact hte
        · have h4 := h1 s hs
          omega
      · rw [List.pairwise_cons]
        exact ⟨h1, h2⟩

/- SKELETON · clock_monotone
  1. Prove the milestone `insAll_facts` above. It gives a sorted new queue, and says where its events come from.
       induction on `xs`, for every `q`                                     R2
       `insAll q (x :: xs)` is `insAll (ins x q) xs`; use the IH there      R5, R13 with `ins_sorted`, R12
       membership of `y`: the IH's second claim at `y`, then `mem_ins`
         checkpoint: h3 : (y = x ∨ y ∈ q) ∨ y ∈ xs
       and the goal `y ∈ q ∨ y ∈ x :: xs`, by propositional logic           R9 → R14
  2. Try this theorem by induction on `n`, for every `q`, to see it fail:   R1, R3, R4
     the non-empty queue leaves, after R7 on the goal,
       ⊢ ∀ a' ∈ (run h n (insAll q (h e))).1, e.1 ≤ a'
     and the IH says nothing about how small the times of a run can be.
  3. So state a lemma of your own ABOVE this theorem. It has the two claims of the theorem and a third one,
     which gives the IH what step 2 lacks. Think about which hypothesis on `q` the third claim needs,
     and which variables the induction must leave general. (The third claim as a lemma of its own
     also works; then this theorem keeps its own induction.)
       fuel 0, and the empty queue: each claim is immediate                 R4 (`simp`), R8
       queue `e :: q`: take `hq : Sorted (e :: q)` apart                    R6 → R7
         checkpoint: hq : (∀ a' ∈ q, e.1 ≤ a'.1) ∧ List.Pairwise (fun a b => a.1 ≤ b.1) q
         its two parts are `hq.1` and `hq.2`; R12 names them instead
       the new queue is sorted; bound the times in it from below            step 1, R10, `Causal`
       use the IH on the new queue, then unfold one step of `run`           R13, R12, R4
       a time in `e.1 :: …` is `e.1` or a later one                         R9 → R10, R11, R15
       the times `e.1 :: …` are sorted                                      R7
  4. Prove the theorem: use your lemma with values that make its extra hypothesis true for every queue.
-/
-- BEGIN SPEC
theorem clock_monotone {Ev : Type} (h : ℕ × Ev → List (ℕ × Ev)) (hc : Causal h)
    (q : List (ℕ × Ev)) (hq : Sorted q) (n : ℕ) :
    (run h n q).1.Pairwise (· ≤ ·) ∧ Sorted (run h n q).2 :=
-- END SPEC
  by
    exact (run_facts h hc n 0 q hq (fun y _ => Nat.zero_le y.1)).2

/- SKELETON · acausal_breaks
  1. Choose a queue with one event and a constant handler, `fun _ => …`. The loop runs twice, so the
     second recorded time is the time of a follow-up. Give both values:      R16
  2. The queue is sorted. Unfold `Sorted` first:                            R6, R17
  3. The two recorded times are not in order; Lean computes them:           R17
-/
-- BEGIN SPEC
theorem acausal_breaks :
    ∃ (q : List (ℕ × ℕ)) (h : ℕ × ℕ → List (ℕ × ℕ)),
      Sorted q ∧ ¬ (run h 2 q).1.Pairwise (· ≤ ·) :=
-- END SPEC
  by
    refine ⟨[(1, 0)], fun _ => [(0, 0)], ?_, ?_⟩
    · unfold Sorted
      decide
    · decide

end M416

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. An event that is processed later was waiting in the queue, or was created by an event processed
    before it. In both cases its time has a lower bound. Put a lower bound into the induction (R1, R13).
H2. Milestone: induct on `xs` with `q` general (R2), and use the IH at the queue `ins x q` (R13).
    Your lemma: for every `t` with `∀ y ∈ q, t ≤ y.1`, also `∀ s ∈ (run h n q).1, t ≤ s`. Induct on `n`
    with `t` and `q` general (R1). In the step, the bound for the IH is not `t` but the time just
    recorded, `e.1` (R13). For the witness, the follow-up must be earlier than the event in the queue (R16).
H3. Milestone, `cons`: `obtain ⟨h1, h2⟩ := ih (ins x q) (ins_sorted x q hq)`.
    Your lemma: `induction n generalizing t q with`, then `cases q with`. For `e :: q`, prove
    `hb : ∀ y ∈ insAll q (h e), e.1 ≤ y.1` (from `hq.1 y hy` or `hc e y hy`), then
    `obtain ⟨h1, h2, h3⟩ := ih e.1 (insAll q (h e)) hs hb`, then `rw [run]`.
    Theorem: your lemma with `t = 0`. Witness: `refine ⟨[(1, 0)], fun _ => [(0, 0)], ?_, ?_⟩`.
-/
