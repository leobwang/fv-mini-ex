/- H234 | Next-event time advance agrees with fixed-tick simulation | 1.5-2 h | discrete-event simulation, event queue, simulation relation, List.Pairwise, List.filter, Function.update, Nat.iterate, generalizing, mathlib
GOAL
  An event `e : Ev` changes a state `s : S` and creates follow-up events: `handle e s` is the pair (new state,
  follow-ups), and a follow-up `(d, e')` means "event `e'`, `d` ticks from now". Time is counted in ticks 0, 1, 2, ….
  Two simulators run the same model.
    Next-event (`desN`): a queue of pairs (time, event), sorted by time. One step handles the first event and
      inserts its follow-ups; events with equal times stay first in, first out. The clock jumps from event to event.
    Fixed-tick (`tickN`): a calendar with one bucket (a list of events) per tick. Tick `t` handles the events of
      bucket `t` in order, and appends each follow-up to the bucket of its time. The clock visits every tick.
  Both start from the state `s0` and the sorted queue `q0`, and every delay is at least 1. Prove: for every `T` there
  is a number `k` of next-event steps after which the state is the fixed-tick state after the ticks `0, …, T - 1`,
  and every event still in the queue has time `T` or later.

GUIDE
  Entries R1–R25: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H234


-- BEGIN SPEC
/-- The queue is sorted by time: every event is no later than the ones behind it. -/
def Sorted {Ev : Type} (q : List (ℕ × Ev)) : Prop :=
  q.Pairwise fun a b => a.1 ≤ b.1

/-- Insert `x` behind the events with time `≤ x.1`. On a sorted queue, equal times stay first in, first out. -/
def ins {Ev : Type} (x : ℕ × Ev) : List (ℕ × Ev) → List (ℕ × Ev)
  | [] => [x]
  | y :: q => if y.1 ≤ x.1 then y :: ins x q else x :: y :: q

/-- Schedule the follow-ups `fs`, pairs (delay, event), of an event handled at time `t`: insert each one
into the queue at time `t + delay`, the head of `fs` first. -/
def sched {Ev : Type} (t : ℕ) (q fs : List (ℕ × Ev)) : List (ℕ × Ev) :=
  fs.foldl (fun q f => ins (t + f.1, f.2) q) q

/-- One step of the next-event simulator: take the first event off the queue, handle it, schedule its
follow-ups. With an empty queue nothing changes. -/
def desStep {S Ev : Type} (handle : Ev → S → S × List (ℕ × Ev)) :
    S × List (ℕ × Ev) → S × List (ℕ × Ev)
  | (s, []) => (s, [])
  | (s, x :: q) => ((handle x.2 s).1, sched x.1 q (handle x.2 s).2)

/-- The next-event simulator after `k` steps. -/
def desN {S Ev : Type} (handle : Ev → S → S × List (ℕ × Ev)) (k : ℕ) :
    S × List (ℕ × Ev) → S × List (ℕ × Ev) :=
  (desStep handle)^[k]

/-- The events of `q` with time `t`, in queue order. `bucketsOf q` is `q` as a calendar: one list per tick. -/
def bucketsOf {Ev : Type} (q : List (ℕ × Ev)) (t : ℕ) : List Ev :=
  (q.filter fun x => x.1 = t).map Prod.snd

/-- Put the follow-ups `fs` of an event handled at tick `t` into the calendar `B`: append each one to
bucket `t + delay`, the head of `fs` first. -/
def post {Ev : Type} (t : ℕ) (B : ℕ → List Ev) (fs : List (ℕ × Ev)) : ℕ → List Ev :=
  fs.foldl (fun B f => Function.update B (t + f.1) (B (t + f.1) ++ [f.2])) B

/-- Handle the events of a list at tick `t`, in order, posting the follow-ups of each. -/
def procBucket {S Ev : Type} (handle : Ev → S → S × List (ℕ × Ev)) (t : ℕ) :
    List Ev → S × (ℕ → List Ev) → S × (ℕ → List Ev)
  | [], c => c
  | e :: es, c => procBucket handle t es ((handle e c.1).1, post t c.2 (handle e c.1).2)

/-- The fixed-tick simulator after the ticks `0, …, T - 1`. Tick `t` handles the events that bucket `t`
holds when the tick begins. -/
def tickN {S Ev : Type} (handle : Ev → S → S × List (ℕ × Ev)) :
    ℕ → S × (ℕ → List Ev) → S × (ℕ → List Ev)
  | 0, c => c
  | T + 1, c => procBucket handle T ((tickN handle T c).2 T) (tickN handle T c)
-- END SPEC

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

/-- Given: the first event of a queue goes to the front of its own bucket, and to no other bucket. -/
theorem bucketsOf_cons {Ev : Type} (x : ℕ × Ev) (q : List (ℕ × Ev)) (t : ℕ) :
    bucketsOf (x :: q) t = if x.1 = t then x.2 :: bucketsOf q t else bucketsOf q t := by
  unfold bucketsOf
  rw [List.filter_cons]
  by_cases h : x.1 = t <;> simp [h]

/-- The follow-ups in `fs`, created at time `t`, that are due at time `t'`, in order. -/
def due {Ev : Type} (t : ℕ) (fs : List (ℕ × Ev)) (t' : ℕ) : List Ev :=
  (fs.filter fun f => t + f.1 = t').map Prod.snd

/-- Given: `due` for a non-empty list of follow-ups. -/
theorem due_cons {Ev : Type} (t : ℕ) (f : ℕ × Ev) (fs : List (ℕ × Ev)) (t' : ℕ) :
    due t (f :: fs) t' = (if t + f.1 = t' then [f.2] else []) ++ due t fs t' := by
  unfold due
  rw [List.filter_cons]
  by_cases h : t + f.1 = t' <;> simp [h]

/-- When every event of `q` is later than `t`, bucket `t` is empty. -/
theorem bucketsOf_eq_nil {Ev : Type} (q : List (ℕ × Ev)) (t : ℕ) (h : ∀ x ∈ q, t < x.1) :
    bucketsOf q t = [] := by
  induction q with
  | nil => rfl
  | cons y q ih =>
    rw [List.forall_mem_cons] at h
    rw [bucketsOf_cons, if_neg (by omega)]
    exact ih h.2

/- SKELETON · bucketsOf_ins   (milestone 1: what one insertion does to the calendar; used by milestone 2)
  Replace the `sorry` by tactics.
  1. ABOVE this theorem, state and prove your own lemma: when every event of `q` is later than `t`, bucket `t`
     of `q` is empty. Induction on `q`, with the given `bucketsOf_cons`:                  R1, R8, R7, R9
  2. Induction on `q`. For `[]`, unfold one step of `ins`, then use `bucketsOf_cons`:     R1, R4
           ⊢ (if x.1 = t then x.2 :: bucketsOf [] t else bucketsOf [] t) =
             bucketsOf [] t ++ if x.1 = t then [x.2] else []
     Now both sides are equal by computation (before `bucketsOf_cons`, `rfl` fails):      R12
  3. For `y :: q`, take `hq` apart, then split on `y.1 ≤ x.1`, the test in `ins`:         R2, R3, R6, R4, R7
       y.1 ≤ x.1:  `y` stays in front. `bucketsOf_cons` on both sides, then the IH:
           ⊢ (if y.1 = t then y.2 :: (bucketsOf q t ++ if x.1 = t then [x.2] else [])
               else bucketsOf q t ++ if x.1 = t then [x.2] else []) =
             (if y.1 = t then y.2 :: bucketsOf q t else bucketsOf q t) ++ if x.1 = t then [x.2] else []
         split on `y.1 = t`; both sides are then equal by computation                     R5, R12
       otherwise:  `x` is now in FRONT of `y :: q`, but the claim puts it at the END of bucket `t`.
           ⊢ (if x.1 = t then x.2 :: bucketsOf (y :: q) t else bucketsOf (y :: q) t) =
             bucketsOf (y :: q) t ++ if x.1 = t then [x.2] else []
         Split on `x.1 = t`:                                                              R6
           x.1 = t:  front and end are the same place in an EMPTY bucket. Show with step 1 that
             bucket `t` of `y :: q` is empty, and rewrite with that:                      R8, R24, R9, R7
               ⊢ [x.2] = [] ++ [x.2]
             Both sides are equal by computation:                                         R12
           otherwise:  both tests are false, so nothing is added:                         R7, R11
               ⊢ bucketsOf (y :: q) t = bucketsOf (y :: q) t ++ []
-/
-- MILESTONE (optional: change or delete)
theorem bucketsOf_ins {Ev : Type} (x : ℕ × Ev) (q : List (ℕ × Ev)) (hq : Sorted q) (t : ℕ) :
    bucketsOf (ins x q) t = bucketsOf q t ++ if x.1 = t then [x.2] else [] := by
  induction q with
  | nil =>
    rw [ins, bucketsOf_cons]
    rfl
  | cons y q ih =>
    unfold Sorted at hq
    rw [List.pairwise_cons] at hq
    obtain ⟨hy, hq⟩ := hq
    by_cases hyx : y.1 ≤ x.1
    · rw [ins, if_pos hyx, bucketsOf_cons, bucketsOf_cons, ih hq]
      split
      · rfl
      · rfl
    · rw [ins, if_neg hyx, bucketsOf_cons]
      by_cases hx : x.1 = t
      · -- WHY: `x` goes in front of `y :: q`, yet the claim appends it. Bucket `t` is empty, so both agree.
        have h0 : bucketsOf (y :: q) t = [] := by
          apply bucketsOf_eq_nil
          rw [List.forall_mem_cons]
          refine ⟨by omega, fun z hz => ?_⟩
          have := hy z hz
          omega
        rw [h0, if_pos hx]
        rfl
      · rw [if_neg hx, if_neg hx, List.append_nil]

/- SKELETON · sched_facts   (milestone 2: scheduling all follow-ups of one event; used by milestone 4)
  1. Induction on `fs`, for every `q`:                                                    R10
  2. `[]`: nothing is scheduled. Two claims are hypotheses. The third appends `due t [] t'`, which is `[]` only
     after unfolding, so `rw` does not see it. Use the term form of `List.append_nil`:    R24, R11
  3. `f :: fs`: `sched t q (f :: fs)` is `sched t (ins (t + f.1, f.2) q) fs` by definition. The events of
     that queue are not before `t` either (`mem_ins`):                                    R13
       hb : ∀ x ∈ ins (t + f.1, f.2) q, t ≤ x.1
     Now use the IH at that queue. Its first two claims are two of yours:                 R14, `ins_sorted`, R3, R24
  4. Third claim: `due_cons`, move the brackets, then milestone 1 from right to left. Lean cannot find the
     inserted pair by itself, so give it: `← bucketsOf_ins (t + f.1, f.2) q hq`.          R11
       ⊢ bucketsOf (sched t q (f :: fs)) t' = bucketsOf (ins (t + f.1, f.2) q) t' ++ due t fs t'
     This is the third claim of the IH.                                                   R12
-/
-- MILESTONE (optional: change or delete)
theorem sched_facts {Ev : Type} (t : ℕ) (fs q : List (ℕ × Ev)) (hq : Sorted q)
    (ht : ∀ x ∈ q, t ≤ x.1) :
    Sorted (sched t q fs) ∧ (∀ x ∈ sched t q fs, t ≤ x.1) ∧
      ∀ t', bucketsOf (sched t q fs) t' = bucketsOf q t' ++ due t fs t' := by
  induction fs generalizing q with
  | nil => exact ⟨hq, ht, fun t' => (List.append_nil _).symm⟩
  | cons f fs ih =>
    have hb : ∀ x ∈ ins (t + f.1, f.2) q, t ≤ x.1 := by
      intro x hx
      rw [mem_ins] at hx
      rcases hx with rfl | hx
      · exact Nat.le_add_right t f.1
      · exact ht x hx
    obtain ⟨h1, h2, h3⟩ := ih (ins (t + f.1, f.2) q) (ins_sorted _ _ hq) hb
    refine ⟨h1, h2, fun t' => ?_⟩
    rw [due_cons, ← List.append_assoc, ← bucketsOf_ins (t + f.1, f.2) q hq]
    exact h3 t'

/- SKELETON · post_apply   (milestone 3: the same for the calendar; used by milestone 4)
  1. Induction on `fs`, for every `B`. For `[]`, the term form again, as in milestone 2:  R10, R11
  2. `f :: fs`: use the IH at the calendar with `f` posted, and evaluate the update in it:   R14, R15
       h : post t (Function.update B (t + f.1) (B (t + f.1) ++ [f.2])) fs t' =
             (if t' = t + f.1 then B (t + f.1) ++ [f.2] else B t') ++ due t fs t'
  3. In the goal: `due_cons`, move the brackets:                                          R11
       ⊢ post t B (f :: fs) t' = (B t' ++ if t + f.1 = t' then [f.2] else []) ++ due t fs t'
  4. Split on `t + f.1 = t'`:                                                             R6
       it holds:  replace `t'` everywhere. Both tests are then `t + f.1 = t + f.1`:       R16, R7
       otherwise:  both tests are false, but `h` has its test the other way round:        R16, R7, R11
           ⊢ post t B (f :: fs) t' = B t' ++ [] ++ due t fs t'
     In both cases `h` is then the goal.
-/
-- MILESTONE (optional: change or delete)
theorem post_apply {Ev : Type} (t : ℕ) (fs : List (ℕ × Ev)) (B : ℕ → List Ev) (t' : ℕ) :
    post t B fs t' = B t' ++ due t fs t' := by
  induction fs generalizing B with
  | nil => exact (List.append_nil _).symm
  | cons f fs ih =>
    have h := ih (Function.update B (t + f.1) (B (t + f.1) ++ [f.2]))
    rw [Function.update_apply] at h
    rw [due_cons, ← List.append_assoc]
    by_cases hf : t + f.1 = t'
    · subst hf
      rw [if_pos rfl] at h ⊢
      exact h
    · rw [if_neg (Ne.symm hf)] at h
      rw [if_neg hf, List.append_nil]
      exact h

/- SKELETON · Agree   (the relation between the two simulators; used by milestone 4 and by the theorem)
  Replace the `sorry` by a proposition: when does the next-event configuration `c` = (state, queue) stand at the
  same point as the fixed-tick configuration `d` = (state, calendar), just before tick `T`? It needs four parts:
    a. the states;   b. the order of the queue;   c. the queue has no work left from before `T`;
    d. the pending work: the queue, read as a calendar, against `d.2`. Careful: `procBucket` never empties a
       bucket, so the buckets before `T` still hold events that were handled long ago.
-/
-- MILESTONE (optional: change or delete; tick_agrees uses Agree)
/-- Before tick `T`, the next-event configuration `c` and the fixed-tick configuration `d` agree. -/
def Agree {S Ev : Type} (T : ℕ) (c : S × List (ℕ × Ev)) (d : S × (ℕ → List Ev)) : Prop :=
  c.1 = d.1 ∧ Sorted c.2 ∧ (∀ x ∈ c.2, T ≤ x.1) ∧ ∀ t, T ≤ t → bucketsOf c.2 t = d.2 t

/-- With delays of at least 1, no follow-up is due at the time of the event that created it. -/
theorem due_now {Ev : Type} (t : ℕ) (fs : List (ℕ × Ev)) (h : ∀ f ∈ fs, 1 ≤ f.1) :
    due t fs t = [] := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.forall_mem_cons] at h
    rw [due_cons, if_neg (by omega)]
    exact ih h.2

/-- The middle of tick `T`: the queue still holds the events `es` at time `T`, and matches `B` after `T`. -/
theorem drain {S Ev : Type} (handle : Ev → S → S × List (ℕ × Ev))
    (hdelay : ∀ e s, ∀ f ∈ (handle e s).2, 1 ≤ f.1) (T : ℕ) (es : List Ev)
    (s : S) (q : List (ℕ × Ev)) (B : ℕ → List Ev) (hq : Sorted q) (hT : ∀ x ∈ q, T ≤ x.1)
    (hes : bucketsOf q T = es) (hB : ∀ t, T < t → bucketsOf q t = B t) :
    Agree (T + 1) (desN handle es.length (s, q)) (procBucket handle T es (s, B)) := by
  induction es generalizing s q B with
  | nil =>
    refine ⟨rfl, hq, fun x hx => ?_, hB⟩
    by_contra hlt
    have hxT : x.1 = T := by
      have := hT x hx
      omega
    have hmem : x.2 ∈ bucketsOf q T :=
      List.mem_map_of_mem (List.mem_filter.2 ⟨hx, decide_eq_true hxT⟩)
    rw [hes] at hmem
    cases hmem
  | cons e es ih =>
    cases q with
    | nil => cases hes
    | cons y q =>
      unfold Sorted at hq
      rw [List.pairwise_cons] at hq
      obtain ⟨hy, hq⟩ := hq
      rw [List.forall_mem_cons] at hT
      obtain ⟨hyT, hT⟩ := hT
      have hyT' : y.1 = T := by
        by_contra hne
        have h0 : bucketsOf q T = [] := by
          apply bucketsOf_eq_nil
          intro z hz
          have := hy z hz
          omega
        rw [bucketsOf_cons, if_neg hne, h0] at hes
        cases hes
      rw [bucketsOf_cons, if_pos hyT'] at hes
      obtain ⟨he, hes⟩ := List.cons.inj hes
      obtain ⟨h1, h2, h3⟩ := sched_facts T (handle e s).2 q hq hT
      have hnow : bucketsOf (sched T q (handle e s).2) T = es := by
        rw [h3, due_now T _ (hdelay e s), List.append_nil, hes]
      -- WHY: only the buckets after `T`. In bucket `T`, `B` still lists the events that are already handled.
      have hlater : ∀ t, T < t →
          bucketsOf (sched T q (handle e s).2) t = post T B (handle e s).2 t := by
        intro t ht
        have hBt := hB t ht
        rw [bucketsOf_cons, if_neg (by omega)] at hBt
        rw [h3, post_apply, hBt]
      have h := ih (handle e s).1 _ (post T B (handle e s).2) h1 h2 hnow hlater
      have hstep : desStep handle (s, y :: q) = ((handle e s).1, sched T q (handle e s).2) := by
        rw [desStep, hyT', he]
      rw [← hstep] at h
      exact h

/- SKELETON · tick_agrees   (milestone 4: one tick = as many next-event steps as bucket `T` has events)
  1. In the middle of a tick `Agree` is false: some events of bucket `T` are done, but `d.2 T` still lists them all.
     So state your own lemma ABOVE this theorem, about `procBucket handle T es (s, B)` for ANY list `es`, the
     events of this tick that are still to be handled. It needs four premises about `q`: it is sorted, no event is
     before `T`, its bucket `T` is `es`, and it matches `B` in some buckets. In which ones, in the middle of a tick?
     The conclusion is `Agree (T + 1) (desN handle es.length (s, q)) (procBucket handle T es (s, B))`.
     Prove it by induction on `es`, for every state, queue and calendar:                  R10
  2. `es = []`: no step, no change. Give the parts of `Agree`; only the third needs work: R24
     An event `x` of the queue has `T ≤ x.1`; you need `T + 1 ≤ x.1`.
     If not, `x.1 = T`, and then `x.2` is a member of an empty bucket:                    R17, R9, R18, R19
  3. `es = e :: es`: the queue is not empty, or its bucket `T` would be:                  R20, R19
       hes : bucketsOf [] T = e :: es
     Its first event `y` has time `T`. If not, the whole queue is later than `T`, and bucket `T` is empty by your
     lemma from milestone 1:                                                              R2, R8, R17, R7
       hyT' : y.1 = T
     So the first event is `e`, and the rest of the queue holds `es`:                     `bucketsOf_cons`, R7, R21
       he : y.2 = e     hes : bucketsOf q T = es
  4. Handle `e` in both simulators. The new queue is `sched T q (handle e s).2`, the new calendar is
     `post T B (handle e s).2`. Milestones 2 and 3 say what they hold. Prove two facts with them, by `rw`:
       hnow : bucketsOf (sched T q (handle e s).2) T = es
       hlater : ∀ (t : ℕ), T < t → bucketsOf (sched T q (handle e s).2) t = post T B (handle e s).2 t
     `hnow` needs that no follow-up is due at `T` itself. This is where `hdelay` is used, and it is a small lemma
     of your own about `due`, by induction on the list of follow-ups, with `due_cons`:    R1, R8, R7, R9, R12
     It leaves `… ++ []` in `hnow`:                                                       R11
     `hlater` needs bucket `t` of `q`, but your hypothesis is about `y :: q`. Since `y.1 = T` and `T < t`, `y` is
     not in bucket `t`. Remove it from the hypothesis with `bucketsOf_cons`:              R7, R9
       hBt : bucketsOf q t = B t
  5. Use the IH at the new state, queue and calendar. It speaks about the configuration after one step; show
     that `desStep` gives that configuration, and rewrite it back:                        R14, R4, `rw [← …]`
       hstep : desStep handle (s, y :: q) = ((handle e s).1, sched T q (handle e s).2)
     The rest is by definition: `es.length + 1` steps are one step and then `es.length`.  R12, R22
  6. This theorem: take `c`, `d` and `h` apart. The first part of `h` says `s = s'`:      R3
       hs : (s, q).1 = (s', B).1
     Write it as `s = s'`, replace `s'`, and use your lemma:                              R12, R16
-/
-- MILESTONE (optional: change or delete)
theorem tick_agrees {S Ev : Type} (handle : Ev → S → S × List (ℕ × Ev))
    (hdelay : ∀ e s, ∀ f ∈ (handle e s).2, 1 ≤ f.1) (T : ℕ)
    (c : S × List (ℕ × Ev)) (d : S × (ℕ → List Ev)) (h : Agree T c d) :
    Agree (T + 1) (desN handle (d.2 T).length c) (procBucket handle T (d.2 T) d) := by
  obtain ⟨s, q⟩ := c
  obtain ⟨s', B⟩ := d
  obtain ⟨hs, hq, hT, hB⟩ := h
  change s = s' at hs
  subst hs
  exact drain handle hdelay T (B T) s q B hq hT (hB T le_rfl) (fun t ht => hB t ht.le)

/- SKELETON · des_matches_ticks   (after milestone 4)
  Replace the `sorry` by `by` and indented tactics.
  1. The claim is too weak for an induction on `T`: it says nothing about the queue against the calendar, so the IH
     cannot tell what happens in tick `T`. Prove the relation instead, then read the claim off it:   R25
       key : ∃ k, Agree T (desN handle k (s0, q0)) (tickN handle T (s0, bucketsOf q0))
  2. Induction on `T`, inside `key`. `T = 0`: no step. Each part of `Agree` is `rfl`, `hq` or `Nat.zero_le`:   R23, R24
  3. `T + 1`: the IH gives a `k`, milestone 4 the steps of tick `T`. Offer the sum. After `k` steps, the steps of
     tick `T` follow, so they are the OUTER iteration; that fixes the order of the sum:                R3, R24, R22
       ⊢ Agree (T + 1) ((desStep handle)^[((tickN handle T (s0, bucketsOf q0)).2 T).length]
           ((desStep handle)^[k] (s0, q0))) (tickN handle (T + 1) (s0, bucketsOf q0))
     This is what milestone 4 gives, by definition of `desN` and `tickN`.                               R12
  4. Take `key` apart and give the two parts that the theorem asks for.                                R3
-/
-- BEGIN SPEC
theorem des_matches_ticks {S Ev : Type} (handle : Ev → S → S × List (ℕ × Ev))
    (hdelay : ∀ e s, ∀ f ∈ (handle e s).2, 1 ≤ f.1)
    (s0 : S) (q0 : List (ℕ × Ev)) (hq : Sorted q0) (T : ℕ) :
    ∃ k, (desN handle k (s0, q0)).1 = (tickN handle T (s0, bucketsOf q0)).1 ∧
      ∀ x ∈ (desN handle k (s0, q0)).2, T ≤ x.1 :=
-- END SPEC
  by
    have key : ∃ k, Agree T (desN handle k (s0, q0)) (tickN handle T (s0, bucketsOf q0)) := by
      induction T with
      | zero => exact ⟨0, rfl, hq, fun x _ => Nat.zero_le x.1, fun t _ => rfl⟩
      | succ T ih =>
        obtain ⟨k, hk⟩ := ih
        have h := tick_agrees handle hdelay T _ _ hk
        refine ⟨((tickN handle T (s0, bucketsOf q0)).2 T).length + k, ?_⟩
        rw [desN, Function.iterate_add_apply]
        exact h
    obtain ⟨k, h1, _, h3, _⟩ := key
    exact ⟨k, h1, h3⟩

end H234

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Bucket `t` of the calendar is the part of the queue with time `t`, in the same order. So read the queue as a
    calendar (`bucketsOf`) and compare the two calendars after each event. Insertion behind equal times (`ins`) and
    appending to a bucket (`post`) are then the same operation: that is milestones 1 to 3, and both sides get
    `due t fs t'` at the end of bucket `t'`. One tick is an induction over the events still to be handled in it.
H2. `Agree`: equal states, sorted queue, no event before `T`, equal buckets from `T` on. For milestone 4, your lemma
    has a list `es` with `bucketsOf q T = es` and equal buckets only for `T < t`, since `procBucket` leaves the
    handled events in bucket `T`. Induct on `es` with state, queue and calendar general (R10). In the step the
    first event of the queue is due at `T`, or the queue would be later than `T` as a whole (R17), and the IH is used
    at `sched …` and `post …` (R14). The theorem: `∃ k, Agree T …` by induction on `T`; the numbers of steps add (R22).
H3. `Agree`: `c.1 = d.1 ∧ Sorted c.2 ∧ (∀ x ∈ c.2, T ≤ x.1) ∧ ∀ t, T ≤ t → bucketsOf c.2 t = d.2 t`.
    The lemma for milestone 4:
      theorem drain … (hq : Sorted q) (hT : ∀ x ∈ q, T ≤ x.1) (hes : bucketsOf q T = es)
        (hB : ∀ t, T < t → bucketsOf q t = B t) :
        Agree (T + 1) (desN handle es.length (s, q)) (procBucket handle T es (s, B))
    by `induction es generalizing s q B with`. In its step, `sched_facts T (handle e s).2 q hq hT` gives the first
    two premises of the IH and `h3`. The small lemma about `due`, by induction on `fs`:
      theorem due_now {Ev : Type} (t : ℕ) (fs : List (ℕ × Ev)) (h : ∀ f ∈ fs, 1 ≤ f.1) : due t fs t = []
    Then `hnow` is `rw [h3, due_now T _ (hdelay e s), List.append_nil, hes]`, and `hlater` is
    `rw [h3, post_apply, hBt]`, where `hBt : bucketsOf q t = B t` is `hB t ht` for the queue `y :: q` after
    `rw [bucketsOf_cons, if_neg (by omega)] at hBt`.
    The theorem, step `T + 1`: `refine ⟨((tickN handle T (s0, bucketsOf q0)).2 T).length + k, ?_⟩`, then
    `rw [desN, Function.iterate_add_apply]`, then `exact tick_agrees handle hdelay T _ _ hk`.
-/
