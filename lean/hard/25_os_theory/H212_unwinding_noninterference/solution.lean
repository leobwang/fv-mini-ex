/- H212 | The unwinding theorem for noninterference | 45-60 min | operating systems, noninterference, unwinding, security domain, purge, Equivalence, structure, List.filter, list induction, generalizing, existential witness, page table, Function.update, milestones, mathlib
GOAL
  1. `unwinding`: conditions on single steps (`Unwinding`) are enough for noninterference (`NI`): no security
     domain, for example a process, can observe whether the actions that it must not notice ran.
  2. `unwinding_complete`: if `NI` holds from every start state, some relation meets these conditions.
  3. `tables_NI`: `NI` holds for two processes whose page tables lead to disjoint parts of the memory.

GUIDE
  Entries R1–R23: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each hole below has a SKELETON: the order in which those entries are used.
  To start on a theorem that ends in `:=`, replace its `sorry` by `by` and an indented tactic block.
-/
import Mathlib.Data.Int.Notation
import Mathlib.Data.Nat.Notation
import Mathlib.Logic.Function.Basic

namespace H212

/- Names in the definitions below
  `step s a`   the state after action `a` in state `s`
  `dom a`      the domain that performs `a`
  `obs u s`    all that domain `u` can observe in state `s`
  `ifr d u`    the policy, "`d` may interfere with `u`": `u` is allowed to notice what `d` does
-/
-- BEGIN SPEC
/-- The state after the actions `as`, first action first. -/
def run {S A : Type} (step : S → A → S) (s : S) (as : List A) : S := as.foldl step s

/-- The actions that remain when every action whose domain may not interfere with `u` is removed. -/
def purge {A D : Type} (dom : A → D) (ifr : D → D → Prop) [DecidableRel ifr] (u : D) (as : List A) :
    List A :=
  as.filter fun a => ifr (dom a) u

/-- Noninterference from `s₀`: no domain can observe whether the actions that are forbidden to it ran. -/
def NI {S A D O : Type} (step : S → A → S) (dom : A → D) (obs : D → S → O) (ifr : D → D → Prop)
    [DecidableRel ifr] (s₀ : S) : Prop :=
  ∀ (as : List A) (u : D), obs u (run step s₀ as) = obs u (run step s₀ (purge dom ifr u as))

/-- The unwinding conditions on `eqv`. Read `eqv u s t` as "domain `u` cannot tell `s` from `t`". -/
structure Unwinding {S A D O : Type} (step : S → A → S) (dom : A → D) (obs : D → S → O)
    (ifr : D → D → Prop) (eqv : D → S → S → Prop) : Prop where
  /-- For each domain, `eqv u` is reflexive, symmetric and transitive. -/
  equiv : ∀ u, Equivalence (eqv u)
  /-- Output consistency: equivalent states give the same observation. -/
  output : ∀ u s t, eqv u s t → obs u s = obs u t
  /-- Step consistency: the same action keeps equivalent states equivalent. -/
  step_cong : ∀ u a s t, eqv u s t → eqv u (step s a) (step t a)
  /-- Local respect: an action that may not interfere with `u` makes no difference to `u`. -/
  respect : ∀ u a s, ¬ ifr (dom a) u → eqv u s (step s a)
-- END SPEC

/- SKELETON · purge_cons_pos, purge_cons_neg   (milestones 1 and 2)
  What `purge` does with the first action: it stays if `dom a` may interfere with `u`, and goes if not.
  1. Each is the definition of `purge` together with the fact `ha`:                 R1
-/
-- MILESTONE (optional: change or delete)
theorem purge_cons_pos {A D : Type} (dom : A → D) (ifr : D → D → Prop) [DecidableRel ifr] (u : D)
    (a : A) (as : List A) (ha : ifr (dom a) u) :
    purge dom ifr u (a :: as) = a :: purge dom ifr u as := by
  simp [purge, ha]

-- MILESTONE (optional: change or delete)
theorem purge_cons_neg {A D : Type} (dom : A → D) (ifr : D → D → Prop) [DecidableRel ifr] (u : D)
    (a : A) (as : List A) (ha : ¬ ifr (dom a) u) :
    purge dom ifr u (a :: as) = purge dom ifr u as := by
  simp [purge, ha]

/- SKELETON · run_respects   (milestone 3: used by `unwinding`)
  Run all actions from `s` and only the allowed ones from `t`. If `u` cannot tell `s` from `t`, it cannot tell
  the two results apart.
  1. Induction on `as`. First decide which variables must be allowed to vary:       R2
  2. No actions: the goal is a hypothesis, by computation.
  3. `a :: as`: may the domain of `a` interfere with `u`?                           R3
     Yes: both runs do `a`. Use milestone 1, then compute one step of each run:     R4 → R5
       Checkpoint: eqv u (run step (step s a) as) (run step (step t a) (purge dom ifr u as))
     No: only the first run does `a`. Use milestone 2, then compute:                R4 → R5
       Checkpoint: eqv u (run step (step s a) as) (run step t (purge dom ifr u as))
  4. In both cases `ih` reduces the goal to the states where the runs now start:    R7
       Yes: ⊢ eqv u (step s a) (step t a)      one field of `h` says this:          R10
       No:  ⊢ eqv u (step s a) t               another field relates `s` and `step s a`; with `hst` this is
                                               two sides of a triangle:             R10, R8, R12 (see W2)
-/
-- MILESTONE (optional: change or delete)
theorem run_respects {S A D O : Type} (step : S → A → S) (dom : A → D) (obs : D → S → O)
    (ifr : D → D → Prop) [DecidableRel ifr] (eqv : D → S → S → Prop)
    (h : Unwinding step dom obs ifr eqv) (u : D) (as : List A) (s t : S) (hst : eqv u s t) :
    eqv u (run step s as) (run step t (purge dom ifr u as)) := by
  -- WHY: after one action the two runs are in new states, so `ih` must hold for all `s` and `t`.
  induction as generalizing s t with
  | nil => exact hst
  | cons a as ih =>
    by_cases ha : ifr (dom a) u
    · rw [purge_cons_pos dom ifr u a as ha]
      change eqv u (run step (step s a) as) (run step (step t a) (purge dom ifr u as))
      refine ih _ _ ?_
      exact h.step_cong u a s t hst
    · rw [purge_cons_neg dom ifr u a as ha]
      change eqv u (run step (step s a) as) (run step t (purge dom ifr u as))
      refine ih _ _ ?_
      have h1 := h.respect u a s ha
      exact (h.equiv u).trans ((h.equiv u).symm h1) hst

/- SKELETON · unwinding
  Prove milestone 3 first.
  1. Introduce the actions and the observer. The goal is then an equation between two observations:   R6
  2. One field of `h` turns "same observation" into "equivalent states":            R10, R7
       Checkpoint: eqv u (run step s₀ as) (run step s₀ (purge dom ifr u as))
  3. That is milestone 3 with both runs started in the same state:                  R12
-/
-- BEGIN SPEC
theorem unwinding {S A D O : Type} (step : S → A → S) (dom : A → D) (obs : D → S → O)
    (ifr : D → D → Prop) [DecidableRel ifr] (eqv : D → S → S → Prop)
    (h : Unwinding step dom obs ifr eqv) (s₀ : S) : NI step dom obs ifr s₀ :=
-- END SPEC
  by
    intro as u
    refine h.output u _ _ ?_
    exact run_respects step dom obs ifr eqv h u as s₀ s₀ ((h.equiv u).refl s₀)

/- SKELETON · unwinding_complete
  1. Choose the relation. This is the whole difficulty, so try it on paper first. "`u` observes the same in
     `s` and in `t`" gives an equivalence and output consistency, but a step need not keep it: `s` and `t`
     may differ in something that `u` sees only later. Make the relation strong enough that step
     consistency holds for ANY machine:                                             R11 (see W3)
  2. One goal per field of `Unwinding`:                                             R9
  3. `equiv`: three facts, each inherited from `=`:                                 R13, R12
  4. `output` and `step_cong`: introduce everything, then use the hypothesis about `s` and `t` at a value
     that you choose:                                                               R8
  5. `respect`: only here is `h` used. Use it twice, both times from the state `s`: for a list that starts
     with `a`, and for the same list without `a`. Milestone 2 shows that the two purged lists are equal:
                                                                                    R8, R4 (at), R12
-/
-- BEGIN SPEC
theorem unwinding_complete {S A D O : Type} (step : S → A → S) (dom : A → D) (obs : D → S → O)
    (ifr : D → D → Prop) [DecidableRel ifr]
    (h : ∀ s₀, NI step dom obs ifr s₀) : ∃ eqv, Unwinding step dom obs ifr eqv :=
-- END SPEC
  by
    -- WHY: "the same observation now" is not kept by a step. "After every continuation" is.
    refine ⟨fun u s t => ∀ as, obs u (run step s as) = obs u (run step t as), ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u
      exact ⟨fun s as => rfl, fun e as => (e as).symm, fun e f as => (e as).trans (f as)⟩
    · intro u s t e
      exact e []
    · intro u a s t e as
      exact e (a :: as)
    · intro u a s ha as
      have h1 := h s (a :: as) u
      rw [purge_cons_neg dom ifr u a as ha] at h1
      have h2 := h s as u
      exact h2.trans h1.symm

/- The machine for `tables_NI`: two processes A and B share one physical memory.
  A frame is a numbered block of memory. `phys p` is the content of frame `p`.
  A page table `pt : Fin 4 → ℕ` sends each page number of a process to a frame.
  The policy is `Eq`: each process may notice only what it does itself.
-/
-- BEGIN SPEC
/-- An instruction: write the value `x` to page `v`, or copy the content of page `src` to page `dst`. -/
inductive Instr
  | store (v : Fin 4) (x : ℤ)
  | copy (dst src : Fin 4)

/-- The memory after one instruction. Every page number goes through the page table `pt`. -/
def exec (pt : Fin 4 → ℕ) (phys : ℕ → ℤ) : Instr → ℕ → ℤ
  | .store v x => Function.update phys (pt v) x
  | .copy dst src => Function.update phys (pt dst) (phys (pt src))

/-- What the process with page table `pt` reads in each of its pages. -/
def view (pt : Fin 4 → ℕ) (phys : ℕ → ℤ) : Fin 4 → ℤ := fun v => phys (pt v)

/-- The two domains: one process each. -/
inductive Dom | A | B
  deriving DecidableEq

/-- One step of the shared machine: the action `(d, i)` is instruction `i`, run by `d` through its table. -/
def tstep (pt : Dom → Fin 4 → ℕ) (phys : ℕ → ℤ) (a : Dom × Instr) : ℕ → ℤ := exec (pt a.1) phys a.2
-- END SPEC

/- SKELETON · tables_ne   (milestone 4: used by `tables_unwinding`)
  `h` compares A's table with B's. Bring it into a form for any two different domains.
  1. One goal per pair of domains:                                                  R14
       two equal domains: `hde` is impossible:                                      R18
       A, B: this is `h`.   B, A: this is `h` read from right to left:              R12
-/
-- MILESTONE (optional: change or delete)
theorem tables_ne (pt : Dom → Fin 4 → ℕ) (h : ∀ v w, pt .A v ≠ pt .B w) (d e : Dom) (hde : d ≠ e)
    (v w : Fin 4) : pt d v ≠ pt e w := by
  cases d <;> cases e
  · exact absurd rfl hde
  · exact h v w
  · exact (h w v).symm
  · exact absurd rfl hde

/- SKELETON · tables_unwinding   (milestone 5: used by `tables_NI`)
  The relation: `d` finds the same content in each of its own pages.
  1. One goal per field:                                                            R9
  2. `equiv`: as in `unwinding_complete`:                                           R13, R12
  3. `output`: two views are equal if they agree at each page:                      R19
  4. `step_cong`: take the action apart into its domain `c` and its instruction `i`, and split on `i`:
                                                                                    R16, R15
     Unfold, and turn each read of an update into an `if`:                          R20, R22
       Checkpoint (copy):
         (if pt d v = pt c dst then s (pt c src) else s (pt d v)) =
           if pt d v = pt c dst then t (pt c src) else t (pt d v)
     Decide the `if`s. If page `v` was not written, the old contents agree:         R23
     If a `store` wrote it, both sides are the stored value.
     If a `copy` wrote it, the goal is about the SOURCE page, which belongs to `c`:
       Checkpoint: hv : pt d v = pt c dst ⊢ s (pt c src) = t (pt c src)
     Is `d` the domain `c`? If so, use the hypothesis about `s` and `t`. If not, `hv` cannot be true, by
     milestone 4:                                                                   R3, R17, R18
  5. `respect`: here `c` is not `d`. By milestone 4 the read at `pt d v` misses every write of `c`:
                                                                                    R16, R8, R15, R20, R21
-/
-- MILESTONE (optional: change or delete)
theorem tables_unwinding (pt : Dom → Fin 4 → ℕ) (h : ∀ v w, pt .A v ≠ pt .B w) :
    Unwinding (tstep pt) Prod.fst (fun d => view (pt d)) Eq
      (fun d s t => ∀ v, s (pt d v) = t (pt d v)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d
    exact ⟨fun s v => rfl, fun e v => (e v).symm, fun e f v => (e v).trans (f v)⟩
  · intro d s t e
    funext v
    exact e v
  · intro d ⟨c, i⟩ s t e v
    cases i with
    | store w x =>
      simp only [tstep, exec, Function.update_apply]
      split
      · rfl
      · exact e v
    | copy dst src =>
      simp only [tstep, exec, Function.update_apply]
      split
      next hv =>
        by_cases hc : d = c
        · subst hc
          exact e src
        · exact absurd hv (tables_ne pt h d c hc v dst)
      · exact e v
  · intro d ⟨c, i⟩ s hc v
    have hv := fun w => tables_ne pt h d c (Ne.symm hc) v w
    cases i with
    | store w x =>
      simp only [tstep, exec]
      rw [Function.update_of_ne (hv w)]
    | copy dst src =>
      simp only [tstep, exec]
      rw [Function.update_of_ne (hv dst)]

/- SKELETON · tables_NI
  1. Apply `unwinding`. Lean finds the machine from the goal and the relation from milestone 5, so write
     `_` for them.                                                                  R7
-/
-- BEGIN SPEC
theorem tables_NI (pt : Dom → Fin 4 → ℕ) (h : ∀ v w, pt .A v ≠ pt .B w) (phys : ℕ → ℤ) :
    NI (tstep pt) Prod.fst (fun d => view (pt d)) Eq phys :=
-- END SPEC
  by
    exact unwinding _ _ _ _ _ (tables_unwinding pt h) phys

end H212

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `unwinding`: compare two runs, one with all actions and one with the allowed actions only, and walk along
    the list. What stays true about the two current states? `unwinding_complete`: two states are the same for
    `u` if no experiment can ever tell them apart. What is an experiment here?
H2. `run_respects`: the induction must generalize `s` and `t` (R2), because after one action both have changed.
    For a forbidden action, go from `step s a` back to `s`, and from there to `t` (R12).
    `unwinding_complete`: an experiment is a list of actions followed by an observation, so quantify over all
    lists. Output consistency uses the empty list, and step consistency uses `a :: as` (R8).
    `tables_unwinding`: in step consistency, a `copy` by `d` itself reads a page of `d` (R17). A `copy` by the
    other process cannot have written a page of `d` (R18).
H3. `run_respects`: `induction as generalizing s t with`. Allowed action: `refine ih _ _ ?_`, then `step_cong`.
    Forbidden action: `have h1 := h.respect u a s ha`, then `symm` and `trans` of `h.equiv u`.
    `unwinding_complete`: the witness is `fun u s t => ∀ as, obs u (run step s as) = obs u (run step t as)`.
    For `respect`, start with `have h1 := h s (a :: as) u` and `have h2 := h s as u`.
    `tables_unwinding`, `respect`: `have hv := fun w => tables_ne pt h d c (Ne.symm hc) v w`.
-/
