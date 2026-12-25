/- H129 | Snooping MSI coherence refines an atomic memory | 1-1.5 h | cache coherence, MSI, snooping, refinement, labeled transition system, trace inclusion, forward simulation, inductive invariant, Fin n, induction, cases, by_cases, grind, milestones
GOAL
  `n` caches may each hold a copy of one memory block. A copy is in state `M` (modified: this cache may write),
  `S` (shared: read only) or `I` (invalid: no copy). All caches watch (*snoop*) one bus, so a request reaches every
  cache; there is no directory. While some cache is in `M`, the memory may hold an old value.
  A step has a *label*: `some e` when a processor sees an event `e` (`ld i v`: cache `i` loads the value `v`;
  `st i v`: cache `i` stores `v`), and `none` when only the protocol moves. A *trace* is the list of events of a run.
  The *atomic memory* is one number: a store replaces it, a load returns it. Prove, for every `n`:
  1. `msi_refines`: every trace of the caches is a trace of the atomic memory. No load ever returns an old value.
  2. `msi_realizes`: every trace of the atomic memory is a trace of the caches. The protocol forbids nothing.
  Model: one block of one word; a bus transaction with all its invalidations and write-backs is one atomic step.
  No message is lost or reordered, and no component crashes.
BANNED: bv_decide

GUIDE
  Entries R1–R20: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace H129

-- BEGIN SPEC
/-- The state of one cache's copy: modified, shared, or invalid (no copy). -/
inductive MSI
  | M
  | S
  | I
  deriving DecidableEq

/-- `st i` and `dat i`: the state and the data of cache `i`. `mem`: the memory behind the caches.
The data of a cache in state `I` mean nothing. -/
structure Sys (n : Nat) where
  st : Fin n → MSI
  dat : Fin n → Nat
  mem : Nat

/-- The start: no cache has a copy, and the memory holds 0. -/
def init (n : Nat) : Sys n := { st := fun _ => .I, dat := fun _ => 0, mem := 0 }

/-- Cache `i` gets a copy `d` to read. A cache in `M` drops to `S`. The memory holds `d` afterwards
(if `d` came from a cache in `M`, this is its write-back). -/
def getS {n : Nat} (i : Fin n) (d : Nat) (s : Sys n) : Sys n where
  st k := if k = i ∨ s.st k = .M then .S else s.st k
  dat k := if k = i then d else s.dat k
  mem := d

/-- Cache `i` gets a copy `d` to write. Every other copy is invalidated. Nothing is written to memory. -/
def getM {n : Nat} (i : Fin n) (d : Nat) (s : Sys n) : Sys n where
  st k := if k = i then .M else .I
  dat k := if k = i then d else s.dat k
  mem := s.mem

/-- Cache `i` gives up its copy. A copy in `M` is written back to memory. -/
def evict {n : Nat} (i : Fin n) (s : Sys n) : Sys n where
  st k := if k = i then .I else s.st k
  dat := s.dat
  mem := if s.st i = .M then s.dat i else s.mem

/-- Cache `i` changes its own data to `v`. Neither the memory nor another cache is told. -/
def write {n : Nat} (i : Fin n) (v : Nat) (s : Sys n) : Sys n where
  st := s.st
  dat k := if k = i then v else s.dat k
  mem := s.mem

/-- What the processors see: the one at cache `i` loads the value `v`, or stores the value `v`. -/
inductive Ev (n : Nat)
  | ld (i : Fin n) (v : Nat)
  | st (i : Fin n) (v : Nat)

/-- `MStep s e s'`: one step of the caches, with label `e`, leads from `s` to `s'`.
The data for a request come from the cache `j` in `M` if there is one, otherwise from memory. -/
inductive MStep {n : Nat} (s : Sys n) : Option (Ev n) → Sys n → Prop
  | getS_owner (i j : Fin n) (hi : s.st i = .I) (hj : s.st j = .M) : MStep s none (getS i (s.dat j) s)
  | getS_mem (i : Fin n) (hi : s.st i = .I) (hM : ∀ j, s.st j ≠ .M) : MStep s none (getS i s.mem s)
  | getM_owner (i j : Fin n) (hi : s.st i ≠ .M) (hj : s.st j = .M) : MStep s none (getM i (s.dat j) s)
  | getM_mem (i : Fin n) (hM : ∀ j, s.st j ≠ .M) : MStep s none (getM i s.mem s)
  | evict (i : Fin n) : MStep s none (evict i s)
  | load (i : Fin n) (h : s.st i ≠ .I) : MStep s (some (.ld i (s.dat i))) s
  | store (i : Fin n) (v : Nat) (h : s.st i = .M) : MStep s (some (.st i v)) (write i v s)

/-- `AStep v e v'`: one step of the atomic memory. Its whole state is the current value `v`. -/
inductive AStep {n : Nat} (v : Nat) : Option (Ev n) → Nat → Prop
  | idle : AStep v none v
  | load (i : Fin n) : AStep v (some (.ld i v)) v
  | store (i : Fin n) (w : Nat) : AStep v (some (.st i w)) w

/-- `Trace R s₀ tr s`: some run of `R`-steps leads from `s₀` to `s`, and `tr` lists its events, oldest first.
`e.toList` is `[]` for `none` and `[a]` for `some a`, so a step without an event adds nothing. -/
inductive Trace {σ ε : Type} (R : σ → Option ε → σ → Prop) (s₀ : σ) : List ε → σ → Prop
  | nil : Trace R s₀ [] s₀
  | snoc {tr : List ε} {s s' : σ} {e : Option ε} (h : Trace R s₀ tr s) (hs : R s e s') :
      Trace R s₀ (tr ++ e.toList) s'
-- END SPEC

/- SKELETON · Inv   (milestone 1: the invariant, for you to find)
  `Inv v s` ties the two machines together: "the caches in state `s` stand for an atomic memory that holds `v`".
  It must hold at the start, survive every step, and say enough to know what a load returns. Three clauses:
  1. which states two different caches can be in at the same time. Ask what `getS` and `getM` do to the others,
     and what goes wrong in `store` if another cache still has a copy;
  2. what the data of a cache are, and for which caches this is true. `load` needs it;
  3. what the memory holds, and WHEN this is true. `getS_mem` and `getM_mem` read the memory: look at their guard.
  If you get stuck in milestone 3, the case where you are stuck tells you which clause is too weak or too strong.
-/
-- MILESTONE (optional: change or delete; inv_init, step_sim, silent_step and acquire use Inv)
def Inv {n : Nat} (v : Nat) (s : Sys n) : Prop :=
  (∀ i j, i ≠ j → s.st i = .M → s.st j = .I) ∧
  (∀ i, s.st i ≠ .I → s.dat i = v) ∧
  ((∀ i, s.st i ≠ .M) → s.mem = v)

/- SKELETON · inv_init   (milestone 2: used by both theorems)
  Everything is written out in `init n`: unfold and compute                                             R11
-/
-- MILESTONE (optional: change or delete)
theorem inv_init (n : Nat) : Inv 0 (init n) := by
  simp [Inv, init]

/- SKELETON · step_sim   (milestone 3, the main work: used by milestone 4 and by both theorems)
  A *forward simulation*: the atomic memory can answer every step of the caches, and `Inv` holds again.
  1. Take `hv` apart into its clauses `h1`, `h2`, `h3`                                                  R1
  2. One goal per step                                                                                  R2
     Checkpoint (`evict`): ⊢ ∃ v', AStep v none v' ∧ Inv v' (evict i s)
  3. Label `none`: the value stays `v`, the atomic step is `.idle`. One goal per clause                 R3
     Close them by computation                                                                          R4
     Two of these goals stay open: clause 3 (the memory) for `getM_owner` and for `evict`. Introduce the
     premise of that clause as `hM`; it speaks about the NEW state                                      R5
       getM_owner: the premise is false for the cache `i`. Use it there, then compute                   R6, R4
       evict: evaluate the new state in `hM` and in the goal, then compute                              R7, R4
  4. `load i h`: no state changes. First show that the loaded value is the current one                  R8
     Checkpoint: ⊢ ∃ v', AStep v (some (Ev.ld i v)) v' ∧ Inv v' s
     Then give the value, the step `.load i`, and the old clauses                                       R3
  5. `store i w h`: the new value is `w`, the atomic step is `.store i w`                               R3
       clause 1: no state changed, so it is the old clause up to unfolding                              exact
       clause 2, for a cache `k`: is `k` the writer `i`?                                                R10
         yes: compute (R11). no: `i` is in `M`, so clause 1 says that `k` has no copy                   R9
       clause 3: its premise is false for `i`                                                           R5, R9
-/
-- MILESTONE (optional: change or delete)
theorem step_sim {n : Nat} {v : Nat} {s s' : Sys n} {e : Option (Ev n)} (hv : Inv v s)
    (hs : MStep s e s') : ∃ v', AStep v e v' ∧ Inv v' s' := by
  obtain ⟨h1, h2, h3⟩ := hv
  cases hs with
  | getS_owner i j hi hj => refine ⟨v, .idle, ?_, ?_, ?_⟩ <;> grind [getS]
  | getS_mem i hi hM => refine ⟨v, .idle, ?_, ?_, ?_⟩ <;> grind [getS]
  | getM_owner i j hi hj =>
    refine ⟨v, .idle, ?_, ?_, fun hM => ?_⟩
    · grind [getM]
    · grind [getM]
    · -- WHY: the memory may be old here, but `i` is in `M` now, so the clause has nothing to say.
      have hMi := hM i
      grind [getM]
  | getM_mem i hM => refine ⟨v, .idle, ?_, ?_, ?_⟩ <;> grind [getM]
  | evict i =>
    refine ⟨v, .idle, ?_, ?_, fun hM => ?_⟩
    · grind [evict]
    · grind [evict]
    · simp only [evict] at hM ⊢
      grind
  | load i h =>
    rw [h2 i h]
    exact ⟨v, .load i, h1, h2, h3⟩
  | store i w h =>
    refine ⟨w, .store i w, ?_, ?_, fun hM => ?_⟩
    · exact h1
    · intro k hk
      by_cases hki : k = i
      · simp [write, hki]
      · exact absurd (h1 i k (Ne.symm hki) h) hk
    · exact absurd h (hM i)

/- SKELETON · silent_step   (milestone 4: used by milestone 5)
  A step without an event extends the run, but neither the trace nor the value changes.
  1. Milestone 3 for this step: `ha : AStep v none v'` and `hv' : Inv v' s'`                            R1
  2. The label is `none`, so only `.idle` fits, and `v'` is `v`                                         R12
  3. Add the step to the run, then clean up the list                                                    R13
     Checkpoint: ht : Trace MStep (init n) (tr ++ none.toList) s'
-/
-- MILESTONE (optional: change or delete)
theorem silent_step {n : Nat} {v : Nat} {tr : List (Ev n)} {s s' : Sys n}
    (h : Trace MStep (init n) tr s) (hv : Inv v s) (hs : MStep s none s') :
    Trace MStep (init n) tr s' ∧ Inv v s' := by
  obtain ⟨v', ha, hv'⟩ := step_sim hv hs
  cases ha
  have ht := h.snoc hs
  simp at ht
  exact ⟨ht, hv'⟩

/- SKELETON · acquire   (milestone 5: used by `msi_realizes`)
  Without any event, cache `i` can get into `M`. At most one bus transaction is needed.
  1. Is `i` in `M` already? Then stay in `s`                                                            R10
  2. Otherwise, is any cache in `M`?                                                                    R14
       yes, `j`: the step is `.getM_owner i j _ _`
       no: the step is `.getM_mem i _`. Turn "no cache is in `M`" into its guard                        R14
     In both cases use milestone 4 (R1), and let Lean read the new state off the run                    R15
     Checkpoint (yes): ht : Trace MStep (init n) tr (getM i (s.dat j) s)
-/
-- MILESTONE (optional: change or delete)
theorem acquire {n : Nat} {v : Nat} {tr : List (Ev n)} {s : Sys n} (i : Fin n)
    (h : Trace MStep (init n) tr s) (hv : Inv v s) :
    ∃ s', Trace MStep (init n) tr s' ∧ Inv v s' ∧ s'.st i = .M := by
  by_cases hi : s.st i = .M
  · exact ⟨s, h, hv, hi⟩
  · by_cases hj : ∃ j, s.st j = .M
    · obtain ⟨j, hj⟩ := hj
      obtain ⟨ht, hv'⟩ := silent_step h hv (.getM_owner i j hi hj)
      exact ⟨_, ht, hv', by simp [getM]⟩
    · obtain ⟨ht, hv'⟩ := silent_step h hv (.getM_mem i fun j hM => hj ⟨j, hM⟩)
      exact ⟨_, ht, hv', by simp [getM]⟩

/- SKELETON · msi_refines   (needs milestones 1, 2 and 3)
  1. The goal forgets how `v` and `s` belong together, and an induction needs that. Prove first             R16
       hsim : ∃ v, Trace AStep 0 tr v ∧ Inv v s
     and read the goal off it                                                                           R1
  2. Prove `hsim` by induction on the run `h`                                                           R17
     Checkpoint (`snoc`): ih : ∃ v, Trace AStep 0 tr✝ v ∧ Inv v s✝
                          ⊢ ∃ v, Trace AStep 0 (tr✝ ++ e✝.toList) v ∧ Inv v s'✝
  3. `nil`: the empty run, with the value 0 and milestone 2
  4. `snoc`: take `ih` apart, apply milestone 3 to the last step (R1 twice), and extend the run         R18
-/
-- BEGIN SPEC
theorem msi_refines {n : Nat} (tr : List (Ev n)) (s : Sys n) (h : Trace MStep (init n) tr s) :
    ∃ v, Trace AStep 0 tr v :=
-- END SPEC
  by
    have hsim : ∃ v, Trace AStep 0 tr v ∧ Inv v s := by
      induction h with
      | nil => exact ⟨0, .nil, inv_init n⟩
      | snoc _ hs ih =>
        obtain ⟨v, ht, hv⟩ := ih
        obtain ⟨v', ha, hv'⟩ := step_sim hv hs
        exact ⟨v', .snoc ht ha, hv'⟩
    obtain ⟨v, ht, -⟩ := hsim
    exact ⟨v, ht⟩

/- SKELETON · msi_realizes   (needs all milestones)
  The other direction: now the atomic memory moves, and the caches must be able to follow.
  1. As above, prove more than the goal                                                                 R16
       hsim : ∃ s : Sys n, Trace MStep (init n) tr s ∧ Inv v s
     by induction on the run of the atomic memory                                                       R17
  2. `nil`: the state `init n` and milestone 2
  3. `snoc`: take `ih` apart (R1), then one goal per atomic step                                        R2
  4. `idle`: the caches do nothing. Clean up the list                                                   R13
  5. `load i`: milestone 5 puts `i` into `M`, in a state `s'` (R1). Then `i` can load, but the label shows
     `s'.dat i`. Make the step a hypothesis `hl` and rewrite in it with clause 2 of `Inv`               R20, R8
     Checkpoint: hl : MStep s' (some (Ev.ld i s✝)) s'
     Extend the run by `hl`                                                                             R18
  6. `store i`: milestone 5 again (R1). The stored value has no name you can write (it prints as `s'✝`), so
     first prove, for every value                                                                       R19
       hw : ∀ w, Inv w (write i w s')
     from milestone 3 for the step `.store i w hi`; its label determines the new value                  R1, R12
     Extend the run by that step, and write `_` for the state and for the value                         R18, R15
-/
-- BEGIN SPEC
theorem msi_realizes {n : Nat} (tr : List (Ev n)) (v : Nat) (h : Trace AStep 0 tr v) :
    ∃ s : Sys n, Trace MStep (init n) tr s :=
-- END SPEC
  by
    have hsim : ∃ s : Sys n, Trace MStep (init n) tr s ∧ Inv v s := by
      induction h with
      | nil => exact ⟨init n, .nil, inv_init n⟩
      | snoc _ ha ih =>
        obtain ⟨s, ht, hv⟩ := ih
        cases ha with
        | idle =>
          simp
          exact ⟨s, ht, hv⟩
        | load i =>
          obtain ⟨s', ht', hv', hi⟩ := acquire i ht hv
          have hl := MStep.load (s := s') i (by simp [hi])
          rw [hv'.2.1 i (by simp [hi])] at hl
          exact ⟨s', .snoc ht' hl, hv'⟩
        | store i =>
          obtain ⟨s', ht', hv', hi⟩ := acquire i ht hv
          have hw : ∀ w, Inv w (write i w s') := by
            intro w
            obtain ⟨w', hb, hw'⟩ := step_sim hv' (.store i w hi)
            cases hb
            exact hw'
          exact ⟨_, .snoc ht' (.store i _ hi), hw _⟩
    obtain ⟨s, ht, -⟩ := hsim
    exact ⟨s, ht⟩

end H129

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do not try to follow the memory: it may be old. Ask instead for the ONE value that all useful copies agree
    on. When is the memory one of these copies? And why can `store` change the value although it tells nobody?
    For `msi_realizes`, a cache in `M` can do everything: bring `i` into `M` before each event.
H2. Clause 1: next to a cache in `M`, all others are in `I`. Clause 2: every cache that is not in `I` holds `v`.
    Clause 3: if no cache is in `M`, the memory holds `v`. Milestone 3: `cases hs with` (R2), then per step
    `refine ⟨v, .idle, ?_, ?_, ?_⟩ <;> grind [getS]` (R3, R4), and by hand only what stays open (R5–R7).
    Both theorems: put `∧ Inv v s` into the statement before the induction (R16, R17).
H3. `Inv v s` is `(∀ i j, i ≠ j → s.st i = .M → s.st j = .I) ∧ (∀ i, s.st i ≠ .I → s.dat i = v) ∧
      ((∀ i, s.st i ≠ .M) → s.mem = v)`.
    Clause 3 of `getM_owner`: `have hMi := hM i`, then `grind [getM]`; of `evict`: `simp only [evict] at hM ⊢`,
    then `grind`. `load`: `rw [h2 i h]`. `store`, clause 2, another cache: `absurd (h1 i k (Ne.symm hki) h) hk`.
    `msi_refines`, `snoc`: `obtain ⟨v', ha, hv'⟩ := step_sim hv hs`, then `exact ⟨v', .snoc ht ha, hv'⟩`.
    `msi_realizes`, `load i`: `have hl := MStep.load (s := s') i (by simp [hi])`, then
    `rw [hv'.2.1 i (by simp [hi])] at hl`. `store i`: end with `exact ⟨_, .snoc ht' (.store i _ hi), hw _⟩`.
-/
