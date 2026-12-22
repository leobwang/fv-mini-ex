/- H217 | Transitive priority inheritance: the CPU always serves an urgent thread | 1-1.5 h | operating systems, scheduling, priority inversion, priority inheritance, locks, Relation.TransGen, well-founded induction, Finset.sup, Finset.filter, counterexample, mathlib
GOAL
  Threads share one CPU. Each thread has a base priority, a number; larger means more urgent. A lock is a kernel
  object that at most one thread holds at a time. A thread that asks for a lock held by another thread waits: it
  cannot run until it gets the lock. A thread that waits for nothing is runnable. The holder of a lock may itself
  wait for a second lock, so threads form chains: `t` is blocked by `u` if `t` waits for a lock that `u` holds.
  Priority inversion is the bug that the CPU runs a thread while a more urgent one waits, and the running thread
  does nothing to help it. The cure is transitive priority inheritance: thread `r` counts with its effective
  priority `eff s r`, the highest base priority among `r` itself and all threads that wait for `r`, directly or
  through other threads. `r` serves these threads: they cannot go on before `r` does. The scheduler picks a
  runnable thread whose priority is highest. Prove, for any finite number of threads and any locks:
    1. there is a thread to pick;
    2. for every thread `h`, blocked or not, a picked thread has an effective priority of at least `base h`, and
       it serves some thread that is at least as urgent as `h`;
    3. inheriting only from threads that are blocked directly (`direct`) is not enough: in some state with four
       threads and two locks, the picked thread serves only threads that are less urgent than some `h`.
  Model: one state of the system, seen from outside, with no steps. `T` is the type of threads, `L` the type of
  locks. A thread waits for at most one lock. Two hypotheses: a lock that is waited for is held by another thread
  (`WellFormed`), and no thread is blocked by itself through a chain, that is, no deadlock (`Acyclic`). Left out:
  how a state is reached, how the kernel computes `eff`, several CPUs, and how long a thread waits.

GUIDE
  Entries R1–R19: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each hole below has a SKELETON: the order in which those entries are used.
  A `sorry` directly after `:=` is replaced by `by` and a tactic block. The `sorry` in `nested` is replaced by a
  state: three functions.
-/
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Relation
import Mathlib.Order.WellFounded

namespace H217

-- BEGIN SPEC
/-- One state: the base priority of each thread, the lock it waits for (`none`: it is runnable), and the thread that
holds each lock (`none`: the lock is free). -/
structure St (T L : Type) where
  base : T → ℕ
  waitsOn : T → Option L
  holder : L → Option T

/-- `t` waits for a lock that `u` holds. -/
def BlockedBy {T L : Type} (s : St T L) (t u : T) : Prop :=
  ∃ l, s.waitsOn t = some l ∧ s.holder l = some u

/-- A lock that a thread waits for is held by another thread. -/
def WellFormed {T L : Type} (s : St T L) : Prop :=
  ∀ t l, s.waitsOn t = some l → ∃ u, s.holder l = some u ∧ u ≠ t

/-- No thread is blocked by itself, directly or through a chain. -/
def Acyclic {T L : Type} (s : St T L) : Prop :=
  ∀ t, ¬ Relation.TransGen (BlockedBy s) t t

/-- `r` serves `w`: `w` is `r` itself, or a chain of one or more `BlockedBy` links leads from `w` to `r`. -/
def Serves {T L : Type} (s : St T L) (r w : T) : Prop :=
  w = r ∨ Relation.TransGen (BlockedBy s) w r

open Classical in
/-- The highest base priority among the threads with property `p` (0 if there are none). -/
noncomputable def highest {T L : Type} [Fintype T] (s : St T L) (p : T → Prop) : ℕ :=
  (Finset.univ.filter p).sup s.base

/-- Transitive inheritance: the effective priority of `r`. -/
noncomputable def eff {T L : Type} [Fintype T] (s : St T L) (r : T) : ℕ :=
  highest s fun w => Serves s r w

/-- One-level inheritance: `r` inherits only from the threads that wait for a lock `r` holds. -/
noncomputable def direct {T L : Type} [Fintype T] (s : St T L) (r : T) : ℕ :=
  highest s fun w => w = r ∨ BlockedBy s w r

/-- With the priorities `prio`, the scheduler may pick `r`: it is runnable, and no runnable thread is above it. -/
def Picked {T L : Type} (s : St T L) (prio : T → ℕ) (r : T) : Prop :=
  s.waitsOn r = none ∧ ∀ t, s.waitsOn t = none → prio t ≤ prio r
-- END SPEC

/- SKELETON · chain_end   (milestone 1: used by both theorems about `eff`)
  Follow the chain from `h` to its end. Why does it end? The threads are finitely many, and none comes twice.
  1. Choose a relation `below` on threads for which you can do induction: the claim for `t` may use the claim for
     every thread below `t`. From `t` you want to go on to the thread that blocks it. Which way round?
     Give Lean the two facts that your relation has no cycles and is transitive:             R1
  2. On a finite type, that makes it well-founded. Do the induction:                         R2, R3
     Checkpoint: `ih : ∀ (y : T), … → ∃ r, s.waitsOn r = none ∧ Serves s r y`
     and the goal `∃ r, s.waitsOn r = none ∧ Serves s r t`
  3. Does `t` wait for a lock?                                                               R4
     If not, `t` is the end of its own chain:                                                R5
     If so, WellFormed gives the holder `u`, and `ih` gives the end `r` of the chain of `u`:   R6, R7
     (`u ≠ t` is not needed.)
  4. The same `r` is right for `t`. Is `u` the end itself, or are there more links?          R8, R7
-/
-- MILESTONE (optional: change or delete)
theorem chain_end {T L : Type} [Finite T] {s : St T L} (hwf : WellFormed s) (hac : Acyclic s) (h : T) :
    ∃ r, s.waitsOn r = none ∧ Serves s r h := by
  -- WHY flipped: `ih` must hold for the thread that `t` waits for, the later one in the chain.
  have : Std.Irrefl (fun u t => Relation.TransGen (BlockedBy s) t u) := ⟨hac⟩
  have : IsTrans T (fun u t => Relation.TransGen (BlockedBy s) t u) := ⟨fun _ _ _ h₁ h₂ => .trans h₂ h₁⟩
  have hw := Finite.wellFounded_of_trans_of_irrefl fun u t => Relation.TransGen (BlockedBy s) t u
  induction h using hw.induction with
  | _ t ih =>
    cases ht : s.waitsOn t with
    | none => exact ⟨t, ht, .inl rfl⟩
    | some l =>
      obtain ⟨u, hu, _⟩ := hwf t l ht
      have hb : BlockedBy s t u := ⟨l, ht, hu⟩
      obtain ⟨r, hr, hs⟩ := ih u (.single hb)
      refine ⟨r, hr, .inr ?_⟩
      rcases hs with rfl | hs
      · exact .single hb
      · exact .head hb hs

/- SKELETON · highest_le_iff   (milestone 2: used by `picked_serves_urgent` and `nested_inversion`)
  1. Unfold `highest`; the largest value is at most `n` if every value is:                   R9, R10
     Checkpoint: `⊢ (∀ b ∈ Finset.filter p Finset.univ, s.base b ≤ n) ↔ ∀ (w : T), p w → s.base w ≤ n`
  2. Say what it means to be in that set:                                                    R11
-/
-- MILESTONE (optional: change or delete)
theorem highest_le_iff {T L : Type} [Fintype T] {s : St T L} {p : T → Prop} {n : ℕ} :
    highest s p ≤ n ↔ ∀ w, p w → s.base w ≤ n := by
  unfold highest
  rw [Finset.sup_le_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/- SKELETON · highest_attained   (milestone 3: used by `picked_serves_urgent`)
  1. Let Lean decide `p`, then show that the set of threads with `p` is not empty:           R9, R11
  2. On a nonempty set, the largest value is the value of some element:                      R12
     Checkpoint: `hw : w ∈ Finset.filter p Finset.univ`,
     `he : (Finset.filter p Finset.univ).sup s.base = s.base w`
  3. `highest s p` is that `sup` by definition, so `he` fits as it is:                       R11, R5
-/
-- MILESTONE (optional: change or delete)
theorem highest_attained {T L : Type} [Fintype T] (s : St T L) {p : T → Prop} {r : T} (h : p r) :
    ∃ w, p w ∧ highest s p = s.base w := by
  classical
  have hne : (Finset.univ.filter p).Nonempty := ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ r, h⟩⟩
  obtain ⟨w, hw, he⟩ := Finset.exists_mem_eq_sup _ hne s.base
  exact ⟨w, (Finset.mem_filter.1 hw).2, he⟩

/- SKELETON · picked_exists
  1. Take any thread, and go to the end of its chain:                                        R13, chain_end, R6
  2. So the set of runnable threads is not empty:                                            have, R11
  3. One of them has the largest effective priority:                                         R14
     Checkpoint: `hmax : ∀ x' ∈ {t | s.waitsOn t = none}, eff s x' ≤ eff s r`
  4. That is `Picked`, once membership in the set is spelled out:                            R11, R5
-/
-- BEGIN SPEC
theorem picked_exists {T L : Type} [Fintype T] [Nonempty T] (s : St T L) (hwf : WellFormed s)
    (hac : Acyclic s) : ∃ r, Picked s (eff s) r :=
-- END SPEC
  by
  obtain ⟨t⟩ := ‹Nonempty T›
  obtain ⟨e, he, _⟩ := chain_end hwf hac t
  have hne : (Finset.univ.filter fun t => s.waitsOn t = none).Nonempty :=
    ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ e, he⟩⟩
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image _ (eff s) hne
  exact ⟨r, (Finset.mem_filter.1 hr).2, fun t ht => hmax t (Finset.mem_filter.2 ⟨Finset.mem_univ t, ht⟩)⟩

/- SKELETON · picked_serves_urgent
  `r` need not be at the end of the chain of `h`. Which thread is, and how does the scheduler compare it with `r`?
  1. Prove the first half as a fact `hle`, because the second half needs it too:             have, chain_end, R6
     `base h ≤ eff s e`: use highest_le_iff from left to right, with `eff s e` for `n`:      R10, R15
     then join it with what `hr` says about `e`:                                             R15
  2. `eff s r` is the base priority of some thread that `r` serves:                          highest_attained, R6
  3. Put the parts together, and rewrite the last goal until it is `hle`:                    R5, R16
-/
-- BEGIN SPEC
theorem picked_serves_urgent {T L : Type} [Fintype T] (s : St T L) (hwf : WellFormed s)
    (hac : Acyclic s) (r : T) (hr : Picked s (eff s) r) (h : T) :
    s.base h ≤ eff s r ∧ ∃ w, Serves s r w ∧ s.base h ≤ s.base w :=
-- END SPEC
  by
  obtain ⟨e, he, hs⟩ := chain_end hwf hac h
  have hle : s.base h ≤ eff s r := (highest_le_iff.1 le_rfl h hs).trans (hr.2 e he)
  obtain ⟨w, hw, heq⟩ := highest_attained s (p := Serves s r) (.inl rfl)
  refine ⟨hle, w, hw, ?_⟩
  rw [← heq]
  exact hle

/- SKELETON · chain_lt   (milestone 4: used by `nested_inversion` for `Acyclic`)
  If every link goes down in `f`, so does every chain.
  1. Induction on the chain, which grows at its end:                                         R17
     Checkpoint: two goals, `f b✝ < f t` with `h : b t b✝`,
     and `f c✝ < f t` with `h : b b✝ c✝` and `ih : f b✝ < f t`
  2. The second goal joins two inequalities:                                                 R15
-/
-- MILESTONE (optional: change or delete)
theorem chain_lt {T : Type} {b : T → T → Prop} {f : T → ℕ} (hb : ∀ t u, b t u → f u < f t) {t u : T}
    (h : Relation.TransGen b t u) : f u < f t := by
  induction h with
  | single h => exact hb _ _ h
  | tail _ h ih => exact (hb _ _ h).trans ih

/- SKELETON · nested   (milestone 5: the state for `nested_inversion`; you choose it)
  Some thread `h` must wait, and the wrong thread `r` must be picked. The state must
    (a) let `r` hold no lock that anybody waits for, so that it serves only itself,
    (b) make `r` less urgent than `h`,
    (c) make `r` at least as urgent as every other runnable thread, even after that thread has inherited from the
        threads it blocks directly. So the thread at the end of the chain of `h` must not block `h` directly.
  Draw the threads with their priorities and the links first. If you can, let every link lead to a thread with a
  smaller priority: then chain_lt gives `Acyclic`.
  Write the functions by cases, with a last case `_`:   `waitsOn | 1 => … | _ => none`
-/
-- MILESTONE (optional: change or delete)
def nested : St (Fin 4) (Fin 2) :=
  { base := fun t => t.val
    waitsOn := fun | 1 => some 0 | 3 => some 1 | _ => none
    holder := fun | 0 => some 0 | 1 => some 1 }

/- SKELETON · nested_inversion
  1. List the links of your state once, as a fact:                                           have
       hb : ∀ t u, BlockedBy nested t u → (t = … ∧ u = …) ∨ (t = … ∧ u = …)                  R6, R18
  2. Give the state, `r` and `h`; five goals are left:                                       refine
       WellFormed, and Picked with `base`: finitely many cases, once the name is unfolded:   R9, R18
       Acyclic: a chain from `t` to `t` would go down in `base`:                             chain_lt, R7, R15
       Picked with `direct`:                                                                 step 3
       what `r` serves is less urgent than `h`:                                              step 4
  3. `direct nested t ≤ direct nested r` for a runnable `t`. Put `nested.base r` in between:   R15
       right half: `r` inherits from itself:                                                 highest_le_iff, R10, R5
       left half: every thread that counts for `t` is at most `nested.base r`:               highest_le_iff, R10
       (`rw` does not see that `direct` is a `highest`; `refine` does)
       Checkpoint, after `rintro w (rfl | h)`: two goals `nested.base w ≤ nested.base …`; the second has
       `h : BlockedBy nested w t`. The first is a finite check; for the second, use `hb`:    R7, R18, R19
  4. If `r` serves `w`, then `w` is `r`, or the last link of a chain ends in `r`.
     Does `hb` have such a link?                                                             R7, R17, R19
-/
-- BEGIN SPEC
theorem nested_inversion :
    ∃ s : St (Fin 4) (Fin 2), WellFormed s ∧ Acyclic s ∧
      ∃ r h, Picked s s.base r ∧ Picked s (direct s) r ∧ ∀ w, Serves s r w → s.base w < s.base h :=
-- END SPEC
  by
  have hb : ∀ t u, BlockedBy nested t u → (t = 1 ∧ u = 0) ∨ (t = 3 ∧ u = 1) := by
    rintro t u ⟨l, h₁, h₂⟩
    revert t u l
    decide
  refine ⟨nested, ?_, ?_, 2, 3, ?_, ?_, ?_⟩
  · unfold WellFormed
    decide
  · intro t h
    have hlt : nested.base t < nested.base t := by
      refine chain_lt (fun t u h => ?_) h
      rcases hb t u h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    exact Nat.lt_irrefl _ hlt
  · unfold Picked
    decide
  · refine ⟨rfl, fun t ht => ?_⟩
    have h2 : nested.base 2 ≤ direct nested 2 := highest_le_iff.1 le_rfl 2 (.inl rfl)
    refine le_trans ?_ h2
    refine highest_le_iff.2 ?_
    rintro w (rfl | h)
    · revert w
      decide
    · rcases hb w t h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · decide
      · cases ht
  · rintro w (rfl | h)
    · decide
    · -- WHY no case is left: `hb` has no link that ends in thread 2.
      cases h with
      | single h => exact absurd (hb _ _ h) (by simp)
      | tail _ h => exact absurd (hb _ _ h) (by simp)

end H217

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Compare `r` not with `h` but with the thread `e` at the end of the chain of `h`. `e` is runnable, so the scheduler
    compared it with `r`; and `e` serves `h`, so `h` counts in `eff s e`. For the counterexample, make a chain of two
    links that starts at `h`, and give the picked thread a priority below that of `h` and above those of the other two.
H2. `chain_end`: `below u t` is "a chain leads from `t` to `u`", `fun u t => Relation.TransGen (BlockedBy s) t u`
    (R1–R3); then `cases ht : s.waitsOn t` (R4) and `ih u (.single hb)`.
    `picked_serves_urgent`: `base h ≤ eff s e ≤ eff s r`, from highest_le_iff and `hr.2 e he` (R15). Then highest_attained
    with `p := Serves s r`.
    `nested`: the priority of thread `t` is `t` itself. Thread 3 waits for thread 1, thread 1 for thread 0, and thread
    2 has nothing to do with them. One-level inheritance lifts thread 0 only to 1, so thread 2 is picked.
H3. `chain_end`, after `obtain ⟨r, hr, hs⟩ := ih u (.single hb)` with `hb : BlockedBy s t u`:
    `refine ⟨r, hr, .inr ?_⟩`, then `rcases hs with rfl | hs`, closed by `.single hb` and `.head hb hs`.
    `picked_serves_urgent`: `have hle : s.base h ≤ eff s r := (highest_le_iff.1 le_rfl h hs).trans (hr.2 e he)`, then
    `obtain ⟨w, hw, heq⟩ := highest_attained s (p := Serves s r) (.inl rfl)`.
    `nested`: `base t := t.val`, `waitsOn | 1 => some 0 | 3 => some 1 | _ => none`, `holder | 0 => some 0 | 1 => some 1`.
    The links: `rintro t u ⟨l, h₁, h₂⟩`, `revert t u l`, `decide`.
-/
