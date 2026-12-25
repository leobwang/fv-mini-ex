/- E138 | A lock server: an inductive invariant over reachable states | 3 min | distributed, protocol, state machine, structure, inductive relation, Relation.ReflTransGen, reachability, inductive invariant, obtain, induction, cases, Function.update_apply, grind, mathlib
GOAL
  A server hands one lock to three clients, `Fin 3 = {0, 1, 2}`. State `s : St`: `s.holder` is the
  server's record of who has the lock (`some i`, or `none` when it is free), and `s.inCS i = true` when
  client `i` is in its critical section. One atomic step `Next s s'` either grants the free lock to `i`,
  who enters, or takes it back from its holder `i`, who leaves. `Reachable s`: finitely many steps
  (`Relation.ReflTransGen Next`) lead to `s` from a state satisfying `Init` (lock free, nobody inside).
  Prove that the given invariant `Inv` (client `i` is inside exactly when the server records `i`)
  holds in every reachable state, and conclude mutual exclusion: two clients that are both inside are equal.
  This is two exercises in one. The first theorem is the long one, and a good place to stop: `./check` then
  lists only `lock_server_mutual_exclusion` as open. The second one is short and needs no induction.

GUIDE
  Entries R1–R10: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E138

-- BEGIN SPEC
-- `holder`: the client the server gave the lock to. `inCS i`: client `i` is in its critical section.
structure St where
  holder : Option (Fin 3)
  inCS : Fin 3 → Bool

-- Initially the lock is free and nobody is in the critical section.
def Init (s : St) : Prop := s.holder = none ∧ ∀ i, s.inCS i = false

-- `Next s s'`: one atomic action leads from `s` to `s'`. `h` is the action's guard.
inductive Next (s : St) : St → Prop
  | grant (i : Fin 3) (h : s.holder = none) :
      Next s { holder := some i, inCS := Function.update s.inCS i true }
  | release (i : Fin 3) (h : s.holder = some i) :
      Next s { holder := none, inCS := Function.update s.inCS i false }

-- Some run of zero or more steps leads from an initial state to `s`.
def Reachable (s : St) : Prop := ∃ s₀, Init s₀ ∧ Relation.ReflTransGen Next s₀ s

-- The inductive invariant: the server's record and the clients agree.
def Inv (s : St) : Prop := ∀ i, s.inCS i = true ↔ s.holder = some i
-- END SPEC

/- SKELETON · lock_server_inv
  1. Take `hs` apart: the initial state `s₀`, `h₀ : Init s₀`, and the run `hr`                R1
  2. Induct on the run                                                                       R2
     Checkpoint: two goals. `refl`: `Inv s₀`. `tail`: from `hstep : Next b✝ c✝` and
     `ih : Inv b✝`, prove `Inv c✝`.
  3. `refl`: split `h₀` into `hn` (no holder) and `hc` (nobody inside), fix a client `i`,
     and simplify with both                                                                  R1, R3, simp [hn, hc]
  4. `tail`: one goal per action                                                             R4
  5. In each of the two: fix a client `i`, take the old invariant at `i`, evaluate the new
     state at `i`, and finish by cases on whether `i` is the client that moved               R3, R5 → R6 → R7
     Checkpoint (`grant k h`, after R6):
     `(if i = k then true else b✝.inCS i) = true ↔ some k = some i`
     Checkpoint (`release k h`, after R6):
     `(if i = k then false else b✝.inCS i) = true ↔ none = some i`
-/
-- BEGIN SPEC
theorem lock_server_inv (s : St) (hs : Reachable s) : Inv s :=
-- END SPEC
  by
    obtain ⟨s₀, h₀, hr⟩ := hs
    induction hr with
    | refl =>
      obtain ⟨hn, hc⟩ := h₀
      intro i
      simp [hn, hc]
    | tail _ hstep ih =>
      cases hstep with
      | grant k h =>
        intro i
        have hi := ih i
        simp only [Function.update_apply]
        grind
      | release k h =>
        intro i
        have hi := ih i
        simp only [Function.update_apply]
        grind

/- SKELETON · lock_server_mutual_exclusion
  No induction here: use the theorem above.
  1. `hinv : Inv s`, from `lock_server_inv`                                                  have
  2. The server's record names `i`, and it names `j`                                         R8 twice
       h₁ : s.holder = some i,  h₂ : s.holder = some j
  3. Substitute one into the other                                                           R9
     Checkpoint: `h₂ : some i = some j`, goal `i = j`.
  4. `some` is injective                                                                     R10
-/
-- BEGIN SPEC
theorem lock_server_mutual_exclusion (s : St) (hs : Reachable s) (i j : Fin 3)
    (hi : s.inCS i = true) (hj : s.inCS j = true) : i = j :=
-- END SPEC
  by
    have hinv := lock_server_inv s hs
    have h₁ := (hinv i).1 hi
    have h₂ := (hinv j).1 hj
    rw [h₁] at h₂
    exact Option.some.inj h₂

end E138

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. "Holds in every reachable state" is proved by induction on the run: `Inv` holds at the start, and
    each step keeps it. Take `hs` apart first (R1), then induct on the run, not on `s` (R2).
H2. In the `tail` case, `cases hstep` gives one goal per action (R4). For a client `i`, `ih i` is what
    you know about the old state (R5). `Function.update_apply` turns the new `inCS` into an `if`
    (R6), and `grind` does the case split `i = k` (R7). For mutual exclusion, `Inv s` read left to
    right gives `s.holder = some i` and `s.holder = some j` (R8).
H3. Each action: `intro i`, `have hi := ih i`, `simp only [Function.update_apply]`, `grind`.
    Mutual exclusion: `have h₁ := (hinv i).1 hi`, `have h₂ := (hinv j).1 hj`, `rw [h₁] at h₂`,
    `exact Option.some.inj h₂`.
-/
