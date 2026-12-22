/- H136 | Token-ring mutual exclusion is starvation-free | 1.5-2 h | distributed, token ring, mutual exclusion, starvation freedom, trace, liveness, weak fairness, leads-to, Nat.le_induction, by_contra, rcases, Function.update, grind, generalize, Fin arithmetic, push_cast, abel, mathlib
GOAL
  `n` nodes stand in a ring, numbered by `Fin n = {0, …, n-1}`, and pass one token around. `+ 1` on
  `Fin n` wraps around, so `i + 1` is the next node after `i` (`[NeZero n]` says `n ≠ 0`). Only the node
  that holds the token may enter the *critical section* (CS), the code that at most one node may run at a
  time. A state `s : St n` has `s.holder` (the node with the token), `s.inCS` (is the holder in its CS?)
  and `s.req p` (has `p` asked for the CS, and not left it since?). It stays true while `p` is in its CS.
  There are four actions:
    Request p   node `p` asks for the CS (any node, at any time);
    Enter       the holder has asked: it enters its CS;
    ExitPass    the holder leaves its CS, its request is done, and the token goes to the next node;
    Skip        the holder has not asked: the token goes to the next node.
  Passing the token is one atomic step: no token is ever lost, and no node crashes while holding it.
  A *trace* `σ : ℕ → St n` is an infinite run: `σ t` is the state at time `t`, and in each time step
  one action happens or nothing does (`IsTrace σ`). An action `A` is *enabled* in a state if it can
  happen there. *Weak fairness* of `A`: from no time on is `A` enabled forever without ever happening
  (`WeakFair A σ`). We assume it for Enter, ExitPass and Skip, and not for Request: nobody has to ask.
  Prove starvation freedom: if `p` has asked at time `t`, then at some time `t' ≥ t` it is in its CS
  (it has the token, and the holder is in the CS). Mutual exclusion alone does not give this: a lock
  that never lets anybody in is safe too. The theorem says that no node that has asked waits forever.

GUIDE
  Entries R1–R17: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Fin.NatCast

namespace H136

-- BEGIN SPEC
-- The state: who has the token, whether that node is in its critical section, and who has asked.
structure St (n : ℕ) where
  holder : Fin n
  inCS : Bool
  req : Fin n → Bool

-- Each action is a relation between the state before, `s`, and the state after, `s'`.
-- `{ s with f := x }` is the state `s` with field `f` replaced by `x`.

-- Node `p` asks for the critical section. If it has asked already, nothing changes.
def Request {n : ℕ} (p : Fin n) (s s' : St n) : Prop :=
  s' = { s with req := Function.update s.req p true }

-- The holder has asked, and enters.
def Enter {n : ℕ} (s s' : St n) : Prop :=
  s.req s.holder = true ∧ s.inCS = false ∧ s' = { s with inCS := true }

-- The holder leaves, its request is done, and the next node gets the token, all in one step. If a
-- holder could leave and keep the token, it could ask and enter again forever, and starve the others.
def ExitPass {n : ℕ} [NeZero n] (s s' : St n) : Prop :=
  s.inCS = true ∧
    s' = { holder := s.holder + 1, inCS := false, req := Function.update s.req s.holder false }

-- The holder has not asked: the next node gets the token.
def Skip {n : ℕ} [NeZero n] (s s' : St n) : Prop :=
  s.req s.holder = false ∧ s.inCS = false ∧ s' = { s with holder := s.holder + 1 }

-- `Next s s'`: one of the four actions leads from `s` to `s'`.
inductive Next {n : ℕ} [NeZero n] (s : St n) : St n → Prop
  | request (p : Fin n) (s' : St n) (h : Request p s s') : Next s s'
  | enter (s' : St n) (h : Enter s s') : Next s s'
  | exitPass (s' : St n) (h : ExitPass s s') : Next s s'
  | skip (s' : St n) (h : Skip s s') : Next s s'

-- An infinite run. In each time step an action happens, or nothing changes (a *stutter*).
-- It may start in any state.
def IsTrace {n : ℕ} [NeZero n] (σ : ℕ → St n) : Prop :=
  ∀ t, Next (σ t) (σ (t + 1)) ∨ σ (t + 1) = σ t

-- The action `A` can happen in the state `s`.
def Enabled {n : ℕ} (A : St n → St n → Prop) (s : St n) : Prop := ∃ s', A s s'

-- Weak fairness of the action `A`: if it is enabled at every time from `t` on, it happens at some
-- time from `t` on.
def WeakFair {n : ℕ} (A : St n → St n → Prop) (σ : ℕ → St n) : Prop :=
  ∀ t, (∀ t' ≥ t, Enabled A (σ t')) → ∃ t' ≥ t, A (σ t') (σ (t' + 1))
-- END SPEC

/- SKELETON · holds_until   (milestone 1: `P` stays true as long as `Q` does not come true)
  `P` and `Q` are properties of a state. `hstay` says: a step from a `P` state leads to a `P` state
  or to a `Q` state.
  1. Fix `k`. Induct on it, starting at `t`                                                  R1
     Checkpoint: two goals, `P (σ t)` and `P (σ (k + 1))`. The second has `ih : P (σ k)`.
  2. What happened at time `k`?                                                              R2
       a step      `hstay` gives `P` or `Q` for the new state; split again                   R2
                   `Q` cannot be: `hno` at time `k + 1`                                      R3, R4
       a stutter   `h : σ (k + 1) = σ k`: rewrite with `h`                                   rw [h]
-/
-- MILESTONE (optional: change or delete)
theorem holds_until {n : ℕ} [NeZero n] {σ : ℕ → St n} (hσ : IsTrace σ) (P Q : St n → Prop)
    (hstay : ∀ s s', P s → Next s s' → P s' ∨ Q s') (t : ℕ) (h0 : P (σ t))
    (hno : ∀ k ≥ t, ¬Q (σ k)) : ∀ k ≥ t, P (σ k) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact h0
  | succ k hk ih =>
    rcases hσ k with h | h
    · rcases hstay _ _ ih h with hP | hQ
      · exact hP
      · exact absurd hQ (hno (k + 1) (by omega))
    · rw [h]
      exact ih

/- SKELETON · leads_to   (milestone 2: one fair action takes the run from `P` to `Q`)
  This rule is the only place that uses fairness. Besides `hstay`, it asks for two facts about the
  helpful action `A`: it is enabled in every `P` state, and it leads from `P` to `Q`.
  No induction here: use milestone 1.
  1. Suppose `Q` never comes true from time `t` on                                           R5, R6
       hno : ∀ k ≥ t, ¬Q (σ k)
  2. Then `P` is true at every time from `t` on                                              holds_until
       hP : ∀ k ≥ t, P (σ k)
  3. So `A` is enabled forever, and fairness makes it happen, at some time `u`                R7
     Checkpoint: hu : u ≥ t,  hstep : A (σ u) (σ (u + 1))
  4. What does that say about time `u + 1`? Contradiction with `hno`                         R4
-/
-- MILESTONE (optional: change or delete)
theorem leads_to {n : ℕ} [NeZero n] {σ : ℕ → St n} (hσ : IsTrace σ)
    {A : St n → St n → Prop} (hA : WeakFair A σ) (P Q : St n → Prop)
    (hstay : ∀ s s', P s → Next s s' → P s' ∨ Q s') (hen : ∀ s, P s → Enabled A s)
    (hdo : ∀ s s', P s → A s s' → Q s') (t : ℕ) (h0 : P (σ t)) : ∃ t' ≥ t, Q (σ t') := by
  by_contra hc
  have hno : ∀ k ≥ t, ¬Q (σ k) := fun k hk hQ => hc ⟨k, hk, hQ⟩
  have hP := holds_until hσ P Q hstay t h0 hno
  obtain ⟨u, hu, hstep⟩ := hA t (fun k hk => hen _ (hP k hk))
  exact hno (u + 1) (by omega) (hdo _ _ (hP u hu) hstep)

/- SKELETON · token_moves   (milestone 3: from any time on, the next node gets the token)
  1. Name the holder at time `t`: `hi : (σ t).holder = i`                                    R8
  2. While `i` has the token, the run is in one of three phases:
       busy      `i` is in its CS;
       waiting   `i` is not in its CS, and has asked;
       idle      `i` is not in its CS, and has not asked.
     Write each phase as a property of a state, `fun s => s.holder = i ∧ …`.
     Which action ends each phase, and what is true afterwards? One leads-to fact for each,
     for every start time `a`:
       hcs     busy leads to `(σ b).holder = i + 1`
       hreq    waiting leads to busy
       hidle   idle leads to … (two possibilities: Skip is not the only step that can end it)
  3. Prove each with milestone 2: give it the fair action, the phase and the result           R9
     Checkpoint: three goals. For `hcs`:
       ⊢ ∀ (s s' : St n), s.holder = i ∧ s.inCS = true → Next s s' →
           s'.holder = i ∧ s'.inCS = true ∨ s'.holder = i + 1
       ⊢ ∀ (s : St n), s.holder = i ∧ s.inCS = true → Enabled ExitPass s
       ⊢ ∀ (s s' : St n), s.holder = i ∧ s.inCS = true → ExitPass s s' → s'.holder = i + 1
       first     one goal per action, then compute the new state                            R10, R11
       second    give the guard; the new state is found by `rfl`                             R12
       third     unfold the action                                                           R11
  4. Which phase is the run in at time `t`? Split on `inCS`, then on the request             R13
     In each case chain the facts, and add up the times                                     R14, R4
-/
-- MILESTONE (optional: change or delete)
theorem token_moves {n : ℕ} [NeZero n] {σ : ℕ → St n} (hσ : IsTrace σ)
    (hE : WeakFair Enter σ) (hX : WeakFair ExitPass σ) (hS : WeakFair Skip σ) (t : ℕ) :
    ∃ t' ≥ t, (σ t').holder = (σ t).holder + 1 := by
  generalize hi : (σ t).holder = i
  have hcs : ∀ a, (σ a).holder = i ∧ (σ a).inCS = true → ∃ b ≥ a, (σ b).holder = i + 1 := by
    apply leads_to hσ hX (fun s => s.holder = i ∧ s.inCS = true) (fun s => s.holder = i + 1)
    · intro s s' hP h
      rcases h with ⟨q, _, rfl⟩ | ⟨_, h1, h2, rfl⟩ | ⟨_, h1, rfl⟩ | ⟨_, h1, h2, rfl⟩ <;> grind
    · intro s hP
      exact ⟨_, hP.2, rfl⟩
    · grind [ExitPass]
  have hreq : ∀ a, (σ a).holder = i ∧ (σ a).inCS = false ∧ (σ a).req i = true →
      ∃ b ≥ a, (σ b).holder = i ∧ (σ b).inCS = true := by
    apply leads_to hσ hE (fun s => s.holder = i ∧ s.inCS = false ∧ s.req i = true)
      (fun s => s.holder = i ∧ s.inCS = true)
    · intro s s' hP h
      rcases h with ⟨q, _, rfl⟩ | ⟨_, h1, h2, rfl⟩ | ⟨_, h1, rfl⟩ | ⟨_, h1, h2, rfl⟩ <;> grind
    · intro s hP
      exact ⟨_, by grind, hP.2.1, rfl⟩
    · grind [Enter]
  -- WHY: while `i` is idle, its own Request disables Skip, so "or `i` is waiting" must be in `Q`.
  have hidle : ∀ a, (σ a).holder = i ∧ (σ a).inCS = false ∧ (σ a).req i = false →
      ∃ b ≥ a, (σ b).holder = i + 1 ∨
        ((σ b).holder = i ∧ (σ b).inCS = false ∧ (σ b).req i = true) := by
    apply leads_to hσ hS (fun s => s.holder = i ∧ s.inCS = false ∧ s.req i = false)
      (fun s => s.holder = i + 1 ∨ (s.holder = i ∧ s.inCS = false ∧ s.req i = true))
    · intro s s' hP h
      rcases h with ⟨q, _, rfl⟩ | ⟨_, h1, h2, rfl⟩ | ⟨_, h1, rfl⟩ | ⟨_, h1, h2, rfl⟩ <;> grind
    · intro s hP
      exact ⟨_, by grind, hP.2.1, rfl⟩
    · grind [Skip]
  have hreq' : ∀ a, (σ a).holder = i ∧ (σ a).inCS = false ∧ (σ a).req i = true →
      ∃ c ≥ a, (σ c).holder = i + 1 := by
    intro a h
    obtain ⟨b, hb, h1⟩ := hreq a h
    obtain ⟨c, hc, h2⟩ := hcs b h1
    exact ⟨c, by omega, h2⟩
  cases hc : (σ t).inCS with
  | true => exact hcs t ⟨hi, hc⟩
  | false =>
    cases hr : (σ t).req i with
    | true => exact hreq' t ⟨hi, hc, hr⟩
    | false =>
      obtain ⟨a, ha, h | h⟩ := hidle t ⟨hi, hc, hr⟩
      · exact ⟨a, ha, h⟩
      · obtain ⟨b, hb, h1⟩ := hreq' a h
        exact ⟨b, by omega, h1⟩

/- SKELETON · token_reaches   (milestone 4: from any time on, every node `p` gets the token)
  1. The token makes any number `k` of moves. `(k : Fin n)` is `k` counted around the ring:
       hk : ∀ k : ℕ, ∃ t' ≥ t, (σ t').holder = (σ t).holder + (k : Fin n)
     by plain induction on `k`:
       zero   time `t`                                                                       R14, simp
       succ   milestone 3, at the time that `ih` gives                                       R14, R4
              Checkpoint, after rewriting with both facts:
              ⊢ (σ t).holder + ↑k + 1 = (σ t).holder + ↑(k + 1)
              push the cast inside, then rearrange                                           R15 → R16
  2. How many moves does the token need from its holder to `p`? The number is
     `(p - (σ t).holder).val`: `-` wraps around too, and `.val` is the number in `ℕ`.
     Use `hk` for it                                                                         R14
     Checkpoint, after rewriting with that fact:
     ⊢ (σ t).holder + ↑↑(p - (σ t).holder) = p
     Remove the two casts, then rearrange                                                    R17 → R16
-/
-- MILESTONE (optional: change or delete)
theorem token_reaches {n : ℕ} [NeZero n] {σ : ℕ → St n} (hσ : IsTrace σ)
    (hE : WeakFair Enter σ) (hX : WeakFair ExitPass σ) (hS : WeakFair Skip σ) (p : Fin n) (t : ℕ) :
    ∃ t' ≥ t, (σ t').holder = p := by
  have hk : ∀ k : ℕ, ∃ t' ≥ t, (σ t').holder = (σ t).holder + (k : Fin n) := by
    intro k
    induction k with
    | zero => exact ⟨t, by omega, by simp⟩
    | succ k ih =>
      obtain ⟨a, ha, h1⟩ := ih
      obtain ⟨b, hb, h2⟩ := token_moves hσ hE hX hS a
      refine ⟨b, by omega, ?_⟩
      rw [h2, h1]
      push_cast
      abel
  obtain ⟨a, ha, h⟩ := hk (p - (σ t).holder).val
  refine ⟨a, ha, ?_⟩
  rw [h, Fin.cast_val_eq_self]
  abel

/- SKELETON · starvation_free
  1. Suppose `p` is never in its CS from time `t` on                                         R5, R6
       hno : ∀ k ≥ t, ¬((σ k).holder = p ∧ (σ k).inCS = true)
  2. Then its request stays. Use milestone 1, with "`p` is in its CS" for `Q`                R9
     `P` must say more than "`p` has asked": which step takes a request away, and from which
     states can it happen? Put into `P` that `s` is not such a state.
     Its first goal is about one step                                                       R10, R11
  3. At some time `a ≥ t` the token is at `p`                                                token_reaches, R14
  4. From time `a` on, only one action can end the phase that `p` is in. Use milestone 2 with it R9–R12
     Checkpoint: this time `apply` leaves four goals. The last one says that the phase has begun
     at time `a`; it follows from steps 1, 2 and 3                                           R11
  5. That contradicts step 1                                                                 R4
-/
-- BEGIN SPEC
theorem starvation_free {n : ℕ} [NeZero n] (σ : ℕ → St n) (hσ : IsTrace σ)
    (hE : WeakFair Enter σ) (hX : WeakFair ExitPass σ) (hS : WeakFair Skip σ) :
    ∀ (p : Fin n) (t : ℕ), (σ t).req p = true →
      ∃ t' ≥ t, (σ t').holder = p ∧ (σ t').inCS = true :=
-- END SPEC
  by
    intro p t hr
    by_contra hc
    have hno : ∀ k ≥ t, ¬((σ k).holder = p ∧ (σ k).inCS = true) := fun k hk h => hc ⟨k, hk, h⟩
    -- WHY: "`p` has asked" alone does not survive a step: ExitPass clears the request of a served `p`.
    have hreq : ∀ k ≥ t, (σ k).req p = true ∧ ¬((σ k).holder = p ∧ (σ k).inCS = true) := by
      apply holds_until hσ (fun s => s.req p = true ∧ ¬(s.holder = p ∧ s.inCS = true))
        (fun s => s.holder = p ∧ s.inCS = true)
      · intro s s' hP h
        rcases h with ⟨q, _, rfl⟩ | ⟨_, h1, h2, rfl⟩ | ⟨_, h1, rfl⟩ | ⟨_, h1, h2, rfl⟩ <;> grind
      · exact ⟨hr, hno t (by omega)⟩
      · exact hno
    obtain ⟨a, ha, hp⟩ := token_reaches hσ hE hX hS p t
    obtain ⟨b, hb, h⟩ : ∃ b ≥ a, (σ b).holder = p ∧ (σ b).inCS = true := by
      apply leads_to hσ hE (fun s => s.holder = p ∧ s.inCS = false ∧ s.req p = true)
        (fun s => s.holder = p ∧ s.inCS = true)
      · intro s s' hP h
        rcases h with ⟨q, _, rfl⟩ | ⟨_, h1, h2, rfl⟩ | ⟨_, h1, rfl⟩ | ⟨_, h1, h2, rfl⟩ <;> grind
      · intro s hP
        exact ⟨_, by grind, hP.2.1, rfl⟩
      · grind [Enter]
      · have h1 := hno a ha
        have h2 := hreq a ha
        grind
    exact hno b (by omega) h

end H136

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do not follow the infinite run step by step. Cut it into phases: in each phase one fair action stays
    enabled until it happens, and nothing else can end the phase, or only in a way you know. Milestone 2
    turns such a phase into "at some later time …". The token at `i` has three phases. Then count the
    moves around the ring. A request is lost only when it is served.
H2. Milestone 1: `Nat.le_induction` (R1), then `rcases` twice (R2). Milestone 2: `by_contra` (R5), and the
    fairness hypothesis used as a function (R7). Milestone 3: the helpful actions are ExitPass for busy,
    Enter for waiting, Skip for idle. A Request by the holder can also end the idle phase, so its result
    is "`i + 1` has the token, or `i` is waiting". In every phase, the goal about one step is
    `rcases h with …` (R10) and then `grind` (R11). To see which action breaks a phase, use `try grind`:
    the goal that is left has the action's name.
    Milestone 4: `push_cast` and `abel` (R15, R16). Theorem: in step 2 take
    "`p` has asked, and is not in its CS" for `P`.
H3. Milestone 3, the waiting phase:
      apply leads_to hσ hE (fun s => s.holder = i ∧ s.inCS = false ∧ s.req i = true)
        (fun s => s.holder = i ∧ s.inCS = true)
    and its first goal, after `intro s s' hP h`:
      rcases h with ⟨q, _, rfl⟩ | ⟨_, h1, h2, rfl⟩ | ⟨_, h1, rfl⟩ | ⟨_, h1, h2, rfl⟩ <;> grind
    Theorem, step 2:
      `apply holds_until hσ (fun s => s.req p = true ∧ ¬(s.holder = p ∧ s.inCS = true))
        (fun s => s.holder = p ∧ s.inCS = true)`.
    Step 4 is the waiting phase again, with `p` for `i`, started at time `a`.
-/
