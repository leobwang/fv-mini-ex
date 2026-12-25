/- H213 | Preemptible revocation removes exactly the derived capabilities | 1-1.5 h | operating systems, capabilities, revocation, preemption, Relation.ReflTransGen, Relation.TransGen, well-founded relation, strong induction, inductive invariant, Finset.erase, mathlib
GOAL
  A capability (a "cap") is a kernel record that lets a program use one kernel object. A cap can be derived from
  another cap, its parent, and derived from again, so the caps form a tree. To revoke a cap `c` is to delete
  everything derived from it, directly or through other caps, and nothing else. That can be a lot of work, so the
  kernel does it in small steps and may be preempted (interrupted to run something else) between any two of them.
  One step deletes one live cap that is derived from `c` and has no live child. A state is stuck if no step is
  possible; then the kernel is done. Prove, for every order in which the kernel may pick the caps:
    1. from every state, some run (a sequence of steps) ends in a stuck state;
    2. no run goes on forever;
    3. at every preemption point, no live cap has a deleted parent, if that was so at the start;
    4. if `c` is live at the start and no cap is derived from itself, then in every stuck state that a run reaches,
       `c` is still live, and the live caps are exactly those of the start that were not derived from `c`.
  Model: a simplified version of the revoke operation of the seL4 microkernel and its capability derivation tree.
  seL4 deletes the next cap in a list. That cap may have live children, which then count as derived from the deleted
  cap's parent. Here a cap is deleted only when it has no live child, so no parent entry ever changes. `C` is the
  finite type of the slots that hold caps. `live` is the set of slots in use, `parent x` the cap that `x` was
  derived from (`none`: from no cap). Deleting one cap is atomic; the kernel can be preempted only between two
  deletions. That no cap is derived from itself (`Acyclic`) is a hypothesis of item 4; deriving into unused slots
  only would guarantee it. Left out: rights, objects, badges, untyped memory, and what other programs do to the
  tree while the kernel is preempted.

GUIDE
  Entries R1–R22: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each hole below has a SKELETON: the order in which those entries are used.
  A `sorry` directly after `:=` is replaced by `by` and a tactic block. The `sorry` in `Kept` is replaced by a
  statement about `s`, `c` and `t`.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Order.WellFounded

namespace H213

-- BEGIN SPEC
/-- The kernel's records of its caps. `C` is the type of slots, one cap per slot. The `parent` entry of a cap that
is not in `live` is a leftover: deleting a cap does not clear it. -/
structure St (C : Type) where
  live : Finset C
  parent : C → Option C

/-- `x` is derived from `c`: one or more parent links lead from `x` up to `c`. -/
def Desc {C : Type} (s : St C) (x c : C) : Prop :=
  Relation.TransGen (fun a b => s.parent a = some b) x c

/-- The parent of a live cap is live. -/
def Closed {C : Type} (s : St C) : Prop :=
  ∀ x ∈ s.live, ∀ p, s.parent x = some p → p ∈ s.live

/-- No cap is derived from itself. -/
def Acyclic {C : Type} (s : St C) : Prop :=
  ∀ x, ¬ Desc s x x

/-- `RevStep c s t`: one atomic step of revoking `c` takes state `s` to state `t`. -/
inductive RevStep {C : Type} [DecidableEq C] (c : C) (s : St C) : St C → Prop
  /-- Delete a live cap `x` that is derived from `c` and is not the parent of a live cap. -/
  | deleteLeaf (x : C) (hx : x ∈ s.live) (hd : Desc s x c) (h : ∀ y ∈ s.live, s.parent y ≠ some x) :
      RevStep c s { s with live := s.live.erase x }
-- END SPEC

/- SKELETON · card_step   (milestone 1: used by `revoke_finishes` and `revoke_no_infinite_run`)
  1. Which step was it? `RevStep` has one constructor:                                  R1
     Checkpoint: `⊢ { live := s.live.erase x, parent := s.parent }.live.card < s.live.card`
  2. A set without one of its elements is smaller:                                      R2
-/
-- MILESTONE (optional: change or delete)
theorem card_step {C : Type} [DecidableEq C] {c : C} {s t : St C} (hs : RevStep c s t) :
    t.live.card < s.live.card := by
  cases hs with
  | deleteLeaf x hx hd h => exact Finset.card_erase_lt_of_mem hx

/- SKELETON · revoke_finishes
  1. Strong induction on the number of live caps, for all states at once:               R3
     Checkpoint:
       ih : ∀ m < n, ∀ (s : St C), s.live.card = m →
              ∃ t, Relation.ReflTransGen (RevStep c) s t ∧ ∀ (u : St C), ¬RevStep c t u
       hn : s.live.card = n
  2. Is a step possible from `s`?                                                       R4
  3. If so, take it, and use `ih` for the state after it. Why may you?                  R5, card_step
     The run for `s` is that step followed by the run from `ih`:                        R6
  4. If not, `s` is the stuck state, and the run has no steps:                          R6, R7
-/
-- BEGIN SPEC
theorem revoke_finishes {C : Type} [DecidableEq C] (c : C) (s : St C) :
    ∃ t, Relation.ReflTransGen (RevStep c) s t ∧ ∀ u, ¬ RevStep c t u :=
-- END SPEC
  by
  induction hn : s.live.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hs : ∃ t, RevStep c s t
    · obtain ⟨t, ht⟩ := hs
      obtain ⟨u, hu, hstuck⟩ := ih t.live.card (by rw [← hn]; exact card_step ht) t rfl
      exact ⟨u, .head ht hu, hstuck⟩
    · exact ⟨s, .refl, fun u hu => hs ⟨u, hu⟩⟩

/- SKELETON · revoke_no_infinite_run
  1. Suppose there is such a run `r`; `hr` says that each `r (n + 1)` is one step after `r n`:   R5
  2. After `n` steps at least `n` caps are gone. State that for all `n`, with only `+` and `≤`:  have
     Prove it by induction on `n`; card_step gives the new fact for one step:            R8, R9
  3. Use it for an `n` that is too large to be true:                                    have, R9
-/
-- BEGIN SPEC
theorem revoke_no_infinite_run {C : Type} [DecidableEq C] (c : C) :
    ¬ ∃ r : ℕ → St C, ∀ n, RevStep c (r n) (r (n + 1)) :=
-- END SPEC
  by
  rintro ⟨r, hr⟩
  have h : ∀ n, (r n).live.card + n ≤ (r 0).live.card := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      have hlt := card_step (hr n)
      omega
  have hbig := h ((r 0).live.card + 1)
  omega

/- SKELETON · revoke_keeps_closed
  1. Induction on the run, from `s` forwards:                                           R10
     Checkpoint: two goals, `Closed s` and `Closed c✝`. The second has `ih : Closed b✝` for the state before
     the last step, and `hs : RevStep c b✝ c✝`.
  2. The last step deleted one cap `x`:                                                 R1
  3. Take a live cap `y` with parent `p`, and say what `∈ erase` means on both sides:    intro, R11
     Checkpoint: `hy : y ≠ x ∧ y ∈ b✝.live, hp : { live := b✝.live.erase x, parent := b✝.parent }.parent y = some p`
     and the goal `p ≠ x ∧ p ∈ b✝.live`.
  4. The right half is `ih`. The left half: what would `y` be if `p` were `x`?          R12
-/
-- BEGIN SPEC
theorem revoke_keeps_closed {C : Type} [DecidableEq C] {c : C} {s t : St C} (hcl : Closed s)
    (h : Relation.ReflTransGen (RevStep c) s t) : Closed t :=
-- END SPEC
  by
  induction h with
  | refl => exact hcl
  | tail _ hs ih =>
    cases hs with
    | deleteLeaf x hx hd hleaf =>
      intro y hy p hp
      rw [Finset.mem_erase] at hy ⊢
      refine ⟨?_, ih y hy.2 p hp⟩
      rintro rfl
      exact hleaf y hy.2 hp

/- SKELETON · exists_leaf   (milestone 2: used by `revoke_exact`)
  As long as something derived from `c` is live, a step is possible. Read `Desc s z y` as "`z` is below `y`".
  1. "Below" has no cycles and is transitive. Give Lean both facts as instances:        R13, R14
  2. On a finite type, that makes it well-founded:                                      R15
  3. So every nonempty set of caps has an element with nothing of that set below it. Choose the set, and use
     `x` to show that it is not empty:                                                  R16
  4. That element is the leaf. If a live `z` had it as its parent, `z` would be in your set and below it:   R14
-/
-- MILESTONE (optional: change or delete)
theorem exists_leaf {C : Type} [Finite C] {s : St C} (hac : Acyclic s) {c x : C} (hx : x ∈ s.live)
    (hd : Desc s x c) : ∃ y ∈ s.live, Desc s y c ∧ ∀ z ∈ s.live, s.parent z ≠ some y := by
  have : Std.Irrefl (Desc s) := ⟨hac⟩
  have : IsTrans C (Desc s) := ⟨fun _ _ _ h₁ h₂ => Relation.TransGen.trans h₁ h₂⟩
  have hwf : WellFounded (Desc s) := Finite.wellFounded_of_trans_of_irrefl (Desc s)
  obtain ⟨y, ⟨hy, hyc⟩, hmin⟩ := hwf.has_min {y | y ∈ s.live ∧ Desc s y c} ⟨x, hx, hd⟩
  refine ⟨y, hy, hyc, ?_⟩
  intro z hz hzy
  exact hmin z ⟨hz, .head hzy hyc⟩ (.single hzy)

/- SKELETON · desc_congr   (milestone 3: used by `kept_run` and `revoke_exact`)
  `Desc` reads only the parent entries. Unfold it on both sides, then rewrite:          R17
-/
-- MILESTONE (optional: change or delete)
theorem desc_congr {C : Type} {s t : St C} (hp : t.parent = s.parent) (x c : C) :
    Desc t x c ↔ Desc s x c := by
  unfold Desc
  rw [hp]

/- SKELETON · Kept   (milestone 4: what every run from `s` keeps; you choose the statement)
  `s` is the state at the start, `t` the state at some preemption point. Nothing in `t` alone says what was there
  before, so the statement compares `t` with `s`. It must
    (a) let you exchange `Desc t` and `Desc s`,
    (b) rule out that caps appear,
    (c) rule out that a cap disappears that had to stay,
    (d) hold for `t = s`, and follow for the next state from the state before it.
  It must not say that the work is done: at a preemption point some derived caps can still be live.
-/
-- MILESTONE (optional: change or delete; kept_run uses Kept)
def Kept {C : Type} (s : St C) (c : C) (t : St C) : Prop :=
  t.parent = s.parent ∧ t.live ⊆ s.live ∧ ∀ x ∈ s.live, ¬ Desc s x c → x ∈ t.live

/- SKELETON · kept_run   (milestone 5: used by `revoke_exact`)
  1. Induction on the run:                                                              R10
     Checkpoint: two goals, `Kept s c s` and `Kept s c c✝`. The second has `ih : Kept s c b✝`.
  2. The start: each part of `Kept` compares `s` with itself:                           R18
  3. The last step: take `ih` apart, then the step:                                     R5, R1
     For each part of `Kept`, the old part gives the new one:                           R11, R18
     In (c), a cap that had to stay is not the deleted `x`, because `x` was derived from `c`. That is known in
     the state before the step; you need it in `s`:                                     R12, desc_congr, R19
-/
-- MILESTONE (optional: change or delete)
theorem kept_run {C : Type} [DecidableEq C] {c : C} {s t : St C}
    (h : Relation.ReflTransGen (RevStep c) s t) : Kept s c t := by
  induction h with
  | refl => exact ⟨rfl, fun _ hx => hx, fun _ hx _ => hx⟩
  | tail _ hs ih =>
    obtain ⟨hp, hsub, hkeep⟩ := ih
    cases hs with
    | deleteLeaf x hx hd hleaf =>
      refine ⟨hp, fun y hy => hsub (Finset.mem_of_mem_erase hy), ?_⟩
      intro y hy hyc
      rw [Finset.mem_erase]
      refine ⟨?_, hkeep y hy hyc⟩
      rintro rfl
      -- WHY `desc_congr`: `hd` speaks about the state before this step, `hyc` about `s`.
      exact hyc ((desc_congr hp y c).1 hd)

/- SKELETON · revoke_exact
  1. Add `Kept s c t` from kept_run and take it apart:                                  R5
  2. First prove that nothing derived from `c` is left:                                 have
       hnone : ∀ x ∈ t.live, ¬ Desc s x c
     Suppose there is such an `x`. Then `t` has a leaf, by exists_leaf, so a step is possible:   R5, R20
     exists_leaf speaks about one state. Use it for `t`; its hypotheses then need Acyclic and Desc for `t`,
     and you have them for `s`:                                                         desc_congr, R19
  3. Split the goal into `c ∈ t.live` and the `∀`, then the `↔`:                        R21, R22
     All three goals follow from the parts of `Kept` and `hnone`. For `c`: is `c` derived from `c`?   R18
-/
-- BEGIN SPEC
theorem revoke_exact {C : Type} [Finite C] [DecidableEq C] {c : C} {s t : St C} (hac : Acyclic s)
    (hc : c ∈ s.live) (h : Relation.ReflTransGen (RevStep c) s t) (hstuck : ∀ u, ¬ RevStep c t u) :
    c ∈ t.live ∧ ∀ x, x ∈ t.live ↔ x ∈ s.live ∧ ¬ Desc s x c :=
-- END SPEC
  by
  obtain ⟨hp, hsub, hkeep⟩ := kept_run h
  have hnone : ∀ x ∈ t.live, ¬ Desc s x c := by
    intro x hx hd
    have hact : Acyclic t := fun y hy => hac y ((desc_congr hp y y).1 hy)
    obtain ⟨y, hy, hyc, hleaf⟩ := exists_leaf hact hx ((desc_congr hp x c).2 hd)
    exact hstuck _ (.deleteLeaf y hy hyc hleaf)
  refine ⟨hkeep c hc (hac c), fun x => ?_⟩
  constructor
  · intro hx
    exact ⟨hsub hx, hnone x hx⟩
  · intro hx
    exact hkeep x hx.1 hx.2

end H213

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two ideas carry everything. Each step makes `live` smaller, so runs end (`card_step`). And if anything derived
    from `c` is live, then something derived from `c` is live and has no live child (`exists_leaf`), so a stuck
    state has nothing left to delete. For the rest, find what a run never changes: `Kept`.
H2. `revoke_finishes`: R3 on `s.live.card`, then R4 on `∃ t, RevStep c s t`. `revoke_no_infinite_run`: prove
    `(r n).live.card + n ≤ (r 0).live.card` by induction (R8, R9).
    `exists_leaf`: R16 with the set `{y | y ∈ s.live ∧ Desc s y c}`. A live child `z` of the minimal `y` is in the set
    too, one link longer (`.head`), and below `y` (`.single`).
    `Kept s c t` has three parts: the parent entries are the same; `t.live ⊆ s.live`; what is live in `s` and not
    derived from `c` is live in `t`.
H3. `Kept` is `t.parent = s.parent ∧ t.live ⊆ s.live ∧ ∀ x ∈ s.live, ¬ Desc s x c → x ∈ t.live`.
    `revoke_finishes`: `induction hn : s.live.card using Nat.strong_induction_on generalizing s with | _ n ih => …`.
    If `ht : RevStep c s t`, then `obtain ⟨u, hu, hstuck⟩ := ih t.live.card (by rw [← hn]; exact card_step ht) t rfl`.
    `hnone`: `intro x hx hd`, then
    `obtain ⟨y, hy, hyc, hleaf⟩ := exists_leaf hact hx ((desc_congr hp x c).2 hd)`, then
    `exact hstuck _ (.deleteLeaf y hy hyc hleaf)`, where `hact : Acyclic t` is
    `fun y hy => hac y ((desc_congr hp y y).1 hy)`.
-/
