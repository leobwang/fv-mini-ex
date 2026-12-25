/- H176 | Gale–Shapley ends in a stable perfect matching | 1.5-2 h | stable matching, state machine, inductive invariant, Relation.ReflTransGen, Function.update, Equiv.symm_apply_eq, rcases, choose, Finite.surjective_of_injective, pigeonhole, by_contra, mathlib
GOAL
  `n` men and `n` women, both numbered by `Fin n`, rank each other (`Prefs n`). While some man is free
  (engaged to nobody) and has not yet asked every woman, such a man proposes to the next woman on his
  list. She accepts if she is free or ranks him better than her fiancé, whom she then leaves. Any such
  man may be the one to move, so many runs exist: `Step P s s'` is one proposal leading from state `s`
  to state `s'`, `Reachable P s` says that some run from the start ends in `s`, and `Stuck P s` says
  that no proposal is possible in `s`. A matching `f` gives each woman `w` a man `f w = some m`, or
  `none`. It is perfect if every woman has a man and no man has two women. A man and a woman block it
  if they are not matched with each other but each ranks the other better than the partner they have.
  Prove: every run that has stopped has produced a perfect matching that no pair blocks, whatever the
  preferences and whatever the order of the proposals. (That every run stops is another problem.)
BANNED: grind, try?

GUIDE
  Entries R1–R26: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H176

-- BEGIN SPEC
-- The preference lists of `n` men and `n` women, both numbered by `Fin n`; 0 is the best place.
-- `mpref m k` is the woman in place `k` on man `m`'s list.
-- `wrank w m` is the place of man `m` on woman `w`'s list.
structure Prefs (n : ℕ) where
  mpref : Fin n → (Fin n ≃ Fin n)
  wrank : Fin n → (Fin n ≃ Fin n)

-- `next m`: how many proposals man `m` has made. `fiance w`: the man woman `w` is engaged to.
structure State (n : ℕ) where
  next : Fin n → ℕ
  fiance : Fin n → Option (Fin n)

-- At the start nobody has proposed and nobody is engaged.
def init (n : ℕ) : State n := { next := fun _ => 0, fiance := fun _ => none }

-- Man `m` is free: no woman is engaged to him.
def Free {n : ℕ} (s : State n) (m : Fin n) : Prop := ∀ w, s.fiance w ≠ some m

-- Woman `w` accepts man `m`: she is free, or she ranks him better than her fiancé `m'`.
def accepts {n : ℕ} (P : Prefs n) (s : State n) (w m : Fin n) : Bool :=
  match s.fiance w with
  | none => true
  | some m' => decide (P.wrank w m < P.wrank w m')

-- `Step P s s'`: some free man `m` who has not yet asked everybody (`hk`) proposes to the next woman
-- on his list. His `next` goes up by one in any case; she becomes engaged to him if she accepts.
inductive Step {n : ℕ} (P : Prefs n) (s : State n) : State n → Prop
  | propose (m : Fin n) (hfree : Free s m) (hk : s.next m < n) :
      Step P s
        { next := Function.update s.next m (s.next m + 1)
          fiance :=
            if accepts P s (P.mpref m ⟨s.next m, hk⟩) m then
              Function.update s.fiance (P.mpref m ⟨s.next m, hk⟩) (some m)
            else s.fiance }

-- Some run of zero or more steps leads from the start to `s`.
def Reachable {n : ℕ} (P : Prefs n) (s : State n) : Prop :=
  Relation.ReflTransGen (Step P) (init n) s

-- No step is possible from `s`: the algorithm has stopped.
def Stuck {n : ℕ} (P : Prefs n) (s : State n) : Prop := ∀ s', ¬ Step P s s'
-- END SPEC

-- BEGIN SPEC
-- The place of woman `w` on man `m`'s list, 0 = best: the inverse direction of `mpref m`.
def mrank {n : ℕ} (P : Prefs n) (m w : Fin n) : Fin n := (P.mpref m).symm w

-- `f w` is the man that woman `w` is matched with. Perfect: every woman has a man, and no man has
-- two women. There are as many men as women, so every man has a woman too.
def Perfect {n : ℕ} (f : Fin n → Option (Fin n)) : Prop :=
  (∀ w, f w ≠ none) ∧ ∀ w w' m, f w = some m → f w' = some m → w = w'

-- `m` and `w` are not matched with each other, but both would rather be: he ranks her better than
-- the woman `w'` he has, and she ranks him better than the man `m'` she has.
def Blocking {n : ℕ} (P : Prefs n) (f : Fin n → Option (Fin n)) (m w : Fin n) : Prop :=
  f w ≠ some m ∧ (∃ w', f w' = some m ∧ mrank P m w < mrank P m w') ∧
    ∀ m', f w = some m' → P.wrank w m < P.wrank w m'

-- Perfect, and no pair would run away together.
def StableMatching {n : ℕ} (P : Prefs n) (f : Fin n → Option (Fin n)) : Prop :=
  Perfect f ∧ ∀ m w, ¬ Blocking P f m w
-- END SPEC

/- SKELETON · asked_step   (milestone 1; inv_step uses it three times)
  "Man `i` has asked woman `w`" is `(mrank P i w : ℕ) < s.next i`: her place on his list lies below his
  counter. One proposal of `m` adds exactly one such pair, `m` and the woman he asks now.
  1. Evaluate the new counter at `i`, and split on whether `i` is `m`:                      R1 → R2
  2. `i = m`: make them one variable, open `mrank`, drop the true part of the `∧`:          R3 → R4
       ⊢ ↑((P.mpref i).symm w) < s.next i + 1 ↔
           w = (P.mpref i) ⟨s.next i, hk⟩ ∨ ↑((P.mpref i).symm w) < s.next i
     Turn "she is in this place" into "her place is this one", then into numbers:           R5 → R6
       ⊢ ↑((P.mpref i).symm w) < s.next i + 1 ↔
           ↑((P.mpref i).symm w) = s.next i ∨ ↑((P.mpref i).symm w) < s.next i
     Close by arithmetic:                                                                   R7
  3. `i ≠ m`: the first alternative is false, and nothing else has changed:                 R4
-/
-- MILESTONE (optional: change or delete)
-- after a proposal of `m`, the pairs "`i` has asked `w`" are the old ones and one new one
theorem asked_step {n : ℕ} (P : Prefs n) (s : State n) (m : Fin n) (hk : s.next m < n)
    (i w : Fin n) :
    (mrank P i w : ℕ) < Function.update s.next m (s.next m + 1) i ↔
      (i = m ∧ w = P.mpref m ⟨s.next m, hk⟩) ∨ (mrank P i w : ℕ) < s.next i := by
  rw [Function.update_apply]
  split_ifs with hi
  · subst hi
    simp only [mrank, true_and]
    rw [← Equiv.symm_apply_eq, Fin.ext_iff]
    dsimp only
    omega
  · simp only [hi, false_and, false_or]

/- SKELETON · Inv   (milestone 2: the invariant, for you to find; replace `sorry` by a conjunction `… ∧ …`)
  It must hold at the start, survive every step, and be strong enough at the end. Work backwards from
  the end. Suppose `m` ranks `w` better than the woman `w'` he is engaged to. To see that the pair does
  not block, you want: `w` is engaged to somebody she ranks at least as good as `m`. Three parts, all
  about one state `s`, do it:
    · about two engagements: what must not happen to one man?
    · from an engagement to the counter: what does it say about `s.next m` that `m` is engaged to `w'`?
      (He asked her at some time. And so he asked every woman whom he ranks better, too.)
    · from the counter to an engagement: what is still true NOW of a woman whom `m` asked at any time in
      the past? She may have refused him, or accepted him and left him later.
  "Man `m` has asked woman `w`" is `(mrank P m w : ℕ) < s.next m`, as in milestone 1.
-/
-- MILESTONE (optional: change or delete; inv_step, free_has_next and stuck_perfect use Inv)
-- what every reachable state satisfies
def Inv {n : ℕ} (P : Prefs n) (s : State n) : Prop :=
  (∀ w w' m, s.fiance w = some m → s.fiance w' = some m → w = w') ∧
  -- WHY: without this part a man could be engaged to a woman he never asked, and prefer another.
  (∀ m w, s.fiance w = some m → (mrank P m w : ℕ) < s.next m) ∧
  ∀ m w, (mrank P m w : ℕ) < s.next m → ∃ m', s.fiance w = some m' ∧ P.wrank w m' ≤ P.wrank w m

/- SKELETON · inv_step   (milestone 3; the main theorem uses it for every step of the run)
  1. Name the parts of `h`, and take the step apart:                                        R8, R9
  2. Put milestone 1 for this `m` into the context,
     and give the woman he asks a short name `w₀`:                                          `have`, R10
       hnew : ∀ (i w : Fin n),
         ↑(mrank P i w) < Function.update s.next m (s.next m + 1) i ↔ i = m ∧ w = w₀ ∨ ↑(mrank P i w) < s.next i
  3. Does she accept? Two goals:                                                            R2
       hacc : accepts P s w₀ m = true
         ⊢ Inv P { next := Function.update s.next m (s.next m + 1), fiance := Function.update s.fiance w₀ (some m) }
       hacc : ¬accepts P s w₀ m = true
         ⊢ Inv P { next := Function.update s.next m (s.next m + 1), fiance := s.fiance }
  4. She accepts. First say in words of `wrank` what `hacc` means (a `have`):               R11
       hbetter : ∀ (m' : Fin n), s.fiance w₀ = some m' → (P.wrank w₀) m < (P.wrank w₀) m'
     Then one goal per part of `Inv` (`refine ⟨?_, ?_, ?_⟩`):
       two engagements: evaluate both hypotheses; is one of the women `w₀`?                 R1, R2 (at)
         an equation between two `some`s says who the man is; `hfree` excludes the rest     R12, R13
       engagement → counter: the same evaluation, and `hnew` from right to left             R1, R2, R12, R14
       counter → engagement: `hnew` from left to right gives two cases:                     R14, R15
         the new pair: the witness is the man himself                                       R3, R16
         an old pair: take the witness of the old state, then ask if `w` is `w₀`. If so,
         he has just been left, for a man she ranks better                                  R8, R2, R3, R16, R17
  5. She refuses. No engagement changes; `hnew` handles the counter:                        R14, R15
       the new pair: who is she engaged to? `none` is impossible, because then she would
       have accepted. `some m'` is the witness                                              R3, R18, R11, R16, R17
-/
-- MILESTONE (optional: change or delete)
-- one proposal keeps the invariant
theorem inv_step {n : ℕ} (P : Prefs n) (s s' : State n) (h : Inv P s) (hstep : Step P s s') :
    Inv P s' := by
  obtain ⟨hinj, hasked, hup⟩ := h
  cases hstep with
  | propose m hfree hk =>
    have hnew := asked_step P s m hk
    generalize P.mpref m ⟨s.next m, hk⟩ = w₀ at hnew ⊢
    split_ifs with hacc
    -- WHY: `accepts` is a `Bool` program; turn it into a statement about ranks before using it.
    · have hbetter : ∀ m', s.fiance w₀ = some m' → P.wrank w₀ m < P.wrank w₀ m' := by
        intro m' hm'
        simpa only [accepts, hm', decide_eq_true_eq] using hacc
      refine ⟨?_, ?_, ?_⟩
      · intro w w' i h1 h2
        simp only [Function.update_apply] at h1 h2
        split_ifs at h1 h2 with hw hw'
        · rw [hw, hw']
        · cases h1
          exact absurd h2 (hfree w')
        · cases h2
          exact absurd h1 (hfree w)
        · exact hinj w w' i h1 h2
      · intro i w h1
        simp only [Function.update_apply] at h1
        refine (hnew i w).mpr ?_
        split_ifs at h1 with hw
        · cases h1
          exact .inl ⟨rfl, hw⟩
        · exact .inr (hasked i w h1)
      · intro i w h1
        simp only [Function.update_apply]
        rcases (hnew i w).mp h1 with ⟨hi, hw⟩ | h2
        · subst hi
          exact ⟨i, if_pos hw, le_refl _⟩
        · obtain ⟨m', hm', hle⟩ := hup i w h2
          split_ifs with hw
          -- WHY: `w` leaves `m'` for `m`; `i` asked her earlier, and the ranks chain up.
          · subst hw
            exact ⟨m, rfl, (hbetter m' hm').le.trans hle⟩
          · exact ⟨m', hm', hle⟩
    · refine ⟨hinj, ?_, ?_⟩
      · intro i w h1
        exact (hnew i w).mpr (.inr (hasked i w h1))
      · intro i w h1
        rcases (hnew i w).mp h1 with ⟨hi, hw⟩ | h2
        · subst hi hw
          cases hf : s.fiance w with
          | none => simp only [accepts, hf, not_true_eq_false] at hacc
          | some m' =>
            simp only [accepts, hf, decide_eq_true_eq] at hacc
            exact ⟨m', rfl, not_lt.mp hacc⟩
        · exact hup i w h2

/- SKELETON · free_has_next   (milestone 4; stuck_perfect uses it)
  1. Suppose not:                                                                           R8, R19
       hlt : ¬s.next m < n ⊢ False
  2. Then `m` has asked every woman, so every woman is engaged (a `have`):                  R8, R7, R16
       hall : ∀ (w : Fin n), ∃ m', s.fiance w = some m'
  3. Make a function out of this: `g w` is the fiancé of `w`.                               R20
     `g` is injective by a part of `Inv`:                                                   R21, R22
  4. Pigeonhole: from `Fin n` to `Fin n`, injective implies surjective. So `m` is somebody's
     fiancé, but `m` is free:                                                               R23, R8, R22
-/
-- MILESTONE (optional: change or delete)
-- a free man has not asked everybody yet
theorem free_has_next {n : ℕ} (P : Prefs n) (s : State n) (h : Inv P s) (m : Fin n)
    (hfree : Free s m) : s.next m < n := by
  obtain ⟨hinj, _, hup⟩ := h
  by_contra hlt
  have hall : ∀ w, ∃ m', s.fiance w = some m' := by
    intro w
    obtain ⟨m', hm', _⟩ := hup m w (by omega)
    exact ⟨m', hm'⟩
  choose g hg using hall
  have hgi : Function.Injective g := by
    intro w w' he
    have h1 := hg w
    rw [he] at h1
    exact hinj w w' (g w') h1 (hg w')
  obtain ⟨w, hw⟩ := Finite.surjective_of_injective hgi m
  have h1 := hg w
  rw [hw] at h1
  exact hfree w h1

/- SKELETON · stuck_perfect   (milestone 5; the main theorem uses it)
  1. One half of `Perfect` is a part of `Inv`. In the other half, suppose that `w` has nobody:
       hw : s.fiance w = none ⊢ False
  2. Prove with `have` that every man is engaged. Suppose `m` is not. Then he is free, milestone 4
     gives him a next woman, and so a step is possible, but `s` is stuck:                   R19 → R24 → R25
       hall : ∀ (m : Fin n), ∃ w', s.fiance w' = some m
  3. The pigeonhole again, now with a function from men to women. It reaches `w`:           R20 → R21 → R23
     The proof that it is injective needs no part of `Inv`: a woman has only one fiancé     R22, R12
  4. So `w` is engaged after all:                                                           R22, R12
-/
-- MILESTONE (optional: change or delete)
-- when no proposal is possible, everybody is engaged
theorem stuck_perfect {n : ℕ} (P : Prefs n) (s : State n) (h : Inv P s) (hst : Stuck P s) :
    Perfect s.fiance := by
  refine ⟨?_, h.1⟩
  intro w hw
  have hall : ∀ m, ∃ w', s.fiance w' = some m := by
    intro m
    by_contra hm
    push Not at hm
    exact hst _ (.propose m hm (free_has_next P s h m hm))
  choose g hg using hall
  have hgi : Function.Injective g := by
    intro m m' he
    have h1 := hg m
    rw [he, hg m'] at h1
    cases h1
    rfl
  obtain ⟨m, hm⟩ := Finite.surjective_of_injective hgi w
  have h1 := hg m
  rw [hm, hw] at h1
  cases h1

/- SKELETON · gs_stable
  1. Every reachable state satisfies the invariant (a `have` about every `t`, not only `s`):
       hinv : ∀ (t : State n), Reachable P t → Inv P t
     By induction on the run:                                                               R26
     The start is a computation (`simp [Inv, init]`). A step is milestone 3:
       hstep : Step P b✝ c✝, ih : Inv P b✝ ⊢ Inv P c✝
  2. Milestone 5 gives the first half of the goal. Second half: suppose `m` and `w` block, and take
     the assumption and the invariant of `s` apart:                                         R8
  3. The engagement of `m` says how far his counter is, and `w` is better, so he has
     asked `w` too:                                                                         R17
  4. So `w` has somebody at least as good as `m`, against the last part of the
     blocking pair:                                                                         R8, R17, R13
-/
-- BEGIN SPEC
theorem gs_stable {n : ℕ} (P : Prefs n) (s : State n) (hr : Reachable P s) (hs : Stuck P s) :
    StableMatching P s.fiance :=
-- END SPEC
  by
  have hinv : ∀ t, Reachable P t → Inv P t := by
    intro t ht
    induction ht with
    | refl => simp [Inv, init]
    | tail _ hstep ih => exact inv_step P _ _ ih hstep
  refine ⟨stuck_perfect P s (hinv s hr) hs, ?_⟩
  intro m w hb
  obtain ⟨hne, ⟨w', hw', hlt⟩, hbetter⟩ := hb
  obtain ⟨hinj, hasked, hup⟩ := hinv s hr
  have h1 := hasked m w' hw'
  obtain ⟨m', hm', hle⟩ := hup m w (lt_trans hlt h1)
  exact absurd (hbetter m' hm') (not_lt.mpr hle)

end H176

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Women only trade up: once asked, a woman is engaged for ever, to better and better men. So a man who
    is refused or left by `w` knows that she has, and will always have, somebody she ranks better. The
    invariant has to say this for every pair in which he asked her. Then try to finish `gs_stable` on
    paper with what you have: where do you use that a man is engaged to `w'`?
H2. The invariant also has to say that a man is engaged only to a woman he has asked. Milestone 1:
    R1 → R2, then R3 → R4 → R5 → R6 → R7. Milestone 3: `hnew` (milestone 1) is the only fact about the
    counters you need, `.mpr` for "engagement → counter" and `.mp` for "counter → engagement".
    Milestone 4: if `s.next m` is `n`, every woman was asked, so every woman is engaged; the map
    woman → fiancé is injective, so it reaches `m` (R19 → R20 → R21 → R23). Milestone 5: the same with the
    map man → woman, and R24 → R25 to show that no man is free.
H3. The three parts of `Inv P s`:
      `(∀ w w' m, s.fiance w = some m → s.fiance w' = some m → w = w') ∧`
      `(∀ m w, s.fiance w = some m → (mrank P m w : ℕ) < s.next m) ∧`
      `∀ m w, (mrank P m w : ℕ) < s.next m → ∃ m', s.fiance w = some m' ∧ P.wrank w m' ≤ P.wrank w m`
    Milestone 3 starts with `have hnew := asked_step P s m hk`, then
    `generalize P.mpref m ⟨s.next m, hk⟩ = w₀ at hnew ⊢` and `split_ifs with hacc`. Its hardest case, an old
    pair with `w = w₀`: `exact ⟨m, rfl, (hbetter m' hm').le.trans hle⟩`.
    Milestone 5: `exact hst _ (.propose m hm (free_has_next P s h m hm))`.
    `gs_stable`: `obtain ⟨m', hm', hle⟩ := hup m w (lt_trans hlt h1)`, where `h1 := hasked m w' hw'`.
-/
