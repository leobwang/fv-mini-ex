/- H131 | Vector clocks characterize happens-before | 1.5-2 h | distributed, event model, happens-before, vector clock, Pi.lt_def, Pi.sup_apply, Pi.single_apply, congrFun, Relation.TransGen, max_choice, Option.elim, strong induction, Nat.strong_induction_on, mathlib
GOAL
  Replicas of a database must know whether one update could have seen another (then the later one wins) or
  the two are concurrent (then there is a conflict to resolve). Vector clocks answer this exactly.
  `Fin n` names the `n` processes; event `(p, k)` is the `k`-th event of process `p`. In an execution `X`,
  `X.src f = some e` says that event `f` receives the message sent at event `e` (`none`: `f` receives
  nothing). `Step X e f`: `f` is the next event after `e` on the same process, or `f` receives `e`'s
  message. Happens-before, `HB X e f`, is a chain of one or more steps: only then can `e` have influenced `f`.
  A vector clock `V` gives each event a vector `V e : Fin n → ℕ` with one counter ("slot") per process. The
  rule `IsVC`: take, slot by slot, the larger of two vectors (`⊔`), that of the previous event on the
  process and that of the event whose message arrives (a missing one is the zero vector), then add 1 to the
  slot of the event's own process (`Pi.single e.1 1` is 1 in slot `e.1` and 0 elsewhere).
  On vectors `u < v` means: `u i ≤ v i` in every slot `i`, and `u i < v i` in at least one.
  Prove `HB X e f ↔ V e < V f`: comparing two vectors decides happens-before. (For Lamport's single
  number only `→` holds.)

GUIDE
  Entries R1–R32: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H131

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
-- The clock of the previous event on the same process; the zero vector for a process's first event.
def prevV {n : ℕ} (V : Ev n → Fin n → ℕ) : Ev n → Fin n → ℕ
  | (_, 0) => 0
  | (p, k + 1) => V (p, k)

-- The vector-clock rule: in every slot take the larger of the previous clock on this process and the
-- clock that arrives with the message (the zero vector if none arrives), then add 1 to the own slot.
def IsVC {n : ℕ} (X : Exec n) (V : Ev n → Fin n → ℕ) : Prop :=
  ∀ e, V e = (prevV V e ⊔ (X.src e).elim 0 V) + Pi.single e.1 1
-- END SPEC

/- SKELETON · rule_at   (milestone 1: used by all the others except `witness`)
  The rule `hV e` is an equation between two vectors. Read it in slot `i`.
  1. Both sides of `hV e` at `i`; call it h:                                             R1
       h : V e i = (prevV V e ⊔ (X.src e).elim 0 V + Pi.single e.1 1) i
  2. Evaluate the right side of h, from the outside in: `+`, then `⊔`, then `Pi.single`:  R2, R3, R4
     Now h is the goal.
-/
-- MILESTONE (optional: change or delete)
theorem rule_at {n : ℕ} (X : Exec n) (V : Ev n → Fin n → ℕ) (hV : IsVC X V) (e : Ev n) (i : Fin n) :
    V e i = max (prevV V e i) ((X.src e).elim 0 V i) + if i = e.1 then 1 else 0 := by
  have h := congrFun (hV e) i
  rw [Pi.add_apply, Pi.sup_apply, Pi.single_apply] at h
  exact h

/- SKELETON · step_lt   (milestone 2: used by the main theorem, direction →)
  1. First, as a fact `hle`: the later event takes a maximum that includes the earlier vector.
       hle : ∀ i, V e i ≤ max (prevV V f i) ((X.src f).elim 0 V i)
     a. Name the slot, then one goal per kind of step:                                   intro i, R5
        Checkpoint: case loc `⊢ V (p, k) i ≤ max (prevV V (p, k + 1) i) ((X.src (p, k + 1)).elim 0 V i)`,
        case msg `h : X.src f = some e`, with the same goal as before.
     b. Case loc: `prevV V (p, k + 1) i` computes to `V (p, k) i`, the left part:          R7
     c. Case msg: put the sender into the goal, then it is the right part:               R6 → R7
        Checkpoint (after R6): `⊢ V e i ≤ max (prevV V f i) (V e i)`.
  2. Unfold `<` and `≤` on vectors, then split the `∧`:                                  R8, constructor
       ⊢ ∀ (i : Fin n), V e i ≤ V f i
       ⊢ ∃ i, V e i < V f i
  3. First goal: `intro i`, add milestone 1 for `f` at `i` and `hle i`; the rest is
     arithmetic with a `max`:                                                            have, R10
  4. Second goal: which slot must grow? Give it, add the same two facts at that slot,
     evaluate the `if`, and finish as before:                                            refine, R9, R10
-/
-- MILESTONE (optional: change or delete)
theorem step_lt {n : ℕ} (X : Exec n) (V : Ev n → Fin n → ℕ) (hV : IsVC X V) {e f : Ev n}
    (h : Step X e f) : V e < V f := by
  have hle : ∀ i, V e i ≤ max (prevV V f i) ((X.src f).elim 0 V i) := by
    intro i
    cases h with
    | loc p k => exact le_max_left _ _
    | msg _ _ h =>
      rw [h, Option.elim_some]
      exact le_max_right _ _
  rw [Pi.lt_def, Pi.le_def]
  constructor
  · intro i
    have hf := rule_at X V hV f i
    have hi := hle i
    omega
  · refine ⟨f.1, ?_⟩
    have hf := rule_at X V hV f f.1
    have hi := hle f.1
    rw [if_pos rfl] at hf
    omega

/- SKELETON · same_process   (milestone 3: used by the main theorem, direction ←)
  1. Induct on the later index `k'`:                                                     R11
     Checkpoint: case zero `h : k < 0`; case succ
     `ih : k < m → HB X (p, k) (p, m) ∧ V (p, k) p < V (p, m) p, h : k < m + 1`.
  2. Case zero: `h` is impossible:                                                       R10
  3. Case succ: first the last step alone, as a fact:
       hs : V (p, m) p < V (p, m + 1) p
     Milestone 1 for the event `(p, m + 1)` at slot `p`; evaluate the `if`, then `prevV`;
     finish by arithmetic:                                                               R9 → R12 → R10
  4. `h` says that `k` is before `m`, or is `m`:                                          R13
     a. before `m`: use `ih`, add one step at the end of the chain, and join the two
        inequalities:                                                                    R17, R14 with R15, R16
     b. equal to `m` (Lean then writes `k` for `m`): a chain of one step, and `hs`:       R14 with R15
-/
-- MILESTONE (optional: change or delete)
theorem same_process {n : ℕ} (X : Exec n) (V : Ev n → Fin n → ℕ) (hV : IsVC X V) (p : Fin n)
    {k k' : ℕ} (h : k < k') : HB X (p, k) (p, k') ∧ V (p, k) p < V (p, k') p := by
  induction k' with
  | zero => omega
  | succ m ih =>
    have hs : V (p, m) p < V (p, m + 1) p := by
      have hf := rule_at X V hV (p, m + 1) p
      rw [if_pos rfl] at hf
      simp only [prevV] at hf
      omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hm | rfl
    · obtain ⟨h₁, h₂⟩ := ih hm
      exact ⟨h₁.tail (Step.loc p m), lt_trans h₂ hs⟩
    · exact ⟨Relation.TransGen.single (Step.loc p k), hs⟩

/- SKELETON · source_step   (milestone 4: used by `witness`)
  Only process `p` adds 1 to slot `p`. An event `f` of another process copied its slot `p` from an event
  one step earlier. Find that event.
  1. Milestone 1 for `f` at slot `p`; the `if` is false, so nothing is added:              R9
       hf : V f p = max (prevV V f p) ((X.src f).elim 0 V p)
     Rewrite with it in `h` and in the goal:                                             R18
  2. The maximum is one of its two parts; rewrite with that too:                         R19, R18
  3. First part, the previous event. Split `f` into its process `q` and index, and the index into `0`
     and `m + 1`:                                                                        R20, R21
     Checkpoint: case zero `h : 0 < prevV V (q, 0) p`;
     case succ `⊢ ∃ g, Step X g (q, m + 1) ∧ V g p = prevV V (q, m + 1) p`.
       zero: `h` says `0 < 0`:                                                           R22
       succ: give the event, the step and the equation, which holds by computation:      R23, R15
  4. Second part, the message. Is there one? Keep the answer as an equation `hsrc`:      R24
     Checkpoint: case none `⊢ ∃ g, Step X g f ∧ V g p = none.elim 0 V p`;
     case some `hsrc : X.src f = some g ⊢ ∃ g_1, Step X g_1 f ∧ V g_1 p = (some g).elim 0 V p`.
       none: rewrite `h` with `hsrc`; it says `0 < 0`:                                    rw, R22
       some: give the event, the step and the equation:                                  R23, R15
-/
-- MILESTONE (optional: change or delete)
theorem source_step {n : ℕ} (X : Exec n) (V : Ev n → Fin n → ℕ) (hV : IsVC X V) {p : Fin n}
    {f : Ev n} (hp : p ≠ f.1) (h : 0 < V f p) : ∃ g, Step X g f ∧ V g p = V f p := by
  have hf := rule_at X V hV f p
  rw [if_neg hp, add_zero] at hf
  rw [hf] at h ⊢
  rcases max_choice (prevV V f p) ((X.src f).elim 0 V p) with hm | hm
  · rw [hm] at h ⊢
    obtain ⟨q, m⟩ := f
    cases m with
    | zero => simp [prevV] at h
    | succ m => exact ⟨(q, m), Step.loc q m, rfl⟩
  · rw [hm] at h ⊢
    cases hsrc : X.src f with
    | none =>
      rw [hsrc] at h
      simp at h
    | some g => exact ⟨g, Step.msg g f hsrc, rfl⟩

/- SKELETON · witness   (milestone 5: used by the main theorem, direction ←)
  A nonzero slot `p` of `V f` is a number that some event `(p, k)` gave itself, and that number reached `f`
  through a chain. Walk back from `f` with milestone 4 until you are on process `p`. Each step back
  lowers the time stamp `X.time`, so the walk ends.
  1. Strong induction on `X.time f`, for every `f` at once:                              R25
     Checkpoint:
       ih : ∀ m < t, ∀ {f : Ev n}, 0 < V f p → X.time f = m →
              ∃ k, V (p, k) p = V f p ∧ ((p, k) = f ∨ HB X (p, k) f)
       h : 0 < V f p, ht : X.time f = t
  2. Is `f` on process `p`?                                                              R26
  3. Yes: replace `p` by `f.1` everywhere; `f` itself is the event, with `k := f.2`. The
     last part of the goal is an `∨`; here its left side holds:                          R26, R23 with R27
  4. No: milestone 4 gives `g` with `hs : Step X g f` and `hg : V g p = V f p`:            R17
     a. `g` is earlier. Look at the kind of step; `X.time_local` and `X.time_msg` say it:  R5
          hlt : X.time g < X.time f
        `ih` wants `X.time g < t`: rewrite hlt with `ht`.
     b. Turn `V f p` into `V g p` in `h` and in the goal (`hg` from right to left, `←`),
        and apply `ih` to `g`:                                                           R18, R17
          hk : V (p, k) p = V g p, hb : (p, k) = g ∨ HB X (p, k) g
     c. The same `k` works for `f`. Give it with hk, and choose the right side of `∨`:    R27
        Checkpoint: `⊢ HB X (p, k) f`.
        Two cases for `hb`; in both, put the step `hs` at the end:                       R28, R14
-/
-- MILESTONE (optional: change or delete)
theorem witness {n : ℕ} (X : Exec n) (V : Ev n → Fin n → ℕ) (hV : IsVC X V) {p : Fin n} {f : Ev n}
    (h : 0 < V f p) : ∃ k, V (p, k) p = V f p ∧ ((p, k) = f ∨ HB X (p, k) f) := by
  -- WHY: `generalizing f`, because the induction hypothesis is used for the earlier event `g`.
  induction ht : X.time f using Nat.strong_induction_on generalizing f with
  | _ t ih =>
    by_cases hp : p = f.1
    · subst hp
      exact ⟨f.2, rfl, Or.inl rfl⟩
    · obtain ⟨g, hs, hg⟩ := source_step X V hV hp h
      have hlt : X.time g < X.time f := by
        cases hs with
        | loc q m => exact X.time_local q m
        | msg _ _ hsrc => exact X.time_msg g f hsrc
      rw [ht] at hlt
      rw [← hg] at h ⊢
      obtain ⟨k, hk, hb⟩ := ih (X.time g) hlt h rfl
      refine ⟨k, hk, Or.inr ?_⟩
      rcases hb with rfl | hb
      · exact Relation.TransGen.single hs
      · exact hb.tail hs

/- SKELETON · hb_iff_clock_lt
  Prove milestones 1, 2, 3 and 5 first (5 needs 4). The statement ends in `:=`: start the proof with `by`.
  1. Split the `↔`:                                                                      constructor
  2. Direction →. Induct on the chain; each step raises the vector (milestone 2):        R29, R16
     Checkpoint: case single `hs : Step X e b✝ ⊢ V e < V b✝`,
     case tail `hs : Step X b✝ c✝, ih : V e < V b✝ ⊢ V e < V c✝`.
  3. Direction ←. Split `e` into process `p` and index `k`. Only slot `p` is needed:      R20
       hle : V (p, k) p ≤ V f p            from `h : V (p, k) < V f`                       R30
       hpos : 0 < V (p, k) p               from milestone 1, as in `same_process`          R9 → R10
  4. Milestone 5 for `f` at slot `p`. Prove its premise first, as a fact with a name:
       hf : 0 < V f p              from hpos and hle                                       R10
     then take the milestone applied to hf apart:                                          R17
       hk : V (p, k') p = V f p, hb : (p, k') = f ∨ HB X (p, k') f
  5. Compare the indices `k` and `k'`; three cases:                                       R31
       k < k'   milestone 3 leads from `(p, k)` to `(p, k')`, and hb leads on to `f`:       R28, R14
       k = k'   either `hb` is the chain, or `f` is `(p, k)` and h is impossible:           R28, R32
                  h : V (p, k) < V (p, k)
       k' < k   milestone 3 gives `V (p, k') p < V (p, k) p`, against hk and hle:          R10
-/
-- BEGIN SPEC
theorem hb_iff_clock_lt {n : ℕ} (X : Exec n) (V : Ev n → Fin n → ℕ) (hV : IsVC X V) (e f : Ev n) :
    HB X e f ↔ V e < V f :=
-- END SPEC
  by
    constructor
    · intro h
      induction h with
      | single hs => exact step_lt X V hV hs
      | tail _ hs ih => exact lt_trans ih (step_lt X V hV hs)
    · intro h
      obtain ⟨p, k⟩ := e
      have hle : V (p, k) p ≤ V f p := h.le p
      have hpos : 0 < V (p, k) p := by
        have he := rule_at X V hV (p, k) p
        rw [if_pos rfl] at he
        omega
      have hf : 0 < V f p := by omega
      obtain ⟨k', hk, hb⟩ := witness X V hV hf
      rcases lt_trichotomy k k' with hlt | rfl | hgt
      · have h₁ := (same_process X V hV p hlt).1
        rcases hb with rfl | hb
        · exact h₁
        · exact h₁.trans hb
      · rcases hb with rfl | hb
        · exact absurd h (lt_irrefl _)
        · exact hb
      · have h₂ := (same_process X V hV p hgt).2
        omega

end H131

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. → is Lamport's argument, once per slot: one step never lowers a slot, and it raises the slot of the
    process that takes the step. ← needs only slot `p := e.1`. Nobody but process `p` ever adds 1 there, so
    the number `V f p` was first written by some event `(p, k')`, and it reached `f` along a chain. On
    process `p` this number grows with every event, so `V e p ≤ V f p` puts `e` at or before `(p, k')`.
H2. `rule_at`: `congrFun (hV e) i` (R1), then `Pi.add_apply`, `Pi.sup_apply`, `Pi.single_apply` (R2–R4).
    `step_lt`: `le_max_left`, `le_max_right` (R7), `rw [Pi.lt_def, Pi.le_def]` (R8), the slot `f.1`.
    `same_process`: `induction k' with` (R11), `rule_at X V hV (p, m + 1) p`, `h₁.tail` (R14).
    `source_step`: `max_choice` (R19), then the previous event `(q, m)` or the sender `g` (R23).
    `witness`: `induction ht : X.time f using Nat.strong_induction_on generalizing f with` (R25),
    `by_cases hp : p = f.1` (R26), and `source_step` when it is not; `Or.inl` or `Or.inr` for the `∨` in
    the goal (R27). The theorem: `h.le p` with its type written out (R30), `witness`,
    `lt_trichotomy k k'` (R31).
H3. `step_lt`, second goal: `refine ⟨f.1, ?_⟩`, `have hf := rule_at X V hV f f.1`, `have hi := hle f.1`,
    `rw [if_pos rfl] at hf`, `omega`.
    `source_step`: `rw [if_neg hp, add_zero] at hf`, `rw [hf] at h ⊢`,
    `rcases max_choice (prevV V f p) ((X.src f).elim 0 V p) with hm | hm`, `rw [hm] at h ⊢` in each case;
    the witnesses are `⟨(q, m), Step.loc q m, rfl⟩` and `⟨g, Step.msg g f hsrc, rfl⟩`.
    `witness`: `⟨f.2, rfl, Or.inl rfl⟩` when `f` is on process `p`. Otherwise, after
    `obtain ⟨g, hs, hg⟩ := source_step X V hV hp h`: `rw [ht] at hlt`, `rw [← hg] at h ⊢`,
    `obtain ⟨k, hk, hb⟩ := ih (X.time g) hlt h rfl`, `refine ⟨k, hk, Or.inr ?_⟩`, then
    `Relation.TransGen.single hs` or `hb.tail hs`.
    The theorem, ←: `have hle : V (p, k) p ≤ V f p := h.le p`, `have hf : 0 < V f p := by omega`, then
    `obtain ⟨k', hk, hb⟩ := witness X V hV hf`; for `k < k'` the chain is
    `(same_process X V hV p hlt).1`, followed by `.trans hb` if `hb` is a chain.
-/
