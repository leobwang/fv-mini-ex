/- H204 | PTX message passing: release/acquire at GPU scope | 1.5-2 h | PTX memory model, release/acquire, scopes, litmus test, view semantics, inductive step relation, Relation.ReflTransGen, inductive invariant, structure update, getElem?, rcases, mathlib
GOAL
  MP litmus in a PTX subset: T0 `st [data],1; st.release [flag],1`, T1 `ld.acquire r1,[flag]; ld r2,[data]`.
  With `c.sync` (release + acquire + a scope covering both threads), every reachable state (`ReflTransGen
  (Step c) init`) with T1 done and r1 = 1 has r2 = 1; without it, both done, r1 = 1, r2 = 0 is reachable.

GUIDE
  Entries R1–R22: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H204

/- The model (frozen below).
  The message-passing (MP) litmus test in a named subset of the PTX memory model: 2 threads,
  2 global locations `data` and `flag` (both 0 at launch), weak `st`/`ld` on data, and on flag
  `st.relaxed` or `st.release` against `ld.relaxed` or `ld.acquire`, both with one scope `.cta` or
  `.gpu`, plus a bit `sameCTA` (are T0 and T1 in one thread block). Out of the subset: fences, RMWs,
  `.sys`, proxies, more threads, and PTX's data-race rules for the weak accesses.
    T0:  st [data], 1;              st{.release} [flag], 1;
    T1:  ld{.acquire} r1, [flag];   ld r2, [data];
  Semantics (view-based): memory is a list `msgs` of messages and a message's timestamp is its
  index; a store appends one; a thread's view `View = Loc → ℕ` gives, per location, the oldest
  timestamp it may still read; each message carries its writer's view, and the flag load `join`s
  (pointwise max) that view into T1's iff `c.sync = rel && acq && (scope = gpu || sameCTA)`.
  `Step c s s'` is one instruction of either thread; `Relation.ReflTransGen (Step c) init s` says s
  is reachable (zero or more steps). pc0, pc1 count the executed instructions of T0, T1.
-/
-- BEGIN SPEC
-- The two global-memory locations of the litmus test, `[data]` and `[flag]`.
inductive Loc where
  | data
  | flag
  deriving DecidableEq

-- The scope qualifier of the two flag operations, `.cta` or `.gpu` (`.sys` is not in the subset).
inductive Scope where
  | cta
  | gpu
  deriving DecidableEq

-- One configuration of the test. T0's second line is `st.release.<scope>` if `rel`, else
-- `st.relaxed.<scope>`; T1's first line is `ld.acquire.<scope>` if `acq`, else
-- `ld.relaxed.<scope>`. `sameCTA`: T0 and T1 run in the same CTA (thread block).
structure Cfg where
  rel : Bool
  acq : Bool
  scope : Scope
  sameCTA : Bool

-- The release store and the acquire load synchronize: both are annotated, and their scope covers
-- both threads (`.gpu` always does, `.cta` only inside one CTA). This Bool approximates PTX's
-- "morally strong" release/acquire pattern.
def Cfg.sync (c : Cfg) : Bool :=
  c.rel && c.acq && (c.scope == Scope.gpu || c.sameCTA)

-- A thread's view: for each location, the oldest timestamp the thread may still read there.
abbrev View := Loc → ℕ

-- Pointwise maximum of two views: what an acquiring reader learns from the released view.
def join (a b : View) : View := fun l => max (a l) (b l)

-- A message in memory: the location and value of a store, and the view of the thread that wrote
-- it (only a synchronizing pair reads it; `Cfg.sync` requires `rel`, so a relaxed store's view is
-- never used).
structure Msg where
  loc : Loc
  val : ℕ
  view : View

-- The machine state. `msgs[t]?` is the message with timestamp t. `pc0`, `pc1`: instructions
-- executed by T0, T1. `v0`, `v1`: their views. `r1`, `r2`: T1's registers.
structure St where
  msgs : List Msg
  pc0 : ℕ
  pc1 : ℕ
  v0 : View
  v1 : View
  r1 : ℕ
  r2 : ℕ

-- Launch: the initial stores `data = 0` (timestamp 0) and `flag = 0` (timestamp 1), all views 0.
def init : St where
  msgs := [⟨.data, 0, fun _ => 0⟩, ⟨.flag, 0, fun _ => 0⟩]
  pc0 := 0
  pc1 := 0
  v0 := fun _ => 0
  v1 := fun _ => 0
  r1 := 0
  r2 := 0

-- One instruction of one thread. A store appends its message (timestamp `msgs.length`) and moves
-- the writer's view there; a load reads any message `m` of its location whose timestamp t is at
-- or after the reader's view, and moves the reader's view to t.
inductive Step (c : Cfg) : St → St → Prop where
  -- T0 line 1, `st.u32 [data], 1;` (weak).
  | stData (s : St) (h : s.pc0 = 0) :
      Step c s { s with
        msgs := s.msgs ++ [⟨.data, 1, Function.update s.v0 .data s.msgs.length⟩]
        v0 := Function.update s.v0 .data s.msgs.length
        pc0 := 1 }
  -- T0 line 2, `st.release.gpu.u32 [flag], 1;` (or `.relaxed`, or `.cta`): carries T0's view.
  | stFlag (s : St) (h : s.pc0 = 1) :
      Step c s { s with
        msgs := s.msgs ++ [⟨.flag, 1, Function.update s.v0 .flag s.msgs.length⟩]
        v0 := Function.update s.v0 .flag s.msgs.length
        pc0 := 2 }
  -- T1 line 1, `ld.acquire.gpu.u32 r1, [flag];` (or `.relaxed`, or `.cta`): joins m's view iff sync.
  | ldFlag (s : St) (t : ℕ) (m : Msg) (h : s.pc1 = 0) (hm : s.msgs[t]? = some m)
      (hloc : m.loc = .flag) (hv : s.v1 .flag ≤ t) :
      Step c s { s with
        v1 := if c.sync then join (Function.update s.v1 .flag t) m.view
              else Function.update s.v1 .flag t
        r1 := m.val
        pc1 := 1 }
  -- T1 line 2, `ld.u32 r2, [data];` (weak).
  | ldData (s : St) (t : ℕ) (m : Msg) (h : s.pc1 = 1) (hm : s.msgs[t]? = some m)
      (hloc : m.loc = .data) (hv : s.v1 .data ≤ t) :
      Step c s { s with
        v1 := Function.update s.v1 .data t
        r2 := m.val
        pc1 := 2 }
-- END SPEC

/- SKELETON · msg_snoc   (milestone 1: used by inv_step for the two stores)
  A message of `l ++ [a]` is a message of `l`, or it is `a`, at timestamp `l.length`.
  1. Index into an append → an `if` on `t < l.length` (in h):                  R1
  2. Split that `if`: two goals, with hlt : t < l.length or ¬…:                R2
  3. First goal: h is the left disjunct:                                       R3
  4. Second goal: index into the one-element list → an `if` on
     `t - l.length = 0`:                                                       R4
     split it; the `none = some m` branch closes by itself:                    R2
  5. `some a = some m`: substitute, then the right disjunct, with
     `t = l.length` from hlt and the `if` fact by linear arithmetic:           R5, R3, R6
-/
-- MILESTONE (optional: change or delete)
theorem msg_snoc {l : List Msg} {a m : Msg} {t : ℕ} (h : (l ++ [a])[t]? = some m) :
    l[t]? = some m ∨ (t = l.length ∧ m = a) := by
  rw [List.getElem?_append] at h
  split_ifs at h with hlt
  · exact Or.inl h
  · rw [List.getElem?_singleton] at h
    split_ifs at h with h0
    cases h
    exact Or.inr ⟨by omega, rfl⟩

/- SKELETON · Inv   (milestone 2: the inductive invariant; replace `sorry` by a conjunction)
  It must hold at `init` (inv_init), survive every `Step` (inv_step), and give the outcome
  (inv_safe). Six conjuncts with these roles work, in this order (other choices work too):
    a. memory: a lower bound on the list's length (only so that T0's data store
       lands at a timestamp past the two launch messages; contents not needed);
    b. memory: what the data messages T0 wrote hold;
    c. memory: what the flag message T0 wrote tells a reader about `data`;
    d. T0: what T0's own view of `data` is once its data store is done;
    e. T1: what T1's view of `data` is after it synchronized on the flag;
    f. T1: the outcome itself, once T1 is done (inv_safe reads it off).
  Each conjunct's guard and bound are yours to find: the memory table in cheatsheet Part 2 shows
  what they must describe, and inv_step tells you when one is too weak.
-/
-- MILESTONE (optional: change or delete; inv_init, inv_step and inv_safe use Inv)
def Inv (c : Cfg) (s : St) : Prop :=
  2 ≤ s.msgs.length ∧
  (∀ (t : ℕ) (m : Msg), s.msgs[t]? = some m → m.loc = .data → 2 ≤ t → m.val = 1) ∧
  (∀ (t : ℕ) (m : Msg), s.msgs[t]? = some m → m.loc = .flag → m.val = 1 → 2 ≤ m.view .data) ∧
  (s.pc0 = 1 → 2 ≤ s.v0 .data) ∧
  (c.sync → s.pc1 = 1 → s.r1 = 1 → 2 ≤ s.v1 .data) ∧
  (c.sync → s.pc1 = 2 → s.r1 = 1 → s.r2 = 1)

/- SKELETON · inv_init   (milestone 3)
  1. Unfold Inv (optional: `refine` sees through it; only for readable goals):  R7
  2. Split the conjunction; the conjuncts about lengths, pcs and views of
     `init` close with `simp [init]`:                                          refine ⟨…⟩
  3. b: introduce t, m and the facts; b's guard puts t past the end of
     `init.msgs`, so the index is `none`; `none = some m` closes the goal:     R8, R5
  4. c: case on t = 0, t = 1, t + 2:                                           R9
     evaluate the index in each (the t + 2 case closes):                       simp [init] at hm
     substitute m, then the location (t = 0) or the value (t = 1) is wrong:    R10, R11
-/
-- MILESTONE (optional: change or delete)
theorem inv_init (c : Cfg) : Inv c init := by
  dsimp only [Inv]
  refine ⟨by simp [init], ?_, ?_, by simp [init], by simp [init], by simp [init]⟩
  · intro t m hm hloc ht
    -- WHY: `init.msgs` has length 2, so index t ≥ 2 is `none`, and `none = some m` is impossible.
    rw [List.getElem?_eq_none (by simp [init]; omega)] at hm
    cases hm
  · intro t m hm hloc hv
    rcases t with _ | _ | t
    all_goals simp [init] at hm
    · subst hm; simp at hloc
    · subst hm; simp at hv

/- SKELETON · inv_step   (milestone 4)
  Prove msg_snoc first.
  1. Split hs into its six conjuncts:                                           R12
  2. One goal per instruction (the constructors of `Step`):                    R13
  3. In each: unfold Inv and reduce the `{ … }.field` projections of the new
     state (optional, only for readable goals: `refine` and `exact` see
     through both), then give the unchanged conjuncts and `?_` for the rest:   R7, refine ⟨…⟩
  4. stData, stFlag (b, c): introduce t, m and the facts; split hm with
     milestone 1 into "old message" | "the new one" (substituted):             R14
       old: the old conjunct; new: its location or value decides it     R11, rfl, hv0 (by omega)
       (`by omega` proves d's guard from hpc : s.pc0 = 1, whatever pc0 guard
       you chose; plain `hv0 hpc` only when the guard is exactly `s.pc0 = 1`)
     a and d: `simp`/`omega` with hlen (the new length is `s.msgs.length + 1`);
     in stFlag, d is `simp` when its guard is false at pc0 = 2, else hv0 again.
  5. ldFlag (e): under sync the new view is a `join`; take the `if` branch,
     then bound the data view of m by c:                                       R15, R16
  6. ldData (f): the message read has timestamp t at or past T1's data view,
     which e bounds, so b gives its value:                                     R17
  7. In each load case, the other T1 conjunct (f for ldFlag, e for ldData)
     is vacuous: its pc premise is false at the new pc:                        simp
-/
-- MILESTONE (optional: change or delete)
theorem inv_step (c : Cfg) (s s' : St) (hs : Inv c s) (h : Step c s s') : Inv c s' := by
  obtain ⟨hlen, hdata, hflag, hv0, hv1, hr2⟩ := hs
  cases h with
  | stData hpc =>
    -- WHY: optional; it shows `{ s with … }.pc1` as `s.pc1`, the form hv1 and hr2 are stated in.
    dsimp only [Inv]
    refine ⟨by simp; omega, ?_, ?_, fun _ => by simpa using hlen, hv1, hr2⟩
    · intro t m hm hloc ht
      rcases msg_snoc hm with hm | ⟨rfl, rfl⟩
      · exact hdata t m hm hloc ht
      · rfl
    · intro t m hm hloc hv
      rcases msg_snoc hm with hm | ⟨rfl, rfl⟩
      · exact hflag t m hm hloc hv
      · simp at hloc
  | stFlag hpc =>
    dsimp only [Inv]
    refine ⟨by simp; omega, ?_, ?_, by simp, hv1, hr2⟩
    · intro t m hm hloc ht
      rcases msg_snoc hm with hm | ⟨rfl, rfl⟩
      · exact hdata t m hm hloc ht
      · simp at hloc
    · intro t m hm hloc hv
      rcases msg_snoc hm with hm | ⟨rfl, rfl⟩
      · exact hflag t m hm hloc hv
      -- WHY: the new flag message carries T0's view, whose data entry is ≥ 2 by d;
      -- `by omega` derives d's guard from hpc : s.pc0 = 1.
      · simpa using hv0 (by omega)
  | ldFlag t m hpc hm hloc hv =>
    dsimp only [Inv]
    refine ⟨hlen, hdata, hflag, hv0, ?_, by simp⟩
    intro hc _ hr1
    rw [if_pos hc]
    exact le_max_of_le_right (hflag t m hm hloc hr1)
  | ldData t m hpc hm hloc hv =>
    dsimp only [Inv]
    refine ⟨hlen, hdata, hflag, hv0, by simp, ?_⟩
    intro hc _ hr1
    exact hdata t m hm hloc (le_trans (hv1 hc hpc hr1) hv)

/- SKELETON · inv_safe   (milestone 5)
  1. Take conjunct f out of hs and apply it to hc, h1, hr1:                    R18
-/
-- MILESTONE (optional: change or delete)
theorem inv_safe (c : Cfg) (s : St) (hs : Inv c s) (hc : c.sync = true) (h1 : s.pc1 = 2)
    (hr1 : s.r1 = 1) : s.r2 = 1 := by
  exact hs.2.2.2.2.2 hc h1 hr1

/- SKELETON · mp_safe
  Prove milestones 2–5 first.
  1. Show `Inv c s` first, in a `have`:                                         have hinv : Inv c s := by …
  2. Inside it, drop h1 and hr1, or the induction drags them into ih:          R19
  3. Induction on the run: `refl` is inv_init, `tail` is inv_step with ih:     R20
  4. inv_safe with hinv; the result closes the goal:                           exact inv_safe …
-/
-- BEGIN SPEC
theorem mp_safe (c : Cfg) (hc : c.sync = true) (s : St)
    (hs : Relation.ReflTransGen (Step c) init s) (h1 : s.pc1 = 2) (hr1 : s.r1 = 1) :
    s.r2 = 1 :=
-- END SPEC
  by
    have hinv : Inv c s := by
      -- WHY: h1 and hr1 mention s; left in context, `induction` would add them to ih's premises.
      clear h1 hr1
      induction hs with
      | refl => exact inv_init c
      | tail _ hstep ih => exact inv_step c _ _ ih hstep
    exact inv_safe c s hinv hc h1 hr1

/- SKELETON · mp_weak
  The witness: stData; stFlag; ldFlag reading timestamp 3 (flag = 1); ldData reading
  timestamp 0 (the launch's data = 0). Without sync, the flag load does not raise T1's data view.
  1. Give the final state as `_` and the run as one term, first step innermost:
     `.tail (… (.tail .refl (.stData _ rfl)) …) (.ldData _ 0 _ rfl rfl rfl ?_)`;
     `rfl` proves each pc, index and location fact, `(by decide)` the flag
     view bound (it runs after the `_` states are filled in, so it sees a
     closed ℕ comparison); the four outcome facts are `rfl` too:               R21
  2. One goal left: T1's data view ≤ 0 after a flag load without sync;
     `simp` with hc and init evaluates the `if` and the views:                 R22
-/
-- BEGIN SPEC
theorem mp_weak (c : Cfg) (hc : c.sync = false) :
    ∃ s, Relation.ReflTransGen (Step c) init s ∧ s.pc0 = 2 ∧ s.pc1 = 2 ∧ s.r1 = 1 ∧ s.r2 = 0 :=
-- END SPEC
  by
    refine ⟨_, .tail (.tail (.tail (.tail .refl (.stData _ rfl)) (.stFlag _ rfl))
      (.ldFlag _ 3 _ rfl rfl rfl (by decide))) (.ldData _ 0 _ rfl rfl rfl ?_), rfl, rfl, rfl, rfl⟩
    simp [hc, init]

end H204

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Safety is an invariant argument: define `Inv`, prove it at `init` and across one `Step`, and
    read the outcome off it. The key facts: the only flag message holding 1 was written after the
    data store, so it carries a data view ≥ 2; under sync T1 adopts that view; and every data message
    at timestamp ≥ 2 holds 1. For mp_weak, write down the four steps of the bad execution.
H2. inv_step is `cases h with | stData hpc => … | stFlag hpc => … | ldFlag t m hpc hm hloc hv => …
    | ldData t m hpc hm hloc hv => …`, each starting `dsimp only [Inv]` and `refine ⟨…⟩`. A message
    of the appended list is old or new: msg_snoc, via `List.getElem?_append`, `split_ifs at h`,
    `List.getElem?_singleton`. mp_safe: `clear h1 hr1` before `induction hs with | refl => … | tail
    _ hstep ih => …`.
H3. Inv c s :=
      2 ≤ s.msgs.length ∧
      (∀ (t : ℕ) (m : Msg), s.msgs[t]? = some m → m.loc = .data → 2 ≤ t → m.val = 1) ∧
      (∀ (t : ℕ) (m : Msg), s.msgs[t]? = some m → m.loc = .flag → m.val = 1 → 2 ≤ m.view .data) ∧
      (s.pc0 = 1 → 2 ≤ s.v0 .data) ∧
      (c.sync → s.pc1 = 1 → s.r1 = 1 → 2 ≤ s.v1 .data) ∧
      (c.sync → s.pc1 = 2 → s.r1 = 1 → s.r2 = 1)
    ldFlag case, the key line after `rw [if_pos hc]`: `exact le_max_of_le_right (hflag t m hm hloc hr1)`.
    ldData case: `le_trans` of conjunct e and `hv` gives the premise `2 ≤ t` of conjunct b.
    mp_weak: the two loads are `.ldFlag _ 3 _ rfl rfl rfl (by decide)` and `.ldData _ 0 _ rfl rfl rfl ?_`;
    the `?_` is closed by `simp [hc, init]`.
-/
