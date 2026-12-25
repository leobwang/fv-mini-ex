/- H135 | A single-server register is linearizable | 1.5-2 h | distributed, linearizability, linearization point, register, protocol, state machine, ghost log, finding an inductive invariant, Relation.ReflTransGen, induction, List.Perm, List.count, List.Pairwise, List.filterMap, Function.update, grind, omega, mathlib
GOAL
  One server holds a register, a natural number that is at first 0. Clients `Fin c = {0, …, c-1}` write
  it and read it. Each operation takes three atomic steps of `Next`: the client calls it (`invoke`), the
  server executes it (`apply`), the client gets the answer (`respond`). Steps of different clients
  interleave in any order, so operations overlap. The two waits model messages: a request or an answer
  may be delayed forever, and a crashed client just takes no more steps. The server never crashes.
  Every step advances the clock `time` by one. In a state `s : St c`, `s.hist` lists the answered
  operations, each a record `Rec` with its call time `inv` and its answer time `res`. `pending s.status`
  lists the operations that the server has executed but not yet answered (`res = none`). `Reachable s`:
  finitely many steps (`Relation.ReflTransGen Next`) lead to `s` from a state satisfying `Init`.
  `Linearizable h`: the operations of `h` can be put in one order in which each read returns the last
  value written before it (`legal 0`: start at 0), and an operation answered before another one was called
  (`precedes`) is never placed after it.
  Prove that `s.hist ++ pending s.status` is linearizable in every reachable state `s`. (A call that the
  server has not executed yet had no effect, so the definition of linearizability allows leaving it out.)
  So to its clients the server looks like a register on which every operation happens at one instant,
  between its call and its answer. You also find the inductive invariant `Inv` that proves it.

GUIDE
  Entries R1–R27: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each hole below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H135

-- BEGIN SPEC
-- What the history records of an operation: a write of `v`, or a read that returned `v`.
inductive Op
  | wr (v : ℕ)
  | rd (v : ℕ)
  deriving DecidableEq

-- One operation: its number, what it did, when it was called, and when it was answered
-- (`none`: the server has executed it, but the client has no answer yet).
structure Rec where
  id : ℕ
  op : Op
  inv : ℕ
  res : Option ℕ
  deriving DecidableEq

-- `a` was answered before `b` was called. An unanswered operation precedes nothing.
def precedes (a b : Rec) : Prop := ∃ t, a.res = some t ∧ t < b.inv

-- Run the operations one at a time on a register that holds `x`: does every read return the value
-- that the register holds at that moment?
def legal : ℕ → List Rec → Bool
  | _, [] => true
  | x, r :: rs =>
    match r.op with
    | .wr v => legal v rs
    | .rd v => v == x && legal x rs

-- Some order `σ` of the operations of `h` never puts `a` before `b` when `b` precedes `a`, and is
-- legal from the initial value 0. (`σ.Perm h`: `σ` is a reordering of `h`.)
def Linearizable (h : List Rec) : Prop :=
  ∃ σ : List Rec, σ.Perm h ∧ σ.Pairwise (fun a b => ¬ precedes b a) ∧ legal 0 σ = true

-- What a client asks for. A read does not know its value yet.
inductive Req
  | write (v : ℕ)
  | read

-- The server executes a request on a register that holds `x`: the new content, and what was done.
def serve (x : ℕ) : Req → ℕ × Op
  | .write v => (v, .wr v)
  | .read => (x, .rd x)

-- A client has no operation open; or its request `q`, called at time `inv`, is on the way to the
-- server; or the server has executed it as `op`, and the answer is on the way back.
inductive Status
  | idle
  | waiting (id : ℕ) (q : Req) (inv : ℕ)
  | applied (id : ℕ) (op : Op) (inv : ℕ)

-- `reg`: the server's register. `time`: a clock that advances by one on every step, from any start
-- value. `nextId`: the next unused number. `hist`: the answered operations. `status i`: what client
-- `i` is doing.
structure St (c : ℕ) where
  reg : ℕ
  time : ℕ
  nextId : ℕ
  hist : List Rec
  status : Fin c → Status

-- Initially the register holds 0, nothing was called, and every client is idle.
def Init {c : ℕ} (s : St c) : Prop :=
  s.reg = 0 ∧ s.hist = [] ∧ ∀ i, s.status i = .idle

-- `Next s s'`: one atomic step leads from `s` to `s'`. `h` is the step's guard. Every step takes one
-- unit of time. `{ s with f := x }` is the state `s` with field `f` replaced by `x`.
inductive Next {c : ℕ} (s : St c) : St c → Prop
  -- An idle client `i` calls an operation: it sends the request `q`.
  | invoke (i : Fin c) (q : Req) (h : s.status i = .idle) :
      Next s { s with
        time := s.time + 1
        nextId := s.nextId + 1
        status := Function.update s.status i (.waiting s.nextId q s.time) }
  -- The server executes the request of client `i` in one step.
  | apply (i : Fin c) (id : ℕ) (q : Req) (t : ℕ) (h : s.status i = .waiting id q t) :
      Next s { s with
        reg := (serve s.reg q).1
        time := s.time + 1
        status := Function.update s.status i (.applied id (serve s.reg q).2 t) }
  -- Client `i` receives the answer. The finished operation enters the history.
  | respond (i : Fin c) (id : ℕ) (op : Op) (t : ℕ) (h : s.status i = .applied id op t) :
      Next s { s with
        time := s.time + 1
        hist := s.hist ++ [⟨id, op, t, some s.time⟩]
        status := Function.update s.status i .idle }

-- Some run of zero or more steps leads from an initial state to `s`.
def Reachable {c : ℕ} (s : St c) : Prop := ∃ s₀, Init s₀ ∧ Relation.ReflTransGen Next s₀ s

-- The record of an operation that the server has executed and not yet answered, if there is one.
def openRec : Status → Option Rec
  | .applied id op t => some ⟨id, op, t, none⟩
  | _ => none

-- All those records, client by client.
def pending {c : ℕ} (status : Fin c → Status) : List Rec :=
  (List.finRange c).filterMap (fun i => openRec (status i))
-- END SPEC

-- A helper for you, not part of the spec: the value that the register holds after the operations of a
-- list, when it held `x` before them. Its recursion has the same shape as the one of `legal`.
def after : ℕ → List Rec → ℕ
  | x, [] => x
  | x, r :: rs =>
    match r.op with
    | .wr v => after v rs
    | .rd _ => after x rs

/- SKELETON · legal_append   (milestone 1: replay a list in two parts)
  First run `σ` from `x`, then run `τ` from the value that `σ` leaves. Used twice in milestone 4.
  1. Induct on `σ`, for every start value `x` at once                                        R1
     Checkpoint: two goals. In `cons`, `ih` begins with `∀ (x : ℕ), legal x (rs ++ τ) = …`.
  2. `nil`: evaluate both functions                                                          R3
  3. `cons`: take the record `r` apart, one goal for a write and one for a read               R2
  4. In both: evaluate one step of `legal` and of `after`, then use `ih`                      R3
     Checkpoint (read), after `simp [legal, after, ih]`: only the brackets of `&&` differ     R4
     ⊢ (v == x && (legal x rs && legal (after x rs) τ)) = (v == x && legal x rs && legal (after x rs) τ)
-/
-- MILESTONE (optional: change or delete)
theorem legal_append (x : ℕ) (σ τ : List Rec) :
    legal x (σ ++ τ) = (legal x σ && legal (after x σ) τ) ∧
      after x (σ ++ τ) = after (after x σ) τ := by
  induction σ generalizing x with
  | nil => simp [legal, after]
  | cons r rs ih =>
    rcases r with ⟨id, v | v, inv, res⟩
    · simp [legal, after, ih]
    · simp [legal, after, ih, Bool.and_assoc]

/- SKELETON · pending_perm   (milestone 2: one client's record enters or leaves `pending`)
  `f` and `g` are the statuses before and after a step, in either direction. They differ only at
  client `i`, who has the record `r` in `f` and none in `g`. No induction is needed.
  1. Cut the list of clients at `i`:  hAB : List.finRange c = A ++ i :: B                     R5
  2. No client occurs twice in it:    hnd : (A ++ i :: B).Nodup                               R6
  3. So `f` and `g` agree on `A`, and on `B`. Prove both facts:                               R7, R8
       hA : A.filterMap (fun j => openRec (f j)) = A.filterMap (fun j => openRec (g j))
       hB : the same for `B`
     Checkpoint (`hA`, after R7):  ⊢ ∀ x ∈ A, openRec (f x) = openRec (g x)
  4. Evaluate both sides: `simp only` with `pending`, `hAB`, R9, `hf`, `hg`, `hA`, `hB`
     Checkpoint, with `X` for `List.filterMap (fun j => openRec (g j)) A` and `Y` for the same on `B`:
     ⊢ (X ++ r :: Y).Perm (r :: (X ++ Y))
  5. Move `r` to the front                                                                   R10
-/
-- MILESTONE (optional: change or delete)
theorem pending_perm {c : ℕ} (f g : Fin c → Status) (i : Fin c) (r : Rec)
    (hf : openRec (f i) = some r) (hg : openRec (g i) = none) (hfg : ∀ j, j ≠ i → f j = g j) :
    (pending f).Perm (r :: pending g) := by
  obtain ⟨A, B, hAB⟩ := List.append_of_mem (List.mem_finRange i)
  have hnd := List.nodup_finRange c
  rw [hAB] at hnd
  have hA : A.filterMap (fun j => openRec (f j)) = A.filterMap (fun j => openRec (g j)) := by
    apply List.filterMap_congr
    grind
  have hB : B.filterMap (fun j => openRec (f j)) = B.filterMap (fun j => openRec (g j)) := by
    apply List.filterMap_congr
    grind
  simp only [pending, hAB, List.filterMap_append, List.filterMap_cons, hf, hg, hA, hB]
  exact List.perm_middle

/- SKELETON · Inv   (milestone 3: the inductive invariant; replace `sorry` by a conjunction)
  It must hold at the start, survive `invoke`, `apply` and `respond`, and give a witness `σ` for
  `Linearizable`. The state does not contain that order, so `Inv` must say that one exists: keep a
  log, a list that no field of `St` holds, under an `∃` (W5 does this for the guide's toy). Decide what
  the log records about an operation besides its record. These roles work (other choices work too):
    a. (outside the `∃`) a request on its way to the server: when it can have been called;
    b. the log's records: which operations they are, all of them and no others;
    c. the order of the log;
    d. one entry of the log: how its call, its execution, its answer and the present lie in time;
    e. the log's records, replayed from 0: every read is right;
    f. the same replay: the value it ends with.
-/
-- MILESTONE (optional: change or delete; inv_step and linearizable_of_inv use Inv)
def Inv {c : ℕ} (s : St c) : Prop :=
  (∀ i id q t, s.status i = .waiting id q t → t ≤ s.time) ∧
  ∃ L : List (Rec × ℕ),
    (L.map Prod.fst).Perm (s.hist ++ pending s.status) ∧
    L.Pairwise (fun a b => a.2 < b.2) ∧
    (∀ p ∈ L, p.1.inv ≤ p.2 ∧ p.2 < s.time ∧ ∀ t, p.1.res = some t → p.2 < t) ∧
    legal 0 (L.map Prod.fst) = true ∧
    after 0 (L.map Prod.fst) = s.reg

/- SKELETON · inv_step   (milestone 4: every step keeps `Inv`; most of the time goes here)
  1. Take `h : Inv s` apart, down to the log `L`                                             R26
  2. One goal per step of the protocol                                                       R11
     Checkpoint: three goals. The last one, `respond`:
     ⊢ Inv { reg := s.reg, time := s.time + 1, nextId := s.nextId, hist := s.hist ++ [{ id := id,
       op := op, inv := t, res := some s.time }], status := Function.update s.status i Status.idle }
  3. `invoke`: the same log works. First prove that `pending` does not change:                R7, R13
       hq : pending (Function.update s.status i (.waiting s.nextId q s.time)) = pending s.status
     Then give `L` as the witness; each role follows from its old version                     R12, R13
  4. `apply`: the server executes the operation now, so it joins the log now. First, from milestone 2
     with the new status as `f` and the old one as `g`:                                       R13
       hq : (pending (Function.update s.status i (.applied id (serve s.reg q).2 t))).Perm
              (⟨id, (serve s.reg q).2, t, none⟩ :: pending s.status)
     Then give the longer log as the witness                                                  R12
       role a                                                                                R13
       role b: count each record `a` on both sides                                            R14 → R15 → R16
       roles c, d                                                                            `grind`
       roles e, f: milestone 1, then the old roles e and f, then one goal per request         R17, R22
  5. `respond`: the operation is in the log already; only its answer time changes. First, from
     milestone 2 with the old status as `f` and the new one as `g`:                           R13
       hq : (pending s.status).Perm (⟨id, op, t, none⟩ :: pending (Function.update s.status i .idle))
     Its unanswered record is in the log: find the entry, and cut the log there               R18, R19 → R5
     Give the log with this one entry replaced as the witness                                 R12
       role a: R13    role b: R14 → R15 → R16    role c: R20    role d: R21, `grind`
       roles e, f: `simpa` with milestone 1 and `legal` or `after`, using the old role
     If a goal does not close, `Inv` may be too weak: see H2.
-/
-- MILESTONE (optional: change or delete)
theorem inv_step {c : ℕ} (s s' : St c) (hstep : Next s s') (h : Inv s) : Inv s' := by
  obtain ⟨hw, L, hp, ho, hb, hl, hr⟩ := h
  cases hstep with
  | invoke i q h =>
    refine ⟨?_, L, ?_, ho, ?_, hl, hr⟩
    · grind [Function.update_apply]
    · have hq : pending (Function.update s.status i (.waiting s.nextId q s.time)) = pending s.status := by
        apply List.filterMap_congr
        grind [openRec, Function.update_apply]
      simp only [hq]
      exact hp
    · grind
  | apply i id q t h =>
    have hq := pending_perm (Function.update s.status i (.applied id (serve s.reg q).2 t)) s.status i
      ⟨id, (serve s.reg q).2, t, none⟩ (by simp [openRec]) (by simp [openRec, h])
      (by grind [Function.update_apply])
    refine ⟨?_, L ++ [(⟨id, (serve s.reg q).2, t, none⟩, s.time)], ?_, ?_, ?_, ?_, ?_⟩
    · grind [Function.update_apply]
    · rw [List.perm_iff_count] at hp hq ⊢
      intro a
      have h₁ := hp a
      have h₂ := hq a
      simp only [List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons,
        List.count_nil] at h₁ h₂ ⊢
      omega
    · grind
    · grind
    · simp only [List.map_append]
      rw [(legal_append _ _ _).1, hl, hr]
      cases q <;> simp [legal, serve]
    · simp only [List.map_append]
      rw [(legal_append _ _ _).2, hr]
      cases q <;> simp [after, serve]
  | respond i id op t h =>
    have hq := pending_perm s.status (Function.update s.status i .idle) i ⟨id, op, t, none⟩
      (by simp [openRec, h]) (by simp [openRec]) (by grind [Function.update_apply])
    have hmem : (⟨id, op, t, none⟩ : Rec) ∈ L.map Prod.fst := by
      rw [hp.mem_iff, List.mem_append, hq.mem_iff]
      simp
    rw [List.mem_map] at hmem
    obtain ⟨⟨_, k⟩, hk, rfl⟩ := hmem
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hk
    refine ⟨?_, A ++ (⟨id, op, t, some s.time⟩, k) :: B, ?_, ?_, ?_, ?_, ?_⟩
    · grind [Function.update_apply]
    · rw [List.perm_iff_count] at hp hq ⊢
      intro a
      have h₁ := hp a
      have h₂ := hq a
      simp only [List.map_append, List.map_cons, List.count_append, List.count_cons,
        List.count_nil] at h₁ h₂ ⊢
      omega
    · simpa [List.pairwise_append] using ho
    · rw [List.forall_mem_append, List.forall_mem_cons] at hb ⊢
      grind
    · simpa [legal_append, legal] using hl
    · simpa [legal_append, after] using hr

/- SKELETON · linearizable_of_inv   (milestone 5: `Inv` implies the theorem)
  1. Take `h : Inv s` apart, and give the log's records as the witness `σ`                    R26, R12
     Checkpoint: three goals. The first (`σ.Perm …`) and the last (`legal 0 σ = true`) are two
     roles of `Inv`; the middle one is the real-time order.
  2. If your log holds more than the records, `σ` is a `List.map`: move the map into the relation  R23
  3. The log's own order implies the new relation. Keep that both entries are in the log       R24
  4. Fix two entries `a` (earlier in the log) and `b`, and assume that `b` precedes `a`        R25
     Checkpoint: `ht` says that `b` was answered at time `t`, `hlt` that `a` was called after `t`.
     ⊢ False
  5. Role d for `a` and for `b` gives a cycle in time                                         R16
-/
-- MILESTONE (optional: change or delete)
theorem linearizable_of_inv {c : ℕ} (s : St c) (h : Inv s) :
    Linearizable (s.hist ++ pending s.status) := by
  obtain ⟨-, L, hp, ho, hb, hl, -⟩ := h
  refine ⟨L.map Prod.fst, hp, ?_, hl⟩
  rw [List.pairwise_map]
  apply ho.imp_of_mem
  rintro a b ha hb' hab ⟨t, ht, hlt⟩
  have h₁ := hb a ha
  have h₂ := (hb b hb').2.2 t ht
  omega

/- SKELETON · server_linearizable
  1. Use milestone 5, so that the goal is `Inv s`                               apply linearizable_of_inv
  2. Take `hs` apart: the initial state `s₀`, `h₀ : Init s₀`, and the run `hr`                R26
  3. Induct on the run                                                                       R27
     Checkpoint: two goals. `refl`: `Inv s₀`. `tail`: from `hstep : Next b✝ c✝` and
     `ih : Inv b✝`, prove `Inv c✝`.
  4. `refl`: split `h₀` into its three facts (R26). Nothing has been executed: which log?     R12
     Then simplify with the three facts and every definition that `Inv` uses                 R3
  5. `tail`: milestone 4
-/
-- BEGIN SPEC
theorem server_linearizable {c : ℕ} (s : St c) (hs : Reachable s) :
    Linearizable (s.hist ++ pending s.status) :=
-- END SPEC
  by
    apply linearizable_of_inv
    obtain ⟨s₀, h₀, hr⟩ := hs
    induction hr with
    | refl =>
      obtain ⟨hreg, hhist, hidle⟩ := h₀
      refine ⟨by simp [hidle], [], ?_⟩
      simp [hreg, hhist, hidle, pending, openRec, legal, after]
    | tail _ hstep ih => exact inv_step _ _ hstep ih

end H135

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. When does an operation "happen"? Not when it is called, and not when it is answered, but when the
    server executes it. That is always between the two. So put the operations in the order of the
    `apply` steps, and let `Inv` remember this order together with the time of each `apply` step.
H2. The log is `L : List (Rec × ℕ)`: a record and the time at which the server executed it. `apply`
    appends an entry at the end; `respond` changes `res := none` to `res := some s.time` inside one
    entry and moves nothing. If a goal of `inv_step` does not close:
      `apply`, role c:    is every execution time in the log before the present? (role d)
      `apply`, role d:    was the request called before now? (role a)
      `apply`, role e:    a read returns the register; is that what the log leaves? (role f)
      `respond`, role d:  the answer comes now; was the execution before now? (role d)
    For the bag equality (role b), `rw [List.perm_iff_count] at hp hq ⊢`, `intro a`, take both
    hypotheses at `a`, evaluate the counts, `omega` (R14–R16, W3).
H3. Roles b and d as formulas (the others have the same style):
      `(L.map Prod.fst).Perm (s.hist ++ pending s.status)`
      `∀ p ∈ L, p.1.inv ≤ p.2 ∧ p.2 < s.time ∧ ∀ t, p.1.res = some t → p.2 < t`
    Witness for `apply`: `L ++ [(⟨id, (serve s.reg q).2, t, none⟩, s.time)]`.
    Witness for `respond`, after `obtain ⟨A, B, rfl⟩ := List.append_of_mem hk`:
      `A ++ (⟨id, op, t, some s.time⟩, k) :: B`.
    `linearizable_of_inv`, for the middle goal: `rw [List.pairwise_map]`, `apply ho.imp_of_mem`,
      `rintro a b ha hb' hab ⟨t, ht, hlt⟩`, then `hb a ha`, `(hb b hb').2.2 t ht` and `omega`.
-/
