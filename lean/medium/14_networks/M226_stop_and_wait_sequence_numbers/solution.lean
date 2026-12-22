/- M226 | Stop-and-wait with sequence numbers survives any channel | 15-20 min | networks, protocol, inductive step relation, Relation.ReflTransGen, inductive invariant, cases, induction, split_ifs, List.IsPrefix, List.prefix_iff_eq_take, List.take_add_one, omega, mathlib
GOAL
  A sender repeats packet `(i, input[i])` until `i` is acknowledged, over a channel that may lose, duplicate
  and reorder packets. Prove that the receiver's output `out` is always a prefix of the list `input`
  (`out <+: input`), and that `i`, the number of elements acknowledged so far, is at most `out.length`.
BANNED: grind, try?

GUIDE
  Entries R1–R20: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M226

/- MODEL: stop-and-wait, one sender, one receiver, sequence numbers in ℕ that never wrap around.
  · HISTORY CHANNEL: `dsent` and `asent` hold every data packet and every ack ever sent, and nothing
    is ever removed. Receiving picks ANY element of the history. Picking one twice is duplication,
    picking out of order is reordering, never picking one is loss. Packets are never corrupted.
  · `Step input s t`: one action takes state `s` to state `t`, in any order (time is not modelled).
    `send`  the sender (re)transmits element `i`, if there is one. `input[i]?` is `some m` when the
            element at position `i` is `m`, and `none` past the end.
    `recv`  the receiver gets a packet `(j, m)`. It appends `m` only if `j` is the next position it
            needs, `out.length`. It acknowledges `j` in both cases.
    `ack`   the sender gets an ack `j`, and moves on only if `j` is its current number.
  · `Relation.ReflTransGen (Step input) init s`: zero or more actions lead from `init` to `s`.
  · `out <+: input`: `input` is `out` followed by some list.
  · `Safe` is the goal. It is not inductive: one step can break it (Part 1). `Inv` adds what is true of
    the channel; every step keeps it (Part 2), so `Safe` holds in every reachable state (Part 3).
  · Neither endpoint crashes.
-/

-- BEGIN SPEC
structure St (α : Type) where
  i : ℕ                  -- sender: position of the element it is sending
  out : List α           -- receiver: the elements delivered so far
  dsent : List (ℕ × α)   -- channel: every data packet (sequence number, element) ever sent
  asent : List ℕ         -- channel: every ack ever sent

def init {α : Type} : St α := ⟨0, [], [], []⟩

inductive Step {α : Type} (input : List α) (s : St α) : St α → Prop
  | send (m : α) (h : input[s.i]? = some m) :
      Step input s { s with dsent := (s.i, m) :: s.dsent }
  | recv (j : ℕ) (m : α) (h : (j, m) ∈ s.dsent) :
      Step input s { s with
        out := if j = s.out.length then s.out ++ [m] else s.out
        asent := j :: s.asent }
  | ack (j : ℕ) (h : j ∈ s.asent) :
      Step input s { s with i := if j = s.i then s.i + 1 else s.i }

-- What we want in every reachable state.
def Safe {α : Type} (input : List α) (s : St α) : Prop :=
  s.out <+: input ∧ s.i ≤ s.out.length

-- The frozen inductive invariant: `Safe`, plus what is true of everything in the channel.
def Inv {α : Type} (input : List α) (s : St α) : Prop :=
  (∀ p ∈ s.dsent, p.1 ≤ s.i ∧ input[p.1]? = some p.2) ∧
  (∀ j ∈ s.asent, j < s.out.length) ∧
  Safe input s
-- END SPEC

/- SKELETON · safe_not_inductive
  In all three theorems, replace the `sorry` after `-- END SPEC` by `by` and indented tactics.
  `Safe` says nothing about the packets in the channel, so choose a state that is `Safe` and has a
  packet in `dsent` that the sender would never have sent.
  1. Give `s` as a literal `⟨i, out, dsent, asent⟩`, `_` for `t`, and a `recv` step:      R1, R2
     checkpoint, three goals (here for the packet `(0, 7)`):
       ⊢ Safe [1, 2] { i := 0, out := [], dsent := [(0, 7)], asent := [] }
       ⊢ (0, 7) ∈ { i := 0, out := [], dsent := [(0, 7)], asent := [] }.dsent
       ⊢ ¬Safe [1, 2] …                                     (`…` is the state after `recv`)
  2. Each goal is a computation on literals:                                             R3
-/
-- BEGIN SPEC
theorem safe_not_inductive : ∃ s t : St ℕ, Safe [1, 2] s ∧ Step [1, 2] s t ∧ ¬ Safe [1, 2] t :=
-- END SPEC
  by
    refine ⟨⟨0, [], [(0, 7)], []⟩, _, ?_, Step.recv 0 7 ?_, ?_⟩
    · simp [Safe]
    · simp
    · simp [Safe]

/- SKELETON · inv_step
  1. Name the four parts of `hs`, then one goal per action:                              R4, R5
     checkpoint   hd : ∀ p ∈ s.dsent, p.1 ≤ s.i ∧ input[p.1]? = some p.2
                  ha : ∀ j ∈ s.asent, j < s.out.length
                  hp : s.out <+: input,   hi : s.i ≤ s.out.length
     In each action, unfold `Inv` and `Safe` in the goal (R6) before you split it.
  2. send: only the claim about `dsent` changes. A packet of the longer list is the new
     one or an old one:                                                R7 → R8 → R9, then
       new: R11, with `le_rfl` for the `≤`          old: `hd`, applied to that packet
  3. recv: BEFORE splitting, get what `hd` says about the received packet:                R10
       hle : j ≤ s.i      hm : input[j]? = some m
     then one goal per branch of the `if`:                                            R6, R12
     a. `j = s.out.length`: replace `j` (R13), then prove the prefix fact on its own:
          hpre : s.out ++ [m] <+: input              R14 (at hp ⊢) → R15 → R16 → rw [hm, ← hp]
          checkpoint, before R17   ⊢ s.out ++ [m] = s.out ++ (some m).toList
        The claim about `asent` (call the ack `k`):                R7 → R8 → R15 → R9, then
          new: R18       old: first `have hlt := ha k hk` (`hk : k ∈ s.asent`), then R18
        The claim about `s.i`:                                                    R15 → R18
     b. `j ≠ s.out.length`: nothing is appended, yet `j` was acknowledged. `hle` and `hi`
        leave only one possibility for `j`:                                R7 → R8 → R9, then
          new: R18       old: `ha`, applied to that ack
  4. ack: get what `ha` says about `j` BEFORE splitting, then:                       R6, R12
     checkpoint   hlt : j < s.out.length, hj : j = s.i
                  ⊢ (∀ p ∈ s.dsent, p.1 ≤ s.i + 1 ∧ input[p.1]? = some p.2) ∧
                      (∀ j ∈ s.asent, j < s.out.length) ∧ s.out <+: input ∧ s.i + 1 ≤ s.out.length
     The claim about `dsent`:                       R7 → R10 → R11, with `by omega` for the `≤`
     The claim about `s.i + 1`:                                                          R18
-/
-- BEGIN SPEC
theorem inv_step {α : Type} {input : List α} {s t : St α}
    (hs : Inv input s) (hst : Step input s t) : Inv input t :=
-- END SPEC
  by
    obtain ⟨hd, ha, hp, hi⟩ := hs
    cases hst with
    | send m h =>
      simp only [Inv, Safe]
      refine ⟨?_, ha, hp, hi⟩
      intro p hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact ⟨le_rfl, h⟩
      · exact hd p hmem
    | recv j m h =>
      obtain ⟨hle, hm⟩ : j ≤ s.i ∧ input[j]? = some m := hd (j, m) h
      simp only [Inv, Safe]
      split_ifs with hj
      · -- WHY: `hle` and `hi` squeeze `j ≤ s.i ≤ s.out.length`, so `m` is exactly the next element
        subst hj
        have hpre : s.out ++ [m] <+: input := by
          rw [List.prefix_iff_eq_take] at hp ⊢
          rw [List.length_append, List.length_singleton, List.take_add_one, hm, ← hp]
          rfl
        refine ⟨hd, ?_, hpre, ?_⟩
        · intro k hk
          simp only [List.mem_cons] at hk
          rw [List.length_append, List.length_singleton]
          rcases hk with rfl | hk
          · omega
          · have hlt := ha k hk
            omega
        · rw [List.length_append, List.length_singleton]
          omega
      · refine ⟨hd, ?_, hp, hi⟩
        intro k hk
        simp only [List.mem_cons] at hk
        rcases hk with rfl | hk
        · omega
        · exact ha k hk
    | ack j h =>
      have hlt := ha j h
      simp only [Inv, Safe]
      split_ifs with hj
      · refine ⟨?_, ha, hp, ?_⟩
        · intro p hmem
          obtain ⟨hle, hm⟩ := hd p hmem
          exact ⟨by omega, hm⟩
        · omega
      · exact ⟨hd, ha, hp, hi⟩

/- SKELETON · safe
  1. State the stronger fact first, with `have`:      hinv : Inv input s
     Prove it by induction on the run `hr`:                                                R19
     checkpoint   ⊢ Inv input init                         (case refl: a computation, R3)
     checkpoint   hst : Step input b✝ c✝, ih : Inv input b✝ ⊢ Inv input c✝
                                                           (case tail: the theorem above;
                                                            the shorter run is also listed)
  2. `Safe` is the last part of `hinv`:                                                    R20
-/
-- BEGIN SPEC
theorem safe {α : Type} {input : List α} {s : St α}
    (hr : Relation.ReflTransGen (Step input) init s) : Safe input s :=
-- END SPEC
  by
    have hinv : Inv input s := by
      induction hr with
      | refl => simp [Inv, Safe, init]
      | tail _ hst ih => exact inv_step ih hst
    exact hinv.2.2

end M226

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Part 1: `Safe` holds as long as nothing is delivered. Put a wrong packet in the channel, and then
    deliver it (W1). Part 2: ask what each action adds to the state; the claims about the other fields
    are already in the context. Part 3: induction on `Safe` itself fails, by Part 1. Use `Inv` (W4).
H2. Part 1: `dsent := [(0, 7)]` with everything else zero or empty, and `Step.recv 0 7` (R1, R2).
    Part 2: `send` is W2, `ack` is W3. In `recv`, `j ≤ s.i` (from `hd`) and `s.i ≤ s.out.length` (`hi`)
    give `j ≤ s.out.length`. So `j` is either the next position, where `hm` says that `m` is the right
    element (R14–R17), or an older one, whose ack is harmless (R18).
H3. Part 1: `refine ⟨⟨0, [], [(0, 7)], []⟩, _, ?_, Step.recv 0 7 ?_, ?_⟩`, then `simp [Safe]` or `simp`.
    Part 2, `recv`: `obtain ⟨hle, hm⟩ : j ≤ s.i ∧ input[j]? = some m := hd (j, m) h`; and for `hpre`,
    after `subst hj`: `rw [List.prefix_iff_eq_take] at hp ⊢`, then `rw [List.length_append,
    List.length_singleton, List.take_add_one, hm, ← hp]`, then `rfl`.
    Part 3: `induction hr with | refl => simp [Inv, Safe, init] | tail _ hst ih => exact inv_step ih hst`.
-/
