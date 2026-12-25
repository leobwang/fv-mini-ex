/- H137 | Alternating-bit protocol over lossy FIFO channels | 1-2 h | networks, protocol, alternating-bit protocol, lossy FIFO channel, inductive step relation, finding an inductive invariant, Relation.ReflTransGen, induction, by_cases, List.Pairwise, pairwise_append, pairwise_cons, List.Sublist, List.IsPrefix, List.take, omega, mathlib
GOAL
  A sender transmits the list `input` one element at a time. It repeats the current element, tagged with
  ONE bit, until that bit is acknowledged; then it flips the bit and moves on. The channels may lose
  packets and acknowledgements (acks), but they deliver what is left in the order it was sent (FIFO:
  first in, first out). Prove that in every reachable state `s`:
  · the receiver's output `s.out` is a prefix of the input (`s.out <+: input`: `input` is `s.out`
    followed by some list), so nothing is delivered twice, skipped or out of order;
  · `s.i`, the number of elements the sender counts as acknowledged, satisfies
    `s.i ≤ s.out.length ≤ s.i + 1`: it never counts an element that was not delivered, and it is at
    most one behind.
  You also find the inductive invariant `Inv` (a property that every action keeps) that proves this.

GUIDE
  Entries R1–R25: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each hole below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H137

/- MODEL: the alternating-bit protocol, one sender, one receiver.
  · LOSSY FIFO CHANNELS: `dch` holds the data packets in transit and `ach` the acks in transit, oldest
    first. Sending appends at the end, receiving takes the head. A loss action replaces a channel by any
    sublist (`List.Sublist l₁ l₂`, printed `l₁.Sublist l₂` or `l₁ <+ l₂`: `l₁` is `l₂` with some elements
    left out, and the order kept). Nothing is reordered, duplicated or corrupted by the channel. The
    sender itself may send the same packet many times.
  · `Step input s t`: one action takes state `s` to state `t`, in any order (time is not modelled).
    `send`   the sender (re)transmits element `i` with its bit `sb`, if there is one. `input[i]?` is
             `some m` when the element at position `i` (from 0) is `m`, and `none` past the end.
    `recv`   the receiver takes the oldest packet `(b, m)`. If `b` is the bit it expects, it appends
             `m` and flips `rb`. It acknowledges `b` in both cases.
    `ack`    the sender takes the oldest ack `b`. If `b` is its current bit, it moves on and flips `sb`.
    `loseD`, `loseA`   the data channel or the ack channel loses any of its elements.
  · `!b` is the other bit. `Relation.ReflTransGen (Step input) init s`: a run, zero or more actions,
    leads from `init` to `s`.
  · Neither endpoint crashes.
-/

-- BEGIN SPEC
structure St (α : Type) where
  i : ℕ                    -- sender: position of the element it is sending
  sb : Bool                -- sender: the bit it puts on that element
  rb : Bool                -- receiver: the bit it expects next
  out : List α             -- receiver: the elements delivered so far, oldest first
  dch : List (Bool × α)    -- channel: data packets (bit, element) in transit, oldest first
  ach : List Bool          -- channel: acks in transit, oldest first

def init {α : Type} : St α := ⟨0, false, false, [], [], []⟩

inductive Step {α : Type} (input : List α) (s : St α) : St α → Prop
  | send (m : α) (h : input[s.i]? = some m) :
      Step input s { s with dch := s.dch ++ [(s.sb, m)] }
  | recv (b : Bool) (m : α) (rest : List (Bool × α)) (h : s.dch = (b, m) :: rest) :
      Step input s { s with
        rb := if b = s.rb then !s.rb else s.rb
        out := if b = s.rb then s.out ++ [m] else s.out
        dch := rest
        ach := s.ach ++ [b] }
  | ack (b : Bool) (rest : List Bool) (h : s.ach = b :: rest) :
      Step input s { s with
        i := if b = s.sb then s.i + 1 else s.i
        sb := if b = s.sb then !s.sb else s.sb
        ach := rest }
  | loseD (l : List (Bool × α)) (h : List.Sublist l s.dch) : Step input s { s with dch := l }
  | loseA (l : List Bool) (h : List.Sublist l s.ach) : Step input s { s with ach := l }

-- What we want in every reachable state.
def Safe {α : Type} (input : List α) (s : St α) : Prop :=
  s.out <+: input ∧ s.i ≤ s.out.length ∧ s.out.length ≤ s.i + 1
-- END SPEC

/- SKELETON · Inv   (milestone 1: the inductive invariant; replace `sorry` by a conjunction `… ∧ …`)
  It must hold in `init`, survive each of the five actions, and imply `Safe`. `Safe` alone does not
  survive `recv`: it says nothing about the packets in transit (W1 shows the same problem on the
  guide's toy). Simulate a run on paper: one row per action, columns `i sb rb out dch ach`, with some
  retransmissions. Compare the rows with `rb = sb` and the rows with `rb ≠ sb`: the protocol alternates
  between these two phases. Conjuncts with these roles work (other choices work too):
    · the prefix claim of `Safe`;
    · IF `rb = sb` (WAITING FOR THE PACKET: the receiver still needs element `i`):
         the exact length of `out`; which acks can be in `ach`; in which order old and current packets
         can stand in `dch`; what a packet with the current bit contains;
    · IF `rb ≠ sb` (WAITING FOR THE ACK: element `i` is delivered, its ack is not back yet):
         the exact length of `out`; which bits can be in `dch`; in which order old and current acks can
         stand in `ach`.
  "In which order" is one statement about pairs of elements, an earlier one and a later one: that is
  `List.Pairwise` (R12). Milestone 3 shows its form.
-/
-- MILESTONE (optional: change or delete; inv_init, inv_step and inv_safe use Inv)
def Inv {α : Type} (input : List α) (s : St α) : Prop :=
  s.out <+: input ∧
  -- waiting for the packet of element `i`: old acks, then old packets followed by copies of element `i`
  (s.rb = s.sb → s.out.length = s.i ∧ (∀ b ∈ s.ach, b ≠ s.sb) ∧
    s.dch.Pairwise (fun p q => p.1 = s.sb → q.1 = s.sb) ∧
    ∀ p ∈ s.dch, p.1 = s.sb → input[s.i]? = some p.2) ∧
  -- waiting for the ack of element `i`: only copies of element `i`, then old acks followed by its acks
  (s.rb ≠ s.sb → s.out.length = s.i + 1 ∧ (∀ p ∈ s.dch, p.1 = s.sb) ∧
    s.ach.Pairwise (fun x y => x = s.sb → y = s.sb))

/- SKELETON · inv_init   (milestone 2: `Inv` holds at the start)
  1. A computation on empty lists                                                            R22
-/
-- MILESTONE (optional: change or delete)
theorem inv_init {α : Type} (input : List α) : Inv input init := by
  simp [Inv, init]

/- SKELETON · pairwise_once_append   (milestone 3: "the bit changes at most once" survives an append)
  `f x` is the bit of the element `x`: `Prod.fst` for a packet, `id` for an ack. The `Pairwise` claim
  says: after an element with bit `b`, every later element has bit `b` too.
  1. Split the claim about `l ++ [a]`                                                       R13
     checkpoint   ⊢ List.Pairwise (fun x y => f x = b → f y = b) l ∧
                    List.Pairwise (fun x y => f x = b → f y = b) [a] ∧
                      ∀ a_1 ∈ l, ∀ b_1 ∈ [a], f a_1 = b → f b_1 = b
  2. The first part is `h`, the second is about a one-element list                          R13
  3. The third part: the later element can only be `a`                       intro, R8 (at), rw
-/
-- MILESTONE (optional: change or delete)
theorem pairwise_once_append {β : Type} (f : β → Bool) (b : Bool) (l : List β) (a : β)
    (h : l.Pairwise (fun x y => f x = b → f y = b)) (ha : f a = b) :
    (l ++ [a]).Pairwise (fun x y => f x = b → f y = b) := by
  rw [List.pairwise_append]
  refine ⟨h, List.pairwise_singleton _ _, ?_⟩
  intro x _ y hy _
  simp only [List.mem_singleton] at hy
  rw [hy]
  exact ha

/- SKELETON · inv_step   (milestone 4: every action keeps `Inv`)
  1. Name the conjuncts of `hs`, then one goal per action                                   R1, R2
     checkpoint: five goals. For example `loseA l h`:
       h : l.Sublist s.ach
       ⊢ Inv input { i := s.i, sb := s.sb, rb := s.rb, out := s.out, dch := s.dch, ach := l }
     In each action, unfold `Inv` in the goal (R3). Inside a phase, first get what the old state says in
     that phase: R1 applied to `hA hb`, where `hA` is the conjunct and `hb` the condition.
  2. `loseD`, `loseA`: nothing new is in the channel, and the order is kept              R11, R14
  3. `send`: the order claim is milestone 3. Another claim about every packet:           R8 → R9
     With a correct `Inv`, `grind [Inv]` alone can do 2 and 3, but not `recv` and `ack`      R24
  4. `recv`: put the channel's contents into the invariant first                               R7
     checkpoint   in the claims about `s.dch` it now says `(b, m) :: rest`
     Which phase? Which bit? Three sub-cases:                                                  R4
     4a. `s.rb = s.sb` and `b = s.rb`: the step that delivers. BEFORE you unfold `Inv`:
          hbs : b = s.sb                                                                      R25
          hm : input[s.i]? = some m       (the packet at the head; needs `hbs`)               R10
          hpre : s.out ++ [m] <+: input   R17 (at hp ⊢) → R18 → R19 → R20
        Then R5. The new phase is `rb ≠ sb`, since `!s.rb` is not `s.sb`: R16. The packets in `rest`
        stand behind `(b, m)`: R12. The order in `ach` is milestone 3; its hypothesis holds because no
        ack in `ach` has the current bit: R15, R6.
     4b. `s.rb = s.sb` and `b ≠ s.rb`: an old packet. Nothing is delivered, an old ack is added, and
        the phase stays.                                                R5, R10, R12, R8 → R9
     4c. `s.rb ≠ s.sb`: first hbs : b = s.sb (R10). So `b ≠ s.rb`, because `b = s.rb` would give
        `s.rb = s.sb` (R25). Nothing is delivered, and the phase stays.      R5, R10, milestone 3
  5. `ack`: the same plan                                                               R7, R4
     5a. `s.rb = s.sb`: the ack is old, and the sender ignores it. The phase stays.       R10, R5
     5b. `s.rb ≠ s.sb` and `b = s.sb`: the step that moves on. The new phase is `rb = sb`, for element
        `i + 1`.                                                                               R5
          the acks in `rest` stand behind `b`:                                           R12, R16
          no packet in `dch` has the NEW bit `!s.sb`, so the claims about such packets have nothing to
          say:                                                                      R16, R15, R6
          two bits that differ from `s.sb` are equal, so the phase `rb ≠ sb` is over:        R16, R6
     5c. `s.rb ≠ s.sb` and `b ≠ s.sb`: the ack is old. The phase stays.                  R5, R12
     Where the phase stays (4b, 4c, 5a, 5c), the claim about the OTHER phase has a false condition: R6
-/
-- MILESTONE (optional: change or delete)
theorem inv_step {α : Type} {input : List α} {s t : St α}
    (hs : Inv input s) (hst : Step input s t) : Inv input t := by
  obtain ⟨hp, hA, hB⟩ := hs
  cases hst with
  | send m h =>
    simp only [Inv]
    refine ⟨hp, ?_, ?_⟩
    · intro hb
      obtain ⟨hl, hach, hone, hpk⟩ := hA hb
      refine ⟨hl, hach, pairwise_once_append Prod.fst s.sb s.dch (s.sb, m) hone rfl, ?_⟩
      intro p hmem hpb
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | rfl
      · exact hpk p hmem hpb
      · exact h
    · intro hb
      obtain ⟨hl, hall, hone⟩ := hB hb
      refine ⟨hl, ?_, hone⟩
      intro p hmem
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | rfl
      · exact hall p hmem
      · rfl
  | recv b m rest h =>
    rw [h] at hA hB
    by_cases hb : s.rb = s.sb
    · obtain ⟨hl, hach, hone, hpk⟩ := hA hb
      rw [List.pairwise_cons] at hone
      by_cases hbr : b = s.rb
      · -- the only step that delivers: the phase changes
        have hbs : b = s.sb := hbr.trans hb
        have hm : input[s.i]? = some m := hpk (b, m) List.mem_cons_self hbs
        have hpre : s.out ++ [m] <+: input := by
          rw [List.prefix_iff_eq_take] at hp ⊢
          rw [List.length_append, List.length_singleton, List.take_add_one, ← hp, hl, hm]
          rfl
        simp only [Inv, if_pos hbr]
        refine ⟨hpre, ?_, ?_⟩
        · intro hc
          simp [hb] at hc
        · intro _
          refine ⟨?_, fun p hmem => hone.1 p hmem hbs, ?_⟩
          · rw [List.length_append, List.length_singleton, hl]
          · refine pairwise_once_append id s.sb s.ach b ?_ hbs
            -- WHY: no old ack carries `sb`, so the condition `x = sb` never holds
            exact List.pairwise_of_forall_mem_list fun x hx y _ hxb => absurd hxb (hach x hx)
      · simp only [Inv, if_neg hbr]
        refine ⟨hp, ?_, fun hc => absurd hb hc⟩
        intro _
        refine ⟨hl, ?_, hone.2, fun p hmem => hpk p (List.mem_cons_of_mem _ hmem)⟩
        intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hach x hx
        · rw [← hb]
          exact hbr
    · obtain ⟨hl, hall, hone⟩ := hB hb
      have hbs : b = s.sb := hall (b, m) List.mem_cons_self
      have hbr : ¬b = s.rb := fun hc => hb (hc.symm.trans hbs)
      simp only [Inv, if_neg hbr]
      exact ⟨hp, fun hc => absurd hc hb, fun _ =>
        ⟨hl, fun p hmem => hall p (List.mem_cons_of_mem _ hmem),
          pairwise_once_append id s.sb s.ach b hone hbs⟩⟩
  | ack b rest h =>
    rw [h] at hA hB
    by_cases hb : s.rb = s.sb
    · obtain ⟨hl, hach, hone, hpk⟩ := hA hb
      have hbs : ¬b = s.sb := hach b List.mem_cons_self
      simp only [Inv, if_neg hbs]
      exact ⟨hp, fun _ => ⟨hl, fun x hx => hach x (List.mem_cons_of_mem _ hx), hone, hpk⟩,
        fun hc => absurd hb hc⟩
    · obtain ⟨hl, hall, hone⟩ := hB hb
      rw [List.pairwise_cons] at hone
      by_cases hbs : b = s.sb
      · -- the only step that moves the sender on: the phase changes back
        have hold : ∀ p ∈ s.dch, ¬p.1 = !s.sb := by
          intro p hmem
          rw [hall p hmem]
          simp
        simp only [Inv, if_pos hbs]
        refine ⟨hp, ?_, ?_⟩
        · intro _
          refine ⟨hl, ?_, ?_, fun p hmem hpb => absurd hpb (hold p hmem)⟩
          · intro x hx
            rw [hone.1 x hx hbs]
            simp
          · exact List.pairwise_of_forall_mem_list fun p hmem q _ hpb => absurd hpb (hold p hmem)
        · intro hc
          exact absurd (Bool.eq_not_of_ne hb) hc
      · simp only [Inv, if_neg hbs]
        exact ⟨hp, fun hc => absurd hc hb, fun _ => ⟨hl, hall, hone.2⟩⟩
  | loseD l h =>
    simp only [Inv]
    refine ⟨hp, ?_, ?_⟩
    · intro hb
      obtain ⟨hl, hach, hone, hpk⟩ := hA hb
      exact ⟨hl, hach, hone.sublist h, fun p hmem => hpk p (h.subset hmem)⟩
    · intro hb
      obtain ⟨hl, hall, hone⟩ := hB hb
      exact ⟨hl, fun p hmem => hall p (h.subset hmem), hone⟩
  | loseA l h =>
    simp only [Inv]
    refine ⟨hp, ?_, ?_⟩
    · intro hb
      obtain ⟨hl, hach, hone, hpk⟩ := hA hb
      exact ⟨hl, fun x hx => hach x (h.subset hx), hone, hpk⟩
    · intro hb
      obtain ⟨hl, hall, hone⟩ := hB hb
      exact ⟨hl, hall, hone.sublist h⟩

/- SKELETON · inv_safe   (milestone 5: `Inv` implies `Safe`)
  1. Name the conjuncts of `hs`, and split on the phase                                    R1, R4
  2. In each phase, the exact length of `out` gives both inequalities                         R21
-/
-- MILESTONE (optional: change or delete)
theorem inv_safe {α : Type} {input : List α} {s : St α} (hs : Inv input s) : Safe input s := by
  obtain ⟨hp, hA, hB⟩ := hs
  by_cases hb : s.rb = s.sb
  · have hl := (hA hb).1
    exact ⟨hp, by omega, by omega⟩
  · have hl := (hB hb).1
    exact ⟨hp, by omega, by omega⟩

/- SKELETON · safe
  Replace the `sorry` after `-- END SPEC` by `by` and indented tactics.
  1. State the stronger fact first, with `have`:      hinv : Inv input s
     Prove it by induction on the run `hr`:                                                   R23
     checkpoint   ⊢ Inv input init                         (case refl: milestone 2)
     checkpoint   hst : Step input b✝ c✝, ih : Inv input b✝ ⊢ Inv input c✝
                                                           (case tail: milestone 4;
                                                            the shorter run is also listed)
  2. Milestone 5 turns `hinv` into the goal                                                 exact
-/
-- BEGIN SPEC
theorem safe {α : Type} {input : List α} {s : St α}
    (hr : Relation.ReflTransGen (Step input) init s) : Safe input s :=
-- END SPEC
  by
    have hinv : Inv input s := by
      induction hr with
      | refl => exact inv_init input
      | tail _ hst ih => exact inv_step ih hst
    exact inv_safe hinv

end H137

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The sender flips `sb` only when it takes an ack for the current element. At that moment everything
    in both channels carries the current bit, so after the flip everything in transit is old. New packets
    go in behind the old ones, and FIFO keeps them there. So at any moment a channel contains old bits
    first and current bits last, and only ONE of the two channels can be mixed. Which one depends on
    whether `rb = sb` (R12, W1).
H2. Phase `rb = sb`: `out` has length `i`; every ack in `ach` is old; `dch` is mixed (old packets, then
    current ones); a packet with the current bit contains `input[i]`. Phase `rb ≠ sb`: `out` has length
    `i + 1`; every packet in `dch` has the current bit; `ach` is mixed.
    `recv` with the expected bit leads from the first phase to the second: the packet at the head has the
    current bit, so everything behind it has too (R12). `ack` with the current bit leads back, by the
    same argument on `ach`. All other steps keep the phase. If a case will not close, write down which
    fact about the old state you would need: it is probably a missing conjunct.
H3. The first conditional conjunct (the second one uses the same words, with the channels swapped):
      `(s.rb = s.sb → s.out.length = s.i ∧ (∀ b ∈ s.ach, b ≠ s.sb) ∧`
      `   s.dch.Pairwise (fun p q => p.1 = s.sb → q.1 = s.sb) ∧`
      `   ∀ p ∈ s.dch, p.1 = s.sb → input[s.i]? = some p.2)`
    In `send`: `pairwise_once_append Prod.fst s.sb s.dch (s.sb, m) hone rfl`, where `hone` is the
    `Pairwise` fact of the old state. In `recv`, sub-case 4a, with `hl : s.out.length = s.i`: prove `hpre` by
    `rw [List.prefix_iff_eq_take] at hp ⊢`, then `rw [List.length_append, List.length_singleton,
    List.take_add_one, ← hp, hl, hm]`, then `rfl`; and the order in `ach` starts with
    `refine pairwise_once_append id s.sb s.ach b ?_ hbs`, where `hbs : b = s.sb`.
-/
