/- M330 | Dally–Seitz with a channel numbering: no circular wait | 5-10 min | channel dependency graph, deadlock, Dally–Seitz numbering, Finset, Finset.exists_max_image, extremal argument, rintro, obtain, rw at, omega, mathlib
GOAL
  In a channel dependency graph `dep` (`dep c c'`: a packet holding channel `c` may request `c'`)
  with a Dally–Seitz numbering `rank : C → ℕ` (`dep c c' → rank c < rank c'`), prove that no
  nonempty finite set `S` of stuck packets is in circular wait (`Deadlock`, defined below): each
  packet `p` holds the channel `held p` and requests `wants p`, and the request is a CDG edge.

GUIDE
  Entries R1–R6: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M330

/- MODEL: Dally–Seitz deadlock analysis of an interconnect router, reduced to this subset.
  · Channels form an arbitrary type `C`, packets an arbitrary type `P`. Each channel has a
    one-flit buffer (the theorem does not need `held` to be injective, so it also covers two
    packets that hold the same channel).
  · Links are reliable: a packet is never dropped, never times out and never reroutes. No crashes,
    no losses.
  · A blocked packet `p` HOLDS exactly one channel, `held p` (its flit sits in that buffer), and
    REQUESTS exactly one channel, `wants p`. It moves only when the packet holding `wants p` moves.
  · The routing function made the request, so every hold-and-request pair is a CDG edge:
    `dep (held p) (wants p)`.
  · No steps: the statement is about one frozen configuration. The only freedom is the types `C`
    and `P`, the CDG `dep`, the maps `held` and `wants`, the stuck set `S` and the numbering
    `rank`, and the theorem holds for all of them.
-/

-- BEGIN SPEC
-- Circular wait: the stuck set `S` is nonempty, and the channel every packet of `S` requests is
-- held by a packet of `S`, so none of them can move first.
def Deadlock {C P : Type} (held wants : P → C) (S : Finset P) : Prop :=
  S.Nonempty ∧ ∀ p ∈ S, ∃ q ∈ S, held q = wants p
-- END SPEC

/- SKELETON · numbering_no_deadlock
  `:=` ends the spec and the hole is the `sorry` on the line after `-- END SPEC`: replace it with
  `by` and indented tactics. Without `by`, Lean reads the first tactic as a term:
  `rintro ⟨hne, hwait⟩` gives "Unknown identifier `rintro`".
  The extremal argument: in a finite stuck set, look at the packet whose HELD channel has the
  largest rank. The channel it requests ranks higher still, yet a packet of `S` holds it.
  1. Unpack the deadlock:                                                             R1
       checkpoint   hne : S.Nonempty, hwait : ∀ p ∈ S, ∃ q ∈ S, held q = wants p ⊢ False
  2. Choose p ∈ S with the largest `rank (held p)`:                                   R2
  3. Choose the packet q ∈ S that holds the channel p requests:                       R3
  4. Two inequalities: p's request ranks above its held channel (`hrank` at
     `hdep p`), and q's held channel ranks no higher than p's (maximality at q):       R4
  5. Make both mention the same channel with the equation from step 3, then the two
     inequalities contradict each other:                                              R5, R6
-/
-- BEGIN SPEC
theorem numbering_no_deadlock {C P : Type} (dep : C → C → Prop) (held wants : P → C)
    (hdep : ∀ p, dep (held p) (wants p)) (rank : C → ℕ)
    (hrank : ∀ c c', dep c c' → rank c < rank c') (S : Finset P) :
    ¬ Deadlock held wants S :=
-- END SPEC
  by
    rintro ⟨hne, hwait⟩
    -- WHY: the LARGEST held rank; the smallest gives no contradiction (its request is higher, as
    -- allowed). Finiteness of `S` is what makes a largest one exist.
    obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image S (fun p => rank (held p)) hne
    obtain ⟨q, hq, hqp⟩ := hwait p hp
    have h1 := hrank _ _ (hdep p)
    have h2 := hmax q hq
    -- WHY: `omega` reads `rank (held q)` and `rank (wants p)` as two unrelated numbers.
    rw [hqp] at h2
    omega

end M330

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A finite nonempty set has an element where a function is largest (R2, W1). Look at the stuck
    packet whose held channel has the largest rank: who holds the channel it requests?
H2. Unpack the deadlock (R1), choose the packet `p` of `S` with the largest `rank (held p)` (R2), and use the
    deadlock at `p` to get the packet `q` that holds what `p` requests (R3). Then write down the two
    inequalities: `p` requests a higher channel than it holds, and `q` holds no higher channel than `p` (R4).
H3. `obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image S (fun p => rank (held p)) hne`. At the end, `omega` treats
    `rank (held q)` and `rank (wants p)` as unrelated numbers until you rewrite one into the other (R5).
-/
