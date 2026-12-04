/- M330 | Dally–Seitz with a channel numbering: no circular wait | 10-15 min | channel dependency graph, deadlock, Dally–Seitz numbering, Relation.TransGen, induction on TransGen, Finset.exists_max_image, extremal argument, rintro, obtain, rw at, omega, mathlib
GOAL
  In a channel dependency graph `dep` (`dep c c'`: a packet holding channel `c` may request `c'`) with
  a Dally–Seitz numbering `rank : C → ℕ` (`dep c c' → rank c < rank c'`), prove that `dep` is
  `Acyclic` and that no finite set of stuck packets is in circular wait (`Deadlock`, defined below).

GUIDE
  Entries R1–R9: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M330

/- MODEL: Dally–Seitz deadlock analysis of an interconnect router, reduced to this subset.
  · Channels form an arbitrary type `C`, packets an arbitrary type `P`. Each channel has a
    one-flit buffer (the theorems do not need `held` to be injective, so they also cover two
    packets that hold the same channel).
  · Links are reliable: a packet is never dropped, never times out and never reroutes. No crashes,
    no losses.
  · A blocked packet `p` HOLDS exactly one channel, `held p` (its flit sits in that buffer), and
    REQUESTS exactly one channel, `wants p`. It moves only when the packet holding `wants p` moves.
  · The routing function made the request, so every hold-and-request pair is a CDG edge:
    `dep (held p) (wants p)`.
  · No steps: the statement is about one frozen configuration. The only freedom is the types `C`
    and `P`, the CDG `dep`, the maps `held` and `wants`, the stuck set `S` and the numbering
    `rank`, and both theorems hold for all of them.
-/

-- BEGIN SPEC
-- A channel dependency graph is acyclic when no channel depends on itself through a chain of one or
-- more dependencies.
def Acyclic {C : Type} (r : C → C → Prop) : Prop := ∀ c, ¬ Relation.TransGen r c c

-- Circular wait: the stuck set `S` is nonempty, and the channel every packet of `S` requests is
-- held by a packet of `S`, so none of them can move first.
def Deadlock {C P : Type} (held wants : P → C) (S : Finset P) : Prop :=
  S.Nonempty ∧ ∀ p ∈ S, ∃ q ∈ S, held q = wants p
-- END SPEC

/- SKELETON · numbering_acyclic
  `:=` ends the spec and the hole is the `sorry` on the line after `-- END SPEC`: replace it with
  `by` and indented tactics. Without `by`, Lean reads the tactics as a term: `have key … := by …`
  still parses (`have` is also a term), and the line after it gives "Unknown identifier `intro`".
  1. Prove first that `rank` grows along every chain, stated for TWO end points
     (`induction` cannot start from a chain `c → … → c` whose ends are the same variable):
       have key : ∀ a b, Relation.TransGen dep a b → rank a < rank b
     inside it: intro a b h, then one goal per constructor of the chain               R1, R2
       one step: that is `hrank`; one more step at the end: chain the two `<`         R3
  2. Assume a cycle at some channel c:                                                intro c h
       checkpoint   h : Relation.TransGen dep c c ⊢ False
  3. `key` at c and c gives `rank c < rank c`, which is impossible:                   R8, R4
-/
-- BEGIN SPEC
theorem numbering_acyclic {C : Type} (dep : C → C → Prop) (rank : C → ℕ)
    (hrank : ∀ c c', dep c c' → rank c < rank c') : Acyclic dep :=
-- END SPEC
  by
    -- WHY: `induction h` on `h : TransGen dep c c` fails (motive type mismatch): the chain's two
    -- ends must be different variables, so prove the fact for any `a`, `b` first.
    have key : ∀ a b, Relation.TransGen dep a b → rank a < rank b := by
      intro a b h
      induction h with
      | single hab => exact hrank _ _ hab
      | tail _ hbc ih => exact lt_trans ih (hrank _ _ hbc)
    intro c h
    have := key c c h
    omega

/- SKELETON · numbering_no_deadlock
  Again replace the `sorry` with `by` and indented tactics.
  The extremal argument: in a finite stuck set, look at the packet whose HELD channel has the
  largest rank. The channel it requests ranks higher still, yet a packet of `S` holds it.
  1. Unpack the deadlock:                                                             R5
       checkpoint   hne : S.Nonempty, hwait : ∀ p ∈ S, ∃ q ∈ S, held q = wants p ⊢ False
  2. Choose p ∈ S with the largest `rank (held p)`:                                   R6
  3. Choose the packet q ∈ S that holds the channel p requests:                       R7
  4. Two inequalities: p's request ranks above its held channel (`hrank` at
     `hdep p`), and q's held channel ranks no higher than p's (maximality at q):       R8
  5. Make both mention the same channel with the equation from step 3, then the two
     inequalities contradict each other:                                              R9, R4
-/
-- BEGIN SPEC
theorem numbering_no_deadlock {C P : Type} (dep : C → C → Prop) (held wants : P → C)
    (hdep : ∀ p, dep (held p) (wants p)) (rank : C → ℕ)
    (hrank : ∀ c c', dep c c' → rank c < rank c') (S : Finset P) :
    ¬ Deadlock held wants S :=
-- END SPEC
  by
    rintro ⟨hne, hwait⟩
    obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image S (fun p => rank (held p)) hne
    obtain ⟨q, hq, hqp⟩ := hwait p hp
    have h1 := hrank _ _ (hdep p)
    have h2 := hmax q hq
    -- WHY: `omega` reads `rank (held q)` and `rank (wants p)` as two unrelated numbers.
    rw [hqp] at h2
    omega

end M330

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A cycle `c → … → c` would give `rank c < rank c`, so you need "`rank` grows along a chain":
    an induction on the chain (R1, R2), stated for two different end points. For the deadlock, look
    at the stuck packet whose held channel has the largest rank (R6): who holds what it requests?
H2. `have key : ∀ a b, Relation.TransGen dep a b → rank a < rank b`, proved by `intro a b h` and
    `induction h with | single hab => … | tail _ hbc ih => …` (R2), the tail case by `lt_trans`
    (R3). Deadlock: `rintro ⟨hne, hwait⟩` (R5), then
    `obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image S (fun p => rank (held p)) hne` (R6) and
    `obtain ⟨q, hq, hqp⟩ := hwait p hp` (R7).
H3. Acyclic: `intro c h`, `have := key c c h`, `omega`. Deadlock: `have h1 := hrank _ _ (hdep p)`,
    `have h2 := hmax q hq`, `rw [hqp] at h2` (R9), `omega`: `omega` treats `rank (held q)` and
    `rank (wants p)` as unrelated numbers until the rewrite.
-/
