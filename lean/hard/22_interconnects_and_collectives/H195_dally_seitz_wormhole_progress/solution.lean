/- H195 | Dally–Seitz: an acyclic CDG guarantees wormhole progress | 45-75 min | channel dependency graph, wormhole switching, deadlock freedom, Dally–Seitz theorem, structure, Relation.TransGen, Relation.ReflTransGen, Relation.TransGen.head', flip, local instances, IsTrans, Std.Irrefl, Finite.wellFounded_of_trans_of_irrefl, WellFounded.has_min, Set.image, Set.univ, List.IsChain, List.relationReflTransGen_of_exists_isChain, List.append_of_mem, List.getLast, List.getLast_append_of_ne_nil, simp only under a dependent proof, rintro, by_contra, mathlib
GOAL
  `dep c c'` is a channel dependency graph (CDG) on a finite type `C` of channels: a packet holding
  channel `c` may request `c'` next. `P` is the type of packets, and `s : Config C P dep` is one
  frozen configuration: each packet `p` holds a worm `s.worm p`, a nonempty list of channels from
  its tail to its head in which each channel is a `dep` step from the one before
  (`List.IsChain dep`). Its head `s.head p` is the last channel of the worm (`List.getLast`), and it
  requests `s.wants p` with `dep (s.head p) (s.wants p)`. A set `S` of packets is `Deadlocked` when
  it is nonempty and each packet in it requests a channel held by the worm of a packet in `S`; a
  packet `CanAdvance` when no worm holds the channel it requests. Prove the Dally–Seitz theorem: if
  the CDG is `Acyclic` (no chain of one or more dependencies, `Relation.TransGen dep`, leads from a
  channel back to itself), then no set of packets is deadlocked, and so, when there is at least one
  packet, some packet can advance.

GUIDE
  Entries R1–R21: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H195

/- MODEL: Dally–Seitz deadlock analysis of a wormhole-routed interconnect, reduced to this subset.
  · Channels form a finite type `C` (`[Finite C]`), packets an arbitrary type `P`. In hardware a
    channel buffers the flits of one packet at a time, but the theorem does not need worms to be
    disjoint, so `Config` does not require it.
  · Links are reliable: a packet is never dropped, never times out and never reroutes. No crashes,
    no losses.
  · A blocked packet HOLDS a worm: the nonempty list of channels its flits occupy, from tail to head.
    The routing function requested each channel of the worm while holding the one before it, so
    consecutive channels are CDG edges. The head flit REQUESTS one more channel, `wants p`, again a
    CDG edge from the head. The packet moves only when no worm holds `wants p`.
  · A deadlock is a nonempty set of packets that wait on each other: every packet of the set
    requests a channel some packet of the set holds (one packet waiting on its own worm counts).
  · No steps: the statements are about one frozen configuration, any configuration at all, not only
    the reachable ones. The only freedom is the CDG, the worms, the requests and the set `S`.
-/

-- BEGIN SPEC
-- A channel dependency graph is acyclic when no channel depends on itself through a chain of one or
-- more dependencies.
def Acyclic {C : Type} (r : C → C → Prop) : Prop := ∀ c, ¬ Relation.TransGen r c c

-- A frozen wormhole configuration over the CDG `dep`: every packet's worm is a nonempty
-- `dep`-chain of channels (tail first, head last), and its request extends the chain by one edge.
structure Config (C P : Type) (dep : C → C → Prop) where
  worm : P → List C
  worm_ne : ∀ p, worm p ≠ []
  worm_chain : ∀ p, List.IsChain dep (worm p)
  wants : P → C
  wants_dep : ∀ p, dep ((worm p).getLast (worm_ne p)) (wants p)

-- The channel holding the packet's head flit: the last channel of its worm.
def Config.head {C P : Type} {dep : C → C → Prop} (s : Config C P dep) (p : P) : C :=
  (s.worm p).getLast (s.worm_ne p)

-- Packet `p` can advance: no packet's worm holds the channel `p` requests.
def Config.CanAdvance {C P : Type} {dep : C → C → Prop} (s : Config C P dep) (p : P) : Prop :=
  ∀ q, s.wants p ∉ s.worm q

-- The packets of `S` are deadlocked: `S` is nonempty, and every packet of `S` requests a channel
-- that the worm of some packet of `S` holds.
def Config.Deadlocked {C P : Type} {dep : C → C → Prop} (s : Config C P dep) (S : Set P) : Prop :=
  S.Nonempty ∧ ∀ p ∈ S, ∃ q ∈ S, s.wants p ∈ s.worm q
-- END SPEC

/- SKELETON · wf_of_acyclic   (milestone 1: used by exists_maximal_head)
  `flip (Relation.TransGen dep) a b` is `Relation.TransGen dep b a`: the chain read backwards.
  Mathlib knows that on a FINITE type a transitive, irreflexive relation is well-founded, but it
  finds those two facts only as instances, so you add them to the context first.
  1. Transitivity of the backwards chain, as a local instance; its proof takes
     `a b c` and the two chains, and joins them in the other order (`hab` is a
     chain from `b` to `a`; R2 shows how `flip` reads, no tactic needed):     R1, R3
       have : IsTrans C (flip (Relation.TransGen dep)) := ⟨…⟩
  2. Irreflexivity, as a local instance; `hacyc` is that fact already:            R4
       checkpoint   this✝ : IsTrans C (flip (Relation.TransGen dep))
                    this : Std.Irrefl (flip (Relation.TransGen dep))
                    ⊢ WellFounded (flip (Relation.TransGen dep))
  3. The library lemma, with the relation given explicitly:                       R5
-/
-- MILESTONE (optional: change or delete)
theorem wf_of_acyclic {C : Type} [Finite C] {dep : C → C → Prop} (hacyc : Acyclic dep) :
    WellFounded (flip (Relation.TransGen dep)) := by
  -- WHY: `Finite.wellFounded_of_trans_of_irrefl` takes both facts as instances, and Mathlib has
  -- no instance for a `flip`ped relation, so they go into the context by `have`.
  have : IsTrans C (flip (Relation.TransGen dep)) :=
    ⟨fun a b c hab hbc => Relation.TransGen.trans hbc hab⟩
  have : Std.Irrefl (flip (Relation.TransGen dep)) := ⟨hacyc⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

/- SKELETON · mem_worm_reaches_head   (milestone 2: used by no_deadlock)
  Every channel of a worm leads, by zero or more `dep` steps, to that worm's head.
  1. Split the worm at `c`: `s.worm q = l₁ ++ c :: l₂`:                           R6
  2. The worm's chain, rewritten with that split, then its right part:
     `c :: l₂` is a chain too:                                   rw [hl] at h0, R7
  3. A chain leads from its first element to its last; here the first is `c`:    R8
       checkpoint   key : Relation.ReflTransGen dep ((c :: l₂).head ⋯) ((c :: l₂).getLast ⋯)
                    ⊢ Relation.ReflTransGen dep c (s.head q)
  4. Unfold `Config.head`, then replace `s.worm q` by the split. `rw [hl]` fails
     here (Traps); `simp only` does it:                                           R9, R10
       checkpoint   ⊢ Relation.ReflTransGen dep c ((l₁ ++ c :: l₂).getLast ⋯)
  5. The last element of `l₁ ++ c :: l₂` is the last element of `c :: l₂`:        R11
  6. That is `key` (`(c :: l₂).head ⋯` is `c` by definition):                     exact key
-/
-- MILESTONE (optional: change or delete)
theorem mem_worm_reaches_head {C P : Type} {dep : C → C → Prop} (s : Config C P dep) {q : P}
    {c : C} (hc : c ∈ s.worm q) : Relation.ReflTransGen dep c (s.head q) := by
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hc
  have h0 := s.worm_chain q
  rw [hl] at h0
  have hch := h0.right_of_append
  have key := List.relationReflTransGen_of_exists_isChain (c :: l₂) hch (List.cons_ne_nil c l₂)
  unfold Config.head
  -- WHY: `rw [hl]` fails ("motive is not type correct"): the proof `s.worm_ne q` inside
  -- `getLast` mentions `s.worm q`. `simp only` rewrites the list and fixes the proof.
  simp only [hl]
  rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil c l₂)]
  exact key

/- SKELETON · exists_maximal_head   (milestone 3: used by no_deadlock)
  Prove wf_of_acyclic first. A minimal element for the BACKWARDS chain is a head that no other
  head can be reached from: maximal for `Relation.TransGen dep`.
  1. The heads of the packets of `S` form the set `s.head '' S`, nonempty
     because `S` is:                                                              R13
  2. Take a minimal element of that set for milestone 1's relation; it is the
     head of some packet of `S`, so name that packet with the `rfl` pattern:      R12, R14
       checkpoint   p : P, hpS : p ∈ S,
                    hmin : ∀ x ∈ s.head '' S, ¬flip (Relation.TransGen dep) x (s.head p)
                    ⊢ ∃ p ∈ S, ∀ q ∈ S, ¬Relation.TransGen dep (s.head p) (s.head q)
  3. Give `p` and `hpS`; for each `q ∈ S`, apply `hmin` to the head of `q`, which
     lies in the image (`flip` is read backwards, so the types agree):            R15
-/
-- MILESTONE (optional: change or delete)
theorem exists_maximal_head {C P : Type} [Finite C] {dep : C → C → Prop}
    (hacyc : Acyclic dep) (s : Config C P dep) {S : Set P} (hS : S.Nonempty) :
    ∃ p ∈ S, ∀ q ∈ S, ¬ Relation.TransGen dep (s.head p) (s.head q) := by
  -- WHY: the image `s.head '' S` is the set of heads; `rfl` names the packet behind the minimum.
  obtain ⟨_, ⟨p, hpS, rfl⟩, hmin⟩ :=
    (wf_of_acyclic hacyc).has_min (s.head '' S) (hS.image _)
  exact ⟨p, hpS, fun q hq => hmin _ ⟨q, hq, rfl⟩⟩

/- SKELETON · no_deadlock
  In this theorem and wormhole_progress below, `:=` ends the spec and the hole is the `sorry` on
  the line after `-- END SPEC`: replace it with `by` and indented tactics (the milestones already
  start with `:= by`). Without `by`, Lean reads the first tactic as a term: `rintro ⟨hne, hall⟩`
  gives "Unknown identifier `rintro`", `by_contra h` gives "Unknown identifier `h`".
  Prove milestones 2 and 3 first. In a deadlocked set take the packet with a maximal head: a worm
  of the set holds its request, so its head would reach that worm's head by one or more steps.
  1. Assume `S` is deadlocked, and take the definition apart:                     R16
       checkpoint   hne : S.Nonempty, hall : ∀ p ∈ S, ∃ q ∈ S, s.wants p ∈ s.worm q ⊢ False
  2. The packet `p ∈ S` with a maximal head (milestone 3 at `hne`), then the
     packet `q ∈ S` whose worm holds `s.wants p` (`hall` at `p`):         obtain, obtain
       checkpoint   hp : ∀ q ∈ S, ¬Relation.TransGen dep (s.head p) (s.head q),
                    hqS : q ∈ S, hq : s.wants p ∈ s.worm q ⊢ False
  3. Turn the goal into the chain that maximality forbids:                        R17
       checkpoint   ⊢ Relation.TransGen dep (s.head p) (s.head q)
  4. One step `s.head p → s.wants p` (the field `s.wants_dep p`), then zero or
     more steps to `s.head q` (milestone 2 at `hq`):                              R18
-/
-- BEGIN SPEC
theorem no_deadlock {C P : Type} [Finite C] {dep : C → C → Prop}
    (hacyc : Acyclic dep) (s : Config C P dep) (S : Set P) : ¬ s.Deadlocked S :=
-- END SPEC
  by
    rintro ⟨hne, hall⟩
    obtain ⟨p, hpS, hp⟩ := exists_maximal_head hacyc s hne
    obtain ⟨q, hqS, hq⟩ := hall p hpS
    apply hp q hqS
    -- WHY: `s.wants_dep p` mentions `(s.worm p).getLast _`, which is `s.head p` by definition.
    exact Relation.TransGen.head' (s.wants_dep p) (mem_worm_reaches_head s hq)

/- SKELETON · wormhole_progress
  Prove no_deadlock first. If no packet could advance, every packet would wait on some worm, and the
  set of all packets, `Set.univ`, would be deadlocked.
  1. Assume that no packet can advance:                                           R19
       checkpoint   h : ¬∃ p, s.CanAdvance p ⊢ False
  2. Turn the goal into "all packets are deadlocked" (no_deadlock at `Set.univ`):  R17
       checkpoint   ⊢ s.Deadlocked Set.univ
  3. Its two parts: `Set.univ` is nonempty, then each packet waits:
                                                     R20, refine ⟨_, fun p _ => ?_⟩
       checkpoint   p : P, x✝ : p ∈ Set.univ ⊢ ∃ q ∈ Set.univ, s.wants p ∈ s.worm q
  4. Assume `p` does not wait:                                                    R19
       checkpoint   hp : ¬∃ q ∈ Set.univ, s.wants p ∈ s.worm q ⊢ False
  5. Then `p` can advance, which `h` rules out: give `h` the packet `p` and a
     proof of `∀ q, s.wants p ∉ s.worm q` built from `hp`:                        R21
-/
-- BEGIN SPEC
theorem wormhole_progress {C P : Type} [Finite C] [Nonempty P] {dep : C → C → Prop}
    (hacyc : Acyclic dep) (s : Config C P dep) : ∃ p, s.CanAdvance p :=
-- END SPEC
  by
    -- WHY: no constructive choice of `p` is needed; contradiction turns "some packet can
    -- advance" into "the set of all packets is not deadlocked", which is no_deadlock.
    by_contra h
    apply no_deadlock hacyc s Set.univ
    refine ⟨Set.univ_nonempty, fun p _ => ?_⟩
    by_contra hp
    exact h ⟨p, fun q hq => hp ⟨q, Set.mem_univ q, hq⟩⟩

end H195

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Look at a packet whose head is as far along the CDG as possible: no other head can be reached
    from it. Finiteness and acyclicity make `flip (Relation.TransGen dep)` well-founded (R5), and a
    well-founded relation has a minimal element in every nonempty set (R12). If a worm held that
    packet's request, its head would reach that worm's head (R8, R18): a contradiction. For
    wormhole_progress, a world where no packet can advance makes `Set.univ` deadlocked (R19).
H2. Milestone 1: `have : IsTrans C (flip (Relation.TransGen dep)) := ⟨fun a b c hab hbc => …⟩`
    (R1, R3), `have : Std.Irrefl (flip (Relation.TransGen dep)) := ⟨hacyc⟩` (R4), then R5.
    Milestone 2: `obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hc` (R6), the chain of `c :: l₂` by
    `.right_of_append` (R7), then `List.relationReflTransGen_of_exists_isChain` (R8).
    Milestone 3: `has_min` on `s.head '' S` with `hS.image _` (R12, R13).
H3. Milestone 1's join: `Relation.TransGen.trans hbc hab`. Milestone 2's goal: `unfold Config.head`,
    `simp only [hl]`, `rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil c l₂)]`, `exact key`.
    Milestone 3: `obtain ⟨_, ⟨p, hpS, rfl⟩, hmin⟩ := …`, then `exact ⟨p, hpS, fun q hq => hmin _
    ⟨q, hq, rfl⟩⟩`. no_deadlock: after the two `obtain`s, `apply hp q hqS`, then
    `exact Relation.TransGen.head' (s.wants_dep p) (mem_worm_reaches_head s hq)`.
    wormhole_progress: `by_contra h`, `apply no_deadlock hacyc s Set.univ`,
    `refine ⟨Set.univ_nonempty, fun p _ => ?_⟩`, `by_contra hp`,
    `exact h ⟨p, fun q hq => hp ⟨q, Set.mem_univ q, hq⟩⟩`.
-/
