/- E173 | A unidirectional 4-ring has a cyclic channel dependency graph | 2-3 min | Relation.TransGen, Relation.TransGen.single, Relation.TransGen.tail, refine, named arguments, rfl, Fin arithmetic, channel dependency graph, deadlock
GOAL
  A unidirectional ring of 4 nodes `0, 1, 2, 3` (type `Fin 4`, whose `+` wraps: `3 + 1 = 0`). Channel
  `c : Fin 4` is the directed link from node `c` to node `c + 1`. Routing is minimal and forward only,
  so a packet that arrives on channel `c` and is not yet at its destination requests channel `c + 1`
  next. The channel dependency graph (CDG) is the relation `dep c c'` ("a packet holding `c` may wait
  for `c'`"), here `c' = c + 1`. `Relation.TransGen dep c c'` says a chain of one or more dependencies
  leads from `c` to `c'`, and the CDG is `Acyclic` when no channel reaches itself that way. Prove the
  ring's CDG is not acyclic. A CDG cycle is the Dally–Seitz precondition for deadlock: four packets,
  each holding one channel and waiting for the next, block each other forever.

GUIDE
  Entries R1–R7: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace E173

-- BEGIN SPEC
-- Channel `c` of the unidirectional 4-ring goes from node `c` to node `c + 1`. A packet arriving on
-- channel `c` that is not yet at its destination requests channel `c + 1` next.
def dep (c c' : Fin 4) : Prop := c' = c + 1

-- A channel dependency graph is acyclic when no channel depends on itself through a chain of one or
-- more dependencies.
def Acyclic {C : Type} (r : C → C → Prop) : Prop := ∀ c, ¬ Relation.TransGen r c c
-- END SPEC

/- SKELETON · ring_cdg_not_acyclic
  1. `¬ Acyclic dep` is an implication to `False`: assume `h : Acyclic dep`, then use `h`
     at channel 0                                                                             R1, R2
     Checkpoint: the goal is then `Relation.TransGen dep 0 0`, the cycle 0 → 1 → 2 → 3 → 0.
  2. Peel the last hop 3 → 0 off the chain: name the channel before it, prove the hop inline   R4, R6
     (without the name the hop is `dep ?b 0`, and `rfl` cannot prove it: R5)
     Checkpoint: the goal is then `Relation.TransGen dep 0 3`.
  3. The same for the hops 2 → 3 and 1 → 2                                                   R4, R6
  4. One hop is left, 0 → 1: a chain of one step                                             R3, R6
-/
-- BEGIN SPEC
theorem ring_cdg_not_acyclic : ¬ Acyclic dep :=
-- END SPEC
  by
    intro h
    apply h 0
    refine Relation.TransGen.tail (b := 3) ?_ (by rfl)
    refine Relation.TransGen.tail (b := 2) ?_ (by rfl)
    refine Relation.TransGen.tail (b := 1) ?_ (by rfl)
    exact Relation.TransGen.single (by rfl)

end E173

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `¬ Acyclic dep` means `Acyclic dep → False`. `intro h` (R1) and `apply h 0` (R2) leave
    `Relation.TransGen dep 0 0`: build the chain 0 → 1 → 2 → 3 → 0 by hand.
H2. `Relation.TransGen` has two constructors: `single` (one hop) and `tail` (a chain to `b`, then a
    hop `b → c`). Work from the end of the chain with `tail`, naming `b` each time (R4), and prove
    each hop with `rfl`, which computes `3 + 1 = 0` in `Fin 4` (R6). `decide` cannot prove a hop:
    `dep` is a definition with no `Decidable` instance.
H3. `refine Relation.TransGen.tail (b := 3) ?_ (by rfl)`, then the same with `b := 2` and `b := 1`,
    and finally `exact Relation.TransGen.single (by rfl)`.
-/
