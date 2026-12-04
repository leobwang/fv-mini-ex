/- M328 | Broadcast in the telephone model needs ⌈log₂ n⌉ rounds, and 3 suffice for 8 nodes | 15-20 min | telephone broadcast, Finset.card, induction generalizing, calc, Nat.clog, decide, #eval, mathlib
GOAL
  `S : Finset V` is the set of nodes that know the message. A round `call : V → V` lets every informed
  node `v` call the node `call v`, so S becomes `pushRound call S = S ∪ S.image call`, and `run calls S`
  plays a list of rounds in order. Prove that each round at most doubles S, so a broadcast from one root
  to all n = `Fintype.card V` nodes needs at least ⌈log₂ n⌉ = `Nat.clog 2 n` rounds. Then design a
  3-round schedule `sched` that informs all 8 nodes of `Fin 8` from node 0 (⌈log₂ 8⌉ = 3: optimal).

GUIDE
  Entries R1–R14: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M328

/- MODEL: MPI_Bcast's binomial-tree broadcast in the push telephone model, reduced to this subset.
  · Nodes are a finite type `V` with decidable equality (`Fin 8` for the concrete instance). The state
    is the `Finset V` of informed nodes: who knows the message, not its contents.
  · Links: every node can call every node, reliably and synchronously, and every round takes one time
    unit. No crashes, no losses.
  · A round is `call : V → V`. Every informed node `v` places ONE call, to `call v`, which then KNOWS the
    message. Calls placed by uninformed nodes carry nothing. Two callers may call the same node, and a
    call to an informed node is wasted. (Push model: one OUTGOING call per node, any number incoming.
    The classical telephone model allows one call per node in total; it is stricter, so the lower
    bound proved here holds there too.)
  · The number of rounds is `calls.length`. The only freedom is whom each node calls in each round.
-/

-- BEGIN SPEC
def pushRound {V : Type} [DecidableEq V] (call : V → V) (S : Finset V) : Finset V :=
  S ∪ S.image call

def run {V : Type} [DecidableEq V] : List (V → V) → Finset V → Finset V
  | [], S => S
  | call :: calls, S => run calls (pushRound call S)
-- END SPEC

/- SKELETON · card_run_le
  The three spec theorems end in `:=`, and the hole is the `sorry` on the line after `-- END SPEC`:
  replace it with `by` and indented tactics. Without `by`, Lean reads the first tactic as a term:
  `induction calls generalizing S with` gives "Unknown identifier `induction`".
  1. Induct on the list of rounds. The first round changes the informed set, so the IH must
     hold for every starting set:                                                         R1
     checkpoint   ih : ∀ (S : Finset V), (run calls S).card ≤ 2 ^ calls.length * S.card
  2. `nil`: unfold `run` and simplify:                                                     simp [run]
  3. `cons`: first the one-round fact `h1 : (pushRound call S).card ≤ 2 * S.card`.
     Add the two card bounds, unfold `pushRound`, then let omega add them up:             R3, R4, R2, R5
  4. A `calc` chain: unfold one round of `run`; the IH at the NEW set `pushRound call S`;
     `h1` under the factor `2 ^ calls.length`; finally the length and the powers of 2:    R6, R2, R7, R8, ring
-/
-- BEGIN SPEC
theorem card_run_le {V : Type} [DecidableEq V] (calls : List (V → V)) (S : Finset V) :
    (run calls S).card ≤ 2 ^ calls.length * S.card :=
-- END SPEC
  by
    -- WHY: without `generalizing S` the IH speaks only about the original S, but the
    -- `cons` case needs it at the bigger set `pushRound call S`.
    induction calls generalizing S with
    | nil => simp [run]
    | cons call calls ih =>
      have h1 : (pushRound call S).card ≤ 2 * S.card := by
        have hu := Finset.card_union_le S (S.image call)
        have hi := Finset.card_image_le (s := S) (f := call)
        -- WHY: omega treats `(pushRound call S).card` and `(S ∪ image call S).card` as
        -- different unknowns, so unfold first.
        rw [pushRound]
        omega
      calc (run (call :: calls) S).card
          = (run calls (pushRound call S)).card := by rw [run]
        _ ≤ 2 ^ calls.length * (pushRound call S).card := ih _
        _ ≤ 2 ^ calls.length * (2 * S.card) := Nat.mul_le_mul_left _ h1
        _ = 2 ^ (call :: calls).length * S.card := by rw [List.length_cons]; ring

/- SKELETON · rounds_lower_bound
  1. Turn the logarithm into a power of 2:                                                R9
     checkpoint   ⊢ Fintype.card V ≤ 2 ^ calls.length
  2. The previous theorem at the root's singleton:                     have hb := card_run_le …
  3. In `hb`: the broadcast reached everyone (`h`), count `univ`, count `{root}`:          R10, R11, R12
     checkpoint   hb : Fintype.card V ≤ 2 ^ calls.length
-/
-- BEGIN SPEC
theorem rounds_lower_bound {V : Type} [Fintype V] [DecidableEq V] (calls : List (V → V))
    (root : V) (h : run calls {root} = Finset.univ) :
    Nat.clog 2 (Fintype.card V) ≤ calls.length :=
-- END SPEC
  by
    rw [Nat.clog_le_iff_le_pow (by norm_num)]
    have hb := card_run_le calls {root}
    rw [h, Finset.card_univ, Finset.card_singleton, mul_one] at hb
    exact hb

/- SKELETON · sched (definition body)
  1. A round at most doubles the informed set, so 3 rounds reach 8 nodes only if every round
     doubles it: {0}, then 2 nodes, 4, 8. In every round each informed node must call a
     DIFFERENT uninformed node.
  2. Write the rule as a recurrence first: if after some round the informed set is
     {0, …, m − 1}, which call, the same rule `fun i => …` for every node, makes the next
     informed set {0, …, 2m − 1}? Then write the list: one call per round, in `Fin 8`
     arithmetic, which wraps around mod 8.
  3. Test it with the `#eval` of the next SKELETON before proving anything:                R13
-/
-- BEGIN SPEC
def sched : List (Fin 8 → Fin 8) :=
-- END SPEC
  -- WHY: round k doubles {0, …, 2^k − 1} by sending each informed i to i + 2^k, a node
  -- that is not yet informed, and no two informed nodes call the same one.
  [fun i => i + 1, fun i => i + 2, fun i => i + 4]

/- SKELETON · sched_informs_all
  Design `sched` first. While `sched` is still `sorry`, `decide` cannot evaluate it: it fails with
  "Tactic `decide` failed … did not reduce to `isTrue` or `isFalse`", and the file is FAIL, not TODO.
  1. Test the design: `#eval` the informed sets after 0, 1, 2 and 3 rounds,
     `(List.range 4).map fun k => run (sched.take k) {0}`. Each set must double the one
     before it, and the last must hold all 8 nodes (printed in any order):                 R13
  2. Every value in the statement is concrete, so Lean evaluates both conjuncts:          R14
-/
-- BEGIN SPEC
theorem sched_informs_all : sched.length = 3 ∧ run sched {0} = Finset.univ :=
-- END SPEC
  by
    decide

end M328

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. One round adds at most one node per informed node: `pushRound call S` is `S` plus the image of
    `S`, and an image is never bigger than its source (R3, R4). The IH is needed at the set after the
    first round, not at `S`, so induct with `generalizing S` (R1).
H2. In the `cons` case, after `h1`:
      calc (run (call :: calls) S).card = (run calls (pushRound call S)).card := by rw [run]
        _ ≤ 2 ^ calls.length * (pushRound call S).card := ih _
        _ ≤ 2 ^ calls.length * (2 * S.card) := Nat.mul_le_mul_left _ h1
        _ = 2 ^ (call :: calls).length * S.card := by …        (R8, then ring)
    Lower bound: `rw [Nat.clog_le_iff_le_pow (by norm_num)]`, then `have hb := card_run_le calls {root}`.
H3. `rw [h, Finset.card_univ, Finset.card_singleton, mul_one] at hb`, then `exact hb`.
    Schedule: in round k every node `i` calls `i + 2 ^ k`, so
    `sched := [fun i => i + 1, fun i => i + 2, fun i => i + 4]`, and `decide` proves it.
-/
