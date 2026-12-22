// M274 | Multi-robot reservation table: no vertex or swap conflicts | 20 min | learner-written search loops, disjunctive predicate as trigger, exists witness, choose for symmetry, pairwise invariant over Vec<Vec<u32>>, &mut self
// GOAL
//   Several robots share one map. Before a robot drives, it reserves a plan: the cell it will occupy
//   at each tick (a tick is one time step). The table accepts a plan only when it conflicts with no
//   plan accepted before. The check is the one of CBS (Conflict-Based Search, a multi-robot path
//   planner; Sharon et al. 2015), and the table plays the role of the traffic schedule in Open-RMF
//   (rmf_traffic). Subset modeled: a fixed horizon of H = 64 ticks. Every cell of the map has one
//   number, its id (for example row * width + column), and a plan is a Vec<u32> of exactly H ids:
//   p[t] is the cell at tick t, and waiting repeats a cell. Changed here: Open-RMF reports a
//   conflict and lets the robots negotiate, while this table refuses the plan. Left out: whether
//   consecutive cells are neighbours, robots following each other closely, and what happens after
//   the horizon.
//   bad(p, q, t) says that plans p and q conflict at tick t, in one of two ways:
//     vertex conflict   both robots are in the same cell at tick t
//     swap conflict     they trade cells between ticks t and t + 1 (they would meet head-on)
//   conflict(p, q) says that this happens at some tick t < H. Example: p = [1, 2, 2, ...] and
//   q = [2, 1, 1, ...] are never in the same cell, but they swap between ticks 0 and 1.
//   The invariant wf of the table is given: every plan has H entries, and no earlier plan conflicts
//   with a later one.
//   Write try_reserve(p): add p at the end and return true exactly when p has H entries and
//   conflicts with no plan in the table; otherwise return false and change nothing. Then prove
//   no_collisions: in a table with wf, two different robots never collide at any tick.
//
// GUIDE
//   Entries R1–R7, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two functions below each have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

fn conflict_exec(p: &Vec<u32>, q: &Vec<u32>) -> (r: bool)
    requires
        p.len() == H,
        q.len() == H,
    ensures
        r == conflict(p@, q@),
{
    for t in 0..H
        invariant
            p.len() == H,
            q.len() == H,
            forall|k: int| 0 <= k < t ==> !bad(p@, q@, k),
    {
        if p[t] == q[t] || (t + 1 < H && p[t] == q[t + 1] && p[t + 1] == q[t]) {
            assert(bad(p@, q@, t as int));
            return true;
        }
    }
    false
}

proof fn lemma_conflict_sym(p: Seq<u32>, q: Seq<u32>)
    ensures
        conflict(p, q) ==> conflict(q, p),
{
    if conflict(p, q) {
        let t = choose|t: int| 0 <= t < H && bad(p, q, t);
        assert(bad(q, p, t));
    }
}

// Given, nothing to write in this block: the conflicts, the table, its invariant, the empty table.
// BEGIN SPEC
const H: usize = 64;  // the horizon, in ticks

// Plans p and q conflict at tick t: the same cell, or a swap between ticks t and t + 1.
spec fn bad(p: Seq<u32>, q: Seq<u32>, t: int) -> bool {
    p[t] == q[t] || (t + 1 < H && p[t] == q[t + 1] && p[t + 1] == q[t])
}

spec fn conflict(p: Seq<u32>, q: Seq<u32>) -> bool {
    exists|t: int| 0 <= t < H && #[trigger] bad(p, q, t)
}

struct Schedule {
    plans: Vec<Vec<u32>>,  // plans[i][t] = the cell of robot i at tick t
}

impl Schedule {
    spec fn wf(&self) -> bool {
        &&& forall|i: int| 0 <= i < self.plans.len() ==> (#[trigger] self.plans[i]).len() == H
        &&& forall|i: int, j: int|
            0 <= i < j < self.plans.len() ==> !#[trigger] conflict(self.plans[i]@, self.plans[j]@)
    }

    fn new() -> (s: Schedule)
        ensures
            s.wf(),
            s.plans.len() == 0,
    {
        Schedule { plans: Vec::new() }
    }
// END SPEC

    /* SKELETON · try_reserve
      1. Write a helper fn at the top of the verus! block, outside the impl: do two plans of H
         entries conflict? Its ensures says that the returned bool is the spec's `conflict`. One
         loop over the ticks, with an early return of true. Exec code cannot call `bad`, so write
         its test out.                                                                         R2
         The loop forgets the two lengths from your `requires`: restate them.                  R4
         Before `return true`, name the tick you found, in terms of `bad`.                     R1
      2. Write a proof fn next to it: if p conflicts with q, then q conflicts with p. Get the tick
         out of the hypothesis (R3), then name it for the goal (R1).
      3. In try_reserve: refuse a plan of the wrong length. Nothing to prove there.
      4. Loop over the table with helper 1 and refuse at the first conflict. Invariants:
           self.wf()                         restated from `requires`                          R4
           p.len() == H                      known from step 3, forgotten by the loop          R4
           forall|k: int| 0 <= k < j ==> …   what the passes so far have found out             W1
         The refusal needs no proof step.
      5. After the loop p is accepted. The push creates new pairs of plans. Work out which ones, and
         in which order wf names the two plans of such a pair. Compare that with what the loop's
         invariant says, and close the difference before the push.                         R5, R6
      6. Push p and return true.
      Checkpoints (measured with helper 1 called as helper(&p, &self.plans[j])).
      - Helper 1 without the assert before `return true`: "postcondition not satisfied" on its
        ensures, at that return. Without the loop's "none so far" invariant: the same clause, at the
        final `false`. With the swap test forgotten: "invariant not satisfied at end of loop body".
        Without the two lengths in the invariant: "precondition not satisfied" at the reads p[t] and
        q[t].
      - The proof fn of step 2 with the tick but without naming it for the goal: "postcondition not
        satisfied" on its ensures.
      - Table loop without self.wf(): "precondition not satisfied" at the call of helper 1 (the
        length of plans[j]), and "postcondition not satisfied" on `final(self).wf()` at the refusal.
        Without p.len() == H: only the first of these, now about the length of p.
      - Without the third invariant: "postcondition not satisfied" on the `ok <==> …` clause at the
        end of the function, and "assertion failed" on your assert of step 5.
      - Without step 5: "postcondition not satisfied" on `final(self).wf()` at the end of the
        function, with ✘ on the `!(conflict(…))` line of the ✔/✘ tree.
      (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
    */
// BEGIN SPEC
    fn try_reserve(&mut self, p: Vec<u32>) -> (ok: bool)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            ok <==> p.len() == H && forall|j: int|
                0 <= j < old(self).plans.len() ==> !#[trigger] conflict(p@, old(self).plans[j]@),
            final(self).plans@ == if ok { old(self).plans@.push(p) } else { old(self).plans@ },
// END SPEC
    {
        if p.len() != H {
            return false;
        }
        for j in 0..self.plans.len()
            invariant
                self.wf(),
                p.len() == H,
                forall|k: int| 0 <= k < j ==> !#[trigger] conflict(p@, self.plans[k]@),
        {
            if conflict_exec(&p, &self.plans[j]) {
                return false;
            }
        }
        proof {
            // WHY: the loop compared p with plans[k]; wf of the longer table needs plans[k] with p.
            assert forall|k: int| 0 <= k < self.plans.len() implies !#[trigger] conflict(
                self.plans[k]@,
                p@,
            ) by {
                lemma_conflict_sym(self.plans[k]@, p@);
            }
        }
        self.plans.push(p);
        true
    }
}

/* SKELETON · no_collisions
  1. wf speaks about `conflict`, `conflict` speaks about `bad`, and the goals speak about cells. The
     verifier does not go down these levels by itself: name one fact per level, for these two plans
     and this tick.                                                                            R7
  2. wf names a pair in one order only, the earlier plan first. i and j come in either order.
  Checkpoints.
  - Empty body: "postcondition not satisfied" on both clauses. The same if you name only the
    `conflict` facts, or if you treat only i < j.
  - Naming only the `bad` facts: "assertion failed" on each of them.
  - Using the i < j facts without a case split: "assertion failed" on the first one, the `conflict`
    fact.
*/
// BEGIN SPEC
// In a table with wf, robots i and j are never in the same cell and never swap cells.
proof fn no_collisions(s: Schedule, i: int, j: int, t: int)
    requires
        s.wf(),
        0 <= i < s.plans.len(),
        0 <= j < s.plans.len(),
        i != j,
        0 <= t < H,
    ensures
        s.plans[i][t] != s.plans[j][t],
        t + 1 < H ==> !(s.plans[i][t] == s.plans[j][t + 1] && s.plans[i][t + 1] == s.plans[j][t]),
// END SPEC
{
    if i < j {
        assert(!conflict(s.plans[i]@, s.plans[j]@));
        assert(!bad(s.plans[i]@, s.plans[j]@, t));
    } else {
        assert(!conflict(s.plans[j]@, s.plans[i]@));
        assert(!bad(s.plans[j]@, s.plans[i]@, t));
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three searches hide in this problem: over the ticks (helper 1), over the table (try_reserve), and
    in the proofs, where the verifier will not search for you: it uses `exists` and `forall` facts
    only at terms that you write down (R1, R7).
H2. Both loops keep "nothing found so far" (R2, W1). For the push, the only new pairs are (k, new)
    with the old plan first, while the loop checked p against plans[k] with p first: the symmetry
    lemma turns each one round (R3, R5, R6). In no_collisions split on i < j, and in the
    other case use wf and `bad` with the plans exchanged (R7).
H3. Helper 1: invariants p.len() == H, q.len() == H (R4) and
      forall|k: int| 0 <= k < t ==> !bad(p@, q@, k)
    and before `return true`: assert(bad(p@, q@, t as int));
    Table loop: invariant forall|k: int| 0 <= k < j ==> !#[trigger] conflict(p@, self.plans[k]@)
    lemma_conflict_sym(p, q) ensures conflict(p, q) ==> conflict(q, p). Its body: inside
    if conflict(p, q) { … }, choose the tick t with bad(p, q, t) (R3), then name the same tick for
    the exchanged plans, assert(bad(q, p, t)) (R1). Before the push:
      assert forall|k: int| 0 <= k < self.plans.len() implies
          !#[trigger] conflict(self.plans[k]@, p@) by { lemma_conflict_sym(self.plans[k]@, p@); }
    no_collisions, case i < j:
      assert(!conflict(s.plans[i]@, s.plans[j]@)); assert(!bad(s.plans[i]@, s.plans[j]@, t));
*/
