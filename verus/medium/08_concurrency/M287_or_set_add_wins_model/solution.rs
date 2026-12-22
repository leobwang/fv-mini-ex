// M287 | OR-set: a concurrent add wins | 15-20 min | spec transition system, CRDT, Seq of structs with Set fields, Set::filter and union, fresh-tag invariant, induction from the middle of a trace, exists witness in a Set [R44]
// GOAL
//   An observed-remove set (OR-set) is a set of ints that several replicas (copies on different
//   machines) change without asking each other. An ENTRY (x, tag) is an element x with a tag that
//   no other add ever gets. Replica i stores rep[i] = Rep { adds, rems }, two sets of entries that
//   only grow; an entry in rems, a TOMBSTONE, is deleted for good. lookup(r, x), "x is in the set
//   that r shows", means: r.adds holds some entry (x, tag) that is not in r.rems. The steps:
//       Add { i, x }     replica i puts (x, (i, clock)) into its adds; clock goes up by 1.
//       Remove { i, x }  replica i puts observed(rep[i], x), the entries for x in its own adds,
//                        into its rems. It cannot delete an entry it has not seen.
//       Merge { i, j }   replica i unions rep[j] into its own: adds with adds, rems with rems.
//   A run is given as tr, its states in order, and steps: steps[k] leads from tr[k] to tr[k + 1].
//   valid_trace(tr, steps) says that tr[0] is the initial state (three empty replicas, clock 0) and
//   that every step is one of the three above.
//   Take one add: steps[a] is Add { i, x }, and e = (x, (i, tr[a].clock)) is the entry it makes. A
//   remove of x is CONCURRENT with this add if it runs after step a, at a replica that has not
//   received e. (A remove that ran before step a is simply earlier.)
//   never_observed(tr, steps, a, n, e) says that all removes of x after step a and before state n
//   are concurrent with the add. Prove that the add wins:
//   1. inv_at: every state of a run satisfies inv: each tag in use has a number below clock, so the
//      next tag is new. (inv is frozen, and so are inv_init and inv_step, which are proved.)
//   2. alive_at: in state n, replica i still has e, and no replica has a tombstone for e.
//   3. add_wins: in state n, replica i shows x, and so does every replica that has received e.
//   The corollary at the end is the textbook case: i adds x, j removes x, i merges j: x stays.
//   Named simplifications: a merge reads the other replica's current state in one step (no message
//   channel), and one global clock stands for any scheme that never gives out a tag twice. Memory
//   model: one step at a time (sequentially consistent). Safety only: nothing says that a merge
//   ever happens, and it is not proved here that the replicas end up equal.
//
// GUIDE
//   Entries R1–R6 and W1, W2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each proof fn with a hole has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
type Entry = (int, (nat, nat));  // (element, tag); a tag is (the replica that added it, clock value)

struct Rep {
    adds: Set<Entry>,  // every entry this replica has received
    rems: Set<Entry>,  // tombstones: the entries that are deleted
}

struct State {
    rep: Seq<Rep>,  // rep[i]: what replica i stores
    clock: nat,     // the number for the next tag
}

enum Step {
    Add { i: nat, x: int },
    Remove { i: nat, x: int },
    Merge { i: nat, j: nat },
}

// x is in the set that replica r shows
spec fn lookup(r: Rep, x: int) -> bool {
    exists|tag: (nat, nat)| #[trigger] r.adds.contains((x, tag)) && !r.rems.contains((x, tag))
}

// the entries for x that replica r has received
spec fn observed(r: Rep, x: int) -> Set<Entry> {
    r.adds.filter(|e: Entry| e.0 == x)
}

spec fn init(s: State) -> bool {
    let empty = Rep { adds: Set::empty(), rems: Set::empty() };
    s == State { rep: seq![empty, empty, empty], clock: 0 }
}

// step st takes the system from s to t
spec fn next(s: State, t: State, st: Step) -> bool {
    match st {
        Step::Add { i, x } => {
            let r = s.rep[i as int];
            let r1 = Rep { adds: r.adds.insert((x, (i, s.clock))), ..r };
            i < 3 && t == State { rep: s.rep.update(i as int, r1), clock: s.clock + 1 }
        },
        Step::Remove { i, x } => {
            let r = s.rep[i as int];
            let r1 = Rep { rems: r.rems.union(observed(r, x)), ..r };
            i < 3 && t == State { rep: s.rep.update(i as int, r1), ..s }
        },
        Step::Merge { i, j } => {
            let r = s.rep[i as int];
            let q = s.rep[j as int];
            let r1 = Rep { adds: r.adds.union(q.adds), rems: r.rems.union(q.rems) };
            i < 3 && j < 3 && t == State { rep: s.rep.update(i as int, r1), ..s }
        },
    }
}

spec fn valid_trace(tr: Seq<State>, steps: Seq<Step>) -> bool {
    &&& tr.len() == steps.len() + 1
    &&& init(tr[0])
    &&& forall|k: int| 0 <= k < steps.len() ==> next(tr[k], tr[k + 1], #[trigger] steps[k])
}

// every tag in use has a number below clock
spec fn inv(s: State) -> bool {
    &&& s.rep.len() == 3
    &&& forall|r: int, e: Entry| 0 <= r < 3 && #[trigger] s.rep[r].adds.contains(e) ==> e.1.1 < s.clock
    &&& forall|r: int, e: Entry| 0 <= r < 3 && #[trigger] s.rep[r].rems.contains(e) ==> e.1.1 < s.clock
}

// given, already proved
proof fn inv_init(s: State)
    requires
        init(s),
    ensures
        inv(s),
{
}

// given, already proved
proof fn inv_step(s: State, t: State, st: Step)
    requires
        inv(s),
        next(s, t, st),
    ensures
        inv(t),
{
}

// each remove of e's element after step a and before state n runs at a replica that does not have e
spec fn never_observed(tr: Seq<State>, steps: Seq<Step>, a: int, n: int, e: Entry) -> bool {
    forall|k: int| a < k < n ==> (#[trigger] steps[k] matches Step::Remove { i, x } ==>
        x == e.0 ==> !tr[k].rep[i as int].adds.contains(e))
}

// replica i has the entry e, and no replica has a tombstone for it
spec fn alive(s: State, i: nat, e: Entry) -> bool {
    &&& i < 3 && s.rep.len() == 3
    &&& s.rep[i as int].adds.contains(e)
    &&& forall|r: int| 0 <= r < 3 ==> !(#[trigger] s.rep[r]).rems.contains(e)
}
// END SPEC

/* SKELETON · inv_at
  Induction on k: the claim for state k from the claim for state k - 1.
  1. For k == 0 there is nothing to write: tr[0] is an initial state, and the verifier sees that
     it satisfies inv. (inv_init says the same. Calling it is allowed, not needed.)
  2. For k > 0, the induction hypothesis: this proof fn for k - 1 gives inv of tr[k - 1].      R1
  3. For k > 0, carry inv over the step from tr[k - 1] to tr[k] with inv_step.                 R1
  Checkpoints (try them on a copy with tools/check-file <copy>).
  Without 2: "precondition not satisfied" on `inv(s)`, at the call of inv_step.
  Without 3: "postcondition not satisfied" on `inv(tr[k])`.
  With 2 and 3 not under `if k > 0`: "could not prove termination", and "precondition not
  satisfied" on `0 <= k < tr.len()`, at the call for k - 1.
*/
// BEGIN SPEC
proof fn inv_at(tr: Seq<State>, steps: Seq<Step>, k: int)
    requires
        valid_trace(tr, steps),
        0 <= k < tr.len(),
    ensures
        inv(tr[k]),
    decreases k,
// END SPEC
{
    if k > 0 {
        inv_at(tr, steps, k - 1);
        inv_step(tr[k - 1], tr[k], steps[k - 1]);
    }
}

/* SKELETON · alive_at
  Induction on n that starts at the add: first n == a + 1, then from n - 1 to n.               R5
  1. Name the last step: steps[n - 1] leads from tr[n - 1] to tr[n]. valid_trace says so, but the
     verifier uses it only for a step that you mention.                                        R2
  2. n == a + 1: the last step is the add. It gives replica i the entry e (R3). Why does no replica
     have a tombstone for e? Because its tag is new: use inv_at for the right state.           R4
  3. n > a + 1: the induction hypothesis, this proof fn for n - 1.                             R5
     What the last step does to e needs no text (R3): an add touches no rems; a remove of x runs
     where e is not in adds, by never_observed; a merge unions two rems that both lack e.      W1
  Checkpoints (try them on a copy with tools/check-file <copy>). All but the last give the same
  message, "postcondition not satisfied" on `alive(tr[n], …)`. The ✘ lines of the tree differ:
  Without 1, or without 3: ✘ on all three parts of alive.
  Without the inv_at of 2: ✘ on `rep.len() == 3` and on the rems part, not on the adds part.
  With inv_at for state n in 2: ✘ on the rems part only.
  With 3 not under `n > a + 1`: "precondition not satisfied" on `0 <= a < n < tr.len()`.
*/
// BEGIN SPEC
proof fn alive_at(tr: Seq<State>, steps: Seq<Step>, a: int, n: int, i: nat, x: int)
    requires
        valid_trace(tr, steps),
        0 <= a < n < tr.len(),
        steps[a] == (Step::Add { i, x }),
        never_observed(tr, steps, a, n, (x, (i, tr[a].clock))),
    ensures
        alive(tr[n], i, (x, (i, tr[a].clock))),
    decreases n,
// END SPEC
{
    // WHY: names steps[n - 1], the trigger of the forall in valid_trace.
    assert(next(tr[n - 1], tr[n], steps[n - 1]));
    if n == a + 1 {
        inv_at(tr, steps, a);
    } else {
        alive_at(tr, steps, a, n - 1, i, x);
    }
}

/* SKELETON · add_wins
  1. Use alive_at for state n. Its result names the entry e as a pair (x, tag), and that tag is the
     witness that lookup asks for, at replica i and at every replica that has e.           R6, W2
  Checkpoints (try them on a copy with tools/check-file <copy>).
  Without 1: "postcondition not satisfied" on both clauses.
  With inv_at for state n instead: the same two errors. inv does not say that anybody has e.
*/
// BEGIN SPEC
proof fn add_wins(tr: Seq<State>, steps: Seq<Step>, a: int, n: int, i: nat, x: int)
    requires
        valid_trace(tr, steps),
        0 <= a < n < tr.len(),
        steps[a] == (Step::Add { i, x }),
        never_observed(tr, steps, a, n, (x, (i, tr[a].clock))),
    ensures
        lookup(tr[n].rep[i as int], x),
        forall|r: int| 0 <= r < 3 && #[trigger] tr[n].rep[r].adds.contains((x, (i, tr[a].clock)))
            ==> lookup(tr[n].rep[r], x),
// END SPEC
{
    alive_at(tr, steps, a, n, i, x);
}

// BEGIN SPEC
// The textbook case, given: replica i adds x, replica j removes x, then i merges j.
proof fn concurrent_add_survives(tr: Seq<State>, steps: Seq<Step>, a: int, i: nat, j: nat, x: int)
    requires
        valid_trace(tr, steps),
        0 <= a && a + 3 < tr.len(),
        i != j,
        steps[a] == (Step::Add { i, x }),
        steps[a + 1] == (Step::Remove { i: j, x }),
        steps[a + 2] == (Step::Merge { i, j }),
    ensures
        lookup(tr[a + 3].rep[i as int], x),
{
    inv_at(tr, steps, a);
    assert(next(tr[a], tr[a + 1], steps[a]));
    add_wins(tr, steps, a, a + 3, i, x);
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. All three proofs are short: they only call proof fns that exist and name one step. inv_at is a
    plain induction over the run (R1). alive_at is an induction that starts at the add (R5), and
    W1 has the same shape. add_wins is a consequence of alive_at (W2).
H2. inv_at: under `if k > 0`, call inv_at for k - 1, then inv_step (R1). alive_at: first assert the
    last step (R2). Then two cases: for n == a + 1 use the invariant of the state BEFORE the add,
    where e's tag was still unused (R4); otherwise use alive_at for n - 1 (R5).
H3. alive_at: assert(next(tr[n - 1], tr[n], steps[n - 1]));
              if n == a + 1 { inv_at(tr, steps, a); } else { … }
    add_wins: the one call alive_at(tr, steps, a, n, i, x);
*/
