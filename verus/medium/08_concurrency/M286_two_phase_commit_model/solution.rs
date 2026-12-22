// M286 | Two-phase commit is atomic | 15-20 min | spec transition system, set of sent messages, enum Step, frozen inductive invariant, lemma_subset_equality, assert forall, induction over a run [R43]
// GOAL
//   Several databases take part in one transaction. TWO-PHASE COMMIT makes them all commit it or
//   all abort it. Phase 1: each PARTICIPANT votes yes or no in a message to one COORDINATOR.
//   Phase 2: the coordinator decides, commit only if everybody voted yes, and sends the decision.
//   This is a proof about a MODEL with one coordinator and the participants 0, 1, 2. A State is one
//   snapshot of the whole system. next(s, t, st) says that the single step st takes the system from
//   s to t. The kinds of step are the variants of Step; nodes take them in any order. For votes and
//   decisions, true means yes / commit and false means no / abort; None means "not yet".
//   net is the set of all messages ever sent. Receiving a message does not remove it, and nobody is
//   ever forced to receive it: so messages may be lost, delayed, reordered or received twice. That
//   is why the coordinator collects a SET yes of voters. With a plain counter, one yes vote that
//   arrives three times would count as three votes.
//   valid_trace(tr, steps) says that tr is a RUN: tr[0] is a start state, and steps[k] takes tr[k]
//   to tr[k + 1]. decided(s, d) says that the coordinator or some participant has decided d. ATOMIC
//   is safe(s): no two nodes have decided differently, and after a commit every vote is yes.
//   The invariant inv is given, with the proofs that every start state satisfies it (inv_init) and
//   that it implies safe (inv_safe). Prove:
//   1. inv_step: every step keeps inv.
//   2. inv_at: inv holds in every state of every run (induction over the run).
//   3. atomic_commit: the last state of every run is safe. Every reachable state is the last state
//      of some run, so two-phase commit is atomic.
//   Named simplifications: participants vote without being asked; a crashed node is one that takes
//   no more steps; the coordinator never forgets its decision. Safety only: nothing here says that
//   a node ever decides. (In real two-phase commit, as in this model, a yes voter can wait forever
//   for a coordinator that crashed.)
//
// GUIDE
//   Entries R1–R6 and W1–W3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each proof fn with a hole has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::set_lib::lemma_subset_equality;

verus! {

// BEGIN SPEC
enum Msg {
    Vote { p: nat, yes: bool },     // participant p's vote, for the coordinator
    Decision { commit: bool },      // the coordinator's decision, for everybody
}

struct State {
    vote: Seq<Option<bool>>,    // vote[p]: how participant p voted
    dec: Seq<Option<bool>>,     // dec[p]: what participant p has decided
    yes: Set<nat>,              // coordinator: the participants whose yes vote it has received
    coord: Option<bool>,        // coordinator: its decision
    net: Set<Msg>,              // every message sent so far
}

enum Step {
    CastVote { p: nat, yes: bool },     // p votes, once, and sends the vote
    CountYes { p: nat },                // the coordinator receives a yes vote of p
    Commit,                             // the coordinator has 3 yes voters: it decides commit
    Abort,                              // the coordinator gives up, at any time before it decides
    Learn { p: nat, commit: bool },     // p receives the coordinator's decision and adopts it
    GiveUp { p: nat },                  // p voted no, so it can abort without waiting
}

spec fn init(s: State) -> bool {
    &&& s.vote == seq![None::<bool>, None, None]
    &&& s.dec == seq![None::<bool>, None, None]
    &&& s.yes == Set::<nat>::empty()
    &&& s.coord is None
    &&& s.net == Set::<Msg>::empty()
}

spec fn next(s: State, t: State, st: Step) -> bool {
    match st {
        Step::CastVote { p, yes } => {
            &&& p < 3 && s.vote[p as int] is None
            &&& t == State {
                vote: s.vote.update(p as int, Some(yes)),
                net: s.net.insert(Msg::Vote { p, yes }),
                ..s
            }
        },
        Step::CountYes { p } => {
            &&& s.net.contains(Msg::Vote { p, yes: true })
            &&& t == State { yes: s.yes.insert(p), ..s }
        },
        Step::Commit => {
            &&& s.coord is None && s.yes.len() == 3
            &&& t == State {
                coord: Some(true),
                net: s.net.insert(Msg::Decision { commit: true }),
                ..s
            }
        },
        Step::Abort => {
            &&& s.coord is None
            &&& t == State {
                coord: Some(false),
                net: s.net.insert(Msg::Decision { commit: false }),
                ..s
            }
        },
        Step::Learn { p, commit } => {
            &&& p < 3 && s.dec[p as int] is None
            &&& s.net.contains(Msg::Decision { commit })
            &&& t == State { dec: s.dec.update(p as int, Some(commit)), ..s }
        },
        Step::GiveUp { p } => {
            &&& p < 3 && s.dec[p as int] is None && s.vote[p as int] == Some(false)
            &&& t == State { dec: s.dec.update(p as int, Some(false)), ..s }
        },
    }
}

spec fn valid_trace(tr: Seq<State>, steps: Seq<Step>) -> bool {
    &&& tr.len() == steps.len() + 1
    &&& init(tr[0])
    &&& forall|k: int| 0 <= k < steps.len() ==> next(tr[k], tr[k + 1], #[trigger] steps[k])
}

spec fn decided(s: State, d: bool) -> bool {
    s.coord == Some(d) || exists|p: int| 0 <= p < 3 && #[trigger] s.dec[p] == Some(d)
}

spec fn safe(s: State) -> bool {
    &&& !(decided(s, true) && decided(s, false))
    &&& decided(s, true) ==> forall|p: int| 0 <= p < 3 ==> #[trigger] s.vote[p] == Some(true)
}

spec fn inv(s: State) -> bool {
    &&& s.vote.len() == 3 && s.dec.len() == 3
    // a Vote message says how its sender voted
    &&& forall|p: nat, yes: bool| #[trigger] s.net.contains(Msg::Vote { p, yes }) ==>
            p < 3 && s.vote[p as int] == Some(yes)
    // everybody whom the coordinator has counted voted yes
    &&& forall|p: nat| #[trigger] s.yes.contains(p) ==> p < 3 && s.vote[p as int] == Some(true)
    // the coordinator has committed only if everybody voted yes
    &&& s.coord == Some(true) ==> forall|p: int| 0 <= p < 3 ==> #[trigger] s.vote[p] == Some(true)
    // a Decision message is the coordinator's decision
    &&& forall|commit: bool| #[trigger] s.net.contains(Msg::Decision { commit }) ==>
            s.coord == Some(commit)
    // a participant has decided what the coordinator decided, or it voted no and aborted
    &&& forall|p: int| 0 <= p < 3 && (#[trigger] s.dec[p]) is Some ==>
            s.dec[p] == s.coord || (s.dec[p] == Some(false) && s.vote[p] == Some(false))
}

// given: every start state satisfies inv
proof fn inv_init(s: State)
    requires
        init(s),
    ensures
        inv(s),
{
}

// given: inv implies safe
proof fn inv_safe(s: State)
    requires
        inv(s),
    ensures
        safe(s),
{
}
// END SPEC

/* SKELETON · inv_step
  1. Six kinds of step. For five of them Verus proves inv(t) with nothing to do: the fields of t,
     the message inserted into net and the updated entry of vote or dec are all known.          R4
     The sixth is Commit. Treat it in a case of its own.                                        R3
  2. After Commit, inv(t) says that every participant voted yes. What next gives you is a number:
     s.yes.len() == 3. What inv(s) gives you is that every member of s.yes is < 3.
     Turn the number into the members: s.yes is the whole set {0, 1, 2}.                    R1, W1
  3. Then for an arbitrary participant p: p is in s.yes, so by inv(s) it voted yes. That clause of
     inv(s) is used only where a term s.yes.contains(..) appears, so name it.                    R2
  Checkpoints (try them on a copy with tools/check-file <copy>).
    With an empty body, or without step 3: "postcondition not satisfied" on inv(t). In the tree
    the only clause with ✘ is the one under coord == Some(true).
    Without step 2: "assertion failed" on the assert that names the member.
    In step 3, without that assert: "assertion failed" on the assert forall.
    With the lemma of step 2 outside the Commit case: "precondition not satisfied", ✘ on the sizes.
*/
// BEGIN SPEC
proof fn inv_step(s: State, t: State, st: Step)
    requires
        inv(s),
        next(s, t, st),
    ensures
        inv(t),
// END SPEC
{
    // the other five kinds of step need nothing
    if st is Commit {
        // WHY: Commit knows only |yes| == 3; the lemma gives yes == {0, 1, 2}
        lemma_subset_equality(s.yes, Set::range(0, 3));
        assert forall|p: int| 0 <= p < 3 implies #[trigger] s.vote[p] == Some(true) by {
            assert(s.yes.contains(p as nat));
        }
    }
}

/* SKELETON · inv_at
  1. Induction on the position k. At k == 0 the state is a start state, and Verus proves inv for it
     alone (as in inv_init).                                                                    R5
  2. For k > 0: get inv one position earlier, from inv_at itself.                               R5
  3. Then carry it over one step with inv_step. Which step leads from tr[k - 1] to tr[k]?   R6, W2
  Checkpoints (try them on a copy with tools/check-file <copy>).
    Without step 2: "precondition not satisfied" at the call of inv_step. The same with the wrong
    step number in step 3.
    Without step 3: "postcondition not satisfied" on inv(tr[k]).
    Without the case k > 0: "could not prove termination" and "precondition not satisfied", both at
    the recursive call.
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

/* SKELETON · atomic_commit
  1. Get inv for the last state of the run. Which position is that?                             W3
  2. inv implies safe. Verus sees this alone (as in inv_safe).
  Checkpoints (try them on a copy with tools/check-file <copy>).
    Without step 1: "postcondition not satisfied" on safe(tr.last()).
    With the position tr.len() as int: the same, and "precondition not satisfied" at the call.
*/
// BEGIN SPEC
proof fn atomic_commit(tr: Seq<State>, steps: Seq<Step>)
    requires
        valid_trace(tr, steps),
    ensures
        safe(tr.last()),
// END SPEC
{
    inv_at(tr, steps, tr.len() - 1);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Ask for each kind of step what could break inv. Only Commit makes a new claim about all
    participants, and it knows only a count. So inv_step is one case (R3) with one library lemma
    (R1). The other two holes are the usual pair: induction over the run (R5), then its last
    state (W3).
H2. inv_step, in the case `st is Commit`: s.yes is a subset of Set::range(0, 3) and both have 3
      members, so lemma_subset_equality makes them equal (R1). Then `assert forall` over p: int,
      with an assert in the block that names s.yes.contains(..) for that p (R2). Set<nat> wants a
      nat, so cast p.
    inv_at: under `if k > 0`, first the recursive call at k - 1, then inv_step from tr[k - 1] to
      tr[k] (W2). Step number j leads from tr[j] to tr[j + 1].
    atomic_commit: one call of inv_at (W3).
H3. inv_step, in the Commit case:
      lemma_subset_equality(s.yes, Set::range(0, 3));
      assert forall|p: int| 0 <= p < 3 implies #[trigger] s.vote[p] == Some(true) by { … }
      with assert(s.yes.contains(p as nat)); in the block.
    inv_at: the step into tr[k] is steps[k - 1].
    atomic_commit: the last position is tr.len() - 1.
*/
