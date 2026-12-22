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
//   a node ever decides. (In real two-phase commit, a yes voter can wait forever for a coordinator
//   that crashed. In this model it takes no more steps either.)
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

// BEGIN SPEC
proof fn inv_step(s: State, t: State, st: Step)
    requires
        inv(s),
        next(s, t, st),
    ensures
        inv(t),
// END SPEC
{
}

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
}

// BEGIN SPEC
proof fn atomic_commit(tr: Seq<State>, steps: Seq<Step>)
    requires
        valid_trace(tr, steps),
    ensures
        safe(tr.last()),
// END SPEC
{
}

} // verus!
