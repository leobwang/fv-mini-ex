// H163 | Single-decree Paxos: agreement | 1.5-2 h | spec transition system, set of sent messages, learner-found inductive invariant, quorum intersection, stability of a nested quantifier, choose, case split on exists, induction over a run, milestones [R45]
// GOAL
//   Several nodes must agree on one value, although messages get lost and nodes stop. PAXOS does it
//   by majority vote, in numbered attempts. Here the voters are the ACCEPTORS 0, 1, 2; a BALLOT is
//   the number of an attempt (a nat); a value is an int. One attempt, ballot b:
//     phase 1b (Promise): acceptor a promises to ignore all ballots below b from now on. The promise
//       carries a report r: the latest vote of a, or None if it never voted.
//     phase 2a (Propose): a proposer that holds promises for b from a MAJORITY q (more than half of
//       the acceptors, so at least two; also called a QUORUM) proposes one value v for ballot b. It is
//       free to pick v only if no member of q reports a vote. Otherwise v must be the value of the
//       reported vote with the highest ballot (max_vote_rule).
//     phase 2b (Accept): acceptor a votes for the proposal (b, v), unless it has promised a higher
//       ballot in the meantime.
//   A value v is CHOSEN at ballot b when all members of some majority have voted for v at b.
//   This is a proof about a MODEL, with no executable code. A State is one snapshot of the whole
//   system. next(s, t, st) says that the single step st takes the system from s to t. net is the
//   set of all messages ever sent; receiving a message does not remove it, and nobody is ever forced
//   to receive it, so messages may be lost, delayed, reordered or received twice. valid_trace(tr,
//   steps) says that tr is a RUN: tr[0] is a start state, and steps[k] takes tr[k] to tr[k + 1].
//   Prove agreement: the last state of every run is safe, that is, any two chosen values are equal,
//   at the same ballot or at different ones. (Every state of a run is the last state of a shorter
//   run, so this covers all reachable states.)
//   You write the invariant inv, a statement that holds in every state that a run can reach. The
//   theorem does not mention it, so any inv that carries the proof is a correct one. The MILESTONEs
//   are its three obligations (inv_init, inv_step, inv_safe), the heart of Paxos (propose_safe) and
//   the induction over the run (inv_at). Below the spec you are given the definition of "no other
//   value can be chosen below ballot b" (safe_at) and two proved lemmas about majorities.
//   Named simplifications: there is no message that asks for a promise (phase 1a), so an acceptor
//   may promise a higher ballot at any time; "no second proposal for b" stands for "ballot b belongs
//   to one proposer"; max_bal starts at 0 and a promise needs a higher ballot, so ballots start at
//   1; a crashed node is one that takes no more steps, and it never forgets max_bal and last.
//   Safety only: nothing here says that a value is ever chosen.
//
// GUIDE
//   Entries R1–R8 and W1–W5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   inv and each proof fn with work to do have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::set_lib::{lemma_len_subset, lemma_set_intersect_union_lens};

verus! {

// BEGIN SPEC
// value v at ballot b
struct Vote {
    b: nat,
    v: int,
}

enum Msg {
    // phase 1b: acceptor a promises ballot b and reports its last vote r (None: it never voted)
    Promise { a: nat, b: nat, r: Option<Vote> },
    // phase 2a: the proposal of ballot b is value v
    Propose { b: nat, v: int },
    // phase 2b: acceptor a has voted for value v at ballot b
    Accepted { a: nat, b: nat, v: int },
}

struct State {
    max_bal: Seq<nat>,          // max_bal[a]: the highest ballot that a has promised or voted at
    last: Seq<Option<Vote>>,    // last[a]: the latest vote of a
    net: Set<Msg>,              // every message sent so far
}

enum Step {
    Promise { a: nat, b: nat },
    // q is the majority whose promises the proposer has received, r[a] the report of its member a
    Propose { b: nat, v: int, q: Set<nat>, r: Seq<Option<Vote>> },
    Accept { a: nat, b: nat, v: int },
}

// the numbers of n nodes: Set::range(0, n) is the finite set {0, 1, .., n - 1}
spec fn nodes(n: nat) -> Set<nat> {
    Set::range(0, n)
}

// q is a majority (a quorum): more than half of the n nodes
spec fn is_majority(n: nat, q: Set<nat>) -> bool {
    q.subset_of(nodes(n)) && 2 * q.len() > n
}

spec fn init(s: State) -> bool {
    &&& s.max_bal == seq![0nat, 0, 0]
    &&& s.last == seq![None::<Vote>, None, None]
    &&& s.net == Set::<Msg>::empty()
}

// every member a of q has promised ballot b, with the report r[a]
spec fn promised(s: State, q: Set<nat>, b: nat, r: Seq<Option<Vote>>) -> bool {
    &&& r.len() == 3
    &&& forall|a: nat| #[trigger] q.contains(a) ==>
            s.net.contains(Msg::Promise { a, b, r: r[a as int] })
}

// no vote reported by a member of q has a ballot above k
spec fn highest(q: Set<nat>, r: Seq<Option<Vote>>, k: nat) -> bool {
    forall|a: nat| #[trigger] q.contains(a) && r[a as int] is Some ==> r[a as int]->0.b <= k
}

// v may be proposed: nobody in q reported a vote, or v is the value of the highest reported vote
spec fn max_vote_rule(q: Set<nat>, r: Seq<Option<Vote>>, v: int) -> bool {
    ||| forall|a: nat| #[trigger] q.contains(a) ==> r[a as int] is None
    ||| exists|a: nat, k: nat| #[trigger] q.contains(a) && r[a as int] == Some(Vote { b: k, v })
            && #[trigger] highest(q, r, k)
}

spec fn next(s: State, t: State, st: Step) -> bool {
    match st {
        Step::Promise { a, b } => {
            &&& a < 3 && b > s.max_bal[a as int]
            &&& t == State {
                max_bal: s.max_bal.update(a as int, b),
                net: s.net.insert(Msg::Promise { a, b, r: s.last[a as int] }),
                ..s
            }
        },
        Step::Propose { b, v, q, r } => {
            &&& is_majority(3, q) && promised(s, q, b, r) && max_vote_rule(q, r, v)
            &&& forall|w: int| !s.net.contains(Msg::Propose { b, v: w })
            &&& t == State { net: s.net.insert(Msg::Propose { b, v }), ..s }
        },
        Step::Accept { a, b, v } => {
            &&& a < 3 && b >= s.max_bal[a as int]
            &&& s.net.contains(Msg::Propose { b, v })
            &&& t == State {
                max_bal: s.max_bal.update(a as int, b),
                last: s.last.update(a as int, Some(Vote { b, v })),
                net: s.net.insert(Msg::Accepted { a, b, v }),
            }
        },
    }
}

// a run: tr[0] is a start state, and steps[k] takes tr[k] to tr[k + 1]
spec fn valid_trace(tr: Seq<State>, steps: Seq<Step>) -> bool {
    &&& tr.len() == steps.len() + 1
    &&& init(tr[0])
    &&& forall|k: int| 0 <= k < steps.len() ==> next(tr[k], tr[k + 1], #[trigger] steps[k])
}

// every member of q has voted for v at ballot b
spec fn accepted_by(s: State, q: Set<nat>, b: nat, v: int) -> bool {
    forall|a: nat| #[trigger] q.contains(a) ==> s.net.contains(Msg::Accepted { a, b, v })
}

spec fn chosen(s: State, b: nat, v: int) -> bool {
    exists|q: Set<nat>| is_majority(3, q) && #[trigger] accepted_by(s, q, b, v)
}

spec fn safe(s: State) -> bool {
    forall|b1: nat, v1: int, b2: nat, v2: int|
        #[trigger] chosen(s, b1, v1) && #[trigger] chosen(s, b2, v2) ==> v1 == v2
}
// END SPEC

// ---- given, with proofs (use, change or delete) ----------------------------------------------

// two majorities share an acceptor, and the call returns one
proof fn quorums_intersect(q1: Set<nat>, q2: Set<nat>) -> (x: nat)
    requires
        is_majority(3, q1),
        is_majority(3, q2),
    ensures
        q1.contains(x),
        q2.contains(x),
{
    lemma_set_intersect_union_lens(q1, q2);
    lemma_len_subset(q1.union(q2), nodes(3));
    let i = q1.intersect(q2);
    assert(i.contains(i.choose()));
    i.choose()
}

// acceptor a has not voted for w at ballot bb, and never will: it has promised a higher ballot
spec fn blocks(s: State, a: nat, bb: nat, w: int) -> bool {
    s.max_bal[a as int] > bb && !s.net.contains(Msg::Accepted { a, b: bb, v: w })
}

// every majority has a member that blocks w at bb: so w is not chosen at bb, and never will be
spec fn none_choosable(s: State, bb: nat, w: int) -> bool {
    forall|q: Set<nat>| #[trigger] is_majority(3, q) ==>
        exists|a: nat| #[trigger] q.contains(a) && blocks(s, a, bb, w)
}

// below ballot b, no value other than v can ever be chosen
spec fn safe_at(s: State, b: nat, v: int) -> bool {
    forall|bb: nat, w: int| bb < b && w != v ==> #[trigger] none_choosable(s, bb, w)
}

// if a whole majority q blocks w at bb, then every majority has a blocker: its member shared with q
proof fn quorum_blocks(s: State, q: Set<nat>, bb: nat, w: int)
    requires
        is_majority(3, q),
        forall|a: nat| #[trigger] q.contains(a) ==> blocks(s, a, bb, w),
    ensures
        none_choosable(s, bb, w),
{
    assert forall|p: Set<nat>| #[trigger] is_majority(3, p) implies
        exists|a: nat| #[trigger] p.contains(a) && blocks(s, a, bb, w) by {
        let x = quorums_intersect(q, p);
    }
}

// ----------------------------------------------------------------------------------------------

/* SKELETON · inv
  Write one `&&&` line per fact, with a comment that names its role. The solution has six facts. The
  formulas are yours:
    1. Sizes: max_bal and last have an entry for each of the three acceptors.
    2. What an Accepted message says about its sender's max_bal, and about the proposals.   R1, W1
    3. How many different values are proposed for one ballot.
    4. What last[a] says about the Accepted messages of a.                                 R2, W1
    5. What a Promise message (a, b, r) says about max_bal[a] now, and what its report r says about
       the Accepted messages of a. Careful: a can vote again after it has sent the promise.  R2, W1
    6. What is so good about every proposal: safe_at, given above.
  Facts 4 and 5 both say "r is the highest vote of a below a bound", with two different bounds.
  Write that once, as a spec fn of your own above inv, with the bound as a parameter.          R2
  In facts 2, 3, 5 and 6 put #[trigger] on the s.net.contains(..) of the message that the fact is
  about, or Verus may never use the fact. Fact 4 is about last[a], not about a message: mark
  s.last[a as int], or leave it unmarked. Both verify.                                         R3
  A way to find them: write the proofs below first, by their SKELETONs, with facts 1 and 6 only. They
  stay the same while inv grows. Where an error is tells you what to ask.
    In propose_safe or inv_safe (the first errors you get): inv says too little about s. What must a
    vote, a report or a proposal mean for this proof to go through? Add that fact.
    In inv_step (such errors can start once inv speaks about last or about reports): a step breaks a
    fact. Which old state, allowed by inv but reached by no run, makes that possible? Add the fact
    that rules it out (R1). If a run does reach it, the broken fact is false: weaken it.
  Checkpoints (try them on a copy with tools/check-file <copy>), once all proofs below are written.
    inv = true: errors in propose_safe, inv_step and inv_safe, and in your helper for inv_step.
    inv = false: "postcondition not satisfied" in inv_init and inv_at.
    Facts 1 and 6 only: the same errors in propose_safe and inv_safe as without fact 2, and none in
    inv_step. Nothing says yet what a report or a vote means.
    Without fact 1: "assertion failed" in your helper for inv_step, and "postcondition not satisfied"
    in inv_step, ✘ on fact 4 (and perhaps on fact 2: that depends on how you wrote them).
    Without fact 2: "assertion failed" and "precondition not satisfied" (at quorum_blocks) in
    propose_safe, "postcondition not satisfied" in inv_step, and "assertion failed" on both asserts
    about none_choosable in inv_safe. Without its part about proposals: the same, but no error in
    inv_step. Without its part about max_bal: only "postcondition not satisfied" in inv_step, ✘ on
    fact 4.
    Without fact 3: "precondition not satisfied" at quorum_blocks in propose_safe, and "assertion
    failed" in inv_safe.
    Without fact 4: "postcondition not satisfied" in inv_step, ✘ on fact 5, and nothing else.
    Without fact 5, or without its part about r: the same two errors in propose_safe as without
    fact 2, and nothing else.
    Without its part about max_bal: "precondition not satisfied" at quorum_blocks in propose_safe, and
    "postcondition not satisfied" in inv_step, ✘ on fact 5.
    Without fact 6: "assertion failed" in propose_safe, "precondition not satisfied" in inv_step at
    your helper, and "assertion failed" on both asserts about none_choosable in inv_safe.
    Fact 5 with r == s.last[a as int], or with r as the highest of all votes of a: "postcondition not
    satisfied" in inv_step, ✘ on fact 5.
*/
// r is the highest vote of acceptor a at a ballot below bound (None: it has no vote there)
spec fn highest_below(s: State, a: nat, bound: nat, r: Option<Vote>) -> bool {
    match r {
        None => forall|k: nat, w: int|
            k < bound ==> !#[trigger] s.net.contains(Msg::Accepted { a, b: k, v: w }),
        Some(m) => {
            &&& m.b < bound && s.net.contains(Msg::Accepted { a, b: m.b, v: m.v })
            &&& forall|k: nat, w: int|
                    k < bound && #[trigger] s.net.contains(Msg::Accepted { a, b: k, v: w }) ==> k <= m.b
        },
    }
}

spec fn inv(s: State) -> bool {
    // 1. sizes
    &&& s.max_bal.len() == 3 && s.last.len() == 3
    // 2. a vote: its sender has reached that ballot, and it answers a proposal
    &&& forall|a: nat, b: nat, v: int| #[trigger] s.net.contains(Msg::Accepted { a, b, v }) ==>
            a < 3 && b <= s.max_bal[a as int] && s.net.contains(Msg::Propose { b, v })
    // 3. one proposal per ballot
    &&& forall|b: nat, v: int, w: int|
            #[trigger] s.net.contains(Msg::Propose { b, v })
                && #[trigger] s.net.contains(Msg::Propose { b, v: w }) ==> v == w
    // 4. last[a] is the highest of all votes of a
    &&& forall|a: nat| a < 3 ==>
            highest_below(s, a, s.max_bal[a as int] + 1, #[trigger] s.last[a as int])
    // 5. a promise is kept, and it reports the sender's highest vote below the promised ballot
    &&& forall|a: nat, b: nat, r: Option<Vote>| #[trigger] s.net.contains(Msg::Promise { a, b, r }) ==>
            a < 3 && b <= s.max_bal[a as int] && highest_below(s, a, b, r)
    // 6. below the ballot of a proposal, no other value can ever be chosen
    &&& forall|b: nat, v: int| #[trigger] s.net.contains(Msg::Propose { b, v }) ==> safe_at(s, b, v)
}

// MILESTONE (optional: change or delete)
// Obligation 1: every start state satisfies inv.
proof fn inv_init(s: State)
    requires
        init(s),
    ensures
        inv(s),
{
}

/* SKELETON · propose_safe
  safe_at(s, b, v) is a claim about every lower ballot bb and every other value w. Prove it for one
  arbitrary pair.
  1. `assert forall|bb: nat, w: int| … implies #[trigger] none_choosable(s, bb, w) by { … }`, with the
     condition copied from safe_at.                                                             R4
  2. In the block, split on the reports: is there a member of q whose reported vote has the value v,
     the highest reported ballot k, and bb < k? The condition is the `exists` of max_vote_rule with
     one more `&&`.                                                                             R5
       Yes: that vote answers a proposal (fact 2), and the proposal is safe_at k (fact 6). Since
         bb < k, that settles the pair, and Verus sees it with no proof text.
       No: then nobody in q has voted for w at bb, and all have promised b > bb. So every member of q
         blocks (bb, w). One given lemma turns that into the claim.                             R5
  Checkpoints (with the inv of the solution; try them on a copy with tools/check-file <copy>).
    Empty body: "postcondition not satisfied" on safe_at(s, b, v).
    Without the lemma call, or without `bb < k` in the condition: "assertion failed" on the
    assert forall.
    With the lemma call but no split: "precondition not satisfied" at the call, ✘ on blocks.
*/
// MILESTONE (optional: change or delete)
// The rule for proposals does its job: the value it allows at ballot b is safe_at b.
proof fn propose_safe(s: State, b: nat, v: int, q: Set<nat>, r: Seq<Option<Vote>>)
    requires
        inv(s),
        is_majority(3, q),
        promised(s, q, b, r),
        max_vote_rule(q, r, v),
    ensures
        safe_at(s, b, v),
{
    assert forall|bb: nat, w: int| bb < b && w != v implies #[trigger] none_choosable(s, bb, w) by {
        if exists|a: nat, k: nat| #[trigger] q.contains(a) && r[a as int] == Some(Vote { b: k, v })
            && #[trigger] highest(q, r, k) && bb < k {
            // WHY: nothing to do. That vote answers the proposal (k, v), which is safe_at k by inv.
        } else {
            quorum_blocks(s, q, bb, w);
        }
    }
}

/* SKELETON · inv_step
  Verus proves facts 1 to 5 about t with no proof text, for all three kinds of step. The work is
  fact 6, and there are two reasons why it could break.                                         W2
  1. A new proposal: name the fields of the step with `if let Step::Propose { … } = st`, and call
     propose_safe. It speaks about s, the state before the step.                                R6
  2. A new state: what was safe_at in s must be safe_at in t. This is a lemma of your own (the solution
     calls it safe_at_stays): from inv(s), next(s, t, st) and safe_at(s, b, v) to safe_at(t, b, v). No
     step undoes a blocks: max_bal only grows, and nobody votes below its own max_bal. The proof is
     an `assert forall` as in propose_safe, whose block names the instance known about s.       R4
  3. `assert forall` over all proposals (b, v) in t.net, with that lemma in the block.          W2
  Checkpoints (with the inv of the solution; try them on a copy with tools/check-file <copy>).
    Empty body, or without the whole step 3: "postcondition not satisfied" on inv(t), ✘ on safe_at.
    Without step 1: "precondition not satisfied" at your lemma in step 3, ✘ on safe_at(s, b, v).
    Step 3 with an empty block: "assertion failed" on the assert forall.
    Your lemma with an empty body: "postcondition not satisfied"; without the instance in its block,
    or without inv(s) in its requires: "assertion failed" on its assert forall.
*/
// every step keeps safe_at: max_bal only grows, and nobody votes below its own max_bal
proof fn safe_at_stays(s: State, t: State, st: Step, b: nat, v: int)
    requires
        inv(s),
        next(s, t, st),
        safe_at(s, b, v),
    ensures
        safe_at(t, b, v),
{
    assert forall|bb: nat, w: int| bb < b && w != v implies #[trigger] none_choosable(t, bb, w) by {
        // WHY: safe_at(s, b, v) is used only for a ballot and a value for which this term appears
        assert(none_choosable(s, bb, w));
    }
}

// MILESTONE (optional: change or delete)
// Obligation 2: every step keeps inv.
proof fn inv_step(s: State, t: State, st: Step)
    requires
        inv(s),
        next(s, t, st),
    ensures
        inv(t),
{
    if let Step::Propose { b, v, q, r } = st {
        propose_safe(s, b, v, q, r);
    }
    assert forall|b: nat, v: int| #[trigger] t.net.contains(Msg::Propose { b, v }) implies
        safe_at(t, b, v) by {
        safe_at_stays(s, t, st, b, v);
    }
}

/* SKELETON · inv_safe
  1. `assert forall` over two ballots and two values, both chosen, implies v1 == v2. Mark both
     chosen(..) with #[trigger], as in safe.                                                    R4
  2. In the block: each chosen(..) hides a majority. Name the two with choose, and get an acceptor in
     both from quorums_intersect.                                                               R7
  3. Equal ballots: nothing to do, the shared acceptor's two votes answer the same proposal (facts 2
     and 3).
  4. Different ballots with v1 != v2 are impossible. The proposal at the higher ballot is safe_at, so
     the pair with the lower ballot is none_choosable, but a whole majority has voted for it. Name
     that instance, for b1 < b2 and for b2 < b1.                                                W3
  Checkpoints (with the inv of the solution; try them on a copy with tools/check-file <copy>).
    Empty body: "postcondition not satisfied" on safe(s).
    Without quorums_intersect: "assertion failed" on both asserts of step 4. The verifier needs the
    acceptor to see that there was a proposal at all.
    Without either one of the asserts of step 4: "assertion failed" on the assert forall.
    With an assert of step 4 that leaves out v1 != v2: "assertion failed" on that assert.
*/
// MILESTONE (optional: change or delete)
// Obligation 3: inv implies safe.
proof fn inv_safe(s: State)
    requires
        inv(s),
    ensures
        safe(s),
{
    assert forall|b1: nat, v1: int, b2: nat, v2: int|
        #[trigger] chosen(s, b1, v1) && #[trigger] chosen(s, b2, v2) implies v1 == v2 by {
        let q1 = choose|q: Set<nat>| is_majority(3, q) && #[trigger] accepted_by(s, q, b1, v1);
        let q2 = choose|q: Set<nat>| is_majority(3, q) && #[trigger] accepted_by(s, q, b2, v2);
        let x = quorums_intersect(q1, q2);
        assert(b1 < b2 && v1 != v2 ==> none_choosable(s, b1, v1));
        assert(b2 < b1 && v1 != v2 ==> none_choosable(s, b2, v2));
    }
}

/* SKELETON · agreement
  1. inv_at: induction on the position k. At k == 0 the state is a start state, and Verus proves inv for
     it alone. For k > 0 call inv_at at k - 1, then inv_step for the step in between.       R8, W4
  2. agreement: inv holds in the last state (which position is that?), and inv_safe does the rest.  W5
  Checkpoints (try them on a copy with tools/check-file <copy>).
    inv_at without the call at k - 1, or with the step steps[k]: "precondition not satisfied" at the
    call of inv_step.
    inv_at without the inv_step call: "postcondition not satisfied" on inv(tr[k]).
    inv_at without the `if`: "could not prove termination" and "precondition not satisfied", both at
    the call at k - 1.
    agreement without the inv_at call: "precondition not satisfied" at inv_safe. With the position
    tr.len() as int: the same, and also at inv_at.
    agreement without the inv_safe call: "postcondition not satisfied" on safe(tr.last()).
*/
// MILESTONE (optional: change or delete)
// The induction: inv holds in every state of a run.
proof fn inv_at(tr: Seq<State>, steps: Seq<Step>, k: int)
    requires
        valid_trace(tr, steps),
        0 <= k < tr.len(),
    ensures
        inv(tr[k]),
    decreases k,
{
    if k > 0 {
        inv_at(tr, steps, k - 1);
        inv_step(tr[k - 1], tr[k], steps[k - 1]);
    }
}

// BEGIN SPEC
proof fn agreement(tr: Seq<State>, steps: Seq<Step>)
    requires
        valid_trace(tr, steps),
    ensures
        safe(tr.last()),
// END SPEC
{
    inv_at(tr, steps, tr.len() - 1);
    inv_safe(tr.last());
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The idea of Paxos is fact 6: a value is proposed at ballot b only when no other value can ever be
    chosen below b. With it, two different chosen values are impossible: the later proposal rules the
    earlier choice out (W3). So start from fact 6 and ask what the proposer has to know when it follows
    max_vote_rule: that the reports tell the truth about old votes, and that no new votes can appear
    below b (W1, R5).
H2. Fact 2: the sender's max_bal is at least the ballot of the vote, and that ballot and value were
    proposed. Fact 3: two Propose messages with the same b have the same v. Facts 4 and 5 use one spec
    fn highest_below(s, a, bound, r) (R2): for None, no Accepted message of a has a ballot below bound;
    for Some(m), there is one with m's ballot and value, and all of a's below bound have a ballot
    <= m.b. Fact 4 is about last[a], with a bound just above max_bal[a]. Fact 5 is about a promise
    (a, b, r): max_bal[a] is still at least b, and r is a's highest vote below b, whatever a does later.
    propose_safe is R5, and its lemma is quorum_blocks. inv_step is W2, inv_safe is R7 and W3, inv_at
    is W4.
H3. fact 4: forall|a: nat| a < 3 ==>
                highest_below(s, a, s.max_bal[a as int] + 1, #[trigger] s.last[a as int])
    fact 5: forall|a: nat, b: nat, r: Option<Vote>| #[trigger] s.net.contains(Msg::Promise { a, b, r })
                ==> a < 3 && b <= s.max_bal[a as int] && highest_below(s, a, b, r)
    propose_safe, in the assert forall:
        if exists|a: nat, k: nat| #[trigger] q.contains(a) && r[a as int] == Some(Vote { b: k, v })
            && #[trigger] highest(q, r, k) && bb < k { } else { quorum_blocks(s, q, bb, w); }
    safe_at_stays, in its assert forall over bb and w: assert(none_choosable(s, bb, w));
    inv_safe, after choose, choose and quorums_intersect:
        assert(b1 < b2 && v1 != v2 ==> none_choosable(s, b1, v1)); and its mirror image.
*/
