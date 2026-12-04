// H033 | A generic runner for transition systems | 60-90 min | associated type, proof fn members as obligations, inductive invariant, generic runner loop, Vec of generic states, exists witness, Copy struct with array fields, dead run-time check, milestones
// GOAL
//   A transition system has states (the trait System's associated type State), initial states
//   init(s), a transition relation next(s, t) (t may follow s; next always allows t == s, a
//   stutter) and a safety property safe(s). A byte choice names one action (and the node it acts
//   at): act(s, choice, t) says t is the state that action leads to when its guard holds in s,
//   else t == s. Each impl also chooses an invariant inv(s), for which three laws (proof fn
//   members) must hold: init(s) ==> inv(s), inv(s) && next(s, t) ==> inv(t), and
//   inv(s) ==> safe(s). Its exec methods give an initial state, take the step a choice names
//   (next(s, t) and act(s, choice, t)), and check safe at run time.
//   1. Write run, once for every System: start from initial(), step once per byte, check every
//      state and return None if a check fails, else Some(trace), all states visited in order.
//      Prove it returns Some and the trace is a safe run of choices: entry k + 1 is what
//      choices[k] does to entry k. Leaving out the checks also verifies; the point is that the
//      proof makes them dead code.
//   2. Implement System for two systems on 3 nodes (shared state, one atomic action per step, no
//      network, safety only), whose init, next, safe, act, initial and check are frozen:
//      TokenRing3 (a token goes round a ring; only its holder may enter its critical section;
//      safe: at most one node is critical) and TwoPhaseCommit3 (three votes, one coordinator
//      decision, three applied outcomes; safe: no two applied outcomes differ, and an applied
//      commit means every vote is yes). For each write inv (stub: true), the three laws and step.
//      In both, safe alone is not an invariant that every step keeps: inv must say more. inv is
//      the creative part: with the right inv the verifier proves all six laws with empty bodies.
//
// GUIDE
//   Entries R1–R6, W1–W2: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   run and the two impls have a SKELETON: the order in which those entries are used, milestones
//   included. The two MILESTONE helpers are optional: change them or delete them.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
trait System {
    type State;

    spec fn init(s: Self::State) -> bool;

    spec fn next(s: Self::State, t: Self::State) -> bool;

    spec fn safe(s: Self::State) -> bool;

    spec fn act(s: Self::State, choice: u8, t: Self::State) -> bool;

    spec fn inv(s: Self::State) -> bool;

    proof fn init_inv(s: Self::State)
        requires
            Self::init(s),
        ensures
            Self::inv(s),
    ;

    proof fn next_inv(s: Self::State, t: Self::State)
        requires
            Self::inv(s),
            Self::next(s, t),
        ensures
            Self::inv(t),
    ;

    proof fn inv_safe(s: Self::State)
        requires
            Self::inv(s),
        ensures
            Self::safe(s),
    ;

    fn initial(&self) -> (s: Self::State)
        ensures
            Self::init(s),
    ;

    fn step(&self, s: &Self::State, choice: u8) -> (t: Self::State)
        ensures
            Self::next(*s, t),
            Self::act(*s, choice, t),
    ;

    fn check(&self, s: &Self::State) -> (b: bool)
        ensures
            b == Self::safe(*s),
    ;
}
// END SPEC

/* SKELETON · run
  run is verified once, for an unknown S: init, next, inv and safe have no body here, and the only
  facts about them are the contracts of the methods and laws you call.                          R1
  1. The first state: s0 = sys.initial(). Its inv comes from the law init_inv and then its safety
     from inv_safe, both in one proof block. Then `if !sys.check(&s0) { return None; }`: with
     safe(s0) known, that branch is dead. Push s0 onto a new Vec tr, the trace.             R1, R6
  2. One loop: for i in 0..choices.len(). Body: t = sys.step(&tr[i], choices[i]) (borrow the last
     entry: State need not be Copy), then the milestone lemma_step_safe on tr[i] and t, then the
     same dead check on t, then push t.                                                    R5, R6
  3. Invariants. The loop changes tr, so they are all you know about it:
       where the next push lands                          tr.len() == i + 1                    R5
       the trace starts in an initial state
       each entry moves to the next                       a forall over neighbours k < i       R5
       each step does what its byte names                 the same forall over act             R5
       every entry so far is safe
       the last entry has inv, which the next lemma_step_safe call needs                       W1
  4. After the loop return Some(tr): the invariants at i = choices.len() are the ensures.
  The step's ensures give next and act for the new pair by themselves; the push keeps the old
  entries.
  Milestone lemma_step_safe: two law calls, next_inv then inv_safe (R1).
  Checkpoints. Without the invariant on inv: "precondition not satisfied" at the lemma_step_safe
  call, ✘ inv(tmp%). Without inv_safe on s0: "postcondition not satisfied" on `r is Some` and on
  the length clause, at the first `return None` (the check is live again). Without the
  lemma_step_safe call: the same, at the `return None` inside the loop. Without init_inv:
  "precondition not satisfied" at the inv_safe call, and "invariant not satisfied before loop"
  on the inv invariant. With the milestone's body left empty: "postcondition not satisfied" on
  its `S::inv(t)` and `S::safe(t)`. Without the act invariant: "postcondition not satisfied" on
  the act clause of the ensures. With a fixed byte in place of choices[i]: "invariant not
  satisfied at end of loop body" on the act invariant.
*/
// BEGIN SPEC
fn run<S: System>(sys: &S, choices: &Vec<u8>) -> (r: Option<Vec<S::State>>)
    ensures
        r is Some,
        r->0.len() == choices.len() + 1,
        S::init(r->0[0]),
        forall|k: int| 0 <= k < choices.len() ==> S::next(#[trigger] r->0[k], r->0[k + 1]),
        forall|k: int|
            0 <= k < choices.len() ==> S::act(#[trigger] r->0[k], choices[k], r->0[k + 1]),
        forall|k: int| 0 <= k <= choices.len() ==> S::safe(#[trigger] r->0[k]),
// END SPEC
{
    let s0 = sys.initial();
    proof {
        S::init_inv(s0);
        S::inv_safe(s0);
    }
    if !sys.check(&s0) {
        return None;
    }
    let mut tr: Vec<S::State> = Vec::new();
    tr.push(s0);
    for i in 0..choices.len()
        invariant
            tr.len() == i + 1,
            S::init(tr[0]),
            forall|k: int| 0 <= k < i ==> S::next(#[trigger] tr[k], tr[k + 1]),
            forall|k: int| 0 <= k < i ==> S::act(#[trigger] tr[k], choices[k], tr[k + 1]),
            forall|k: int| 0 <= k <= i ==> S::safe(#[trigger] tr[k]),
            S::inv(tr[i as int]),  // WHY: the next lemma_step_safe call needs it
    {
        let t = sys.step(&tr[i], choices[i]);
        proof {
            lemma_step_safe::<S>(tr[i as int], t);
        }
        if !sys.check(&t) {
            return None;
        }
        tr.push(t);
    }
    Some(tr)
}

// MILESTONE (optional: change or delete)
// One step from a state that has inv lands in a state that has inv and is safe, for every System.
proof fn lemma_step_safe<S: System>(s: S::State, t: S::State)
    requires
        S::inv(s),
        S::next(s, t),
    ensures
        S::inv(t),
        S::safe(t),
{
    S::next_inv(s, t);
    S::inv_safe(t);
}

/* SKELETON · TokenRing3
  Write inv, the three laws and step below END SPEC; the rest of the impl is frozen. Inside the
  impl the bodies of init, next, safe and act are known.                                        R2
  1. inv (stub: true). safe alone is not kept by every step: a state where one node is critical
     while another node holds the token is safe, and the holder may enter next. inv must say who
     may be critical at all. One forall over the 3 nodes, with the crit entry as trigger.         R2
  2. The laws. With the right inv all three bodies stay empty: the verifier proves each one from
     the bodies. When one fails, inv is wrong (too weak, or not kept by some action), not the
     proof.                                                                                     R2
  3. step. Decode as act does: node i = choice % 3, action choice / 3 % 3. Copy *s into a
     mutable t, and when the action's guard holds change t's fields for it (R4); otherwise
     return t unchanged, a stutter. Test the guards in act's order, and guard the pass on
     s.holder < 3 too, as act does. act is then proved by itself. After an enter or a leave,
     assert that action at i: next's exists needs its witness (R3). pass_token needs none: it
     sits in next with no exists.                                                     R3, R4, W2
  Checkpoints. With the stub's inv: "postcondition not satisfied" on `Self::safe(s)`, pointing at
  inv_safe's ensures in the trait. With inv == safe: the same on `Self::inv(t)` (next_inv's
  ensures). Without the enter (or the leave) witness: the same on `Self::next(*s, t)`, ✘
  next(old(s), %return). With the stub's step (always a stutter): the same on
  `Self::act(*s, choice, t)`, ✘ act(old(s), old(choice), %return).
*/
// BEGIN SPEC
// A ring of 3 nodes. holder is the node with the token; crit[i] says node i is in its critical
// section.
#[derive(Clone, Copy)]
struct Ring {
    holder: u8,
    crit: [bool; 3],
}

// Node i, the holder, enters its critical section.
spec fn enter(s: Ring, t: Ring, i: int) -> bool {
    &&& s.holder == i
    &&& !s.crit@[i]
    &&& t.holder == s.holder
    &&& t.crit@ == s.crit@.update(i, true)
}

// Node i, if critical, leaves its critical section.
spec fn leave(s: Ring, t: Ring, i: int) -> bool {
    &&& s.crit@[i]
    &&& t.holder == s.holder
    &&& t.crit@ == s.crit@.update(i, false)
}

// The holder, if not critical, passes the token to the next node.
spec fn pass_token(s: Ring, t: Ring) -> bool {
    &&& !s.crit@[s.holder as int]
    &&& t.holder == (s.holder + 1) % 3
    &&& t.crit@ == s.crit@
}

struct TokenRing3;

impl System for TokenRing3 {
    type State = Ring;

    spec fn init(s: Ring) -> bool {
        s.holder == 0 && s.crit@ == seq![false, false, false]
    }

    spec fn next(s: Ring, t: Ring) -> bool {
        ||| t == s
        ||| exists|i: int| 0 <= i < 3 && #[trigger] enter(s, t, i)
        ||| exists|i: int| 0 <= i < 3 && #[trigger] leave(s, t, i)
        ||| pass_token(s, t)
    }

    // At most one node is critical.
    spec fn safe(s: Ring) -> bool {
        &&& !(s.crit[0] && s.crit[1])
        &&& !(s.crit[0] && s.crit[2])
        &&& !(s.crit[1] && s.crit[2])
    }

    // choice names node i = choice % 3 and action choice / 3 % 3: 0 enter, 1 leave, 2 pass. t is
    // that action at i when its guard holds in s, else t == s.
    spec fn act(s: Ring, choice: u8, t: Ring) -> bool {
        let i = (choice % 3) as int;
        let a = choice / 3 % 3;
        if a == 0 && s.holder == i && !s.crit@[i] {
            enter(s, t, i)
        } else if a == 1 && s.crit@[i] {
            leave(s, t, i)
        } else if a == 2 && s.holder < 3 && !s.crit@[s.holder as int] {
            pass_token(s, t)
        } else {
            t == s
        }
    }

    fn initial(&self) -> (s: Ring) {
        Ring { holder: 0, crit: [false, false, false] }
    }

    fn check(&self, s: &Ring) -> (b: bool) {
        !(s.crit[0] && s.crit[1]) && !(s.crit[0] && s.crit[2]) && !(s.crit[1] && s.crit[2])
    }
// END SPEC

    spec fn inv(s: Ring) -> bool {
        forall|i: int| 0 <= i < 3 && #[trigger] s.crit@[i] ==> i == s.holder
    }

    proof fn init_inv(s: Ring) {
    }

    proof fn next_inv(s: Ring, t: Ring) {
    }

    proof fn inv_safe(s: Ring) {
    }

    fn step(&self, s: &Ring, choice: u8) -> (t: Ring) {
        let i = (choice % 3) as usize;
        let a = choice / 3 % 3;
        let mut t = *s;
        if a == 0 && s.holder as usize == i && !s.crit[i] {
            t.crit[i] = true;
            assert(enter(*s, t, i as int));  // WHY: next's exists needs this witness
        } else if a == 1 && s.crit[i] {
            t.crit[i] = false;
            assert(leave(*s, t, i as int));
        } else if a == 2 && s.holder < 3 && !s.crit[s.holder as usize] {
            t.holder = (s.holder + 1) % 3;
        }
        t
    }
}

/* SKELETON · TwoPhaseCommit3
  The same shape as TokenRing3.                                                                 R2
  1. inv (stub: true), two conjuncts. safe alone is not kept by every step: it allows a state
     where participant 0 has applied commit while the decision is abort, and applying the
     decision at participant 1 then breaks it. inv must rule out such states:
       a link from every applied outcome to the coordinator's decision    (outcomes agree)     R2
       what a commit decision says about the votes                  (an applied commit is safe)
     The first is a forall over the 3 participants, with the applied entry as trigger.
  2. The laws: empty bodies, as in TokenRing3.                                                  R2
  3. step. Participant i = choice % 3, action choice / 3 % 5: 0 vote yes, 1 vote no, 2 commit,
     3 abort, 4 apply. Each action under its guard from act, else a stutter (R4). Commit's
     guard reads the votes in exec code: the milestone all_yes_exec. Each action needs its
     witness: vote at i with its vote, decide with its decision, apply at i.          R3, R4, W2
  Milestone all_yes_exec: one boolean expression; exec == on Option<bool> works.
  Checkpoints. With the stub's inv, or without either conjunct: "postcondition not satisfied" on
  `Self::safe(s)` (inv_safe's ensures). With inv == safe: the same on `Self::inv(t)`. Without a
  witness: the same on `Self::next(*s, t)`. With the stub's step: the same on
  `Self::act(*s, choice, t)`. With the milestone's stub: on `b == all_yes(v@)`.
*/
// BEGIN SPEC
// Two-phase commit with 3 participants. votes[i]: participant i's vote (None until cast, Some(true)
// for yes). decision: the coordinator's (None until decided, Some(true) for commit). applied[i]:
// the outcome participant i has applied.
#[derive(Clone, Copy)]
struct Commit {
    votes: [Option<bool>; 3],
    decision: Option<bool>,
    applied: [Option<bool>; 3],
}

spec fn all_yes(v: Seq<Option<bool>>) -> bool {
    v[0] == Some(true) && v[1] == Some(true) && v[2] == Some(true)
}

// a and b do not conflict: one is missing, or they are equal.
spec fn agree(a: Option<bool>, b: Option<bool>) -> bool {
    a is None || b is None || a == b
}

// Participant i casts vote b, once.
spec fn vote(s: Commit, t: Commit, i: int, b: bool) -> bool {
    &&& s.votes@[i] is None
    &&& t.votes@ == s.votes@.update(i, Some(b))
    &&& t.decision == s.decision
    &&& t.applied@ == s.applied@
}

// The coordinator decides d, once: commit (d == true) only if every vote is yes.
spec fn decide(s: Commit, t: Commit, d: bool) -> bool {
    &&& s.decision is None
    &&& d ==> all_yes(s.votes@)
    &&& t.votes@ == s.votes@
    &&& t.decision == Some(d)
    &&& t.applied@ == s.applied@
}

// Participant i applies the decision, once it exists.
spec fn apply(s: Commit, t: Commit, i: int) -> bool {
    &&& s.decision is Some
    &&& s.applied@[i] is None
    &&& t.votes@ == s.votes@
    &&& t.decision == s.decision
    &&& t.applied@ == s.applied@.update(i, s.decision)
}

struct TwoPhaseCommit3;

impl System for TwoPhaseCommit3 {
    type State = Commit;

    spec fn init(s: Commit) -> bool {
        &&& s.votes@ == seq![None::<bool>, None, None]
        &&& s.decision is None
        &&& s.applied@ == seq![None::<bool>, None, None]
    }

    spec fn next(s: Commit, t: Commit) -> bool {
        ||| t == s
        ||| exists|i: int, b: bool| 0 <= i < 3 && #[trigger] vote(s, t, i, b)
        ||| exists|d: bool| #[trigger] decide(s, t, d)
        ||| exists|i: int| 0 <= i < 3 && #[trigger] apply(s, t, i)
    }

    // No two applied outcomes differ, and an applied commit means every vote is yes.
    spec fn safe(s: Commit) -> bool {
        &&& agree(s.applied[0], s.applied[1])
        &&& agree(s.applied[0], s.applied[2])
        &&& agree(s.applied[1], s.applied[2])
        &&& (s.applied[0] == Some(true) || s.applied[1] == Some(true) || s.applied[2] == Some(
            true,
        )) ==> all_yes(s.votes@)
    }

    // choice names participant i = choice % 3 and action choice / 3 % 5: 0 vote yes, 1 vote no,
    // 2 commit, 3 abort, 4 apply. t is that action at i when its guard holds in s, else t == s.
    spec fn act(s: Commit, choice: u8, t: Commit) -> bool {
        let i = (choice % 3) as int;
        let a = choice / 3 % 5;
        if a <= 1 && s.votes@[i] is None {
            vote(s, t, i, a == 0)
        } else if a == 2 && s.decision is None && all_yes(s.votes@) {
            decide(s, t, true)
        } else if a == 3 && s.decision is None {
            decide(s, t, false)
        } else if a == 4 && s.decision is Some && s.applied@[i] is None {
            apply(s, t, i)
        } else {
            t == s
        }
    }

    fn initial(&self) -> (s: Commit) {
        Commit { votes: [None, None, None], decision: None, applied: [None, None, None] }
    }

    fn check(&self, s: &Commit) -> (b: bool) {
        let a = s.applied;
        let ok01 = match (a[0], a[1]) {
            (Some(x), Some(y)) => x == y,
            _ => true,
        };
        let ok02 = match (a[0], a[2]) {
            (Some(x), Some(y)) => x == y,
            _ => true,
        };
        let ok12 = match (a[1], a[2]) {
            (Some(x), Some(y)) => x == y,
            _ => true,
        };
        let any_commit = matches!(a[0], Some(true)) || matches!(a[1], Some(true)) || matches!(
            a[2],
            Some(true)
        );
        let yes = matches!(s.votes[0], Some(true)) && matches!(s.votes[1], Some(true)) && matches!(
            s.votes[2],
            Some(true)
        );
        ok01 && ok02 && ok12 && (!any_commit || yes)
    }
// END SPEC

    spec fn inv(s: Commit) -> bool {
        &&& forall|i: int| 0 <= i < 3 && (#[trigger] s.applied@[i]) is Some
                ==> s.applied@[i] == s.decision
        &&& s.decision == Some(true) ==> all_yes(s.votes@)
    }

    proof fn init_inv(s: Commit) {
    }

    proof fn next_inv(s: Commit, t: Commit) {
    }

    proof fn inv_safe(s: Commit) {
    }

    fn step(&self, s: &Commit, choice: u8) -> (t: Commit) {
        let i = (choice % 3) as usize;
        let a = choice / 3 % 5;
        let mut t = *s;
        if a <= 1 && s.votes[i].is_none() {
            t.votes[i] = Some(a == 0);
            assert(vote(*s, t, i as int, a == 0));
        } else if a == 2 && s.decision.is_none() && all_yes_exec(&s.votes) {
            t.decision = Some(true);
            assert(decide(*s, t, true));
        } else if a == 3 && s.decision.is_none() {
            t.decision = Some(false);
            assert(decide(*s, t, false));
        } else if a == 4 && s.decision.is_some() && s.applied[i].is_none() {
            t.applied[i] = s.decision;
            assert(apply(*s, t, i as int));
        }
        t
    }
}

// MILESTONE (optional: change or delete)
// Every vote in v is yes, decided in exec code.
fn all_yes_exec(v: &[Option<bool>; 3]) -> (b: bool)
    ensures
        b == all_yes(v@),
{
    v[0] == Some(true) && v[1] == Some(true) && v[2] == Some(true)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. run is W1 with a Vec: borrow tr[i] for the step (R5), call the laws in proof blocks (R1), and
    the checks are dead once safe is known (R6). In each impl, inv is the only creative line: find
    a safe state that is never reached but one step turns unsafe, and rule it out (R2). Each step:
    copy, change fields under a guard, assert the action as the exists witness (R3, R4, W2).
H2. run's invariant: tr.len() == i + 1; S::init(tr[0]); a forall over k < i of
    S::next(tr[k], tr[k + 1]) with tr[k] as trigger, and one of S::act(tr[k], choices[k],
    tr[k + 1]); a forall over k <= i of S::safe(tr[k]); and S::inv of the last entry. TokenRing3: only the holder may be critical. TwoPhaseCommit3: an
    applied outcome is the decision, and a commit decision means all votes are yes.
H3. run:  invariant tr.len() == i + 1, S::init(tr[0]),
              forall|k: int| 0 <= k < i ==> S::next(#[trigger] tr[k], tr[k + 1]),
              forall|k: int| 0 <= k < i ==> S::act(#[trigger] tr[k], choices[k], tr[k + 1]),
              forall|k: int| 0 <= k <= i ==> S::safe(#[trigger] tr[k]),
              S::inv(tr[i as int]),
    TokenRing3::inv:  forall|i: int| 0 <= i < 3 && #[trigger] s.crit@[i] ==> i == s.holder
    TwoPhaseCommit3::inv:
        &&& forall|i: int| 0 <= i < 3 && (#[trigger] s.applied@[i]) is Some
                ==> s.applied@[i] == s.decision
        &&& s.decision == Some(true) ==> all_yes(s.votes@)
    step (enter):  t.crit[i] = true; assert(enter(*s, t, i as int));
*/
