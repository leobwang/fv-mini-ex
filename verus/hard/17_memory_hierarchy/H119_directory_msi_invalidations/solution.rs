// H119 | Directory MSI with in-flight invalidations | 1-2 h | spec-level protocol state machine, struct with Seq/Set/Option fields, Set<Msg> network with loss and reordering, Set::map, learner-found inductive invariant, counterexample to induction, message clauses, data-value invariant with a ghost last, opaque invariant with reveal, induction over a behavior, milestones
// GOAL
//   One cache line is shared by three cores, the ids 0, 1, 2 (is_core), and kept coherent by a
//   directory running the MSI protocol. This is a state machine at spec level: there is no exec
//   code. In a state s: DirState, core k's copy has the state s.state[k] (I: no copy; S:
//   shared, a read-only copy; M: modified, the one writable copy) and the value s.copy[k]. mem
//   is the value in main memory, and last (ghost: no step reads it) is the value of the most
//   recent write. The directory keeps owner (the core it last granted M, if any), sharers (the
//   cores it has granted S since then, and an owner that a GetS downgraded to S; a core that
//   dropped its copy may still be listed), pending (the core whose GetM it is serving, if any)
//   and acks (the cores whose Ack it has received for that GetM). holders(s) is sharers plus
//   the owner. net is the set of messages in flight: Inv(k) (sent to core k: invalidate your
//   copy) and Ack(k) (sent by core k: done). Messages may be lost (Lose) and are received in
//   any order, but never duplicated, and every step is atomic.
//   init: every core is I, mem == last, the directory is empty and so is net. A Step is one of:
//   GetS(c): an I core c reads, only while no GetM is pending. If there is an owner o, o writes
//     its copy back to mem and drops to S in the same step. c gets mem's value in S; the
//     directory adds c (and o) to sharers and has no owner.
//   GetM(c): a core c that is not M asks to write, only while no GetM is pending. The directory
//     records pending = c, clears acks and sends Inv(k) to every holder k other than c.
//   RecvInv(k): core k takes Inv(k) off net. An M copy first writes back to mem. k drops to I
//     and sends Ack(k).
//   RecvAck(k): the directory takes Ack(k) off net and adds k to acks.
//   Grant: once every holder other than the requester r has acked, r gets mem's value in M;
//     the directory records owner r, no sharers, nothing pending.
//   Write(c, v): the M core c writes v; last becomes v.
//   Evict(c): c drops its copy. An S copy goes silently (the directory still lists c). An M copy
//     writes back to mem and clears owner, only while no GetM is pending.
//   Lose(m): the network loses the message m.
//   safety(s): SWMR (single writer, multiple readers: if a core is M, every other core is I),
//   and every readable (S or M) copy equals last. behavior_safe: every state of every behavior
//   is safe (is_behavior: bh[0] satisfies init, and steps[k] is a step from bh[k] to
//   bh[k + 1]). safety is not inductive: you write the invariant inv (its body is the hole).
//   inv is opaque: its body is known only where reveal(inv) says so. The MILESTONEs are inv's
//   three obligations (init_inv, step_preserves, inv_safe), which reveal it, and the
//   induction inv_at, which only calls them.
//   Model: one line, MSI only (no E or O states); data never travels in a message, only through
//   mem, at the write-backs above.
//
// GUIDE
//   Entries R1–R6 and worked combinations W1–W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   inv and behavior_safe below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub enum Msi {
    I,
    S,
    M,
}

pub enum Msg {
    Inv(int),
    Ack(int),
}

pub struct DirState {
    pub state: Seq<Msi>,
    pub copy: Seq<u64>,
    pub mem: u64,
    pub last: u64,
    pub owner: Option<int>,
    pub sharers: Set<int>,
    pub pending: Option<int>,
    pub acks: Set<int>,
    pub net: Set<Msg>,
}

pub enum Step {
    GetS(int),
    GetM(int),
    RecvInv(int),
    RecvAck(int),
    Grant,
    Write(int, u64),
    Evict(int),
    Lose(Msg),
}

pub open spec fn is_core(c: int) -> bool {
    0 <= c < 3
}

// the cores the directory believes may hold a copy
pub open spec fn holders(s: DirState) -> Set<int> {
    match s.owner {
        Some(o) => s.sharers.insert(o),
        None => s.sharers,
    }
}

pub open spec fn init(s: DirState) -> bool {
    &&& s.state.len() == 3
    &&& s.copy.len() == 3
    &&& forall|k: int| is_core(k) ==> s.state[k] == Msi::I
    &&& s.mem == s.last
    &&& s.owner is None
    &&& s.sharers == Set::<int>::empty()
    &&& s.pending is None
    &&& s.acks == Set::<int>::empty()
    &&& s.net == Set::<Msg>::empty()
}

pub open spec fn get_s(s: DirState, s2: DirState, c: int) -> bool {
    &&& is_core(c)
    &&& s.pending is None
    &&& s.state[c] == Msi::I
    &&& match s.owner {
        // the owner writes back and drops to S; c reads memory
        Some(o) => s2 == DirState {
            mem: s.copy[o],
            state: s.state.update(o, Msi::S).update(c, Msi::S),
            copy: s.copy.update(c, s.copy[o]),
            owner: None,
            sharers: s.sharers.insert(o).insert(c),
            ..s
        },
        None => s2 == DirState {
            state: s.state.update(c, Msi::S),
            copy: s.copy.update(c, s.mem),
            sharers: s.sharers.insert(c),
            ..s
        },
    }
}

pub open spec fn get_m(s: DirState, s2: DirState, c: int) -> bool {
    &&& is_core(c)
    &&& s.pending is None
    &&& s.state[c] != Msi::M
    &&& s2 == DirState {
        pending: Some(c),
        acks: Set::empty(),
        net: s.net.union(holders(s).remove(c).map(|k: int| Msg::Inv(k))),
        ..s
    }
}

pub open spec fn recv_inv(s: DirState, s2: DirState, k: int) -> bool {
    &&& is_core(k)
    &&& s.net.contains(Msg::Inv(k))
    &&& s2 == DirState {
        mem: if s.state[k] == Msi::M { s.copy[k] } else { s.mem },
        state: s.state.update(k, Msi::I),
        net: s.net.remove(Msg::Inv(k)).insert(Msg::Ack(k)),
        ..s
    }
}

pub open spec fn recv_ack(s: DirState, s2: DirState, k: int) -> bool {
    &&& s.net.contains(Msg::Ack(k))
    &&& s2 == DirState { net: s.net.remove(Msg::Ack(k)), acks: s.acks.insert(k), ..s }
}

pub open spec fn grant(s: DirState, s2: DirState) -> bool {
    &&& s.pending is Some
    &&& holders(s).remove(s.pending->0).subset_of(s.acks)
    &&& s2 == DirState {
        state: s.state.update(s.pending->0, Msi::M),
        copy: s.copy.update(s.pending->0, s.mem),
        owner: s.pending,
        sharers: Set::empty(),
        pending: None,
        acks: Set::empty(),
        ..s
    }
}

pub open spec fn write(s: DirState, s2: DirState, c: int, v: u64) -> bool {
    &&& is_core(c)
    &&& s.state[c] == Msi::M
    &&& s2 == DirState { copy: s.copy.update(c, v), last: v, ..s }
}

pub open spec fn evict(s: DirState, s2: DirState, c: int) -> bool {
    &&& is_core(c)
    &&& s.state[c] != Msi::I
    &&& if s.state[c] == Msi::M {
        &&& s.pending is None
        &&& s2 == DirState { mem: s.copy[c], state: s.state.update(c, Msi::I), owner: None, ..s }
    } else {
        s2 == DirState { state: s.state.update(c, Msi::I), ..s }
    }
}

pub open spec fn lose(s: DirState, s2: DirState, m: Msg) -> bool {
    &&& s.net.contains(m)
    &&& s2 == DirState { net: s.net.remove(m), ..s }
}

pub open spec fn next_step(s: DirState, s2: DirState, step: Step) -> bool {
    match step {
        Step::GetS(c) => get_s(s, s2, c),
        Step::GetM(c) => get_m(s, s2, c),
        Step::RecvInv(k) => recv_inv(s, s2, k),
        Step::RecvAck(k) => recv_ack(s, s2, k),
        Step::Grant => grant(s, s2),
        Step::Write(c, v) => write(s, s2, c, v),
        Step::Evict(c) => evict(s, s2, c),
        Step::Lose(m) => lose(s, s2, m),
    }
}

// steps[k] is the step from bh[k] to bh[k + 1]
pub open spec fn is_behavior(bh: Seq<DirState>, steps: Seq<Step>) -> bool {
    &&& bh.len() >= 1
    &&& steps.len() == bh.len() - 1
    &&& init(bh[0])
    &&& forall|k: int| 0 <= k < steps.len() ==> next_step(bh[k], bh[k + 1], #[trigger] steps[k])
}

pub open spec fn safety(s: DirState) -> bool {
    // SWMR
    &&& forall|j: int, k: int|
        is_core(j) && is_core(k) && j != k && #[trigger] s.state[j] == Msi::M ==> #[trigger] s.state[k]
            == Msi::I
    // every readable copy holds the last value written
    &&& forall|k: int| is_core(k) && #[trigger] s.state[k] != Msi::I ==> s.copy[k] == s.last
}
// END SPEC

/* SKELETON · inv
  inv is yours: the facts that keep safety true through every step. Write one conjunct per
  line, with a comment naming its role. Find them by counterexamples to induction (R1): start
  with inv = safety(s) and `reveal(inv);` as step_preserves's body (R5), let it fail, and read
  the ✘ lines under its `ensures inv(s2)`. Each points at a conjunct the new state breaks; ask
  which fact about the old state would rule that old state out, add it, and repeat.
  step_preserves's tree merges all eight steps: to see one step alone, copy it into a scratch
  lemma whose requires names that step (grant(s, s2) in place of next_step(s, s2, step)) and
  also reveals inv. The solution has six groups of conjuncts (the formulas are yours):
    1. shape: state and copy have three entries each. update keeps a length, but only inv
       carries it from one state to the next.                                             R1
    2. safety itself, and memory is current when nobody is M (a forall on the left of ==>):
       GetS without an owner and Grant read mem, and nothing else says it holds last.     R1
    3. the directory knows every copy: an M core is the owner, an S core is a sharer, and
       when no GetM is pending the owner (if any) is a core, and it is M.                 R4
    4. the pending GetM (facts about pending->0, under `pending is Some`): the requester is a
       core and not M, and every other core that still has a copy is a holder whose Ack has
       not been received.                                                                 R4
    5. an Inv(k) in flight: a GetM is pending, k is not its requester, k is a holder, and
       k's Ack has not been received. GetM's broadcast and RecvInv keep it alone.     R2, R3
    6. an Ack(k) in flight: the same four facts, k is already I, and Inv(k) is no longer in
       flight (the network never duplicates a message, but inv has to say so).       R1, R2
  Groups 4 to 6 are what make Grant safe: it fires once every holder but the requester has
  acked, and group 4 then says every other core is I.
  Checkpoints, with every other body from the solution; each is "postcondition not satisfied"
  on `ensures inv(s2)` in step_preserves, and nothing else fails. inv = safety(s) alone: ✘
  under both clauses of safety. Without group 1: the same, and ✘ on `mem == last`. Without
  group 2's mem clause: ✘ on the copy clause of safety. Without "an M core is the owner": ✘
  under both clauses of safety, on `mem == last` and on group 4's holders part. Without group
  4's last clause: ✘ under both clauses of safety and on `mem == last`. Without "k is not its
  requester" in group 5: ✘ on `mem == last`, on `pending is Some` in the Inv(k) clause and on
  `k != pending->0` in the Ack(k) clause. Without "Inv(k) is no longer in flight" in group 6: ✘
  on `mem == last` and on group 5's acks part. (A dropped conjunct leaves the goal too, so its
  ✘ lands on the conjuncts it supported.) Try each on a copy with tools/check-file <copy>.
*/
// opaque: the body is known only after reveal(inv) (R5)
#[verifier::opaque]
spec fn inv(s: DirState) -> bool {
    // shape
    &&& s.state.len() == 3
    &&& s.copy.len() == 3
    // safety, and memory is current when nobody is M
    &&& safety(s)
    &&& (forall|k: int| is_core(k) ==> #[trigger] s.state[k] != Msi::M) ==> s.mem == s.last
    // the directory knows every copy
    &&& forall|k: int| is_core(k) && #[trigger] s.state[k] == Msi::M ==> s.owner == Some(k)
    &&& forall|k: int| is_core(k) && #[trigger] s.state[k] == Msi::S ==> s.sharers.contains(k)
    &&& s.pending is None && s.owner is Some ==> is_core(s.owner->0) && s.state[s.owner->0] == Msi::M
    // the pending GetM: every other copy is a holder still to ack
    &&& s.pending is Some ==> {
        let r = s.pending->0;
        &&& is_core(r)
        &&& s.state[r] != Msi::M
        &&& forall|k: int|
            is_core(k) && k != r && #[trigger] s.state[k] != Msi::I ==> holders(s).contains(k) && !s.acks.contains(k)
    }
    // an Inv in flight belongs to the pending GetM
    &&& forall|k: int| #[trigger] s.net.contains(Msg::Inv(k)) ==> {
        &&& s.pending is Some
        &&& k != s.pending->0
        &&& holders(s).contains(k)
        &&& !s.acks.contains(k)
    }
    // an Ack in flight too, and its core has already invalidated
    &&& forall|k: int| #[trigger] s.net.contains(Msg::Ack(k)) ==> {
        &&& s.pending is Some
        &&& k != s.pending->0
        &&& holders(s).contains(k)
        &&& !s.acks.contains(k)
        &&& s.state[k] == Msi::I
        &&& !s.net.contains(Msg::Inv(k))
    }
}

// MILESTONE (optional: change or delete)
// Obligation 1: every initial state satisfies inv (reveal inv; the rest is inv's job).
proof fn init_inv(s: DirState)
    requires
        init(s),
    ensures
        inv(s),
{
    reveal(inv);
}

// MILESTONE (optional: change or delete)
// Obligation 2: every step keeps inv (reveal inv; its ✘ lines are your counterexamples to
// induction).
proof fn step_preserves(s: DirState, s2: DirState, step: Step)
    requires
        inv(s),
        next_step(s, s2, step),
    ensures
        inv(s2),
{
    reveal(inv);
}

// MILESTONE (optional: change or delete)
// Obligation 3: inv implies safety (reveal inv).
proof fn inv_safe(s: DirState)
    requires
        inv(s),
    ensures
        safety(s),
{
    reveal(inv);
}

// MILESTONE (optional: change or delete)
// The induction: inv holds at every state of a behavior (calls the obligations only).
proof fn inv_at(bh: Seq<DirState>, steps: Seq<Step>, k: int)
    requires
        is_behavior(bh, steps),
        0 <= k < bh.len(),
    ensures
        inv(bh[k]),
    decreases k,
{
    if k == 0 {
        init_inv(bh[0]);
    } else {
        inv_at(bh, steps, k - 1);
        step_preserves(bh[k - 1], bh[k], steps[k - 1]);
    }
}

/* SKELETON · behavior_safe
  The milestones above, from the bottom up; behavior_safe itself is then one assert forall.
  inv is opaque, so outside the three obligations a fact about it comes only from a call.
  1. init_inv, step_preserves, inv_safe: the body is `reveal(inv);` and nothing else, once
     inv has the six groups. The verifier then unfolds inv, splits next_step's match by
     itself, and the set facts about net (insert, remove, union, map) need no help.
                                                                            R5, R2, R3, W1
  2. inv_at(bh, steps, k): induction on k. k == 0: init_inv on bh[0]. k > 0: inv_at at
     k - 1 (the induction hypothesis), then step_preserves on bh[k - 1], bh[k] and
     steps[k - 1].                                                                      R6
  3. behavior_safe: an assert forall over k whose by block calls inv_at at k, then inv_safe
     on bh[k].                                                                          W2
  Checkpoints, each a step deleted from the solution. A milestone without its reveal:
  "postcondition not satisfied" on its `ensures`, with `function is opaque` under it.
  inv_at without the init_inv call: "postcondition not satisfied" on `ensures inv(bh[k])`,
  `function is opaque`; the same without the step_preserves call. inv_at without the call at
  k - 1: "precondition not satisfied" at the step_preserves call, on `inv(tmp%)`. The by
  block without inv_at: "precondition not satisfied" at the inv_safe call. The by block
  without inv_safe: "assertion failed" on the assert forall, ✘ under both clauses of safety.
  behavior_safe's empty body: "postcondition not satisfied", ✘ under both clauses of safety.
  Try each on a copy with tools/check-file <copy>.
*/
// BEGIN SPEC
proof fn behavior_safe(bh: Seq<DirState>, steps: Seq<Step>)
    requires
        is_behavior(bh, steps),
    ensures
        forall|k: int| 0 <= k < bh.len() ==> safety(#[trigger] bh[k]),
// END SPEC
{
    assert forall|k: int| 0 <= k < bh.len() implies safety(#[trigger] bh[k]) by {
        inv_at(bh, steps, k);
        inv_safe(bh[k]);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start from inv = safety(s), reveal it in step_preserves, and let step_preserves tell you
    what is missing (R1, R5, W1). Once inv is right, each obligation is `reveal(inv);` and
    nothing else; the other proof lines are the induction (R6) and an assert forall (W2).
H2. inv's groups: the two lengths; safety, and "no core is M ==> mem == last"; the directory
    tracks M and S copies, and with nothing pending the owner is a core in M (R4); with a GetM
    pending, the requester is a core not in M and every other core with a copy is a holder
    not yet acked (R4); every Inv(k) and Ack(k) in flight belongs to that GetM (pending,
    k != requester, a holder, not acked), and an Ack(k) also says k is I and Inv(k) is gone
    (R1, R2, R3).
H3. &&& s.pending is Some ==> { let r = s.pending->0; &&& is_core(r) &&& s.state[r] != Msi::M
        &&& forall|k: int| is_core(k) && k != r && #[trigger] s.state[k] != Msi::I
                ==> holders(s).contains(k) && !s.acks.contains(k) }
    &&& forall|k: int| #[trigger] s.net.contains(Msg::Ack(k)) ==> { &&& s.pending is Some
        &&& k != s.pending->0 &&& holders(s).contains(k) &&& !s.acks.contains(k)
        &&& s.state[k] == Msi::I &&& !s.net.contains(Msg::Inv(k)) }
    (the Inv(k) clause is the same without its last two lines), plus
    (forall|k: int| is_core(k) ==> #[trigger] s.state[k] != Msi::M) ==> s.mem == s.last.
    init_inv, step_preserves, inv_safe: { reveal(inv); }
    inv_at: if k == 0 { init_inv(bh[0]); } else { inv_at(bh, steps, k - 1);
        step_preserves(bh[k - 1], bh[k], steps[k - 1]); }
    behavior_safe: assert forall|k: int| 0 <= k < bh.len() implies safety(#[trigger] bh[k])
        by { inv_at(bh, steps, k); inv_safe(bh[k]); }
*/
