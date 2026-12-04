// M178 | Conntrack admits replies only after a handshake | 15-20 min | strengthened induction hypothesis, trace induction on drop_last, bridging forall with a trigger, take
// GOAL
//   Prove that a stateful firewall passes reply data only after a TCP three-way handshake that no
//   reset has torn down. Subset: Linux nf_conntrack's TCP tracker cut down to the RFC 9293
//   handshake as a middlebox sees it; no sequence-number windows, no timeouts, no FIN states, and
//   every Rst closes (real nf_conntrack treats an Rst on a New connection as invalid). An event
//   Ev has a direction (Orig: from the side that opened the connection; Reply: toward it) and a
//   kind (Syn, SynAck, Ack, Data, Rst). step(s, e) is the tracker's frozen table over the states
//   New, SynSent, SynRecv, Established, Closed; run(t) is the state after the trace t (a Seq of
//   events), starting from New; allow(s, e) passes Reply Data only in Established, the tracker's
//   own TCP state (not iptables' --ctstate ESTABLISHED, which already matches the SYN-ACK);
//   no_rst(t, lo, hi) says no event at positions lo .. hi-1 is an Rst. If Reply Data at position
//   k is allowed, then before k come an Orig Syn, a Reply SynAck and an Orig Ack, in that order,
//   and no Rst from that Syn up to k.
//
// GUIDE
//   Entries R1–R3 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · lemma_reply_data_safe
  The statement is about one state (Established) at one position k. An induction on the trace
  needs, at every step, what EACH state says about the events before it. So prove that stronger
  fact as a helper over every trace, then use it at t.take(k).                                R2
  1. Outside the spec, a spec fn inv(s: St, t: Seq<Ev>) -> bool: a match on s saying what state s
     tells about the trace t that led to it. Positions are in increasing order, and "no Rst" runs
     from the Syn's position to the end of t (write it with no_rst):
       SynSent        some Orig Syn in t, and no Rst from it on
       SynRecv        an Orig Syn, then a Reply SynAck, and no Rst from the Syn on
       Established    an Orig Syn, a Reply SynAck, then an Orig Ack, and no Rst from the Syn on
       New, Closed    nothing (true)                                                          R2
  2. A helper lemma_run_inv(t) with ensures inv(run(t), t): an induction on the trace. Add
     decreases t.len(), and for a nonempty t call the helper on t.drop_last().                  R1
     The positions found in t.drop_last() serve for t by themselves, and the new last event is
     t.last(). The no_rst part does not carry over: assert that t and t.drop_last() agree at every
     position below t.len() - 1, as a forall triggered on t[j].                                R3
  3. In lemma_reply_data_safe, call the helper at t.take(k) (length k). allow and t[k] make that
     state Established, so inv gives the three positions inside t.take(k). Carry no_rst from
     t.take(k) to t with the same kind of forall, over the positions below k.                   W1
  Checkpoints (try them on a copy with tools/check-file <copy>). Without step 3's call, or
  without step 3's forall: "postcondition not satisfied" on the lemma's exists. Without step 2's
  recursive call, or without its forall: "postcondition not satisfied" on inv(run(t), t). Without
  decreases: "recursive function must have a decreases clause". With inv's SynSent case weakened
  to true: "postcondition not satisfied" on inv(run(t), t), the induction no longer goes through.
  Without no_rst in inv's Established case: the helper verifies, and the lemma's exists fails.
*/
// BEGIN SPEC
pub enum Dir {
    Orig,
    Reply,
}

pub enum Kind {
    Syn,
    SynAck,
    Ack,
    Data,
    Rst,
}

pub struct Ev {
    pub dir: Dir,
    pub kind: Kind,
}

pub enum St {
    New,
    SynSent,
    SynRecv,
    Established,
    Closed,
}

spec fn syn() -> Ev {
    Ev { dir: Dir::Orig, kind: Kind::Syn }
}

spec fn syn_ack() -> Ev {
    Ev { dir: Dir::Reply, kind: Kind::SynAck }
}

spec fn ack() -> Ev {
    Ev { dir: Dir::Orig, kind: Kind::Ack }
}

spec fn reply_data() -> Ev {
    Ev { dir: Dir::Reply, kind: Kind::Data }
}

spec fn step(s: St, e: Ev) -> St {
    match (s, e.dir, e.kind) {
        (_, _, Kind::Rst) => St::Closed,
        (St::New, Dir::Orig, Kind::Syn) => St::SynSent,
        (St::Closed, Dir::Orig, Kind::Syn) => St::SynSent,
        (St::SynSent, Dir::Reply, Kind::SynAck) => St::SynRecv,
        (St::SynRecv, Dir::Orig, Kind::Ack) => St::Established,
        _ => s,
    }
}

spec fn run(t: Seq<Ev>) -> St
    decreases t.len(),
{
    if t.len() == 0 { St::New } else { step(run(t.drop_last()), t.last()) }
}

spec fn allow(s: St, e: Ev) -> bool {
    e == reply_data() ==> s == St::Established
}

spec fn no_rst(t: Seq<Ev>, lo: int, hi: int) -> bool {
    forall|j: int| lo <= j < hi ==> (#[trigger] t[j]).kind != Kind::Rst
}

proof fn lemma_reply_data_safe(t: Seq<Ev>, k: int)
    requires
        0 <= k < t.len(),
        t[k] == reply_data(),
        allow(run(t.take(k)), t[k]),
    ensures
        exists|a: int, b: int, c: int|
            0 <= a < b < c < k && #[trigger] t[a] == syn() && #[trigger] t[b] == syn_ack()
                && #[trigger] t[c] == ack() && no_rst(t, a, k),
// END SPEC
{
    lemma_run_inv(t.take(k));
    // WHY: no_rst(t.take(k), a, k) fires only on t.take(k)[j] terms; the goal's no_rst(t, a, k)
    // produces t[j]. This forall, triggered on t[j], links the two.
    assert(forall|j: int| 0 <= j < k ==> #[trigger] t[j] == t.take(k)[j]);
}

// What each state says about the trace that led to it. The lemma's statement (Established only)
// is too weak to prove by induction: reaching Established needs the SynRecv fact one step back.
spec fn inv(s: St, t: Seq<Ev>) -> bool {
    match s {
        St::SynSent => exists|a: int| 0 <= a < t.len() && t[a] == syn() && no_rst(t, a, t.len() as int),
        St::SynRecv => exists|a: int, b: int|
            0 <= a < b < t.len() && t[a] == syn() && t[b] == syn_ack() && no_rst(t, a, t.len() as int),
        St::Established => exists|a: int, b: int, c: int|
            0 <= a < b < c < t.len() && t[a] == syn() && t[b] == syn_ack() && t[c] == ack()
                && no_rst(t, a, t.len() as int),
        _ => true,
    }
}

proof fn lemma_run_inv(t: Seq<Ev>)
    ensures
        inv(run(t), t),
    decreases t.len(),
{
    if t.len() > 0 {
        lemma_run_inv(t.drop_last());
        // WHY: the positions carry over by themselves (t.drop_last()[a] unfolds to t[a]), but
        // no_rst(t, a, t.len()) needs the old no_rst at each t[j], which nothing links without this.
        assert(forall|j: int| 0 <= j < t.len() - 1 ==> #[trigger] t[j] == t.drop_last()[j]);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The lemma's own statement is not inductive: prove inv(run(t), t) for every trace t first
    (R2), by induction on t.drop_last() (R1), then apply it at t.take(k) (W1).
H2. inv is a match on the state with one exists per handshake state; each exists also says
    no_rst(t, a, t.len()). The helper: decreases t.len(), the recursive call, then the R3 forall
    linking t.drop_last() to t. The lemma: the helper at t.take(k), then the same forall for
    t.take(k).
H3. spec fn inv(s: St, t: Seq<Ev>) -> bool {
        match s {
            St::SynSent => exists|a: int| 0 <= a < t.len() && t[a] == syn() && no_rst(t, a, t.len() as int),
            St::SynRecv => exists|a: int, b: int| 0 <= a < b < t.len() && t[a] == syn()
                && t[b] == syn_ack() && no_rst(t, a, t.len() as int),
            St::Established => exists|a: int, b: int, c: int| 0 <= a < b < c < t.len() && t[a] == syn()
                && t[b] == syn_ack() && t[c] == ack() && no_rst(t, a, t.len() as int),
            _ => true,
        }
    }
    helper step:  lemma_run_inv(t.drop_last());
                  assert(forall|j: int| 0 <= j < t.len() - 1 ==> #[trigger] t[j] == t.drop_last()[j]);
    lemma:        lemma_run_inv(t.take(k));
                  assert(forall|j: int| 0 <= j < k ==> #[trigger] t[j] == t.take(k)[j]);
*/
