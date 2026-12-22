// M288 | Seqlock: accepted reads are published, and why the even check matters | 15-20 min | spec transition system, frozen inductive invariant, ghost log, Seq::contains across a push, choose, assert forall, trace induction, counterexample trace, exists witness [R58]
// GOAL
//   A seqlock lets a reader copy shared data without taking a lock. One writer publishes versions
//   of a pair of words (x, y). It keeps a counter seq next to them and adds 1 before it starts to
//   write and 1 after it has finished, so seq is odd exactly while a write is going on:
//       write(a, b):  seq += 1;  x = a;  y = b;  seq += 1;      [WBegin, WriteX, WriteY, WEnd]
//       read():       s1 = seq;  rx = x;  ry = y;               [ReadSeq, ReadX, ReadY]
//                     if seq == s1 && s1 % 2 == 0 { accept (rx, ry) } else { retry }
//                                                               [Accept, Retry]
//   A read is TORN if its pair mixes two versions: one word old, the other word new.
//   This is a proof about a MODEL of that code, a transition system. State is one snapshot of all
//   the variables, init(s) says that s is a start state, and next(even, s, t, st) says that the
//   action st takes the system from s to t. The flag even selects the reader: true is the one
//   above, false is a careless one that checks only seq == s1. Two fields are ghost, bookkeeping
//   that the code does not have: hist lists the published versions, oldest first (the start value,
//   then one entry per WEnd), and got logs every pair the reader has accepted. A run is given as
//   tr, its states in order, and steps, the actions between them; valid_trace(even, tr, steps) says
//   that tr starts in an init state and that each step is one action of the model.
//   safe(s) says that every pair in got is in hist. torn(s) says that the last pair in got is
//   neither in hist nor new, the version that is being written.
//   The invariant inv is given, and so is the proof that every start state satisfies it. Prove:
//   1. inv_step: every step of a system with the correct reader (even == true) keeps inv.
//   2. inv_at: so inv holds in every state of every run.
//   3. no_torn_read: so every run ends in a safe state. (A run may be cut off anywhere, so this
//      covers every reachable state.)
//   4. torn_read: with the careless reader there is a run whose last state is torn. Any run that
//      ends like this is a correct answer.
//   The model: memory is sequentially consistent (one action at a time, seen by both threads at
//   once), one writer, one reader, and each action touches at most one shared word. Real code
//   needs memory fences to get this order; they are left out, and so is a counter that wraps
//   around (seq is a nat). Accept reads seq and logs the pair in one action. Safety only: nothing
//   here says that a reader is ever successful; a busy writer can make it retry forever.
//
// GUIDE
//   Entries R1–R7 and W1–W3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each proof fn below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
struct State {
    seq: nat,                // shared: the counter; odd while a write is going on
    x: int,                  // shared: the first data word
    y: int,                  // shared: the second data word
    wpc: int,                // writer: 0 = idle, 1 = seq is odd, 2 = x written, 3 = y written too
    new: (int, int),         // writer: the version it is writing (or wrote last)
    rpc: int,                // reader: 0 = idle, 1 = seq read, 2 = x read, 3 = y read too
    s1: nat,                 // reader: the value of seq it read first
    rx: int,                 // reader: its copy of x
    ry: int,                 // reader: its copy of y
    hist: Seq<(int, int)>,   // ghost: the published versions, oldest first
    got: Seq<(int, int)>,    // ghost: the pairs the reader has accepted, oldest first
}

enum Step {
    WBegin { a: int, b: int },
    WriteX,
    WriteY,
    WEnd,
    ReadSeq,
    ReadX,
    ReadY,
    Accept,
    Retry,
}

spec fn init(s: State) -> bool {
    &&& s.seq == 0 && s.wpc == 0 && s.rpc == 0
    &&& s.hist == seq![(s.x, s.y)]
    &&& s.got == Seq::<(int, int)>::empty()
}

// The reader's check after its copy. even == false leaves out the test that s1 is even.
spec fn accepts(even: bool, s: State) -> bool {
    s.seq == s.s1 && (even ==> s.s1 % 2 == 0)
}

// The action st takes the system from s to t.
spec fn next(even: bool, s: State, t: State, st: Step) -> bool {
    match st {
        Step::WBegin { a, b } => s.wpc == 0 && t == State { seq: s.seq + 1, wpc: 1, new: (a, b), ..s },
        Step::WriteX => s.wpc == 1 && t == State { x: s.new.0, wpc: 2, ..s },
        Step::WriteY => s.wpc == 2 && t == State { y: s.new.1, wpc: 3, ..s },
        Step::WEnd => s.wpc == 3 && t == State { seq: s.seq + 1, wpc: 0, hist: s.hist.push(s.new), ..s },
        Step::ReadSeq => s.rpc == 0 && t == State { s1: s.seq, rpc: 1, ..s },
        Step::ReadX => s.rpc == 1 && t == State { rx: s.x, rpc: 2, ..s },
        Step::ReadY => s.rpc == 2 && t == State { ry: s.y, rpc: 3, ..s },
        Step::Accept => s.rpc == 3 && accepts(even, s)
            && t == State { got: s.got.push((s.rx, s.ry)), rpc: 0, ..s },
        Step::Retry => s.rpc == 3 && !accepts(even, s) && t == State { rpc: 0, ..s },
    }
}

// tr is the states of a run, in order; steps[k] is the action from tr[k] to tr[k + 1].
spec fn valid_trace(even: bool, tr: Seq<State>, steps: Seq<Step>) -> bool {
    &&& tr.len() == steps.len() + 1
    &&& init(tr[0])
    &&& forall|k: int| 0 <= k < steps.len() ==> next(even, tr[k], tr[k + 1], #[trigger] steps[k])
}

// Every accepted pair is a published version.
spec fn safe(s: State) -> bool {
    forall|k: int| 0 <= k < s.got.len() ==> s.hist.contains(#[trigger] s.got[k])
}

// The last accepted pair is neither a published version nor the one being written.
spec fn torn(s: State) -> bool {
    s.got.len() > 0 && !s.hist.contains(s.got.last()) && s.got.last() != s.new
}

spec fn inv(s: State) -> bool {
    &&& 0 <= s.wpc <= 3 && s.hist.len() >= 1
    &&& s.seq % 2 == (if s.wpc == 0 { 0int } else { 1int })
    // the data words, by how far the writer is
    &&& s.wpc <= 1 ==> (s.x, s.y) == s.hist.last()
    &&& s.wpc >= 2 ==> s.x == s.new.0
    &&& s.wpc == 3 ==> s.y == s.new.1
    // the reader's copies are still current, as long as its check would succeed
    &&& s.rpc >= 1 ==> s.s1 <= s.seq
    &&& s.rpc >= 1 && s.s1 == s.seq && s.s1 % 2 == 0 ==> {
        &&& s.rpc >= 2 ==> s.rx == s.x
        &&& s.rpc >= 3 ==> s.ry == s.y
    }
    &&& safe(s)
}

// Every start state satisfies inv (already proved).
proof fn inv_init(s: State)
    requires
        init(s),
    ensures
        inv(s),
{
}
// END SPEC

/* SKELETON · inv_step
@@STEP
*/
// BEGIN SPEC
proof fn inv_step(s: State, t: State, st: Step)
    requires
        inv(s),
        next(true, s, t, st),
    ensures
        inv(t),
// END SPEC
{
}

/* SKELETON · inv_at
@@AT
*/
// BEGIN SPEC
proof fn inv_at(tr: Seq<State>, steps: Seq<Step>, k: int)
    requires
        valid_trace(true, tr, steps),
        0 <= k < tr.len(),
    ensures
        inv(tr[k]),
    decreases k,
// END SPEC
{
}

/* SKELETON · no_torn_read
@@SAFE
*/
// BEGIN SPEC
proof fn no_torn_read(tr: Seq<State>, steps: Seq<Step>)
    requires
        valid_trace(true, tr, steps),
    ensures
        safe(tr.last()),
// END SPEC
{
}

/* SKELETON · torn_read
@@TORN
*/
// BEGIN SPEC
proof fn torn_read()
    ensures
        exists|tr: Seq<State>, steps: Seq<Step>| #[trigger] valid_trace(false, tr, steps) && torn(tr.last()),
// END SPEC
{
}

} // verus!
@@HINTS
