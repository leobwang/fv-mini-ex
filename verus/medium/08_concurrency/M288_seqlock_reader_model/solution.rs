// M288 | Seqlock: accepted reads are published, and why the even check matters | 15-20 min | spec transition system, frozen inductive invariant, ghost log, Seq::contains across a push, choose, assert forall, trace induction, counterexample trace, exists witness [R58]
// GOAL
//   A seqlock lets a reader copy shared data without taking a lock. One writer publishes versions
//   of a pair of words (x, y). It adds 1 to a counter seq before it starts to write and 1 after it
//   has finished, so seq is odd exactly while a write is going on:
//       write(a, b):  seq += 1;  x = a;  y = b;  seq += 1;      [WBegin, WriteX, WriteY, WEnd]
//       read():       s1 = seq;  rx = x;  ry = y;               [ReadSeq, ReadX, ReadY]
//                     if seq == s1 && s1 % 2 == 0 { accept (rx, ry) } else { retry }
//                                                               [Accept, Retry]
//   A read is TORN if its pair mixes two versions: one word old, the other word new.
//   The spec below is a MODEL of that code: State is one snapshot of all the variables, and
//   next(even, s, t, st) says that the action st takes the system from s to t. even == true is the
//   reader above; even == false is a careless one that checks only seq == s1. Two fields are ghost
//   (bookkeeping that the code does not have): hist lists the published versions, and got the pairs
//   the reader has accepted. A run is tr, its states in order, and steps, the actions between them.
//   safe(s): every pair in got is in hist. torn(s): the last pair in got is neither in hist nor new,
//   the version that is being written. The invariant inv is given. Prove:
//   1. inv_step: every step of a system with the correct reader (even == true) keeps inv.
//   2. inv_at: so inv holds in every state of every run.
//   3. no_torn_read: so every run ends in a safe state. (A run may be cut off anywhere.)
//   4. torn_read: with the careless reader there is a run whose last state is torn. Any such run
//      is a correct answer.
//   The model is sequentially consistent (one action at a time, seen by both threads at once), and
//   it is about safety only. Its other limits are in cheatsheet.md, "What the model leaves out".
//
// GUIDE
//   Entries R1–R7: one per construct, each an experiment (toggle its step, see the error it
//   fixes). W1–W2 combine them.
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
  1. A case per action: `match st { .. }`. Ask for `assert(inv(t));` in every arm. Only one arm
     fails, and the ✘ line names one conjunct of inv: safe(t).                                R4
     All the reasoning about seq, the data words and the reader's copies is automatic.
  2. In that arm t.hist is longer than s.hist, and t.got is s.got. "hist contains it" has to be
     proved again for every logged pair: assert forall|k: int| .. implies .. by { .. }.       R3
  3. In the block: safe(s) says that s.hist contains got[k]. Take its index in s.hist.        R2
  4. Say what t.hist holds at that index. That is the witness (the value that makes an
     `exists` true) for t.hist.contains(..).                                              R1, W1
  5. Every other arm is `_ => {}`.                                                             R4
  This is one way. A shorter proof exists; compare yours with cheatsheet.md, W1, afterwards.
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  - With the empty body: "postcondition not satisfied" on inv(t), ✘ on safe(..).
  - Without step 3 or step 4 (an empty block, or a block with the choose alone): "assertion
    failed" on the assert forall line.
  - With steps 2-4 outside the match, for every action: "assertion failed" on the assert of
    step 4. After Accept the last entry of t.got is not an old one, so s says nothing about it.
  - With next(false, ..) in `requires`, which is frozen (try it on a copy only): "postcondition
    not satisfied" on inv(t), ✘ on safe(..), even with a complete proof. The careless reader's
    Accept breaks it.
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
    match st {
        Step::WEnd => {
            // WHY: hist has grown, so each old "hist contains it" must be proved again, by its index
            assert forall|k: int| 0 <= k < t.got.len() implies t.hist.contains(#[trigger] t.got[k]) by {
                let v = choose|v: int| 0 <= v < s.hist.len() && s.hist[v] == s.got[k];
                assert(t.hist[v] == t.got[k]);
            }
        },
        _ => {},
    }
}

/* SKELETON · inv_at
  1. Induction on k. State 0 is an init state, and inv_init was proved with an empty body, so
     k == 0 needs no text. The rest goes under `if k > 0`.                                     R5
  2. inv for state k - 1: call inv_at itself.                                                  R5
  3. From state k - 1 to state k: call inv_step with the action between them. Look at
     valid_trace to see which index that action has in steps.                                  R5
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  - Without step 2: "precondition not satisfied" on inv(s), at the call of inv_step.
  - Without step 3: "postcondition not satisfied" on inv(tr[k]).
  - Without the `if`: "could not prove termination" and "precondition not satisfied" on
    0 <= k < tr.len(), both at the recursive call.
  - With steps[k] as the action: "precondition not satisfied" on next(true, s, t, st).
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
    if k > 0 {
        inv_at(tr, steps, k - 1);
        inv_step(tr[k - 1], tr[k], steps[k - 1]);
    }
}

/* SKELETON · no_torn_read
  1. safe(s) is the last conjunct of inv(s), so inv at the last state is enough.
  2. One call of inv_at, at the index of tr.last().                                            R6
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  - Without the call: "postcondition not satisfied" on safe(tr.last()).
  - With `tr.len() as int` as the index: "precondition not satisfied" on 0 <= k < tr.len(), and the
    postcondition fails as well. (The cast is needed because len() is a nat and k is an int: a
    bare tr.len() is a type error. `tr.len() - 1` needs no cast, since a subtraction gives an int.)
*/
// BEGIN SPEC
proof fn no_torn_read(tr: Seq<State>, steps: Seq<Step>)
    requires
        valid_trace(true, tr, steps),
    ensures
        safe(tr.last()),
// END SPEC
{
    inv_at(tr, steps, tr.len() - 1);
}

/* SKELETON · torn_read
  The proof is one concrete run. You write its states down, and Verus checks them.
  1. On paper: find the run. The careless reader accepts when seq has not changed during its
     read. So the whole read, from ReadSeq to Accept, fits between two changes of seq. In which
     of these gaps do x and y belong to different versions?                                    W2
  2. The start state t0, all of it literals. Every field needs a value, also those that init
     does not mention.                                                                          R7
  3. One state per action, each built from the one before it in the form `next` uses:
     `let t1 = State { changed fields, ..t0 };`.                                                R7
  4. Assert valid_trace of the two literals seq![t0, t1, ..] and seq![Step::.., ..]. That names
     the witness for the `exists`. Verus sees by itself that the last state is torn.       R7, W2
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  - Without the assert: "postcondition not satisfied" on the exists.
  - With a wrong value in one state: "assertion failed" on valid_trace, with ✘ on next(..) and
    on the field. To find the state, assert one action on its own:
    `assert(next(false, t4, t5, Step::ReadY));`.
  - With `true` in place of `false` in the assert: "assertion failed", ✘ on `s1 % 2 == 0`
    (s1 is the field). This is the test that the careless reader leaves out.
  - With ReadSeq before WBegin: "assertion failed" on the assert for Accept, ✘ on
    `seq == s1`. This run is stopped without the even test.
  - With a reader that starts after WriteY: the assert on valid_trace verifies, and only
    "postcondition not satisfied" is left. It accepts the pair new, too early but not torn.
  - The same happens if the version being written shares a word with the old one: the mixed pair
    is then one of the two versions. Choose other numbers.
*/
// BEGIN SPEC
proof fn torn_read()
    ensures
        exists|tr: Seq<State>, steps: Seq<Step>| #[trigger] valid_trace(false, tr, steps) && torn(tr.last()),
// END SPEC
{
    let t0 = State {
        seq: 0, x: 1, y: 1, wpc: 0, new: (1, 1), rpc: 0, s1: 0, rx: 0, ry: 0,
        hist: seq![(1, 1)], got: Seq::empty(),
    };
    // the writer starts on version (2, 2) and gets as far as x
    let t1 = State { seq: 1, wpc: 1, new: (2, 2), ..t0 };
    let t2 = State { x: 2, wpc: 2, ..t1 };
    // the whole read happens now: seq is 1 before it and after it
    let t3 = State { s1: 1, rpc: 1, ..t2 };
    let t4 = State { rx: 2, rpc: 2, ..t3 };
    let t5 = State { ry: 1, rpc: 3, ..t4 };
    let t6 = State { got: t5.got.push((2, 1)), rpc: 0, ..t5 };
    assert(valid_trace(
        false,
        seq![t0, t1, t2, t3, t4, t5, t6],
        seq![Step::WBegin { a: 2, b: 2 }, Step::WriteX, Step::ReadSeq, Step::ReadX, Step::ReadY, Step::Accept],
    ));
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. inv_step: ask for inv(t) in each arm of a match on st (R4); the arm that fails is the one that
    changes hist. inv_at is an induction on k (R5), and no_torn_read is one call (R6). torn_read:
    stop the writer in the middle, and let the reader do its whole read there (W2).
H2. inv_step: for each k, s.hist contains got[k] at some index v (R2, R3). push keeps the old
    entries, so t.hist has the same pair at v (R1); W1 is this proof for another system.
    inv_at: if k > 0, call inv_at at k - 1, then inv_step on tr[k - 1], tr[k] and steps[k - 1].
    torn_read: start with x == y == 1. The writer begins version (2, 2) and writes x only. Now seq
    is 1, and it stays 1 during the whole read, which copies x == 2 and y == 1. The last state
    is after the Accept: 6 actions, so 7 states (R7).
H3. inv_step, in the arm Step::WEnd:
        assert forall|k: int| 0 <= k < t.got.len() implies t.hist.contains(#[trigger] t.got[k])
        by {
            let v = choose|v: int| 0 <= v < s.hist.len() && s.hist[v] == s.got[k];
            assert(t.hist[v] == t.got[k]);
        }
    no_torn_read: inv_at(tr, steps, tr.len() - 1);
    torn_read:
        let t0 = State { seq: 0, x: 1, y: 1, wpc: 0, new: (1, 1), rpc: 0, s1: 0, rx: 0, ry: 0,
            hist: seq![(1, 1)], got: Seq::empty() };
        let t1 = State { seq: 1, wpc: 1, new: (2, 2), ..t0 };
        .. t2 to t5: WriteX, ReadSeq, ReadX, ReadY ..
        let t6 = State { got: t5.got.push((2, 1)), rpc: 0, ..t5 };
        assert(valid_trace(false, seq![t0, t1, .., t6],
            seq![Step::WBegin { a: 2, b: 2 }, Step::WriteX, .., Step::Accept]));
*/
