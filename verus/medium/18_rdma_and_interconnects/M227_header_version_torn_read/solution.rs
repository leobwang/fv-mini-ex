// M227 | Header-only version check tears | 10-15 min | spec-level state machine, exists proved by an explicit witness, concrete behavior as seq! of structs, struct update syntax, Option is/->, trigger of an exists
// GOAL
//   Model: InfiniBand Architecture Vol 1, RC transport only (verbs RDMA WRITE, RDMA READ, SEND,
//   8-byte atomics); this problem is one RDMA READ of a two-line object that a local writer
//   updates, as a spec state machine (no exec code). A cache line (64 bytes) is the unit the
//   NIC reads atomically; one READ reads each line exactly once, in either order, and writer
//   steps may run between the two. Line 0, the header hdr, holds a lock bit, the version ver
//   and a data word a; line 1 holds the data word b. Version v's contents are hist_a(v) and
//   hist_b(v) (frozen; hist_b(v) = v, so two versions never share a b). A state st: ObjState is
//   the object (hdr, b) plus what the READ has got so far (got_hdr, got_b: None until that line
//   is read). init: version 0, unlocked, nothing read. A Step is one of: Lock (sets the lock);
//   WriteB (while locked, writes hist_b(ver + 1) to line 1); Commit (once line 1 holds it,
//   installs version ver + 1 and its a, unlocked, in one header write); ReadHdr / ReadB (the
//   READ copies line 0 / line 1, once). A behavior is a sequence of states bh from init, with
//   steps[k] the step from bh[k] to bh[k + 1] (is_behavior). The reader checks the header only:
//   it accepts when both lines are read and the header it got was unlocked (accepted).
//   consistent: both data words are those of the version it got. The header is one line, so
//   the a it carries always matches its ver: only b can tear. Prove header_check_tears: some
//   behavior ends accepted but not consistent, so a version in one line cannot vouch for the
//   other lines of the same READ.
//
// GUIDE
//   Entries R1–R4 and the worked combination W1: one per construct, each an experiment (toggle
//   its step, see the error it fixes; R3 and R4 have no step, only probes to uncomment).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The proof below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
// Line 0 of the object: the lock bit, the version and the header's data word.
pub struct Header {
    pub lock: bool,
    pub ver: nat,
    pub a: int,
}

// The object (hdr = line 0, b = line 1) and what the READ has got so far.
pub struct ObjState {
    pub hdr: Header,
    pub b: int,
    pub got_hdr: Option<Header>,
    pub got_b: Option<int>,
}

pub enum Step {
    Lock,
    WriteB,
    Commit,
    ReadHdr,
    ReadB,
}

// The contents of version v: the header word and line 1.
spec fn hist_a(v: nat) -> int {
    v + 100int
}

spec fn hist_b(v: nat) -> int {
    v as int
}

spec fn init(st: ObjState) -> bool {
    &&& st.hdr == Header { lock: false, ver: 0, a: hist_a(0) }
    &&& st.b == hist_b(0)
    &&& st.got_hdr is None
    &&& st.got_b is None
}

spec fn lock(st: ObjState, st2: ObjState) -> bool {
    &&& !st.hdr.lock
    &&& st2 == ObjState { hdr: Header { lock: true, ..st.hdr }, ..st }
}

spec fn write_b(st: ObjState, st2: ObjState) -> bool {
    &&& st.hdr.lock
    &&& st2 == ObjState { b: hist_b(st.hdr.ver + 1), ..st }
}

spec fn commit(st: ObjState, st2: ObjState) -> bool {
    &&& st.hdr.lock
    &&& st.b == hist_b(st.hdr.ver + 1)
    &&& st2 == ObjState {
        hdr: Header { lock: false, ver: st.hdr.ver + 1, a: hist_a(st.hdr.ver + 1) },
        ..st
    }
}

spec fn read_hdr(st: ObjState, st2: ObjState) -> bool {
    &&& st.got_hdr is None
    &&& st2 == ObjState { got_hdr: Some(st.hdr), ..st }
}

spec fn read_b(st: ObjState, st2: ObjState) -> bool {
    &&& st.got_b is None
    &&& st2 == ObjState { got_b: Some(st.b), ..st }
}

spec fn next_step(st: ObjState, st2: ObjState, step: Step) -> bool {
    match step {
        Step::Lock => lock(st, st2),
        Step::WriteB => write_b(st, st2),
        Step::Commit => commit(st, st2),
        Step::ReadHdr => read_hdr(st, st2),
        Step::ReadB => read_b(st, st2),
    }
}

// steps[k] is the step from bh[k] to bh[k + 1]
spec fn is_behavior(bh: Seq<ObjState>, steps: Seq<Step>) -> bool {
    &&& bh.len() >= 1
    &&& steps.len() == bh.len() - 1
    &&& init(bh[0])
    &&& forall|k: int| 0 <= k < steps.len() ==> next_step(bh[k], bh[k + 1], #[trigger] steps[k])
}

// The header-only check: both lines read, and the header read while unlocked.
spec fn accepted(st: ObjState) -> bool {
    &&& st.got_hdr is Some
    &&& st.got_b is Some
    &&& !st.got_hdr->0.lock
}

// What the reader returns is version got_hdr->0.ver in both words.
spec fn consistent(st: ObjState) -> bool {
    &&& st.got_hdr->0.a == hist_a(st.got_hdr->0.ver)
    &&& st.got_b->0 == hist_b(st.got_hdr->0.ver)
}
// END SPEC

/* SKELETON · header_check_tears
  1. On paper first: pick the order of the two reads and where the writer's three steps go.
     The header the READ gets must be unlocked, and b must come from a different version.
  2. Name each state with a let. s0 is init's state, every field given. Build each next state
     from the one before with struct update syntax, naming only the fields its step changes
     (the header is a struct too: Header { lock: true, ..s1.hdr }).                     R2 R4
  3. Collect them: bh = seq![s0, …] and steps = seq![Step::…, …], one step fewer than
     states. The solver checks every step of a literal behavior by itself.                  R3
  4. One assert of the whole exists body at (bh, steps). It must mention
     is_behavior(bh, steps): that term is the exists' trigger.                           R1 W1
  Checkpoints. Without step 4: "postcondition not satisfied" on the exists. Asserting only
  accepted(bh.last()) and !consistent(bh.last()): the same error. A consistent interleaving
  (ReadB after WriteB, ReadHdr after Commit): "assertion failed", tree
  !(consistent(bh.last())) ✘. The header read while locked: "assertion failed", tree
  accepted(bh.last()) ✘ with !bh.last().got_hdr.0.lock ✘. A state that does not follow from
  the one before: "assertion failed", tree next_step(bh.index(k), bh.index(k + 1),
  steps.index(k)) ✘; the tree cannot say which k, so assert next_step(bh[2], bh[3], steps[2])
  one k at a time (W1's probe). One step too few: steps.len() == bh.len() - 1 ✘. Try each on
  a copy with tools/check-file <copy>.
*/
// BEGIN SPEC
proof fn header_check_tears()
    ensures
        exists|bh: Seq<ObjState>, steps: Seq<Step>|
            is_behavior(bh, steps) && accepted(bh.last()) && !consistent(bh.last()),
// END SPEC
{
    // Read line 1 before the writer starts, read the header after it commits.
    let s0 = ObjState {
        hdr: Header { lock: false, ver: 0, a: hist_a(0) },
        b: hist_b(0),
        got_hdr: None,
        got_b: None,
    };
    let s1 = ObjState { got_b: Some(s0.b), ..s0 };
    let s2 = ObjState { hdr: Header { lock: true, ..s1.hdr }, ..s1 };
    let s3 = ObjState { b: hist_b(1), ..s2 };
    let s4 = ObjState { hdr: Header { lock: false, ver: 1, a: hist_a(1) }, ..s3 };
    let s5 = ObjState { got_hdr: Some(s4.hdr), ..s4 };
    let bh = seq![s0, s1, s2, s3, s4, s5];
    let steps = seq![Step::ReadB, Step::Lock, Step::WriteB, Step::Commit, Step::ReadHdr];
    // WHY: is_behavior(bh, steps) is the exists' trigger; an assert without it proves nothing.
    assert(is_behavior(bh, steps) && accepted(bh.last()) && !consistent(bh.last()));
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The READ gets its two lines at two different moments, and the writer may run a whole
    update in between. The version it gets is the header's at the moment line 0 was read, and
    says nothing about when line 1 was read. W1 builds a behavior the same way.
H2. Read line 1 first (b = hist_b(0)), let the writer Lock, WriteB and Commit, then read the
    header (unlocked, version 1). That is six states: build them with struct update (R2), put
    them in seq! with the five steps (R3), and assert the exists body at them (R1).
H3. let s0 = ObjState { hdr: Header { lock: false, ver: 0, a: hist_a(0) }, b: hist_b(0),
                        got_hdr: None, got_b: None };
    let s1 = ObjState { got_b: Some(s0.b), ..s0 };                   // ReadB
    let s2 = ObjState { hdr: Header { lock: true, ..s1.hdr }, ..s1 }; // Lock
    … s3 (WriteB: b = hist_b(1)), s4 (Commit), s5 (ReadHdr) …
    let steps = seq![Step::ReadB, Step::Lock, Step::WriteB, Step::Commit, Step::ReadHdr];
    assert(is_behavior(bh, steps) && accepted(bh.last()) && !consistent(bh.last()));
*/
