// H125 | FaRM per-line versions make one READ consistent | 1-1.5 h | spec-level state machine with a Step enum, ghost true-version mirror of an 8-bit counter, frozen window bound, learner-found inductive invariant, exists over observed entries, wrapped counters equal within a window, Seq::update on Option entries, induction over a behavior, milestones
// GOAL
//   Model: InfiniBand Architecture Vol 1, RC transport only (the verbs, i.e. the operations a
//   program posts: RDMA WRITE, RDMA READ, SEND, 8-byte atomics), plus FaRM's platform
//   assumption, which IB itself does not promise: the NIC reads each 64-byte cache line
//   atomically (cache-coherent DMA). This problem is one RDMA READ of a four-line object that a
//   local writer updates, checked with FaRM's per-line versions, as a state machine at spec
//   level (there is no exec code). One READ reads each line once, in any order, and writer
//   steps may run in between.
//   The object: line 0, the header hdr, holds a lock bit, the full version number ver and one
//   data word. The other three lines are the data lines lines[k], k = 0, 1, 2; each holds ver8,
//   the low 8 bits of the version that wrote it, and one data word. Version v puts hist_hdr(v)
//   in the header and hist(v, k) in data line k; line_of(v, k) is data line k as version v
//   writes it. tv[k] is the full version that wrote lines[k]: a ghost mirror of ver8 (the READ
//   never sees it; only the proof and Commit's guard use it).
//   A state st: FarmState is the object (hdr, lines, tv) plus the READ: active once it has
//   started; read_start, the header's ver when it started (ghost: only the window bound reads
//   it); got_hdr and got[k], None until that line has been read.
//   init: version 0 everywhere, unlocked, no READ yet. A Step is one of: Lock, sets the lock;
//   WriteLine(k), while locked, writes line_of(ver + 1, k) into data line k; Commit, once every
//   data line holds version ver + 1, writes the header in one go: unlocked, ver + 1 and its word;
//   Start, the READ begins (once per behavior); ReadHdr and ReadLine(k), the READ copies line 0 or
//   data line k, each once.
//   Window bound (frozen): while the READ is active, Commit needs ver < read_start + 254, so
//   fewer than 255 versions commit during one READ. Without it ver8 could wrap all the way round
//   (the ABA problem): a line written 256 versions later carries the same 8 bits.
//   accepted(st): the READ has every line, the header it got is unlocked, and every data line it
//   got has ver8 == that header's ver % 256. consistent(st): every word it got is that version's.
//   safety(st): accepted ==> consistent. Prove behavior_safe: every state of every behavior is
//   safe (is_behavior: bh[0] satisfies init, and steps[k] is a step from bh[k] to bh[k + 1]).
//   safety is not inductive: you write the invariant inv (its body is the hole), and the
//   MILESTONEs are its three obligations and the induction.
//
// GUIDE
//   Entries R1–R5 and worked combinations W1–W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   inv and behavior_safe below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
// Line 0: the lock bit, the full version and the header's data word.
pub struct Header {
    pub lock: bool,
    pub ver: nat,
    pub data: int,
}

// A data line: the low 8 bits of the version that wrote it, and its data word.
pub struct Line {
    pub ver8: nat,
    pub data: int,
}

// The object (hdr, lines, and the ghost tv) and the READ (active, read_start, got_hdr, got).
pub struct FarmState {
    pub hdr: Header,
    pub lines: Seq<Line>,
    pub tv: Seq<nat>,
    pub active: bool,
    pub read_start: nat,
    pub got_hdr: Option<Header>,
    pub got: Seq<Option<Line>>,
}

pub enum Step {
    Lock,
    WriteLine(int),
    Commit,
    Start,
    ReadHdr,
    ReadLine(int),
}

// The contents of version v: the header word, and the word of data line k.
spec fn hist_hdr(v: nat) -> int {
    4 * v as int
}

spec fn hist(v: nat, k: int) -> int {
    4 * v as int + k + 1
}

// data line k as version v writes it
spec fn line_of(v: nat, k: int) -> Line {
    Line { ver8: v % 256, data: hist(v, k) }
}

spec fn init(st: FarmState) -> bool {
    &&& st.hdr == Header { lock: false, ver: 0, data: hist_hdr(0) }
    &&& st.lines == seq![line_of(0, 0), line_of(0, 1), line_of(0, 2)]
    &&& st.tv == seq![0nat, 0nat, 0nat]
    &&& !st.active
    &&& st.got_hdr is None
    &&& st.got == seq![None::<Line>, None::<Line>, None::<Line>]
}

spec fn lock(st: FarmState, st2: FarmState) -> bool {
    &&& !st.hdr.lock
    &&& st2 == FarmState { hdr: Header { lock: true, ..st.hdr }, ..st }
}

spec fn write_line(st: FarmState, st2: FarmState, k: int) -> bool {
    &&& st.hdr.lock
    &&& 0 <= k < 3
    &&& st2 == FarmState {
        lines: st.lines.update(k, line_of(st.hdr.ver + 1, k)),
        tv: st.tv.update(k, st.hdr.ver + 1),
        ..st
    }
}

spec fn commit(st: FarmState, st2: FarmState) -> bool {
    &&& st.hdr.lock
    // the writer has written every data line in this round
    &&& forall|k: int| 0 <= k < 3 ==> #[trigger] st.tv[k] == st.hdr.ver + 1
    // the window bound
    &&& st.active ==> st.hdr.ver < st.read_start + 254
    &&& st2 == FarmState {
        hdr: Header { lock: false, ver: st.hdr.ver + 1, data: hist_hdr(st.hdr.ver + 1) },
        ..st
    }
}

spec fn start(st: FarmState, st2: FarmState) -> bool {
    &&& !st.active
    &&& st2 == FarmState {
        active: true,
        read_start: st.hdr.ver,
        got_hdr: None,
        got: seq![None::<Line>, None::<Line>, None::<Line>],
        ..st
    }
}

spec fn read_hdr(st: FarmState, st2: FarmState) -> bool {
    &&& st.active
    &&& st.got_hdr is None
    &&& st2 == FarmState { got_hdr: Some(st.hdr), ..st }
}

spec fn read_line(st: FarmState, st2: FarmState, k: int) -> bool {
    &&& st.active
    &&& 0 <= k < 3
    &&& st.got[k] is None
    &&& st2 == FarmState { got: st.got.update(k, Some(st.lines[k])), ..st }
}

spec fn next_step(st: FarmState, st2: FarmState, step: Step) -> bool {
    match step {
        Step::Lock => lock(st, st2),
        Step::WriteLine(k) => write_line(st, st2, k),
        Step::Commit => commit(st, st2),
        Step::Start => start(st, st2),
        Step::ReadHdr => read_hdr(st, st2),
        Step::ReadLine(k) => read_line(st, st2, k),
    }
}

// steps[k] is the step from bh[k] to bh[k + 1]
spec fn is_behavior(bh: Seq<FarmState>, steps: Seq<Step>) -> bool {
    &&& bh.len() >= 1
    &&& steps.len() == bh.len() - 1
    &&& init(bh[0])
    &&& forall|k: int| 0 <= k < steps.len() ==> next_step(bh[k], bh[k + 1], #[trigger] steps[k])
}

// FaRM's check: every line read, the header unlocked, every line's 8 bits match the header's.
spec fn accepted(st: FarmState) -> bool {
    &&& st.active
    &&& st.got_hdr is Some
    &&& !st.got_hdr->0.lock
    &&& forall|k: int| 0 <= k < 3 ==> (#[trigger] st.got[k]) is Some
    &&& forall|k: int| 0 <= k < 3 ==> (#[trigger] st.got[k])->0.ver8 == st.got_hdr->0.ver % 256
}

// every word the READ got is version got_hdr->0.ver's
spec fn consistent(st: FarmState) -> bool {
    &&& st.got_hdr->0.data == hist_hdr(st.got_hdr->0.ver)
    &&& forall|k: int| 0 <= k < 3 ==> (#[trigger] st.got[k])->0.data == hist(st.got_hdr->0.ver, k)
}

spec fn safety(st: FarmState) -> bool {
    accepted(st) ==> consistent(st)
}
// END SPEC

/* SKELETON · inv
  inv is yours: the facts that make safety survive every step. Find them by counterexamples to
  induction (R1): start with inv = safety(st), keep the milestone bodies empty, and read the ✘
  lines of each failing ensures. A ✘ line names a part of inv that some step breaks, from a
  state your inv allows but no behavior reaches. Ask which step, and what fact about the old
  state rules that state out; add the fact as a conjunct, and repeat. The solution has seven
  conjuncts. Their roles are below; the formulas are yours, and the window ends are the part
  to get exactly right.
    about the object
    1. the lengths of the sequences that WriteLine and ReadLine update at k.                  R4
    2. the header's data word.
    3. what each data line holds, given its ghost true version tv[k].
    4. how each tv[k] relates to the header's ver: look at what WriteLine writes and what
       Commit waits for.
    about the READ, each under active
    5. where the header's ver can be while the READ is active (what the frozen bound buys).
    6. the header the READ got: its word, and where its version lies.
    7. each data line the READ got. The READ kept its 8 bits, not its version: say what you
       can about the version that wrote it, with bounds that hold when the line is read and
       stay true afterwards. W1 does this for a photo.                                    R2, W1
  With all seven, init_inv, step_preserves and inv_safe verify with EMPTY bodies. inv_safe is
  R3 with modulus 256: the bounds you gave the header's version and each line's version must
  make equal low 8 bits mean equal versions.                                                 R3
  Checkpoints, with every other body from the solution. inv = safety(st) alone: "postcondition
  not satisfied" on step_preserves's `inv(st2)`, with ✘ under both parts of consistent,
  `old(st2).got_hdr.0.data == hist_hdr(…)` and `old(st2).got.index(k).0.data == hist(…)`.
  Each conjunct deleted from the solution's inv (the ✘ lines then print the solution's own
  formulas, so they are named here by conjunct number):
    1, lines: the same error, ✘ under conjunct 3 and both its field equations;
    1, tv: the same, plus ✘ under both comparisons of conjunct 4;
    1, got, or 3 or 4: the same error, ✘ under conjunct 7's exists;
    2: the same error, ✘ under conjunct 6's word;
    5: that error (✘ under the first comparison of conjunct 6's range, and under 7's exists)
       and "postcondition not satisfied" on inv_safe's `safety(st)`, ✘
       `old(st).got.index(k).0.data == hist(old(st).got_hdr.0.ver, k)`;
    6's word: inv_safe only, ✘ `old(st).got_hdr.0.data == hist_hdr(old(st).got_hdr.0.ver)`;
    6's version range, or 7: inv_safe only, ✘ `old(st).got.index(k).0.data == hist(…)`.
  Conjunct 5's or 7's upper end one larger than the solution's: inv_safe only, with that same
  ✘ line. Try each on a copy with tools/check-file <copy>.
*/
spec fn inv(st: FarmState) -> bool {
    // 1. the sequences keep their 3 entries (update at k says nothing otherwise)
    &&& st.lines.len() == 3
    &&& st.tv.len() == 3
    &&& st.got.len() == 3
    // 2. the header's word is its version's
    &&& st.hdr.data == hist_hdr(st.hdr.ver)
    // 3. each data line is what its true version wrote
    &&& forall|k: int| 0 <= k < 3 ==> #[trigger] st.lines[k] == line_of(st.tv[k], k)
    // 4. the writer is at most one version ahead of the header
    &&& forall|k: int| 0 <= k < 3 ==> st.hdr.ver <= #[trigger] st.tv[k] <= st.hdr.ver + 1
    // 5. the header's version stays in the window while the READ is active
    &&& st.active ==> st.read_start <= st.hdr.ver <= st.read_start + 254
    // 6. the header the READ got
    &&& st.active && st.got_hdr is Some ==> {
        &&& st.got_hdr->0.data == hist_hdr(st.got_hdr->0.ver)
        &&& st.read_start <= st.got_hdr->0.ver <= st.hdr.ver
    }
    // 7. each data line the READ got was written by some version in the window
    // WHY: the copy keeps only 8 bits of its version, so the version is an exists; its upper
    // end ver + 1 never exceeds read_start + 255, while the header's is at most read_start + 254.
    &&& st.active ==> forall|k: int| 0 <= k < 3 && (#[trigger] st.got[k]) is Some ==>
        exists|t: nat| st.read_start <= t <= st.hdr.ver + 1 && st.got[k]->0 == #[trigger] line_of(t, k)
}

// MILESTONE (optional: change or delete)
// Obligation 1: every initial state satisfies inv. Like obligations 2 and 3, its hole is inv:
// with the right inv it needs no body, and its ✘ lines tell you what inv still lacks.
proof fn init_inv(st: FarmState)
    requires
        init(st),
    ensures
        inv(st),
{
}

// MILESTONE (optional: change or delete)
// Obligation 2: every step keeps inv (no body once inv is right; its ✘ lines are your
// counterexamples to induction).
proof fn step_preserves(st: FarmState, st2: FarmState, step: Step)
    requires
        inv(st),
        next_step(st, st2, step),
    ensures
        inv(st2),
{
}

// MILESTONE (optional: change or delete)
// Obligation 3: inv implies safety (no body once inv's windows are right).
proof fn inv_safe(st: FarmState)
    requires
        inv(st),
    ensures
        safety(st),
{
}

// MILESTONE (optional: change or delete)
// The induction: inv holds at every state of a behavior.
proof fn inv_at(bh: Seq<FarmState>, steps: Seq<Step>, k: int)
    requires
        is_behavior(bh, steps),
        0 <= k < bh.len(),
    ensures
        inv(bh[k]),
    decreases k,
{
    if k > 0 {
        inv_at(bh, steps, k - 1);
        step_preserves(bh[k - 1], bh[k], steps[k - 1]);
    }
}

/* SKELETON · behavior_safe
  1. The three obligations: init_inv, step_preserves and inv_safe (SKELETON · inv). With the
     full inv they need no body.
  2. inv_at(bh, steps, k): induction on k (R5). For k > 0: call inv_at at k - 1 (the
     induction hypothesis), then step_preserves from bh[k - 1] to bh[k] with steps[k - 1]
     (is_behavior's forall fires on that term). k == 0 needs nothing: init_inv's work is
     done by the verifier.                                                                   R5
  3. behavior_safe: an assert forall over k whose by block calls inv_at at k, then inv_safe
     at bh[k].                                                                              W2
  Checkpoints, each a step deleted from the solution. behavior_safe's empty body:
  "postcondition not satisfied", with ✘ under both parts of consistent. Without the inv_at
  call in the by block: "precondition not satisfied" at the inv_safe call, ✘ under inv's
  conjuncts at `tmp%`. inv_at without the call at k - 1: "precondition not satisfied" at the
  step_preserves call, ✘ `inv(tmp%)`. inv_at without the step_preserves call: "postcondition
  not satisfied" on `inv(bh[k])`.
*/
// BEGIN SPEC
proof fn behavior_safe(bh: Seq<FarmState>, steps: Seq<Step>)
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
H1. Start with inv = safety(st) and let step_preserves's ✘ lines tell you what is missing
    (R1). The heart of it: a line the READ got is a copy from the past, and it keeps only 8 bits
    of its version. Say which versions could have written it (an exists, R2), and keep all of
    them, and the header's, inside one window of 256 (R3). W1 does this for a photo of a crate.
H2. Object: the three lengths are 3 (R4); hdr.data is hist_hdr(hdr.ver); lines[k] is
    line_of(tv[k], k); tv[k] is ver or ver + 1. READ, under active: ver stays in the window
    that Commit's bound allows; the header it got has its own word, and its version is at
    least read_start and at most the current ver; each line it got is line_of(t, k) for some
    t at least read_start and at most one more than the current ver. Check that those two
    upper ends together span fewer than 256 versions. inv_at: induction (R5); behavior_safe:
    assert forall (W2).
H3. &&& st.lines.len() == 3 &&& st.tv.len() == 3 &&& st.got.len() == 3
    &&& st.hdr.data == hist_hdr(st.hdr.ver)
    &&& forall|k: int| 0 <= k < 3 ==> #[trigger] st.lines[k] == line_of(st.tv[k], k)
    &&& forall|k: int| 0 <= k < 3 ==> st.hdr.ver <= #[trigger] st.tv[k] <= st.hdr.ver + 1
    &&& st.active ==> st.read_start <= st.hdr.ver <= st.read_start + 254
    &&& st.active && st.got_hdr is Some ==> st.got_hdr->0.data == hist_hdr(st.got_hdr->0.ver)
            && st.read_start <= st.got_hdr->0.ver <= st.hdr.ver
    &&& st.active ==> forall|k: int| 0 <= k < 3 && (#[trigger] st.got[k]) is Some ==>
            exists|t: nat| st.read_start <= t <= st.hdr.ver + 1 && st.got[k]->0 == #[trigger] line_of(t, k)
    inv_at: if k > 0 { inv_at(bh, steps, k - 1); step_preserves(bh[k - 1], bh[k], steps[k - 1]); }
*/
