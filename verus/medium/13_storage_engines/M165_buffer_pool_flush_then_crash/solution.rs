// M165 | Flush dirty frames, then a crash loses nothing | 15-20 min | buffer pool, dirty write-back, recursive overlay spec, crash model, struct update with Vec::set, ghost snapshot, induction lemma
// GOAL
//   A buffer pool keeps copies of disk pages in memory. disk holds 8 pages of one u64 each (page
//   pid is disk[pid]); frames holds 4 frames. A frame with valid set holds page pid's contents in
//   data; dirty means data was changed in memory and not yet written back to disk.
//   wf(frames, disk): 4 frames, 8 pages, every valid pid < 8, no two valid frames hold the same
//   pid, and a valid frame that is not dirty has data == disk[pid].
//   logical(frames, disk) is the database a reader sees: disk with each valid frame's data laid
//   over page pid. same_page(a, b): a and b agree on valid, pid and data (dirty may differ).
//   A crash loses memory: crash(frames, disk) keeps disk and drops the frames, and recover(d)
//   restarts with no frames, so it is logical(empty, d), which is d.
//   Write flush_all: write the dirty frames back and mark them clean, with every frame keeping
//   its page. old(x) / final(x) are x at the start / at the return. The last ensures is the crash
//   statement: a crash right after flush_all loses nothing.
//
// GUIDE
//   Entries R1–R5 and the worked combinations W1–W2: one per construct, each an experiment
//   (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
#[derive(Clone, Copy)]
struct Frame {
    valid: bool,
    pid: u32,
    data: u64,
    dirty: bool,
}

spec fn wf(frames: Seq<Frame>, disk: Seq<u64>) -> bool {
    &&& frames.len() == 4
    &&& disk.len() == 8
    &&& forall|i: int| 0 <= i < 4 && (#[trigger] frames[i]).valid ==> frames[i].pid < 8
    &&& forall|i: int, j: int|
            0 <= i < 4 && 0 <= j < 4 && i != j && (#[trigger] frames[i]).valid && (#[trigger] frames[j]).valid
                ==> frames[i].pid != frames[j].pid
    &&& forall|i: int|
            0 <= i < 4 && (#[trigger] frames[i]).valid && !frames[i].dirty ==> frames[i].data == disk[frames[i].pid as int]
}

spec fn same_page(a: Frame, b: Frame) -> bool {
    a.valid == b.valid && a.pid == b.pid && a.data == b.data
}

spec fn logical(frames: Seq<Frame>, disk: Seq<u64>) -> Seq<u64>
    decreases frames.len(),
{
    if frames.len() == 0 {
        disk
    } else {
        let d = logical(frames.drop_last(), disk);
        let f = frames.last();
        if f.valid { d.update(f.pid as int, f.data) } else { d }
    }
}

spec fn crash(frames: Seq<Frame>, disk: Seq<u64>) -> Seq<u64> {
    disk
}

spec fn recover(disk: Seq<u64>) -> Seq<u64> {
    logical(Seq::empty(), disk)
}
// END SPEC

/* SKELETON · flush_all
  1. Name the start: `let ghost f0 = frames@; let ghost d0 = disk@;`. A ghost value exists only
     for the proof; the compiled code never reads it.                                            R4
  2. One loop, for i in 0..4. Inside it the verifier knows only the invariants, even about f0:
       f0.len() == 4                                 restated: unfolding f0's prefixes needs it  R4
       wf(frames@, disk@)                            the pool stays well-formed after a write    R2
       forall|k: int| 0 <= k < 4 ==> same_page(frames[k], f0[k])    every frame keeps its page   R4
       forall|k: int| 0 <= k < i && frames[k].valid ==> …          the frames before i are clean   R4
       disk@ == logical(f0.subrange(0, i as int), d0)       disk = d0, first i frames laid over W1
  3. Body: read f = frames[i]. If f is valid and dirty, write f.data to disk at f.pid and store f
     back with dirty false (R1). A valid clean frame needs no write: wf already gives
     disk[f.pid] == f.data. Then unfold logical one frame on f0's prefix (R3).
  4. After the loop, f0.subrange(0, 4) is f0 (R3), so disk@ == logical(f0, d0): the crash clause.
  5. logical(final frames, final disk) == final disk needs induction. Write a proof fn (R5): if
     every valid frame of fs has pid < d.len() and data == d[pid], then logical(fs, d) == d,
     recursive on fs.drop_last(). Call it on frames@, disk@ inside proof { } (W2).
  Checkpoints. Without the R3 assert in the body: "invariant not satisfied at end of loop body"
  on the disk invariant. Without f0.len() == 4: the same error, plus "assertion failed" at the R3
  assert and "note: recommendation not met" at f0.subrange(0, i + 1), at f0.subrange(0, i as int)
  and at f0[k] (f0's length is unknown in the loop). Without wf in the invariant: "precondition
  not satisfied" at frames[i], at disk.set and at the lemma call, and "postcondition not
  satisfied" at wf(final(frames)@, final(disk)@), plus "note: recommendation not met" at
  frames[k] in the two frame invariants and at final(frames)[k] in the same_page and !dirty
  ensures (frames' length now comes from nowhere). Without the "frames before i are clean"
  invariant: "postcondition not satisfied" at the !dirty clause and "precondition not satisfied"
  at the lemma call. Without the same_page invariant: "postcondition not satisfied" at the
  same_page clause and "invariant not satisfied at end of loop body" on the disk invariant.
  Without the step-4 assert: "postcondition not satisfied" at the logical clause and at the crash
  clause. Without the lemma call: the logical clause only.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
fn flush_all(frames: &mut Vec<Frame>, disk: &mut Vec<u64>)
    requires
        wf(old(frames)@, old(disk)@),
    ensures
        wf(final(frames)@, final(disk)@),
        forall|k: int| 0 <= k < 4 ==> same_page(final(frames)[k], old(frames)[k]),
        forall|k: int| 0 <= k < 4 && final(frames)[k].valid ==> !final(frames)[k].dirty,
        logical(final(frames)@, final(disk)@) == logical(old(frames)@, old(disk)@),
        recover(crash(final(frames)@, final(disk)@)) == logical(old(frames)@, old(disk)@),
// END SPEC
{
    let ghost f0 = frames@;
    let ghost d0 = disk@;
    for i in 0..4
        invariant
            // WHY: a ghost value's facts are forgotten in the loop too; subrange(0, i + 1) needs it.
            f0.len() == 4,
            wf(frames@, disk@),
            forall|k: int| 0 <= k < 4 ==> same_page(frames[k], f0[k]),
            forall|k: int| 0 <= k < i && frames[k].valid ==> !frames[k].dirty,
            disk@ == logical(f0.subrange(0, i as int), d0),
    {
        let f = frames[i];
        if f.valid && f.dirty {
            disk.set(f.pid as usize, f.data);
            frames.set(i, Frame { dirty: false, ..f });
        }
        assert(f0.subrange(0, i + 1).drop_last() =~= f0.subrange(0, i as int));
    }
    assert(f0.subrange(0, 4) =~= f0);
    proof { lemma_matching(frames@, disk@); }
}

// WHY: logical is recursive, so "laying matching frames over d changes nothing" is an induction.
proof fn lemma_matching(fs: Seq<Frame>, d: Seq<u64>)
    requires
        forall|k: int| 0 <= k < fs.len() && fs[k].valid ==> fs[k].pid < d.len() && d[fs[k].pid as int] == fs[k].data,
    ensures
        logical(fs, d) == d,
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_matching(fs.drop_last(), d);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Snapshot frames and disk in ghost values (R4). One loop writes back each valid dirty frame and
    stores it with dirty false (R1), keeping wf (R2) and "disk = d0 with the first i frames laid
    over it" (W1). The last step is an induction lemma (R5) called in proof { } (W2).
H2. Invariants: f0's length, wf(frames@, disk@), every frame's page unchanged (same_page), the frames
    before i clean, disk@ == logical(f0.subrange(0, i as int), d0). End the body with the R3 unfold
    on f0; after the loop, assert f0.subrange(0, 4) =~= f0. The lemma: a pool whose valid frames all
    match d shows exactly d.
H3. invariant f0.len() == 4, wf(frames@, disk@),
        forall|k: int| 0 <= k < 4 ==> same_page(frames[k], f0[k]),
        forall|k: int| 0 <= k < i && frames[k].valid ==> !frames[k].dirty,
        disk@ == logical(f0.subrange(0, i as int), d0),
    body: if f.valid && f.dirty { disk.set(f.pid as usize, f.data); frames.set(i, Frame { dirty: false, ..f }); }
          assert(f0.subrange(0, i + 1).drop_last() =~= f0.subrange(0, i as int));
    proof fn lemma_matching(fs: Seq<Frame>, d: Seq<u64>)
        requires forall|k: int| 0 <= k < fs.len() && fs[k].valid ==> fs[k].pid < d.len() && d[fs[k].pid as int] == fs[k].data,
        ensures logical(fs, d) == d,
        decreases fs.len(),
    { if fs.len() > 0 { lemma_matching(fs.drop_last(), d); } }
*/
