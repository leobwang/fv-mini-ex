// H092 | Shadow-paging commit survives torn writes | 30-60 min | spec-level state machine with a Step enum, Map of pending writes, torn-write crash step, atomic one-sector commit record, learner-found inductive invariant, forall over Map keys, Option matches in spec, opaque invariant with reveal, induction over a run, milestones
// GOAL
//   Shadow paging commits a change without overwriting live data: the new version of a page
//   goes to a free block, a new table naming the new blocks goes to another free block, and one
//   write of the commit record (the root) switches readers from the old table to the new one.
//   Modeled subset, a frozen spec-level state machine Disk (no exec code): 6 blocks of 4
//   sectors each (a sector holds one u64), blocks[b][i] is sector i of block b, and there are 2
//   logical pages. root is the durable commit record: the number of the table block, whose
//   sectors 0 and 1 hold the numbers of the blocks of logical pages 0 and 1. view_at(blocks, r)
//   is the pair of page blocks that table r names; good(blocks, r) says r and both numbers are
//   blocks (< 6); live(blocks, r, b) says block b is table r or one of its two pages.
//   The disk has a volatile write cache. blocks is durable (it survives a crash). pending is
//   the cache: block writes not yet on disk (block number -> its 4 new sectors). pending_root
//   is a root write not yet on disk. committed and intended are ghost fields (bookkeeping for
//   the proof; no step reads them to decide anything): the pages that root and pending_root
//   name. A Step is one of:
//     Write(b, data): put a write of block b in the cache (replacing a cached write of b, if
//       any). Allowed only to a block that is not live under root, nor under pending_root if
//       there is one (shadow paging never overwrites a live block).
//     Barrier: a cache flush. Every pending write lands, and a pending root becomes root.
//     Commit(r): only with no pending block writes (the new table and pages are already on
//       disk), no pending root write (the previous commit has landed, so the cache holds at
//       most one root write), and good(blocks, r): cache the root write r and set
//       intended := view_at(blocks, r).
//     Crash(masks, keep): power fails, and crash(s, masks, keep) is what is left. A block
//       write is 4 sector writes, and a crash may land any subset of them: block b becomes
//       torn(old, new, masks[b]), sector i new where masks[b][i] holds (a torn write). The
//       root is one sector, and a one-sector write is atomic: the pending root lands whole
//       when keep holds and is lost otherwise. The cache is empty afterwards.
//   Simplification: a real cache may land a write early; here cached writes land only at a
//   Barrier or a Crash. Only a block no root reads can tell: a rewrite of a cached block tears
//   against the durable block, not against the earlier cached write.
//   init(s): 6 blocks of 4 sectors, a good root, nothing cached, committed == view_at(blocks,
//   root). recover(s) is what a restart reads: root, then its table, then the two pages.
//   safety(s): recover(s) == s.committed. Crash is a step of next, so a crash at any point of
//   a run is covered.
//   Prove recovers_committed: every state of a run (init, then next steps; steps[k] leads from
//   bh[k] to bh[k + 1]) is safe. safety is not inductive: you write the inductive invariant inv
//   (its body is the hole). inv is opaque: its body is known only where reveal(inv) says so.
//   The MILESTONEs are its obligations and the induction. crash_inv (the Crash step alone) is
//   an optional diagnostic: the final proof does not call it, since step_inv covers Crash too.
//
// GUIDE
//   Entries R1–R6 and worked combinations W1–W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   inv and recovers_committed below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub struct Disk {
    pub blocks: Seq<Seq<u64>>,
    pub pending: Map<nat, Seq<u64>>,
    pub root: nat,
    pub pending_root: Option<nat>,
    pub committed: Seq<Seq<u64>>,
    pub intended: Seq<Seq<u64>>,
}

pub enum Step {
    Write(nat, Seq<u64>),
    Barrier,
    Commit(nat),
    Crash(Seq<Seq<bool>>, bool),
}

spec fn torn(old: Seq<u64>, new: Seq<u64>, mask: Seq<bool>) -> Seq<u64> {
    Seq::new(4, |i: int| if mask[i] { new[i] } else { old[i] })
}

spec fn view_at(blocks: Seq<Seq<u64>>, r: nat) -> Seq<Seq<u64>> {
    seq![blocks[blocks[r as int][0] as int], blocks[blocks[r as int][1] as int]]
}

spec fn good(blocks: Seq<Seq<u64>>, r: nat) -> bool {
    r < 6 && blocks[r as int][0] < 6 && blocks[r as int][1] < 6
}

spec fn live(blocks: Seq<Seq<u64>>, r: nat, b: nat) -> bool {
    b == r || b == blocks[r as int][0] || b == blocks[r as int][1]
}

spec fn init(s: Disk) -> bool {
    &&& s.blocks.len() == 6
    &&& forall|b: int| 0 <= b < 6 ==> (#[trigger] s.blocks[b]).len() == 4
    &&& good(s.blocks, s.root)
    &&& s.pending == Map::<nat, Seq<u64>>::empty()
    &&& s.pending_root is None
    &&& s.committed == view_at(s.blocks, s.root)
}

spec fn crash(s: Disk, masks: Seq<Seq<bool>>, keep: bool) -> Disk {
    let lands = keep && s.pending_root is Some;
    Disk {
        blocks: Seq::new(
            s.blocks.len(),
            |b: int|
                if s.pending.contains_key(b as nat) {
                    torn(s.blocks[b], s.pending[b as nat], masks[b])
                } else {
                    s.blocks[b]
                },
        ),
        pending: Map::empty(),
        root: if lands { s.pending_root->0 } else { s.root },
        pending_root: None,
        committed: if lands { s.intended } else { s.committed },
        ..s
    }
}

spec fn recover(s: Disk) -> Seq<Seq<u64>> {
    view_at(s.blocks, s.root)
}

spec fn next(s: Disk, t: Disk, st: Step) -> bool {
    match st {
        Step::Write(b, data) => {
            &&& b < 6
            &&& data.len() == 4
            &&& !live(s.blocks, s.root, b)
            &&& (s.pending_root matches Some(r) ==> !live(s.blocks, r, b))
            &&& t == Disk { pending: s.pending.insert(b, data), ..s }
        },
        Step::Barrier => t == Disk {
            blocks: Seq::new(
                s.blocks.len(),
                |b: int| if s.pending.contains_key(b as nat) { s.pending[b as nat] } else { s.blocks[b] },
            ),
            pending: Map::empty(),
            root: if s.pending_root is Some { s.pending_root->0 } else { s.root },
            pending_root: None,
            committed: if s.pending_root is Some { s.intended } else { s.committed },
            ..s
        },
        Step::Commit(r) => {
            &&& s.pending == Map::<nat, Seq<u64>>::empty()
            &&& s.pending_root is None
            &&& good(s.blocks, r)
            &&& t == Disk { pending_root: Some(r), intended: view_at(s.blocks, r), ..s }
        },
        Step::Crash(masks, keep) => t == crash(s, masks, keep),
    }
}

spec fn safety(s: Disk) -> bool {
    recover(s) == s.committed
}

spec fn run(bh: Seq<Disk>, steps: Seq<Step>) -> bool {
    &&& bh.len() == steps.len() + 1
    &&& init(bh[0])
    &&& forall|k: int| 0 <= k < steps.len() ==> next(bh[k], bh[k + 1], #[trigger] steps[k])
}
// END SPEC

/* SKELETON · inv
  The inductive invariant: the creative part of this problem. inv is opaque (R5): only the
  four obligations below see its body, after `reveal(inv);`. safety alone is not inductive
  (R1): start with inv = safety(s), give crash_inv and step_inv the body `reveal(inv);`, and
  read the tree under their `ensures inv(...)`. Each failure is a state your inv allows and no
  run reaches; the fact that rules it out is the next conjunct. crash_inv shows the Crash step
  alone (optional: the final proof does not need it); step_inv shows all four steps at once.
  The roles, one or two `&&&` conjuncts each; the formulas are yours:
    1. shape: how many blocks there are, so that an entry of the next state's blocks can
       be read at all. Sector counts are never needed: good and view_at read sectors 0 and 1
       whatever a block's length. If you add "every block has 4 sectors" anyway, group 3
       must also give every cached write 4 sectors (Barrier copies pending[b] into blocks);
       without that, step_inv fails with ✘ on `old(t).blocks.index(b).len() == 4`.  R4, R2
    2. the durable commit: the root a restart reads now, and what it finds there.        R1
    3. the cache vs. the current root.                                              R2, R4
    4. the cache vs. the pending root, while there is one.                          R2, R3
    5. the pending commit: what Barrier, or a Crash with keep, switches to.         R3, R4
  Checkpoints (measured on the solution, each conjunct dropped alone; every error is
  "postcondition not satisfied", and nothing else fails). With inv = safety(s) alone: on
  crash_inv's and step_inv's `ensures inv(...)`, with `recover(…) == ….committed` and "datatype
  is opaque here" under it (a Seq equality the tree cannot split). Without the shape: on
  crash_inv's and step_inv's, ✘ on good's `….index(0) < 6` and `….index(1) < 6` and ✘ on
  safety. Without group 2's safety conjunct: on inv_safe's `ensures safety(s)` only. Without
  group 2's other conjunct: on crash_inv's and step_inv's, ✘ on safety only. Without group 3,
  or without group 4: on crash_inv's and step_inv's, the same ✘ lines as without the shape (a
  dropped conjunct leaves the goal too, so its ✘ lands on the conjuncts it supported).
  Without group 5: the same, and ✘ also on `….root < 6`. inv = true with every other body
  from the solution: inv_safe alone.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// opaque: the body is known only after reveal(inv) (R5)
#[verifier::opaque]
spec fn inv(s: Disk) -> bool {
    // WHY: Barrier's and crash's Seq::new keep the length, but only inv carries init's 6 on.
    &&& s.blocks.len() == 6
    &&& good(s.blocks, s.root)
    &&& safety(s)
    &&& forall|b: nat| #[trigger] s.pending.contains_key(b) ==> !live(s.blocks, s.root, b)
    // WHY: Barrier, or a Crash with keep, switches to pending_root, so its blocks must not be
    // cached writes either; Write's guard checks this, but only inv remembers it.
    &&& s.pending_root matches Some(r) ==> forall|b: nat|
            #[trigger] s.pending.contains_key(b) ==> !live(s.blocks, r, b)
    &&& s.pending_root matches Some(r) ==> good(s.blocks, r) && view_at(s.blocks, r) == s.intended
}

// MILESTONE (optional: change or delete)
// Obligation 1: every initial state satisfies inv.
proof fn init_inv(s: Disk)
    requires
        init(s),
    ensures
        inv(s),
{
    reveal(inv);
}

// MILESTONE (optional: change or delete)
// Obligation 2a: a crash keeps inv, whatever the masks and keep (the Crash step alone).
// A diagnostic: step_inv covers Crash too, so the final proof never calls it.
proof fn crash_inv(s: Disk, masks: Seq<Seq<bool>>, keep: bool)
    requires
        inv(s),
    ensures
        inv(crash(s, masks, keep)),
{
    reveal(inv);
}

// MILESTONE (optional: change or delete)
// Obligation 2: every step keeps inv.
proof fn step_inv(s: Disk, t: Disk, st: Step)
    requires
        inv(s),
        next(s, t, st),
    ensures
        inv(t),
{
    reveal(inv);
}

// MILESTONE (optional: change or delete)
// Obligation 3: inv implies safety.
proof fn inv_safe(s: Disk)
    requires
        inv(s),
    ensures
        safety(s),
{
    reveal(inv);
}

// MILESTONE (optional: change or delete)
// The induction: inv holds at every position of a run.
proof fn inv_at(bh: Seq<Disk>, steps: Seq<Step>, k: int)
    requires
        run(bh, steps),
        0 <= k < bh.len(),
    ensures
        inv(bh[k]),
    decreases k,
{
    if k == 0 {
        init_inv(bh[0]);
    } else {
        inv_at(bh, steps, k - 1);
        step_inv(bh[k - 1], bh[k], steps[k - 1]);
    }
}

/* SKELETON · recovers_committed
  The milestones above, from the bottom up; the theorem itself is then one assert forall.
  inv is opaque, so outside the four obligations a fact about it comes only from a call.
  1. init_inv, crash_inv, step_inv, inv_safe: each starts with `reveal(inv);` (R5). When one
     fails, look at inv before writing proof lines: W1's step lemma needs none once its
     invariant is right, because the verifier splits the step's match by itself.  R5, R1, W1
  2. inv_at(bh, steps, k): induction on k (R6): the start at k == 0; otherwise the induction
     hypothesis, then the step lemma for the step that leads into bh[k].                 R6
  3. The theorem: one `assert forall|k: int| 0 <= k < bh.len() implies safety(bh[k]) by
     { … }` whose block gives inv at bh[k], then safety from it.                         W2
  Checkpoints (measured on the solution, each step deleted alone). init_inv, crash_inv or
  step_inv without its reveal: "postcondition not satisfied" on its `ensures`, with
  `function is opaque` under it. inv_safe without its reveal: "postcondition not satisfied"
  on `safety(s)`. In inv_at, without the init_inv call, or without the step_inv call:
  "postcondition not satisfied" on `inv(bh[k])`, `function is opaque`; without the call at
  k - 1: "precondition not satisfied" at the step_inv call, ✘ `inv(tmp%)` (tmp% is the
  argument bh[k - 1]). In the assert forall's block, without the inv_at call: "precondition
  not satisfied" at the inv_safe call; without the inv_safe call: "assertion failed" on the
  assert forall. The theorem's empty body: "postcondition not satisfied".
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
proof fn recovers_committed(bh: Seq<Disk>, steps: Seq<Step>)
    requires
        run(bh, steps),
    ensures
        forall|k: int| 0 <= k < bh.len() ==> #[trigger] safety(bh[k]),
// END SPEC
{
    assert forall|k: int| 0 <= k < bh.len() implies #[trigger] safety(bh[k]) by {
        inv_at(bh, steps, k);
        inv_safe(bh[k]);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start from inv = safety(s) and let crash_inv and step_inv tell you what is missing (R1, W1):
    each obligation starts with `reveal(inv);` (R5). Ask what Barrier and a Crash may change: only
    the cached blocks (R4). So inv must say which blocks the cache may hold (R2), and what a
    pending root points to (R3). The theorem is an induction over the run (R6) inside an assert
    forall (W2), as W2 does for the editor.
H2. Five roles, six conjuncts: blocks.len() == 6; good(blocks, root) and safety(s); every key b of
    pending is not live under root; with pending_root == Some(r), every key b of pending is not
    live under r; with pending_root == Some(r), good(blocks, r) and view_at(blocks, r) ==
    intended (one conjunct). Then init_inv, crash_inv, step_inv and inv_safe need only
    `reveal(inv);`, inv_at is R6's induction with init_inv at 0, and the theorem is W2's assert
    forall.
H3. inv(s):  &&& s.blocks.len() == 6
             &&& good(s.blocks, s.root)
             &&& safety(s)
             &&& forall|b: nat| #[trigger] s.pending.contains_key(b) ==> !live(s.blocks, s.root, b)
             &&& s.pending_root matches Some(r) ==> forall|b: nat|
                     #[trigger] s.pending.contains_key(b) ==> !live(s.blocks, r, b)
             &&& s.pending_root matches Some(r) ==> good(s.blocks, r) && view_at(s.blocks, r) == s.intended
    init_inv, crash_inv, step_inv, inv_safe: { reveal(inv); }
    inv_at: if k == 0 { init_inv(bh[0]); } else { inv_at(bh, steps, k - 1);
        step_inv(bh[k - 1], bh[k], steps[k - 1]); }
    recovers_committed: assert forall|k: int| 0 <= k < bh.len() implies #[trigger] safety(bh[k])
        by { inv_at(bh, steps, k); inv_safe(bh[k]); }
*/
