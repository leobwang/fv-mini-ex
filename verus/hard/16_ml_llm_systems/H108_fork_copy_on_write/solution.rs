// H108 | Fork and copy-on-write blocks | 1-2 h | spec-level state machine, struct of Map/Set/Seq fields, Map::new over a domain, inductive invariant design, counterexample to induction, assert forall implies, Seq::contains witness and choose, lemma with a forall ensures, set nonempty and extensionality, trigger mention, induction over a behavior, milestones
// GOAL
//   vLLM lets sequences share KV-cache blocks (a block holds the attention keys and values of 16
//   tokens). Fork (parallel sampling, beam search) gives a child sequence its parent's blocks
//   without copying them, and a sequence that appends to a shared last block first copies it
//   (copy-on-write). This is that sharing logic as a state machine over N = 16 physical blocks,
//   the ids 0..15. A state st: KvState has tables[s], sequence s's block table (its physical
//   blocks in logical order); holders[b], the set of sequences whose table names block b (its
//   size is b's reference count in vLLM); and free, the set of free blocks.
//   init: no sequences; every block is free and has an empty holder set. A Step is one of:
//   Create(s), a new sequence s with an empty table. Grow(s, b): s appends the free block b to its
//   table and becomes b's only holder. Fork(src, dst): a new sequence dst gets a copy of src's
//   table and joins the holders of each of those blocks. Write(s, b_new): s appends a token to its
//   last block. If s is that block's only holder, it writes in place and nothing changes;
//   otherwise copy-on-write: the free block b_new replaces the last block in s's table, s leaves
//   the old block's holders and becomes b_new's only holder. Free(s): s is deleted, leaves every
//   holder set, and each of its blocks that nobody else holds becomes free. A behavior is a
//   sequence of states bh that starts at init, with steps[k] the step from bh[k] to bh[k + 1]
//   (is_behavior).
//   safety(st): every block a table names is < 16; a free block is in no table (no use after
//   free); holders[b] is exactly the set of sequences whose table names b (reference counts are
//   right); every block is free or held (no leak).
//   1. behavior_safe: every state of every behavior is safe. safety is not inductive: you write
//      the invariant inv (its body is the hole) and prove that each step keeps it (milestones).
//   2. cow_write_is_private: in a safe state, after Write(s, b_new) s is the only holder of its
//      last block and no other sequence's table names it, so the token s writes is seen by
//      nobody else.
//   Model: vLLM's block manager, fork and copy-on-write only (no swap, no prefix cache, no block
//   contents), one thread, spec level: there is no exec code.
//
// GUIDE
//   Entries R1–R6 and worked combinations W1–W3: one per construct, each an experiment (toggle
//   its step, see the error it fixes). M192's entries (contains witness, choose, assert forall)
//   are assumed.
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The invariant and the two proofs below each have a SKELETON: the order in which those entries
//   are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
// tables[s]: sequence s's physical blocks in logical order. holders[b]: the sequences whose
// table names block b. free: the free blocks.
pub struct KvState {
    pub tables: Map<nat, Seq<nat>>,
    pub holders: Map<nat, Set<nat>>,
    pub free: Set<nat>,
}

pub enum Step {
    Create(nat),
    Grow(nat, nat),
    Fork(nat, nat),
    Write(nat, nat),
    Free(nat),
}

spec fn init(st: KvState) -> bool {
    &&& st.tables == Map::<nat, Seq<nat>>::empty()
    &&& forall|b: nat| #[trigger] st.holders.dom().contains(b) <==> b < 16
    &&& forall|b: nat| b < 16 ==> #[trigger] st.holders[b] == Set::<nat>::empty()
    &&& forall|b: nat| #[trigger] st.free.contains(b) <==> b < 16
}

spec fn create(st: KvState, st2: KvState, s: nat) -> bool {
    &&& !st.tables.dom().contains(s)
    &&& st2 == KvState { tables: st.tables.insert(s, Seq::empty()), ..st }
}

spec fn grow(st: KvState, st2: KvState, s: nat, b: nat) -> bool {
    &&& st.tables.dom().contains(s)
    &&& st.free.contains(b)
    &&& st2 == KvState {
        tables: st.tables.insert(s, st.tables[s].push(b)),
        holders: st.holders.insert(b, set![s]),
        free: st.free.remove(b),
    }
}

spec fn fork(st: KvState, st2: KvState, src: nat, dst: nat) -> bool {
    &&& st.tables.dom().contains(src)
    &&& !st.tables.dom().contains(dst)
    &&& st2 == KvState {
        tables: st.tables.insert(dst, st.tables[src]),
        holders: Map::new(
            st.holders.dom(),
            |b: nat| if st.tables[src].contains(b) { st.holders[b].insert(dst) } else { st.holders[b] },
        ),
        free: st.free,
    }
}

spec fn write(st: KvState, st2: KvState, s: nat, b_new: nat) -> bool {
    &&& st.tables.dom().contains(s)
    &&& st.tables[s].len() > 0
    &&& if st.holders[st.tables[s].last()] == set![s] {
        st2 == st
    } else {
        let last = st.tables[s].last();
        &&& st.free.contains(b_new)
        &&& st2 == KvState {
            tables: st.tables.insert(s, st.tables[s].update(st.tables[s].len() - 1, b_new)),
            holders: st.holders.insert(last, st.holders[last].remove(s)).insert(b_new, set![s]),
            free: st.free.remove(b_new),
        }
    }
}

spec fn free_seq(st: KvState, st2: KvState, s: nat) -> bool {
    &&& st.tables.dom().contains(s)
    &&& st2 == KvState {
        tables: st.tables.remove(s),
        holders: Map::new(st.holders.dom(), |b: nat| st.holders[b].remove(s)),
        free: st.free.union(
            st.tables[s].to_set().filter(|b: nat| st.holders[b].remove(s) == Set::<nat>::empty()),
        ),
    }
}

spec fn next_step(st: KvState, st2: KvState, step: Step) -> bool {
    match step {
        Step::Create(s) => create(st, st2, s),
        Step::Grow(s, b) => grow(st, st2, s, b),
        Step::Fork(src, dst) => fork(st, st2, src, dst),
        Step::Write(s, b_new) => write(st, st2, s, b_new),
        Step::Free(s) => free_seq(st, st2, s),
    }
}

// steps[k] is the step from bh[k] to bh[k + 1]
spec fn is_behavior(bh: Seq<KvState>, steps: Seq<Step>) -> bool {
    &&& bh.len() >= 1
    &&& steps.len() == bh.len() - 1
    &&& init(bh[0])
    &&& forall|k: int| 0 <= k < steps.len() ==> next_step(bh[k], bh[k + 1], #[trigger] steps[k])
}

spec fn safety(st: KvState) -> bool {
    // every block a table names is one of the 16 physical blocks
    &&& forall|q: nat, i: int| st.tables.dom().contains(q) && 0 <= i < st.tables[q].len()
        ==> #[trigger] st.tables[q][i] < 16
    // no use after free: a free block is in no table
    &&& forall|b: nat, q: nat| st.free.contains(b) && st.tables.dom().contains(q)
        ==> !#[trigger] st.tables[q].contains(b)
    // reference counts are right: b's holders are exactly the sequences whose table names b
    &&& forall|b: nat, q: nat| b < 16
        ==> (#[trigger] st.holders[b].contains(q) <==> st.tables.dom().contains(q) && st.tables[q].contains(b))
    // no leak: every block is free or held
    &&& forall|b: nat| b < 16 ==> st.free.contains(b) || #[trigger] st.holders[b] != Set::<nat>::empty()
}
// END SPEC

/* SKELETON · inv
  inv is yours: safety(st) plus the facts that safety needs to survive every step. Write one
  conjunct per line, with a comment naming its role. Find them by counterexamples to induction
  (R1): start with inv = safety(st) alone, write the milestones, and read the ✔/✘ tree of each
  failing `ensures inv(st2)`. A ✘ line names the part of inv that some step breaks, from a state
  that your inv allows but no behavior reaches. Ask which step, and what fact about the old
  state rules that state out; add the fact as a conjunct, and repeat. The solution has three
  conjuncts besides safety (the formulas are yours):
    1. every block 0..15 has an entry in holders: Fork rebuilds holders with Map::new over
       holders.dom(), which says nothing about a key outside that domain;                   R4
    2. only the 16 real blocks are ever free: Grow and Write move a free block into a table;
    3. no table names a block twice: Write replaces the LAST entry of s's table and removes s
       from that block's holders. What if the block also sat at an earlier index?
  Each holds at init, so inv_at needs no proof for k == 0.
  Checkpoints, with every other body from the solution. inv = safety(st) alone: seven error
  messages in four milestones, the ones below together (Verus's summary line says "5 verified,
  4 errors": it counts failing functions, not messages). Without conjunct 1: "assertion failed" twice in fork_preserves (its
  assert forall and the assert inside it) and twice in free_preserves (on the no-leak assert
  forall, and on the assert inside the other one). Without conjunct 2: "postcondition not
  satisfied" on `ensures inv(st2)` in grow_preserves and in write_preserves, with
  ✘ `old(st2).tables.index(q).index(i) < 16`. Without conjunct 3: "precondition not satisfied"
  where write_preserves calls the update helper (step 1 of behavior_safe's SKELETON), with
  ✘ `t.no_duplicates()`: what an updated sequence contains cannot be said without it.
*/
spec fn inv(st: KvState) -> bool {
    &&& safety(st)
    // every block 0..15 has a holder set
    &&& forall|b: nat| b < 16 ==> #[trigger] st.holders.dom().contains(b)
    // only the 16 real blocks are ever free
    &&& forall|b: nat| #[trigger] st.free.contains(b) ==> b < 16
    // no table names a block twice
    &&& forall|q: nat| #[trigger] st.tables.dom().contains(q) ==> st.tables[q].no_duplicates()
}

// t.push(x) contains exactly t's entries and x.
proof fn push_contains(t: Seq<nat>, x: nat)
    ensures
        forall|y: nat| #[trigger] t.push(x).contains(y) <==> (t.contains(y) || y == x),
{
    assert forall|y: nat| #[trigger] t.push(x).contains(y) <==> (t.contains(y) || y == x) by {
        if t.contains(y) {
            // WHY: a known contains is an exists; choose names its index, the witness for push
            let i = choose|i: int| 0 <= i < t.len() && t[i] == y;
            assert(t.push(x)[i] == y);
        }
        assert(t.push(x)[t.len() as int] == x);
    }
}

// Replacing entry i of a duplicate-free t by x: the result contains x and t's other entries.
proof fn update_contains(t: Seq<nat>, i: int, x: nat)
    requires
        0 <= i < t.len(),
        t.no_duplicates(),
    ensures
        forall|y: nat| #[trigger] t.update(i, x).contains(y) <==> (y == x || (t.contains(y) && y != t[i])),
{
    assert forall|y: nat| #[trigger] t.update(i, x).contains(y) <==> (y == x || (t.contains(y) && y != t[i])) by {
        if t.contains(y) && y != t[i] {
            let j = choose|j: int| 0 <= j < t.len() && t[j] == y;
            assert(t.update(i, x)[j] == y);
        }
        assert(t.update(i, x)[i] == x);
    }
}

// MILESTONE (optional: change or delete)
proof fn grow_preserves(st: KvState, st2: KvState, s: nat, b: nat)
    requires
        inv(st),
        grow(st, st2, s, b),
    ensures
        inv(st2),
{
    push_contains(st.tables[s], b);
    // WHY: b was free, so (no use after free) s's old table does not name it: the push keeps
    // the table duplicate-free
    assert(!st.tables[s].contains(b));
    // WHY: b's new holder set {s} is nonempty; a set is known nonempty only through a member
    assert(st2.holders[b].contains(s));
}

// MILESTONE (optional: change or delete)
proof fn fork_preserves(st: KvState, st2: KvState, src: nat, dst: nat)
    requires
        inv(st),
        fork(st, st2, src, dst),
    ensures
        inv(st2),
{
    assert forall|b: nat| b < 16 implies st2.free.contains(b) || #[trigger] st2.holders[b] != Set::<nat>::empty() by {
        if st.tables[src].contains(b) {
            assert(st2.holders[b].contains(dst));
        }
    }
}

// MILESTONE (optional: change or delete)
proof fn write_preserves(st: KvState, st2: KvState, s: nat, b_new: nat)
    requires
        inv(st),
        write(st, st2, s, b_new),
    ensures
        inv(st2),
{
    let t = st.tables[s];
    let last = t.last();
    if st.holders[last] != set![s] {
        // WHY: s's new table is t with its last entry replaced; no_duplicates (inv) makes sure
        // the old last block does not survive at an earlier index
        update_contains(t, t.len() - 1, b_new);
        // WHY: b_new was free, so t does not name it: the new table stays duplicate-free
        assert(!t.contains(b_new));
        assert(st2.holders[b_new].contains(s));
    }
}

// MILESTONE (optional: change or delete)
proof fn free_preserves(st: KvState, st2: KvState, s: nat)
    requires
        inv(st),
        free_seq(st, st2, s),
    ensures
        inv(st2),
{
    let t = st.tables[s];
    assert forall|b: nat| b < 16 implies st2.free.contains(b) || #[trigger] st2.holders[b] != Set::<nat>::empty() by {
        if !st.holders[b].contains(s) {
            // WHY: s did not hold b, so removing s leaves b's holder set as it was
            assert(st.holders[b].remove(s) =~= st.holders[b]);
        }
    }
    assert forall|b: nat, q: nat| st2.free.contains(b) && st2.tables.dom().contains(q) implies !#[trigger] st2.tables[q].contains(b) by {
        if t.contains(b) && st.tables[q].contains(b) {
            // WHY: q's table names b, so q still holds b: b cannot have become free
            assert(st2.holders[b].contains(q));
        }
    }
}

// MILESTONE (optional: change or delete)
proof fn inv_at(bh: Seq<KvState>, steps: Seq<Step>, k: int)
    requires
        is_behavior(bh, steps),
        0 <= k < bh.len(),
    ensures
        inv(bh[k]),
    decreases k,
{
    if k > 0 {
        inv_at(bh, steps, k - 1);
        match steps[k - 1] {
            Step::Create(s) => {},
            Step::Grow(s, b) => grow_preserves(bh[k - 1], bh[k], s, b),
            Step::Fork(src, dst) => fork_preserves(bh[k - 1], bh[k], src, dst),
            Step::Write(s, b_new) => write_preserves(bh[k - 1], bh[k], s, b_new),
            Step::Free(s) => free_preserves(bh[k - 1], bh[k], s),
        }
    }
}

/* SKELETON · behavior_safe
  1. Two helper lemmas (yours to write, anywhere outside the spec), each with a forall ensures
     over every value y, so that one call gives the fact at every y a later goal mentions (W1):
       what t.push(x) contains: t's entries and x;
       what t.update(i, x) contains for 0 <= i < t.len(): x, and t's entries other than t[i].
       This one needs t.no_duplicates() in its requires (inv's conjunct 3): otherwise t[i]
       could survive at another index.
     Each is M192's witness (`assert(s[k] == y);`) and choose, inside an assert forall.       W1
  2. One milestone per step that needs help. In each, the goal inv(st2) is a conjunction of
     foralls about st2's fields, which the step's `st2 == KvState { … }` spells out. The verifier
     proves most of it alone: read the ✘ lines of the failing ensures and supply only what is
     missing.
       grow_preserves: call the push helper on s's old table. Two facts are still missing: the
         old table does not name b (b was free: no use after free), and b's new holder set {s}
         is not empty (name its member).                                                 W1, R2
       fork_preserves: only the no-leak conjunct. An assert forall over b < 16 whose by block
         names a member of the new holder set of each block of src's table.                 W2
       write_preserves: the in-place case needs nothing. Copy-on-write: call the update helper
         on s's old table t at its last index; then the same two facts as in grow, for b_new.
         (That the old last block keeps a holder, s having left it, the verifier finds alone.)
                                                                                         W1, R2
       free_preserves: two assert foralls. No leak: a block s did not hold keeps its holder set,
         since removing an absent member changes nothing (R3). No use after free: a block that
         became free is in no remaining table, since if q's table named it, q would still be
         among its holders; mention that holder-set membership.                    R3, R6, M192
  3. inv_at(bh, steps, k): induction on k (R5). For k > 0: call inv_at at k - 1, then match on
     steps[k - 1] and call that step's milestone (Create needs none).                        R5
  4. behavior_safe: an assert forall over k whose by block calls inv_at.                     W3
  Checkpoints, each a step deleted from the solution. behavior_safe's empty body: "postcondition
  not satisfied", with ✘ under the parts of safety. inv_at without the call at k - 1:
  "precondition not satisfied" at the Grow and Fork milestone calls (Verus stops after those two:
  "not all errors may have been reported"), with ✘ `inv(tmp%)`. inv_at without the
  match: "postcondition not satisfied". grow_preserves without the push helper call:
  "postcondition not satisfied", ✘ `!(old(st2).tables.index(q).contains(b))`. Without "the old
  table does not name b": the same error, ✘ `old(st2).tables.index(q).no_duplicates()`. Without
  the member of {s}: the same error, ✘ `!(old(st2).holders.index(b) == empty())`. The same
  three for write_preserves without its update helper call, its "t does not name b_new", or
  its member of {s}. fork_preserves's empty body: "postcondition not satisfied",
  ✘ `!(old(st2).holders.index(b) == empty())`; its assert forall without the member inside:
  "assertion failed" on the assert forall. free_preserves without the =~= line: "assertion
  failed" on the no-leak assert forall. Without the holder-set assert: "assertion failed" on
  the other assert forall; without that whole assert forall: "postcondition not satisfied",
  ✘ `!(old(st2).tables.index(q).contains(b))`. A helper's assert forall without one of its
  witness asserts: "assertion failed" on that assert forall.
*/
// BEGIN SPEC
proof fn behavior_safe(bh: Seq<KvState>, steps: Seq<Step>)
    requires
        is_behavior(bh, steps),
    ensures
        forall|k: int| 0 <= k < bh.len() ==> safety(#[trigger] bh[k]),
// END SPEC
{
    assert forall|k: int| 0 <= k < bh.len() implies safety(#[trigger] bh[k]) by {
        inv_at(bh, steps, k);
    }
}

/* SKELETON · cow_write_is_private
  Only safety(st) is known here, not inv: this is a fact about one step from any safe state.
  The first ensures needs no help. For the second, an assert forall over q != s with
  st2.tables.dom().contains(q); in its by block, split as write does (holders[last] == {s} or
  not, with last the old table's last entry):
    in place: q is not in {s}, so (reference counts) q's table does not name last. The
      reference-count conjunct's trigger is the holder-set membership `holders[b].contains(q)`,
      and the goal mentions only q's table: mention the membership at (last, q).             R6
    copy-on-write: s's last block is now b_new, which was free; the no-use-after-free
      conjunct fires on the goal's own term, so nothing is needed.
  Checkpoints. The empty body: "postcondition not satisfied" on the second ensures, with
  ✘ `!(old(st2).tables.index(q).contains(old(st2).tables.index(old(s)).last()))`. The assert
  forall with an empty by block: "assertion failed" on it. The membership assert without the
  in-place test around it: "assertion failed" on that assert (in the copy-on-write case q may
  well hold last).
*/
// BEGIN SPEC
proof fn cow_write_is_private(st: KvState, st2: KvState, s: nat, b_new: nat)
    requires
        safety(st),
        write(st, st2, s, b_new),
    ensures
        st2.holders[st2.tables[s].last()] == set![s],
        forall|q: nat| q != s && st2.tables.dom().contains(q)
            ==> !(#[trigger] st2.tables[q]).contains(st2.tables[s].last()),
// END SPEC
{
    let last = st.tables[s].last();
    assert forall|q: nat| q != s && st2.tables.dom().contains(q) implies !(#[trigger] st2.tables[q]).contains(st2.tables[s].last()) by {
        if st.holders[last] == set![s] {
            // WHY: mentions the reference-count conjunct's trigger at (last, q); q is not in {s}
            assert(!st.holders[last].contains(q));
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Write inv = safety(st) first and let the milestones tell you what is missing (R1). The
    sequence facts go in two helper lemmas with forall ensures (W1). The milestones are then a
    few asserts each: a member that makes a set nonempty (R2), an =~= for a set that lost an
    absent member (R3), a mention that fires a forall (R6). inv_at is an induction over the
    behavior (R5), and behavior_safe calls it for every k (W3).
H2. The three extra conjuncts: holders.dom() contains every b < 16 (R4); every free block is
    < 16; every table is no_duplicates(). grow_preserves: the push helper on st.tables[s], then
    assert(!st.tables[s].contains(b)); assert(st2.holders[b].contains(s)); write_preserves in
    the copy-on-write case: the same with the update helper at index t.len() - 1 and b_new.
    fork_preserves: assert forall over b < 16 of the no-leak conjunct; inside, if b is in src's
    table, assert that dst is in st2.holders[b].
H3. inv: &&& safety(st)
         &&& forall|b: nat| b < 16 ==> #[trigger] st.holders.dom().contains(b)
         &&& forall|b: nat| #[trigger] st.free.contains(b) ==> b < 16
         &&& forall|q: nat| #[trigger] st.tables.dom().contains(q) ==> st.tables[q].no_duplicates()
    push helper: ensures forall|y: nat| #[trigger] t.push(x).contains(y) <==> (t.contains(y) || y == x)
    update helper: requires 0 <= i < t.len(), t.no_duplicates(),
      ensures forall|y: nat| #[trigger] t.update(i, x).contains(y) <==> (y == x || (t.contains(y) && y != t[i]))
    free_preserves: in the no-leak assert forall,
        if !st.holders[b].contains(s) { assert(st.holders[b].remove(s) =~= st.holders[b]); }
      in the no-use-after-free one (over b, q),
        if st.tables[s].contains(b) && st.tables[q].contains(b) { assert(st2.holders[b].contains(q)); }
    inv_at: if k > 0 { inv_at(bh, steps, k - 1); match steps[k - 1] { Step::Create(s) => {},
      Step::Grow(s, b) => grow_preserves(bh[k - 1], bh[k], s, b), … } }
    cow_write_is_private, with last = st.tables[s].last(), in the assert forall:
      if st.holders[last] == set![s] { assert(!st.holders[last].contains(q)); }
*/
