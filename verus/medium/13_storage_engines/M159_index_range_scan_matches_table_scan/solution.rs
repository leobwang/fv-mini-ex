// M159 | Index range scan returns the table-scan rows | 15-20 min | heap file and secondary index, recursive filter spec, induction lemma on drop_last, while loop with an early exit, assert forall with a witness
// GOAL
//   A heap file heap: Vec<Option<(u64, u64)>> stores a table's rows by record id (rid = position):
//   heap[rid] = Some((key, payload)) is a live row, None a free slot. A secondary index on key,
//   idx: Vec<(u64, u32)>, lists (key, rid) pairs. sorted(idx): the pairs strictly increase in
//   (key, rid) order, so keys may repeat. consistent(heap, idx): idx holds (k, r) exactly when
//   row r is live with key k. scan(s, lo, hi) walks s in order and keeps the rid of each pair
//   whose key lies in [lo, hi). Seq notation: s.last() is the last entry, s.drop_last() is s
//   without it, s.push(x) appends x, s.subrange(a, b) is s[a .. b), s.contains(x) says x is in s.
//   1. lemma_scan_cut: cutting off a tail of s whose keys are all >= hi leaves scan unchanged.
//   2. range_scan: walk idx in key order and stop at the first key >= hi (an index range scan).
//      A real engine would first seek to the first key >= lo with a B+-tree descent like M161's;
//      here the walk starts at position 0 and skips the keys < lo. Return the rids of the keys in
//      [lo, hi): exactly scan(idx, lo, hi), in index order. Then prove that these are exactly the
//      live rows with lo <= key < hi, the rows a full table scan of heap would find. The spec pins
//      the result, not the access path: a pass over all of idx also verifies, but it reads the
//      whole index. Stopping early is the index scan, and lemma_scan_cut is what it costs.
//   lemma_scan_contains (a rid is in scan(s, lo, hi) exactly when some (k, rid) in s has k in
//   [lo, hi)) is given, already proved.
//
// GUIDE
//   Entries R1–R7 and worked combinations W1–W3, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below with a hole has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn sorted(idx: Seq<(u64, u32)>) -> bool {
    forall|a: int, b: int| #![trigger idx[a], idx[b]]
        0 <= a < b < idx.len() ==> idx[a].0 < idx[b].0 || (idx[a].0 == idx[b].0 && idx[a].1 < idx[b].1)
}

spec fn consistent(heap: Seq<Option<(u64, u64)>>, idx: Seq<(u64, u32)>) -> bool {
    forall|k: u64, r: u32| #[trigger] idx.contains((k, r)) <==>
        (r < heap.len() && heap[r as int] is Some && (heap[r as int]->0).0 == k)
}

spec fn scan(s: Seq<(u64, u32)>, lo: u64, hi: u64) -> Seq<u32>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else if lo <= s.last().0 < hi {
        scan(s.drop_last(), lo, hi).push(s.last().1)
    } else {
        scan(s.drop_last(), lo, hi)
    }
}

// Given, already proved: a rid is in scan(s, lo, hi) exactly when some (k, rid) in s has a key k
// in [lo, hi).
proof fn lemma_scan_contains(s: Seq<(u64, u32)>, lo: u64, hi: u64, rid: u32)
    ensures
        scan(s, lo, hi).contains(rid) <==> exists|k: u64| lo <= k < hi && s.contains((k, rid)),
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        let st = scan(t, lo, hi);
        lemma_scan_contains(t, lo, hi, rid);
        assert forall|k: u64|
            #[trigger] s.contains((k, rid)) <==> (t.contains((k, rid)) || s.last() == (k, rid)) by {
            if t.contains((k, rid)) {
                let j = choose|j: int| 0 <= j < t.len() && t[j] == (k, rid);
                assert(s[j] == (k, rid));
            }
            if s.last() == (k, rid) {
                assert(s[s.len() - 1] == (k, rid));
            }
            if s.contains((k, rid)) {
                let j = choose|j: int| 0 <= j < s.len() && s[j] == (k, rid);
                if j < t.len() {
                    assert(t[j] == (k, rid));
                }
            }
        }
        if st.contains(rid) {
            let k = choose|k: u64| lo <= k < hi && t.contains((k, rid));
            assert(s.contains((k, rid)));
        }
        if lo <= s.last().0 < hi {
            if st.contains(rid) {
                let i = choose|i: int| 0 <= i < st.len() && st[i] == rid;
                assert(st.push(s.last().1)[i] == rid);
            }
            if st.push(s.last().1).contains(rid) && s.last().1 != rid {
                let i = choose|i: int| 0 <= i < st.len() + 1 && st.push(s.last().1)[i] == rid;
                assert(st[i] == rid);
            }
            if s.last().1 == rid {
                assert(st.push(s.last().1)[st.len() as int] == rid);
                assert(s.contains((s.last().0, rid)));
            }
        }
    }
}
// END SPEC

/* SKELETON · lemma_scan_cut
  By induction on s, peeling the last pair as scan does (`decreases s.len()` is given). Split on
  s.len() > j.
  1. s.len() > j: the last pair's key is >= hi (the requires at k = s.len() - 1), so scan(s)
     unfolds to scan(s.drop_last()) with no step. The induction hypothesis is a recursive call
     on s.drop_last(), the same lo, hi, j. Its requires hold with no step: s.len() > j gives
     j <= s.drop_last().len(), and positions j .. of s.drop_last() are positions of s, so their
     keys are >= hi. (`decreases` is a separate check: s.drop_last() is shorter.)            R1
  2. s.len() > j: the hypothesis talks about s.drop_last().subrange(0, j), the goal about
     s.subrange(0, j). Assert that these two are equal (=~=).                                R2
  3. s.len() == j: s.subrange(0, j) is s itself; one =~= assert.                             R2
  Checkpoints. Without step 1, 2 or 3: "postcondition not satisfied", each time on the one
  ensures clause.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
proof fn lemma_scan_cut(s: Seq<(u64, u32)>, lo: u64, hi: u64, j: int)
    requires
        0 <= j <= s.len(),
        forall|k: int| j <= k < s.len() ==> (#[trigger] s[k]).0 >= hi,
    ensures
        scan(s, lo, hi) == scan(s.subrange(0, j), lo, hi),
    decreases s.len(),
// END SPEC
{
    if s.len() > j {
        lemma_scan_cut(s.drop_last(), lo, hi, j);
        // WHY: the equality sits inside scan's argument, so it is not checked element by element.
        assert(s.drop_last().subrange(0, j) =~= s.subrange(0, j));
    } else {
        assert(s.subrange(0, j) =~= s);
    }
}

/* SKELETON · range_scan
  1. A new Vec r, a counter j: usize = 0, and one loop that stops at the first key >= hi:
     while j < idx.len() && idx[j].0 < hi, with decreases idx.len() - j.                     R3
  2. Invariants:
       j <= idx.len()                                  the guard does not keep it            R3
       r@ == scan(idx@.subrange(0, j as int), lo, hi)  the rids kept so far                  R4
  3. In the body: the M037 unfolding step for idx@.subrange(0, j + 1) (R4), then push idx[j].1
     when lo <= idx[j].0, then j += 1.
  4. After the loop the guard is false: j == idx.len(), or idx[j].0 >= hi. sorted then gives
     "every key from j on is >= hi" with no step (R5), so lemma_scan_cut(idx@, lo, hi, j as int)
     can be called in a proof block (`j as int`: a bare usize j is rustc E0308 "mismatched
     types", before verification). The first ensures follows.
  5. The second ensures: an `assert forall|rid: u32| … <==> … by { … }` restating it. In the
     block, call lemma_scan_contains(idx@, lo, hi, rid) (R6). The ==> direction then follows
     from consistent. For <==, when rid is a live row with its key in [lo, hi), assert that idx
     contains (that key, rid): consistent's forall fires on it, and it is the witness the
     lemma's exists needs (R7, W3).
  Checkpoints. Without the step 3 unfolding: "invariant not satisfied at end of loop body" on
  the scan invariant. Without `j <= idx.len()`: "precondition not satisfied" at the
  lemma_scan_cut call (its requires 0 <= j <= s.len()). Without the lemma_scan_cut call, or
  without the scan invariant: "postcondition not satisfied" on r@ == scan(idx@, lo, hi), and
  "assertion failed" on the assert forall of step 5. Without the lemma_scan_contains call, or
  without the witness assert: "assertion failed" on that assert forall.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
fn range_scan(heap: &Vec<Option<(u64, u64)>>, idx: &Vec<(u64, u32)>, lo: u64, hi: u64) -> (r: Vec<u32>)
    requires
        sorted(idx@),
        consistent(heap@, idx@),
    ensures
        r@ == scan(idx@, lo, hi),
        forall|rid: u32| #[trigger] r@.contains(rid) <==>
            (rid < heap.len() && heap[rid as int] is Some && lo <= (heap[rid as int]->0).0 < hi),
// END SPEC
{
    let mut r: Vec<u32> = Vec::new();
    let mut j: usize = 0;
    while j < idx.len() && idx[j].0 < hi
        invariant
            j <= idx.len(),  // WHY: the && guard says nothing about j once it is false
            r@ == scan(idx@.subrange(0, j as int), lo, hi),
        decreases idx.len() - j,
    {
        assert(idx@.subrange(0, j + 1).drop_last() =~= idx@.subrange(0, j as int));
        if lo <= idx[j].0 {
            r.push(idx[j].1);
        }
        j += 1;
    }
    proof {
        lemma_scan_cut(idx@, lo, hi, j as int);
        assert forall|rid: u32| #[trigger] r@.contains(rid) <==>
            (rid < heap.len() && heap[rid as int] is Some && lo <= (heap[rid as int]->0).0 < hi) by {
            lemma_scan_contains(idx@, lo, hi, rid);
            if rid < heap.len() && heap[rid as int] is Some && lo <= (heap[rid as int]->0).0 < hi {
                assert(idx@.contains(((heap[rid as int]->0).0, rid)));
            }
        }
    }
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. lemma_scan_cut is W1 with s.subrange(0, j) in place of s and the tail inside s. range_scan is
    W2's walk with scan's two-sided filter (an `if` around the push), then W3's join, with
    lemma_scan_contains called for each rid (R6).
H2. lemma_scan_cut: in the case s.len() > j, recurse on s.drop_last() (R1) and connect
    s.drop_last().subrange(0, j) to s.subrange(0, j) (R2); in the other case s.subrange(0, j) is
    s. range_scan: invariants j <= idx.len() and "r is scan of the prefix" (R3, R4); after the
    loop, lemma_scan_cut at j needs no other step (R5).
H3. lemma_scan_cut, case s.len() > j:
        lemma_scan_cut(s.drop_last(), lo, hi, j);
        assert(s.drop_last().subrange(0, j) =~= s.subrange(0, j));
    case s.len() == j: assert(s.subrange(0, j) =~= s);
    range_scan loop: invariant j <= idx.len(), r@ == scan(idx@.subrange(0, j as int), lo, hi),
        body: assert(idx@.subrange(0, j + 1).drop_last() =~= idx@.subrange(0, j as int));
    after the loop, in proof { }: lemma_scan_cut(idx@, lo, hi, j as int); then
        assert forall|rid: u32| <the second ensures> by {
            lemma_scan_contains(idx@, lo, hi, rid);
            if <rid is live with key in [lo, hi)> {
                assert(idx@.contains(((heap[rid as int]->0).0, rid)));
            }
        }
*/
