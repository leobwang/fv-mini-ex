// M129 | Run-length encoding | 15-20 min | Vec of pairs, Seq::new repeat, pending-run invariant, drop_last unfold, subrange push, u8 count cap [R23]
// GOAL
//   Encode the bytes v as pairs r = (count, byte): rle_decode (count copies of byte per pair,
//   concatenated in order) gives v back, every count is >= 1, and adjacent pairs share a byte only
//   when the first is full (count 255, the largest u8). Exactly one r meets all three clauses.
//
// GUIDE
//   Entries R1–R6 and worked combinations W1–W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · rle_encode
  1. r starts as an empty Vec of (count, byte) pairs (R1). If v is empty, return r at once: the
     code below reads v[0] and loops from 1 (R4).                                           R1 R4
  2. The open run, not yet pushed: its byte cur = v[0] and its length cnt: u8 = 1. One loop:
     for i in 1..v.len().
  3. Invariants (five):
       1 <= cnt                                    the open run is never empty
       closed pairs, then the open run, spell the scanned part v@.subrange(0, i as int):
         rle_decode(r@) + Seq::new(cnt as nat, …) == …                                  R2 W2
       every closed count is >= 1                  the second postcondition, for r so far
       adjacent closed pairs are maximal           the third postcondition, for r so far
       the boundary: if r is not empty, its last pair differs from cur in its byte, or is
         full (count 255)                                                                  R6
  4. In the body, first, once for both branches: the scanned part grows by v[i],
     v@.subrange(0, i + 1) =~= v@.subrange(0, i as int).push(v[i as int])                  W2
     Then, if v[i] == cur and cnt < 255, extend the open run: cnt + 1 (R5). Otherwise close it:
     unfold rle_decode on r@ with the pair (cnt, cur) pushed, BEFORE the push (R3, W1), push the
     pair, and open a new run at v[i] with length 1.                                  R3 R5 W1
  5. After the loop: close the open run once more (the same unfold, then push), and return r.
  Checkpoints. Without the R3 step in the loop: "invariant not satisfied at end of loop body" on
  the rle_decode invariant. Without it after the loop: "postcondition not satisfied" on
  rle_decode(r@) == v@. Without the step-4 subrange assert: with all five invariants the loop
  still verifies, but only by luck (the boundary invariant happens to hand the verifier the
  facts it needs in the extend branch); with only 1 <= cnt and the rle_decode invariant, the
  order W2 builds them, it gives "invariant not satisfied at end of loop body" on the rle_decode
  invariant (plus "postcondition not satisfied" on the two pair clauses, whose invariants are
  not there yet). Keep it. Without the boundary invariant: "postcondition not satisfied" on the
  maximal-runs clause and "invariant not satisfied at end of loop body" on the maximal-runs
  invariant. Without `cnt < 255`: "possible arithmetic underflow/overflow" on cnt + 1. Without
  the early return: "precondition not satisfied" on v[0], "invariant not satisfied before loop"
  on the rle_decode invariant, and "postcondition not satisfied" on rle_decode(r@) == v@.
  Without 1 <= cnt: "postcondition not satisfied" and "invariant not satisfied at end of loop
  body" on the counts clause.
*/
// BEGIN SPEC
spec fn rle_decode(p: Seq<(u8, u8)>) -> Seq<u8>
    decreases p.len(),
{
    if p.len() == 0 {
        Seq::empty()
    } else {
        rle_decode(p.drop_last()) + Seq::new(p.last().0 as nat, |_k: int| p.last().1)
    }
}

fn rle_encode(v: &Vec<u8>) -> (r: Vec<(u8, u8)>)
    ensures
        rle_decode(r@) == v@,
        forall|k: int| 0 <= k < r.len() ==> r[k].0 >= 1,
        forall|k: int| 0 <= k < r.len() - 1 ==> r[k].1 != r[k + 1].1 || r[k].0 == 255,
// END SPEC
{
    let mut r: Vec<(u8, u8)> = Vec::new();
    if v.len() == 0 {
        return r;
    }
    let mut cur: u8 = v[0];
    let mut cnt: u8 = 1;
    for i in 1..v.len()
        invariant
            1 <= cnt,
            rle_decode(r@) + Seq::new(cnt as nat, |_k: int| cur) == v@.subrange(0, i as int),
            forall|k: int| 0 <= k < r.len() ==> r[k].0 >= 1,
            forall|k: int| 0 <= k < r.len() - 1 ==> r[k].1 != r[k + 1].1 || r[k].0 == 255,
            // WHY: the pair pushed next is (cnt, cur); this links it to the pair already last.
            r.len() > 0 ==> r[r.len() - 1].1 != cur || r[r.len() - 1].0 == 255,
    {
        // WHY: the extend branch needs this; without it, it verifies only when R6's invariant is
        // present, by luck.
        assert(v@.subrange(0, i + 1) =~= v@.subrange(0, i as int).push(v[i as int]));
        // WHY: without `cnt < 255`, cnt + 1 overflows u8 on a run of 256 equal bytes.
        if v[i] == cur && cnt < 255 {
            cnt = cnt + 1;
        } else {
            // WHY: rle_decode peels the LAST pair; it unfolds on r@.push(..) only through this.
            assert(r@.push((cnt, cur)).drop_last() =~= r@);
            r.push((cnt, cur));
            cur = v[i];
            cnt = 1;
        }
    }
    assert(r@.push((cnt, cur)).drop_last() =~= r@);
    r.push((cnt, cur));
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Keep the run in progress outside r, as a byte cur and a u8 length cnt (W2 keeps a pending
    count the same way). Push it as a pair only when the byte changes or cnt reaches 255 (R5),
    and once more after the loop.
H2. Invariants: 1 <= cnt; rle_decode(r@) followed by cnt copies of cur is v@ up to i (R2, W2);
    the two pair postconditions for r as it stands; and the boundary fact between r's last pair
    and cur (R6). At the top of the body, say that the scanned part grows by v[i] (W2). Before
    each push, unfold rle_decode on the longer sequence (R3, W1). Handle the empty v first (R4).
H3. let mut r: Vec<(u8, u8)> = Vec::new();
    if v.len() == 0 { return r; }
    let mut cur: u8 = v[0];
    let mut cnt: u8 = 1;
    for i in 1..v.len()
        invariant
            1 <= cnt,
            rle_decode(r@) + Seq::new(cnt as nat, |_k: int| cur) == v@.subrange(0, i as int),
            forall|k: int| 0 <= k < r.len() ==> r[k].0 >= 1,
            forall|k: int| 0 <= k < r.len() - 1 ==> r[k].1 != r[k + 1].1 || r[k].0 == 255,
            r.len() > 0 ==> r[r.len() - 1].1 != cur || r[r.len() - 1].0 == 255,
    {
        assert(v@.subrange(0, i + 1) =~= v@.subrange(0, i as int).push(v[i as int]));
        if v[i] == cur && cnt < 255 { cnt = cnt + 1; }
        else { assert(r@.push((cnt, cur)).drop_last() =~= r@); r.push((cnt, cur)); cur = v[i]; cnt = 1; }
    }
    assert(r@.push((cnt, cur)).drop_last() =~= r@);
    r.push((cnt, cur));
    r
*/
