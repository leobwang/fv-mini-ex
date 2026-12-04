// M151 | Find an unmapped area | 20 min | first-fit gap search, lowest-start invariant, jumping cursor, induction over neighbours, overflow-safe a + n
// GOAL
//   First-fit mmap, as Linux's bottom-up (legacy-layout) search unmapped_area() does it, with no
//   hint address. vmas lists the mapped areas (VMAs) of an address space: each is a pair (s, e),
//   the half-open range [s, e) of virtual page numbers (vpn = va / 4096), non-empty, sorted and
//   disjoint (each ends at or before the next starts). Some may lie partly or wholly outside the
//   window [lo, hi). Given n > 0 pages, return Some(a) for the LOWEST a with lo <= a, a + n <= hi
//   and [a, a + n) overlapping no VMA, or None when no such a exists. lo, hi and n are any u64.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · find_gap
  One pass over the VMAs with a cursor cur (start: lo), the lowest page that may still start a gap.
  1. A helper proof fn, here called later_start(v, i, j): for i <= j, VMA j starts at or after
     VMA i. vmas_ok relates only neighbours, so it is an induction on j - i (R4): the call on
     (i, j - 1), and a line that mentions vmas_ok's trigger term at j - 1, the end v[j - 1].1
     (R5). Writing it before or after find_gap is free.                                     R4 R5
  2. for k in 0..vmas.len(), reading let (s, e) = vmas[k]. Invariants:
       vmas_ok(vmas@)                          restated from `requires` (loop isolation)
       lo <= cur
       every VMA before k ends at or before cur          forall over j < k                    R3
       no valid start below cur                          forall over b, lo <= b < cur         R2
  3. In the body: if [cur, cur + n) fits below hi and ends at or before s, return Some(cur).
     Test the fit without forming cur + n (n is any u64): cur <= hi, then n <= hi - cur. Only
     after those two may cur + n <= s come, so here the order is fixed.                        R1
     Before the return, the verifier must know that every VMA from k on starts at or after s:
     an assert forall over j that calls your helper on (k, j).                                 R6
  4. Otherwise move cur up to e when e > cur (cur never moves down). Every start b skipped
     (cur <= b < e) is invalid: the area [b, b + n) ends past hi or overlaps VMA k. The verifier
     finds the overlap with VMA k by itself, because the code reads vmas[k].                   R3
  5. After the loop, the same fit test on cur: Some(cur), else None.                           R1
  Checkpoints. Without the assert forall: "postcondition not satisfied" on the Some arm, at
  `return Some(cur);`. Without the recursive call or the v[j - 1].1 line in the helper:
  "postcondition not satisfied" on its `ensures`. Without the restated vmas_ok: "precondition
  not satisfied" on the helper call. Without either forall invariant: "postcondition not
  satisfied". Testing `cur + n <= hi`: "possible arithmetic underflow/overflow" on `cur + n`;
  dropping `cur <= hi`: the same error on `hi - cur`. Setting cur = e even when e <= cur:
  "invariant not satisfied at end of loop body" on `lo <= cur` and on the VMA-ends invariant.
*/
// BEGIN SPEC
// A VMA is a pair (s, e): the virtual pages s, s + 1, ..., e - 1.
// vmas_ok: every VMA is non-empty, and each ends at or before the next one starts (so the list is
// sorted and disjoint). Both facts about VMA k are triggered by its end, v[k].1.
spec fn vmas_ok(v: Seq<(u64, u64)>) -> bool {
    &&& forall|k: int| 0 <= k < v.len() ==> v[k].0 < #[trigger] v[k].1
    &&& forall|k: int| 0 <= k < v.len() - 1 ==> #[trigger] v[k].1 <= v[k + 1].0
}

// The n pages from a, [a, a + n), share a page with the VMA [s, e).
spec fn overlaps(a: int, n: int, s: int, e: int) -> bool {
    a < e && s < a + n
}

// [a, a + n) overlaps no VMA.
spec fn free_at(v: Seq<(u64, u64)>, a: int, n: int) -> bool {
    forall|k: int| 0 <= k < v.len() ==> !overlaps(a, n, v[k].0 as int, #[trigger] v[k].1 as int)
}

// a can start the area: [a, a + n) lies in the window [lo, hi) and is free.
spec fn valid_start(v: Seq<(u64, u64)>, lo: int, hi: int, n: int, a: int) -> bool {
    lo <= a && a + n <= hi && free_at(v, a, n)
}

fn find_gap(vmas: &Vec<(u64, u64)>, lo: u64, hi: u64, n: u64) -> (r: Option<u64>)
    requires
        vmas_ok(vmas@),
        0 < n,
    ensures
        match r {
            Some(a) => valid_start(vmas@, lo as int, hi as int, n as int, a as int)
                && forall|b: int| lo <= b < a ==> !#[trigger] valid_start(vmas@, lo as int, hi as int, n as int, b),
            None => forall|b: int| !#[trigger] valid_start(vmas@, lo as int, hi as int, n as int, b),
        },
// END SPEC
{
    let mut cur = lo;
    for k in 0..vmas.len()
        invariant
            vmas_ok(vmas@),
            lo <= cur,
            forall|j: int| 0 <= j < k ==> #[trigger] vmas@[j].1 <= cur,
            forall|b: int| lo <= b < cur ==> !#[trigger] valid_start(vmas@, lo as int, hi as int, n as int, b),
    {
        let (s, e) = vmas[k];
        // WHY: n may be close to 2^64, so cur + n is formed only once n <= hi - cur is known.
        if cur <= hi && n <= hi - cur && cur + n <= s {
            assert forall|j: int| k <= j < vmas.len() implies s <= #[trigger] vmas@[j].0 by {
                later_start(vmas@, k as int, j);
            }
            return Some(cur);
        }
        if e > cur {
            cur = e;
        }
    }
    if cur <= hi && n <= hi - cur {
        Some(cur)
    } else {
        None
    }
}

// WHY: vmas_ok relates only NEIGHBOURS (k and k + 1), so "a later VMA starts after an earlier one"
// needs induction on j - i.
proof fn later_start(v: Seq<(u64, u64)>, i: int, j: int)
    requires
        vmas_ok(v),
        0 <= i <= j < v.len(),
    ensures
        v[i].0 <= v[j].0,
    decreases j - i,
{
    if i < j {
        later_start(v, i, j - 1);
        // WHY: vmas_ok's facts fire only on the term v[k].1; this mentions it at k = j - 1.
        assert(v[j - 1].1 <= v[j].0);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Keep the cursor cur of R3's running maximum, and the "nothing good below" invariant of R2 over
    cur instead of an index. The return inside the loop needs the VMAs AFTER k, which only a
    helper proved by induction (R4, R5) and an assert forall (R6) can give.
H2. Invariants: vmas_ok(vmas@) restated, lo <= cur, every VMA j < k ends at or before cur (R3),
    no b in [lo, cur) is a valid start (R2). Fit test: cur <= hi && n <= hi - cur (R1). Helper:
    v[i].0 <= v[j].0 for i <= j, by recursion on (i, j - 1) plus a line that mentions v[j - 1].1.
H3. forall|j: int| 0 <= j < k ==> #[trigger] vmas@[j].1 <= cur,
    forall|b: int| lo <= b < cur ==> !#[trigger] valid_start(vmas@, lo as int, hi as int, n as int, b),
    before `return Some(cur);`:
      assert forall|j: int| k <= j < vmas.len() implies s <= #[trigger] vmas@[j].0 by {
          later_start(vmas@, k as int, j); }
    the helper (rename the calls above if yours has another name):
      proof fn later_start(v: Seq<(u64, u64)>, i: int, j: int)
          requires vmas_ok(v), 0 <= i <= j < v.len(),
          ensures v[i].0 <= v[j].0,
          decreases j - i,
      { if i < j { later_start(v, i, j - 1); assert(v[j - 1].1 <= v[j].0); } }
*/
