// H006 | Bubble sort as a terminating spec | 1-2 h | decreases with a spec-fn measure, via_fn, termination by a counting lemma, induction along a via-terminated recursion, broadcast push lemmas, =~= into pushes, group_to_multiset_ensures, milestones
// GOAL
//   gt_count(s, x) is the number of elements of s greater than x. inv(s) is the number of
//   inversions of s: pairs i < j with s[i] > s[j]. swap(s, k) exchanges s[k] and s[k + 1].
//   first_inv(s, from) is the first k >= from with s[k] > s[k + 1], or -1 if there is none.
//   bsort(s) is bubble sort as a spec: swap the first adjacent inversion until none is left
//   (strictly an exchange sort, since each step restarts the scan at index 0). Its
//   termination measure is inv(s), a spec fn, and the decrease is proved in the via fn bsort_dec:
//   prove it there. Then prove that bsort(s) has the length of s, the same multiset (the values
//   with their multiplicities, s.to_multiset()), and is sorted: s[i] <= s[j] for all i < j.
// BANNED: rlimit
//
// GUIDE
//   Entries R1–R6 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two proof fns below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · bsort_dec
  Verus checks bsort's termination goal, inv(swap(s, k)) < inv(s) with k = first_inv(s, 0), at
  the END of this body, under the branch where bsort recurses (k >= 0). The milestones below
  supply the fact; prove them bottom-up.                                                       R4
  1. lemma_first_inv: an induction from `from` up to the end of s; after its `ensures`, before `{`:
     decreases s.len() - from, and one recursive call at from + 1.                             R1
  2. lemma_gt_count_push and lemma_inv_push: one level of gt_count and inv at a push, each a
     broadcast lemma with its own one-term trigger. One `=~=` each, as in E078.                R2
  3. lemma_gt_count_swap: induction on p.len() with `broadcast use` of the push lemmas. If k + 1
     is not the last index, swap(p, k) is swap(p.drop_last(), k) with p.last() pushed: assert
     that with `=~=` and call the lemma on p.drop_last() (R3). If it is, write p and swap(p, k)
     as two pushes on p.subrange(0, k) (`=~=` twice): the push lemmas fire down the chain.      R2
  4. lemma_swap_dec: the same two cases. The first adds a lemma_gt_count_swap call for the new
     last element; in the second, both inversion counts come out of the push lemmas and differ
     by the one pair (k, k + 1).                                                               R3
  5. This body: name k = first_inv(s, 0) and open the branch with `if k >= 0 { … }`; inside it,
     call lemma_first_inv(s, 0) (for lemma_swap_dec's `requires`), then lemma_swap_dec(s, k).    W1
  Checkpoints. Without the lemma_swap_dec call: "could not prove termination" on the recursive
  call `bsort(swap(s, k))`. Without the lemma_first_inv call: "precondition not satisfied" on
  the lemma_swap_dec call. Both calls without the `if` around them: "precondition not
  satisfied" on the lemma_swap_dec call. In lemma_first_inv, without the recursive call:
  "postcondition not satisfied" on both clauses. In the push lemmas, and in
  lemma_gt_count_swap and lemma_swap_dec, without any one `=~=` assert, `broadcast use` or
  call: "postcondition not satisfied" there.
*/
// BEGIN SPEC
spec fn gt_count(s: Seq<int>, x: int) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { gt_count(s.drop_last(), x) + if s.last() > x { 1nat } else { 0nat } }
}

spec fn inv(s: Seq<int>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { inv(s.drop_last()) + gt_count(s.drop_last(), s.last()) }
}

spec fn swap(s: Seq<int>, k: int) -> Seq<int> {
    s.update(k, s[k + 1]).update(k + 1, s[k])
}

spec fn first_inv(s: Seq<int>, from: int) -> int
    decreases s.len() - from,
{
    if from + 1 >= s.len() {
        -1
    } else if s[from] > s[from + 1] {
        from
    } else {
        first_inv(s, from + 1)
    }
}

spec fn sorted(s: Seq<int>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] <= s[j]
}

spec fn bsort(s: Seq<int>) -> Seq<int>
    decreases inv(s)
    via bsort_dec
{
    let k = first_inv(s, 0);
    if k < 0 { s } else { bsort(swap(s, k)) }
}

#[via_fn]
proof fn bsort_dec(s: Seq<int>)
// END SPEC
{
    let k = first_inv(s, 0);
    // WHY: the via fn does not know bsort's branch condition; lemma_swap_dec needs k >= 0.
    if k >= 0 {
        lemma_first_inv(s, 0);
        lemma_swap_dec(s, k);
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_first_inv(s: Seq<int>, from: int)
    requires
        0 <= from,
    ensures
        first_inv(s, from) >= 0 ==> from <= first_inv(s, from) && first_inv(s, from) + 1 < s.len()
            && s[first_inv(s, from)] > s[first_inv(s, from) + 1],
        first_inv(s, from) < 0 ==> forall|i: int, j: int| from <= i < j < s.len() ==> s[i] <= s[j],
    decreases s.len() - from,
{
    if from + 1 < s.len() {
        lemma_first_inv(s, from + 1);
    }
}

// MILESTONE (optional: change or delete)
broadcast proof fn lemma_gt_count_push(s: Seq<int>, v: int, x: int)
    ensures
        #[trigger] gt_count(s.push(v), x) == gt_count(s, x) + if v > x { 1nat } else { 0nat },
{
    assert(s.push(v).drop_last() =~= s);
}

// MILESTONE (optional: change or delete)
broadcast proof fn lemma_inv_push(s: Seq<int>, v: int)
    ensures
        #[trigger] inv(s.push(v)) == inv(s) + gt_count(s, v),
{
    assert(s.push(v).drop_last() =~= s);
}

// MILESTONE (optional: change or delete)
proof fn lemma_gt_count_swap(p: Seq<int>, k: int, y: int)
    requires
        0 <= k,
        k + 1 < p.len(),
    ensures
        gt_count(swap(p, k), y) == gt_count(p, y),
    decreases p.len(),
{
    broadcast use lemma_gt_count_push;
    if k + 2 < p.len() {
        assert(swap(p, k) =~= swap(p.drop_last(), k).push(p.last()));
        lemma_gt_count_swap(p.drop_last(), k, y);
    } else {
        let r = p.subrange(0, k);
        // WHY: as two pushes on r, both sides match the push lemma's trigger twice.
        assert(p =~= r.push(p[k]).push(p[k + 1]));
        assert(swap(p, k) =~= r.push(p[k + 1]).push(p[k]));
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_swap_dec(s: Seq<int>, k: int)
    requires
        0 <= k,
        k + 1 < s.len(),
        s[k] > s[k + 1],
    ensures
        inv(swap(s, k)) + 1 == inv(s),
    decreases s.len(),
{
    broadcast use lemma_gt_count_push, lemma_inv_push;
    if k + 2 < s.len() {
        assert(swap(s, k) =~= swap(s.drop_last(), k).push(s.last()));
        lemma_swap_dec(s.drop_last(), k);
        lemma_gt_count_swap(s.drop_last(), k, s.last());
    } else {
        let r = s.subrange(0, k);
        assert(s =~= r.push(s[k]).push(s[k + 1]));
        assert(swap(s, k) =~= r.push(s[k + 1]).push(s[k]));
    }
}

/* SKELETON · lemma_bsort_correct
  An induction that follows bsort's own recursion: one recursive call, at swap(s, k).
  1. After END SPEC, before `{`: decreases inv(s), — the same measure as bsort, but the via fn
     cannot serve this lemma: it proves its own decrease.                                      R5
  2. `broadcast use` vstd's multiset facts: the multiset of an update is then known.           R6
  3. Name k = first_inv(s, 0) and call lemma_first_inv(s, 0). If k < 0, bsort(s) is s, and the
     milestone's second fact is `sorted`: nothing more to add.                                 R1
  4. k >= 0: call lemma_swap_dec(s, k) (the termination goal of the next call), then the lemma
     itself at swap(s, k) (the induction hypothesis). The multiset of swap(s, k) equals that of
     s by step 2.                                                                              W2
  Checkpoints. Without the decreases line: "recursive function must have a decreases clause"
  (nothing is verified). Without the lemma_swap_dec call: "could not prove termination" on the
  recursive call. Without the lemma_first_inv call: "postcondition not satisfied" on
  sorted(bsort(s)), and "precondition not satisfied" on the lemma_swap_dec call. Without the
  `broadcast use`: "postcondition not satisfied" on the multiset clause. Without the recursive
  call: "postcondition not satisfied", and the ✔/✘ tree marks all three clauses ✘.
*/
// BEGIN SPEC
proof fn lemma_bsort_correct(s: Seq<int>)
    ensures
        bsort(s).len() == s.len(),
        bsort(s).to_multiset() == s.to_multiset(),
        sorted(bsort(s)),
// END SPEC
    decreases inv(s),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    let k = first_inv(s, 0);
    lemma_first_inv(s, 0);
    if k >= 0 {
        lemma_swap_dec(s, k);
        lemma_bsort_correct(swap(s, k));
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. bsort_dec must make inv(swap(s, k)) < inv(s) known under k = first_inv(s, 0) >= 0 (R4):
    one swap of an inversion removes exactly one inversion. Prove that by induction on the
    length (lemma_swap_dec), with the push lemmas (R2) for the case where k + 1 is the last
    index and the "swap commutes with push" step (R3) for the other case.
H2. lemma_gt_count_swap and lemma_swap_dec: `broadcast use` the push lemmas; if k + 2 < len,
    assert swap(p, k) =~= swap(p.drop_last(), k).push(p.last()) and recurse; else write both
    sides as r.push(..).push(..) with r = p.subrange(0, k). lemma_bsort_correct: decreases inv(s)
    (R5), the multiset group (R6), lemma_first_inv(s, 0) (R1), then lemma_swap_dec and the
    recursive call when k >= 0. W1 and W2 have the same shape on zero_all.
H3. bsort_dec:  let k = first_inv(s, 0); if k >= 0 { lemma_first_inv(s, 0); lemma_swap_dec(s, k); }
    lemma_swap_dec, last case, with r = s.subrange(0, k):
      assert(s =~= r.push(s[k]).push(s[k + 1])); assert(swap(s, k) =~= r.push(s[k + 1]).push(s[k]));
    lemma_bsort_correct:  decreases inv(s),
      broadcast use vstd::seq_lib::group_to_multiset_ensures;
      let k = first_inv(s, 0); lemma_first_inv(s, 0);
      if k >= 0 { lemma_swap_dec(s, k); lemma_bsort_correct(swap(s, k)); }
*/
