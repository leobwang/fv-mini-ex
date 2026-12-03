// M038 | Filter evens | 10-15 min | Seq::filter (opaque), reveal, subrange invariant
// GOAL
//   Return the even elements of v, in order. The spec uses vstd's Seq::filter.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · evens
  1. An empty result r: Vec<u64>, and one loop: for i in 0..v.len().                          R3
  2. One invariant: r is the filter of the scanned prefix, r@ == (v's prefix of length i)
     filtered by the predicate. Copy the predicate closure from the spec: closures are
     compared by their form after Verus's own simplification, not by meaning (R1).             R3
  3. At the top of the body, in a proof block: reveal filter (R1), then the step that lets      R1
     the filter of the prefix of length i + 1 unfold one element (R2). The reveal goes in       R2
     the body: one above the loop does not reach it (W1).
  4. Push v[i] when it is even.
  5. After the loop the invariant is about the prefix of length v.len(): make that v@ (R3).    R3
  Checkpoints. Without the R1 reveal, or without the R2 step: "invariant not satisfied at end
  of loop body" on the invariant. Without the R3 step after the loop: "postcondition not
  satisfied". With an equivalent but differently written closure in the invariant
  (x % 2 != 1): "postcondition not satisfied".
*/
// BEGIN SPEC
fn evens(v: &Vec<u64>) -> (r: Vec<u64>)
    ensures r@ == v@.filter(|x: u64| x % 2 == 0),
// END SPEC
{
    let mut r: Vec<u64> = Vec::new();
    for i in 0..v.len()
        invariant r@ == v@.subrange(0, i as int).filter(|x: u64| x % 2 == 0),
    {
        proof {
            reveal(Seq::filter);
            assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));
        }
        if v[i] % 2 == 0 {
            r.push(v[i]);
        }
    }
    assert(v@.subrange(0, v.len() as int) =~= v@);
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Loop over v and push the even elements, like W1's count but building a Vec. The invariant
    says r is the filter of the scanned prefix (R3).
H2. filter is opaque and peels off the LAST element: in each pass reveal it (R1, inside the body)
    and assert that the prefix of length i + 1 minus its last element is the prefix of length i
    (R2). After the loop, turn the full-length prefix into v@ (R3).
H3. invariant r@ == v@.subrange(0, i as int).filter(|x: u64| x % 2 == 0),
    body:  proof { reveal(Seq::filter);
                   assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int)); }
    after: assert(v@.subrange(0, v.len() as int) =~= v@);
*/
