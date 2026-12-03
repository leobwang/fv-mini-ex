// M046 | Dedup a sorted Vec | 15-20 min | strictly increasing output, Seq::contains, ghost reasoning [R16]
// GOAL
//   Given a sorted Vec, return its distinct elements: strictly increasing, and containing
//   exactly the same values as the input.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

broadcast use vstd::seq_lib::group_seq_properties;

/* SKELETON · dedup
  1. At file level, right after `verus! {`, make the Seq lemmas known (push/contains facts):
       broadcast use vstd::seq_lib::group_seq_properties;                                  R1
  2. An empty result r: Vec<u64> and one loop: for i in 0..v.len().
  3. Invariants. Inside the loop the `requires` are not known, so restate what you need (R2):
       sorted(v@)                                    restated from `requires`              R2
       r is strictly increasing                      the first postcondition, so far       R3
       r contains exactly the values of v[0..i)      forall|x: u64| r@.contains(x) <==> …  R4
         (the second postcondition, with v@ replaced by the scanned part
          v@.subrange(0, i as int))
       the link between r and the scan: what r's last entry is, in terms of v, once
         i > 0 (v[i - 1] exists only then), and what r is while i == 0                     R5
  4. In the body: push v[i] when r is empty or its last entry differs from v[i]. Read that
     last entry only behind the `r.len() == 0 ||` test (R6). With sortedness, the R5 link
     turns "v[i] differs from the last entry" into "v[i] is larger than every entry".
  5. After the loop the invariants at i = v.len() are the postconditions: v@.subrange(0, i)
     at i = v.len() is all of v@, and with the R1 line the verifier sees that by itself.
  Checkpoints. Without the R1 line: "invariant not satisfied at end of loop body" on the
  contains invariant, and "postcondition not satisfied" on the second `ensures` clause. Without the restated sorted(v@), or without either clause of the R5 link:
  "invariant not satisfied at end of loop body" on the strictly-increasing invariant. Without
  the strictly-increasing invariant, or the contains invariant: "postcondition not satisfied" on
  the matching `ensures` clause. Without the `r.len() == 0 ||` test: "possible arithmetic
  underflow/overflow" on `r.len() - 1`. No `subrange` assert is needed: with the R1 line at
  file level the verifier relates v@.subrange(0, i + 1) to v@.subrange(0, i as int) itself.
*/
// BEGIN SPEC
spec fn sorted(s: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] <= s[j]
}

fn dedup(v: &Vec<u64>) -> (r: Vec<u64>)
    requires sorted(v@),
    ensures
        forall|i: int, j: int| 0 <= i < j < r.len() ==> r[i] < r[j],
        forall|x: u64| r@.contains(x) <==> v@.contains(x),
// END SPEC
{
    let mut r: Vec<u64> = Vec::new();
    for i in 0..v.len()
        invariant
            sorted(v@),
            forall|a: int, b: int| 0 <= a < b < r.len() ==> r[a] < r[b],
            forall|x: u64| r@.contains(x) <==> v@.subrange(0, i as int).contains(x),
            i > 0 ==> r.len() > 0 && r[r.len() - 1] == v[i - 1],
            i == 0 ==> r.len() == 0,
    {
        if r.len() == 0 || r[r.len() - 1] != v[i] {
            r.push(v[i]);
        }
    }
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Push v[i] unless it equals the last entry pushed: v is sorted, so duplicates are adjacent.
    Read that last entry only when r is nonempty (R6). W1 has the same shape on other objects.
H2. Invariants: sorted(v@) restated (R2); r strictly increasing (R3); r contains exactly the
    values of the prefix v[0..i) (R4); and the link (R5): r's last entry is v[i-1] when i > 0,
    and r is empty when i == 0. With sortedness the link turns "v[i] differs from the last entry"
    into "v[i] is larger than every entry". Put `broadcast use vstd::seq_lib::group_seq_properties;`
    at file level (R1) for the push/contains facts.
H3. invariant sorted(v@), forall|a: int, b: int| 0 <= a < b < r.len() ==> r[a] < r[b],
        forall|x: u64| r@.contains(x) <==> v@.subrange(0, i as int).contains(x),
        i > 0 ==> r.len() > 0 && r[r.len() - 1] == v[i - 1],  i == 0 ==> r.len() == 0,
*/
