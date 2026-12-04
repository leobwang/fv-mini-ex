// M083 | Histogram in a HashMap | 15-20 min | std HashMap view, map domain as a loop invariant, Seq::contains witness, induction lemma, recursive count spec
// GOAL
//   Build the histogram of v: a HashMap<u64, u64> m (std::collections::HashMap) whose keys are
//   exactly the values that occur in v, each mapped to how many times it occurs. m@ is the map's
//   view, a spec Map<u64, u64>: m@.dom() is its key set and m@[k] the value under the key k.
//   v@.contains(k) means some entry of v equals k. count(s, x) is the number of entries of the
//   sequence s equal to x; like M033's, it peels off the last entry. A count is at most v.len(),
//   so it fits in u64, but each exec `+ 1` must still be shown not to overflow.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//   W1 combines R1 and R5 on a loop.
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use std::collections::HashMap;

verus! {

/* SKELETON · histogram
  0. Above histogram (outside the spec), a helper lemma: a value that does not occur in a
     sequence s has count 0 in s. Induction on s.len(): for a non-empty s, one recursive call
     on s.drop_last(). The call's `requires` the verifier finds by itself.                    R3
  1. An empty HashMap m, then one loop: for i in 0..v.len().                                   R5
  2. Invariants. Inside the loop only the scanned prefix v@.subrange(0, i as int) is done:
       the two postconditions, restated for that prefix instead of v@. The keys one is R5's
       shape, as in W1; the counts one has the same shape, with count(prefix, k)              R5
       a bound on every value in m, so that the `+ 1` below cannot overflow                   R6
  3. In the body, read x = v[i]. Then, in a proof block, three facts the verifier does not
     find by itself:
       a. count on the longer prefix unfolds one element                                      R2
       b. x is an element of the longer prefix (contains is an exists: name the index)        R1
       c. if x is not yet a key of m, its count in the prefix is 0: call the lemma, inside
          an `if`, because its `requires` holds only there                                    R3, R4
     Then add 1 to x's entry: m.entry(x).or_insert(0) and a write through the reference (E096).
     The connection between m@ after the write and the prefix one longer is found by itself.
  4. After the loop the prefix is v@.subrange(0, v.len() as int). Say that it is v@.          W1
  Checkpoints (measured on the solution).
     Without step 3a: "invariant not satisfied at end of loop body" on the counts invariant.
     Without step 3b: "invariant not satisfied at end of loop body" on the keys invariant.
     Without the lemma call in step 3c: the same error as 3a, on the counts invariant.
     Without the bound in step 2: "possible arithmetic underflow/overflow" on `*r + 1`.
     Without step 4: "postcondition not satisfied" on both ensures clauses.
     Without the recursive call in the lemma: "postcondition not satisfied" on its ensures.
*/
proof fn lemma_count_absent(s: Seq<u64>, x: u64)
    requires
        !s.contains(x),
    ensures
        count(s, x) == 0,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_count_absent(s.drop_last(), x);
    }
}

// BEGIN SPEC
spec fn count(s: Seq<u64>, x: u64) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { count(s.drop_last(), x) + if s.last() == x { 1nat } else { 0nat } }
}

fn histogram(v: &Vec<u64>) -> (m: HashMap<u64, u64>)
    ensures
        forall|k: u64| #[trigger] m@.dom().contains(k) <==> v@.contains(k),
        forall|k: u64| #[trigger] m@.dom().contains(k) ==> m@[k] == count(v@, k),
// END SPEC
{
    let mut m: HashMap<u64, u64> = HashMap::new();
    for i in 0..v.len()
        invariant
            forall|k: u64| #[trigger] m@.dom().contains(k) <==> v@.subrange(0, i as int).contains(k),
            forall|k: u64| #[trigger] m@.dom().contains(k) ==> m@[k] == count(v@.subrange(0, i as int), k),
            forall|k: u64| #[trigger] m@.dom().contains(k) ==> m@[k] <= i,
    {
        let x = v[i];
        proof {
            assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));
            // WHY: contains is an exists; naming entry i puts its trigger in the context.
            assert(v@.subrange(0, i + 1)[i as int] == x);
            if !m@.dom().contains(x) {
                // WHY: or_insert(0) gives *r == 0 here, and the invariant must say that is the count.
                lemma_count_absent(v@.subrange(0, i as int), x);
            }
        }
        let r = m.entry(x).or_insert(0);
        *r = *r + 1;
    }
    assert(v@.subrange(0, v.len() as int) =~= v@);
    m
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. One pass over v that adds 1 to v[i]'s entry (E096). The invariants are the ensures on the
    scanned prefix (R5) plus a bound for the `+ 1` (R6). Each pass needs three facts: count
    unfolds (R2), v[i] is in the longer prefix (R1), and a value not yet in m has count 0 (R3).
H2. The bound: every value in m is at most i (R6). In the body, an `=~=` for drop_last (R2), an
    assert naming entry i of the longer prefix (R1, as in W1), and the lemma called on the
    prefix only when x is not a key (R4). After the loop, the `=~=` of W1.
H3. proof fn lemma_count_absent(s: Seq<u64>, x: u64) requires !s.contains(x),
        ensures count(s, x) == 0, decreases s.len()
    invariant forall|k: u64| #[trigger] m@.dom().contains(k) <==> v@.subrange(0, i as int).contains(k),
              forall|k: u64| #[trigger] m@.dom().contains(k) ==> m@[k] == count(v@.subrange(0, i as int), k),
              forall|k: u64| #[trigger] m@.dom().contains(k) ==> m@[k] <= i,
    body: assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));
          assert(v@.subrange(0, i + 1)[i as int] == x);
          if !m@.dom().contains(x) { lemma_count_absent(v@.subrange(0, i as int), x); }
*/
