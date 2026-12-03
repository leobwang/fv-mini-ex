// M033 | Count occurrences | 10-15 min | recursive spec on Seq, subrange invariant, =~= [R06]
// GOAL
//   Count how many times x occurs in v; the result must equal the recursive spec count.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · count_occurrences
  1. A counter c: usize (start 0) and one loop: for i in 0..v.len().
  2. Invariants (the loop forgets everything that is not in them):
       c <= i                          a bound, so `c += 1` cannot overflow                    R3
       c == count of the prefix v[0..i), written with v@.subrange(0, i as int)
                                       the running count (W1's running total)                  W1
  3. In the body: unfold count one element on the prefix (R1), then add 1 to c when v[i] == x.
  4. After the loop the count invariant speaks of v@.subrange(0, v.len()); the postcondition
     speaks of v@. Make the two equal (R2), then return c.
  Checkpoints. Without the R1 step: "invariant not satisfied at end of loop body" on the count
  invariant. Without the R2 step, or without the count invariant: "postcondition not satisfied"
  on `r == count(v@, x)`. Without the bound c <= i: "possible arithmetic underflow/overflow" on
  `c += 1`.
*/
// BEGIN SPEC
spec fn count(s: Seq<i64>, x: i64) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        count(s.drop_last(), x) + if s.last() == x { 1nat } else { 0nat }
    }
}

fn count_occurrences(v: &Vec<i64>, x: i64) -> (r: usize)
    ensures r == count(v@, x),
// END SPEC
{
    let mut c: usize = 0;
    for i in 0..v.len()
        invariant
            c <= i,
            c == count(v@.subrange(0, i as int), x),
    {
        assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));
        if v[i] == x {
            c += 1;
        }
    }
    assert(v@.subrange(0, v.len() as int) =~= v@);
    c
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. count peels elements off the END, so grow a prefix v[0..i) and add v[i] at each step: the
    same loop as W1, with a count instead of a sum.
H2. Invariant: c == count of the prefix (W1's second invariant), plus c <= i for overflow (R3).
    Verus will not unfold count(prefix of length i + 1) into count(prefix of length i) unless it
    knows the drop_last of the longer prefix IS the shorter one: assert that with =~= (R1). After
    the loop, the prefix of length v.len() is v@ (R2).
H3. invariant c <= i, c == count(v@.subrange(0, i as int), x),
    body: assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));
    after the loop: assert(v@.subrange(0, v.len() as int) =~= v@);
*/
