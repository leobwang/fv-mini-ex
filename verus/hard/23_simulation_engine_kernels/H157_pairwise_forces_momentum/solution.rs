// H157 | Pairwise forces sum to zero: momentum is conserved exactly | 45-90 min | nested loops with a running total, double sum by induction on a rectangle, antisymmetry, in-place update of a Vec, assert forall by a lemma, sums over a prefix (take, drop_last), overflow bounds, milestones
// GOAL
//   The force pass of a particle simulation (molecular dynamics, a soft-body or crowd simulation), in
//   one dimension: n <= 256 bodies of equal mass on a line. x[i] is the position of body i, v[i] its
//   velocity. All numbers are fixed point with 16 fractional bits: the integer q stands for
//   q / 0x1_0000. Positions are i32 (the format called Q16.16: 16 integer bits, 16 fractional bits);
//   velocities and forces are i64, for a larger range. Positions lie within -ARENA ..= ARENA (16 metres
//   to each side); with n <= N_MAX = 256 this is wf.
//   Every pair of bodies is joined by a spring that acts only at short range. The force on a body at a
//   from a body at b is the spec fn
//     pf(a, b) = b - a  if the two are at most RANGE apart (1/16 metre, limit included),  else 0.
//   It pulls a towards b. force_on(x, i) adds up pf(x[i], x[j]) over all bodies j other than i.
//   One step ("kick") adds to each v[i] the force on body i: the units of stiffness, mass and time are
//   chosen so that no factor is left. The positions do not change in this step.
//     forces    compute force_on(x, i) exactly for every i, with no overflow.
//     newton3   prove that the forces on all bodies add up to 0. Newton's third law says that a and b
//               pull at each other with opposite forces; here pf(a, b) == -pf(b, a).
//     kick      add f[i] to v[i] in place, for every i, with no overflow.
//     step      forces, then kick. Prove that total(v), the sum of the velocities, is what it was. The
//               masses are equal, so this is the momentum: it is conserved exactly, not up to rounding.
//               (With floats it is not: each sum is rounded, in a different order for each body.)
//   Example (as integers, RANGE = 4096): x = [0, 2048, 6144]. Bodies 0 and 1 are 2048 apart, bodies 1
//   and 2 are 4096 apart (still in range), bodies 0 and 2 are out of range. The forces are 2048,
//   -2048 + 4096 = 2048 and -4096, which add up to 0. v = [10, 20, 30] becomes [2058, 2068, -4066]:
//   the total is 60 before and after.
//   The five MILESTONE helpers are optional. While block is still `0 // TODO`, lemma_block_zero verifies
//   with an empty body: it is not done until block is written.
//
// GUIDE
//   Entries R1–R8 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The functions below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
// Fixed point with 16 fractional bits: one unit is 1/0x1_0000 metre, or metre per second.
const N_MAX: usize = 256;                // most bodies
const ARENA: i32 = 0x10_0000;            // largest |x[i]|: 16 metres
const RANGE: i32 = 0x1000;               // two bodies further apart than this do not interact: 1/16 metre
const V_MAX: i64 = 0x100_0000_0000;      // largest |v[i]| before a kick (2^40): far from i64's limits
const F_MAX: i64 = 0x20_0000;            // largest |f[i]| that kick accepts (2^21)

// At most N_MAX bodies, each within -ARENA ..= ARENA.
spec fn wf(x: Seq<i32>) -> bool {
    &&& x.len() <= N_MAX
    &&& forall|i: int| 0 <= i < x.len() ==> -ARENA <= #[trigger] x[i] <= ARENA
}

// The force on a body at a from a body at b: towards b, and 0 when they are out of range.
spec fn pf(a: int, b: int) -> int {
    if -RANGE <= b - a <= RANGE { b - a } else { 0 }
}

// The force on body i from the bodies 0 .. m-1. A body exerts no force on itself.
spec fn force_upto(x: Seq<i32>, i: int, m: int) -> int
    decreases m,
{
    if m <= 0 {
        0
    } else {
        force_upto(x, i, m - 1) + if m - 1 == i { 0 } else { pf(x[i] as int, x[m - 1] as int) }
    }
}

// The force on body i from all other bodies.
spec fn force_on(x: Seq<i32>, i: int) -> int {
    force_upto(x, i, x.len() as int)
}

// force_on(x, 0) + ... + force_on(x, k - 1).
spec fn net_force(x: Seq<i32>, k: int) -> int
    decreases k,
{
    if k <= 0 { 0 } else { net_force(x, k - 1) + force_on(x, k - 1) }
}

// s[0] + ... + s[n - 1], n = s.len(). For the velocities this is the momentum (equal masses).
spec fn total(s: Seq<i64>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { total(s.drop_last()) + s.last() }
}
// END SPEC

/* SKELETON · forces
  1. An outer loop over the bodies i, with one push per pass.                                   R3
     Invariants: wf, the length of f, and "the entries pushed so far are right" (the second
     ensures clause with its bound replaced).                                               R1 R3
  2. In its body: a running total acc: i64, and an inner loop over the bodies j.            R1 W1
     Invariants:
       wf, and i < x.len()              the inner loop forgets both                             R1
       acc == force_upto(…, …, …)       the force from the bodies looked at so far              R1
       … <= acc <= …                    a bound on both sides that grows with j                 R2
  3. In the inner body: d = x[j] - x[i], which fits in an i32 because of wf. If body j is in range,
     add d to acc. No assert is needed: the verifier unfolds force_upto by one term.            R1
     You may leave out the test j != i. Look at what d is there.
  4. After the inner loop, acc is force_on(x@, i): nothing to prove.
  Checkpoints.
  - Without wf in the inner loop: "possible arithmetic underflow/overflow" twice, on x[j] - x[i] and on
    the addition to acc. Without wf in the outer loop only: "invariant not satisfied before loop" on the
    inner wf.
  - Without i < x.len(): "precondition not satisfied" at the read x[i], and "possible arithmetic
    underflow/overflow" on the difference.
  - Without the bound, or with one half of it only: "possible arithmetic underflow/overflow" on the
    addition to acc. With one half, the single ✘ line names the end that is still open.
  - Without the invariant acc == …: "invariant not satisfied at end of loop body" on the outer
    invariant about the entries.
  - Without the length of f: "postcondition not satisfied" on f.len() == x.len(), and "invariant not
    satisfied at end of loop body" on the entries. Without the entries: "postcondition not satisfied"
    on the last ensures clause.
  - With `<` in place of `<=` in the range test, or with x[i] - x[j]: "invariant not satisfied at end of
    loop body" on acc == …. Without the range test: the same on acc == … and on the bound.
  Stretch, after everything passes: a real engine visits each pair i < j once, adds d to f[i] and
  subtracts it from f[j]. This fn can be written that way, with the same spec: start from n zeros
  (vec![0i64; n]) and let j run over i + 1..n. In the middle of the work the entries have counted
  different bodies. Take one entry f[k] and ask which bodies it has counted so far, in the outer loop
  for k < i and k >= i, in the inner loop for k < i, k == i, i < k < j and k >= j. Each answer is one
  invariant. The additions need a bound again: call the milestone lemma_force_bound for the two
  entries. (The end of H3 gives the answers.)
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
fn forces(x: &Vec<i32>) -> (f: Vec<i64>)
    requires
        wf(x@),
    ensures
        f.len() == x.len(),
        forall|i: int| 0 <= i < x.len() ==> #[trigger] f[i] == force_on(x@, i),
// END SPEC
{
    let mut f: Vec<i64> = Vec::new();
    for i in 0..x.len()
        invariant
            wf(x@),
            f.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] f[k] == force_on(x@, k),
    {
        let mut acc: i64 = 0;
        for j in 0..x.len()
            invariant
                wf(x@),
                i < x.len(),
                acc == force_upto(x@, i as int, j as int),
                -(j * RANGE) <= acc <= j * RANGE,
        {
            let d = x[j] - x[i];
            // WHY no test for j == i: there d == 0, so adding it changes nothing.
            if -RANGE <= d && d <= RANGE {
                acc = acc + d as i64;
            }
        }
        f.push(acc);
    }
    f
}

/* SKELETON · newton3
  Think of a table with the force on body i from body j in row i, column j. net_force adds up whole
  rows, one after the other.
  1. The statement has no induction of its own: the forces on the first k < n bodies do not add up to 0,
     because the other bodies pull at them too. What does add up to 0 is the SQUARE of the first m
     rows and the first m columns.                                                              R5
  2. From the square of size m to that of size m + 1, the number of rows grows and each row gets
     longer. So you need a sum over a RECTANGLE, with one size for the rows and one for the columns:
     the milestone block(x, k, m). Recursion on the rows; one row of length m is already a spec fn. R5
  3. The milestone lemma_cross: one more column. Induction on the rows. Each pass adds one entry of
     the new column and one entry of row m, and pf makes the two cancel. The verifier unfolds pf and
     sees that by itself.                                                                    R4 R5
  4. The milestone lemma_block_zero: induction on the size of the square. The self-call gives the
     smaller square, lemma_cross the new column, and the new row is one unfolding of block.  R4 R5
  5. A lemma of your own (it has no stub below): the first k rows of net_force are the rectangle with
     k rows and all x.len() columns. The rows are the same, so this is an induction on k.       R4
  6. newton3: step 4 for all bodies, then step 5.
  Checkpoints.
  - A lemma "net_force(x, k) == 0 for every k" with a self-call: "postcondition not satisfied" on it.
    It is false.
  - lemma_cross, lemma_block_zero or the lemma of step 5 without its self-call: "postcondition not
    satisfied" on that lemma. Without `decreases`: "recursive function must have a decreases clause".
  - lemma_block_zero without the call of lemma_cross: "postcondition not satisfied" on it.
  - lemma_cross with + in place of - in its ensures: "postcondition not satisfied" on it, and on
    lemma_block_zero.
  - block with rows of full length (force_on in place of a row of length m): "postcondition not
    satisfied" on lemma_cross and on lemma_block_zero.
  - newton3 without step 4 or without step 5: "postcondition not satisfied" on newton3.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
proof fn newton3(x: Seq<i32>)
    ensures
        net_force(x, x.len() as int) == 0,
// END SPEC
{
    lemma_block_zero(x, x.len() as int);
    lemma_net_is_block(x, x.len() as int);
}

// MILESTONE (optional: change or delete; lemma_cross and lemma_block_zero use block)
// The sum of all forces ON the bodies 0 .. k-1 FROM the bodies 0 .. m-1.
spec fn block(x: Seq<i32>, k: int, m: int) -> int
    decreases k,
{
    if k <= 0 { 0 } else { block(x, k - 1, m) + force_upto(x, k - 1, m) }
}

// MILESTONE (optional: change or delete)
// One more body, m, that pulls at the bodies 0 .. k-1. The sum changes by what they do to body m, with
// the opposite sign.
proof fn lemma_cross(x: Seq<i32>, k: int, m: int)
    requires
        0 <= m < x.len(),
    ensures
        block(x, k, m + 1) == block(x, k, m) - force_upto(x, m, k),
    decreases k,
{
    if k > 0 {
        lemma_cross(x, k - 1, m);
    }
}

// MILESTONE (optional: change or delete)
// The forces among the first m bodies alone add up to 0.
proof fn lemma_block_zero(x: Seq<i32>, m: int)
    requires
        0 <= m <= x.len(),
    ensures
        block(x, m, m) == 0,
    decreases m,
{
    if m > 0 {
        lemma_block_zero(x, m - 1);
        lemma_cross(x, m - 1, m - 1);  // the column of body m-1; its row is one unfolding of block
    }
}

proof fn lemma_net_is_block(x: Seq<i32>, k: int)
    ensures
        net_force(x, k) == block(x, k, x.len() as int),
    decreases k,
{
    if k > 0 {
        lemma_net_is_block(x, k - 1);
    }
}

/* SKELETON · kick
  1. One loop, for i in 0..f.len(): read v[i] and f[i], write the sum with set.                 R6
  2. Invariants:
       the length of v                         the loop changes v, so even this is forgotten    R6
       the ranges of the entries               two foralls from `requires`: one about f, one
                                               about old(v)                                  R1 R6
       the entries before i are done           the second ensures clause, with another bound    R6
       the entries from i on are untouched     they are still what they were in old(v)          R6
  Checkpoints.
  - Without the length: "precondition not satisfied" at the read v[i] and at set, and "postcondition
    not satisfied" on final(v).len() == old(v).len().
  - Without one of the ranges: "possible arithmetic underflow/overflow" on the sum. With the range about
    v in place of old(v): "invariant not satisfied at end of loop body" on it.
  - Without "done": "postcondition not satisfied" on the last ensures clause.
  - Without "untouched": "possible arithmetic underflow/overflow" on the sum, and "invariant not
    satisfied at end of loop body" on "done".
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
fn kick(v: &mut Vec<i64>, f: &Vec<i64>)
    requires
        old(v).len() == f.len(),
        forall|i: int| 0 <= i < f.len() ==> -V_MAX <= #[trigger] old(v)[i] <= V_MAX,
        forall|i: int| 0 <= i < f.len() ==> -F_MAX <= #[trigger] f[i] <= F_MAX,
    ensures
        final(v).len() == old(v).len(),
        forall|i: int| 0 <= i < f.len() ==> #[trigger] final(v)[i] == old(v)[i] + f[i],
// END SPEC
{
    for i in 0..f.len()
        invariant
            v.len() == f.len(),
            forall|k: int| 0 <= k < f.len() ==> -V_MAX <= #[trigger] old(v)[k] <= V_MAX,
            forall|k: int| 0 <= k < f.len() ==> -F_MAX <= #[trigger] f[k] <= F_MAX,
            forall|k: int| 0 <= k < i ==> #[trigger] v[k] == old(v)[k] + f[k],
            forall|k: int| i <= k < f.len() ==> #[trigger] v[k] == old(v)[k],
    {
        let sum = v[i] + f[i];
        v.set(i, sum);
    }
}

/* SKELETON · step
  1. Call forces. Its ensures says what every f[i] is, but not how large it is, and kick wants a range.
  2. The milestone lemma_force_bound: induction on the number of bodies m.                      R4
  3. A proof block with an assert forall over i, in the shape of kick's `requires`: call the lemma for
     body i inside it.                                                                          R7
  4. Call kick. Now two ensures clauses are known, and the one about the totals is left.
  5. The milestone lemma_total_prefix: w[i] == v[i] + force_on(x, i) for each i, so the totals of the
     first k entries differ by net_force(x, k). Induction on k. total peels off the LAST entry, so
     relate the first k entries without their last one to the first k - 1: for v and for w.  R4 R8 W2
  6. A second proof block, after kick: the lemma for all entries, with old(v)@ before the kick and v@
     after it. Then newton3. Then: the first x.len() entries of each are all of it.             R8
  Checkpoints.
  - Without step 3: "precondition not satisfied" at the call of kick. With an empty `by` block:
    "assertion failed" on the assert forall.
  - Without step 6, or without any one of its four parts: "postcondition not satisfied" on the clause
    about the totals.
  - lemma_total_prefix called before kick: "precondition not satisfied" on it, and "postcondition not
    satisfied" on the clause about the totals.
  - lemma_force_bound or lemma_total_prefix without the self-call, or the latter without one of the two
    facts of step 5: "postcondition not satisfied" on that lemma.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
fn step(x: &Vec<i32>, v: &mut Vec<i64>)
    requires
        wf(x@),
        old(v).len() == x.len(),
        forall|i: int| 0 <= i < x.len() ==> -V_MAX <= #[trigger] old(v)[i] <= V_MAX,
    ensures
        final(v).len() == old(v).len(),
        forall|i: int| 0 <= i < x.len() ==> #[trigger] final(v)[i] == old(v)[i] + force_on(x@, i),
        total(final(v)@) == total(old(v)@),
// END SPEC
{
    let f = forces(x);
    proof {
        assert forall|i: int| 0 <= i < f.len() implies -F_MAX <= #[trigger] f[i] <= F_MAX by {
            lemma_force_bound(x@, i, x.len() as int);
        }
    }
    kick(v, &f);
    proof {
        lemma_total_prefix(x@, old(v)@, v@, x.len() as int);
        newton3(x@);
        assert(old(v)@.take(x.len() as int) =~= old(v)@);
        assert(v@.take(x.len() as int) =~= v@);
    }
}

// MILESTONE (optional: change or delete)
// m bodies pull at body i with at most RANGE each.
proof fn lemma_force_bound(x: Seq<i32>, i: int, m: int)
    requires
        0 <= m,
    ensures
        -(m * RANGE) <= force_upto(x, i, m) <= m * RANGE,
    decreases m,
{
    if m > 0 {
        lemma_force_bound(x, i, m - 1);
    }
}

// MILESTONE (optional: change or delete)
// v before the kick, w after it: over the first k bodies the totals differ by the forces on them.
proof fn lemma_total_prefix(x: Seq<i32>, v: Seq<i64>, w: Seq<i64>, k: int)
    requires
        v.len() == x.len(),
        w.len() == x.len(),
        forall|i: int| 0 <= i < x.len() ==> #[trigger] w[i] == v[i] + force_on(x, i),
        0 <= k <= x.len(),
    ensures
        total(w.take(k)) == total(v.take(k)) + net_force(x, k),
    decreases k,
{
    if k > 0 {
        lemma_total_prefix(x, v, w, k - 1);
        assert(v.take(k).drop_last() =~= v.take(k - 1));
        assert(w.take(k).drop_last() =~= w.take(k - 1));
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. forces is W1 with a Vec in place of the grand total (R3). kick is R6 with a second Vec. In newton3
    the entries (i, j) and (j, i) of the table cancel; to use that, let the table grow by one body at a
    time (R5). step puts the parts together: a bound for each force (R7), then sums over prefixes (R8).
H2. forces, inner loop: acc is the force on body i from the first j bodies, and each of them adds at
    most RANGE in absolute value (R2). newton3: block(x, k, m) adds up k rows of length m. One more
    column, m, adds the forces from body m on the bodies 0 .. k-1, which is minus the force on body m
    from them. From the square of size m - 1 to that of size m: first the column, for the m - 1 old
    rows, then the row. step: |force_on| <= x.len() * RANGE <= 0x10_0000, which is below F_MAX.
H3. forces, inner invariant: wf(x@), i < x.len(), acc == force_upto(x@, i as int, j as int),
        -(j * RANGE) <= acc <= j * RANGE.
    block: decreases k, if k <= 0 { 0 } else { block(x, k - 1, m) + force_upto(x, k - 1, m) }
    lemma_block_zero, for m > 0: lemma_block_zero(x, m - 1); lemma_cross(x, m - 1, m - 1);
    the lemma of your own: net_force(x, k) == block(x, k, x.len() as int).
    kick: v.len() == f.len(), the two ranges (of old(v)[k] and f[k]), and
        forall|k: int| 0 <= k < i ==> #[trigger] v[k] == old(v)[k] + f[k],
        forall|k: int| i <= k < f.len() ==> #[trigger] v[k] == old(v)[k].
    lemma_total_prefix: assert(v.take(k).drop_last() =~= v.take(k - 1)); and the same for w.
    step, after kick: lemma_total_prefix(x@, old(v)@, v@, x.len() as int); newton3(x@);
        assert(v@.take(x.len() as int) =~= v@); and the same for old(v)@.
    Stretch (each pair once, f starts as n zeros): in the outer invariant f[k] is force_on(x@, k) for
        k < i, and force_upto(x@, k, i as int) for k >= i. In the inner one, f[i] is
        force_upto(x@, i as int, j as int), and f[k] has i + 1 bodies for i < k < j, but i for k >= j.
        The bounds come from lemma_force_bound.
*/
