// M100 | Fork two half-sums | 8-12 min | Vec::split_off, Vec moved into a thread, closure ensures, JoinHandle::predicate in a postcondition, overflow bound by a lemma
// GOAL
//   Add up a Vec<u32> with two threads: fork (start a thread for each half), then join (wait for
//   both results) and add them. sum(s) is the mathematical sum of the sequence s, an int. For a
//   sequence s, front(s) is its first s.len() / 2 elements (rounded down) and back(s) is the rest.
//   1. spawn_halves(v) starts the two threads and returns their JoinHandles r.0 and r.1. A
//      JoinHandle h is the object that waits for a thread, and h.predicate(x) is what is promised
//      about any result x of that thread. Here: r.0's result is the sum of the front half, r.1's
//      the sum of the back half.
//   2. lemma_sum_bound(s): a sum of u32s lies between 0 and s.len() * u32::MAX.
//   3. add_halves(a, b, s) adds two half-sums a and b without overflow. s is a Ghost parameter: it
//      exists only for the proof, so the running code sees nothing but a and b.
//   seq_sum (the sequential sum, for use inside the threads), lemma_sum_split and the driver par_sum
//   are given. par_sum returns None if a thread failed: then nothing is known about its half.
//   Memory model: sequentially consistent, that is, all threads see one common order of the
//   operations on shared memory. It plays no role here: each thread owns its half, nothing is shared.
//   Safety only: nothing says that a thread finishes. Verus does not check where the work is done
//   either, so adding up both halves before the two spawns verifies too. Do it in the threads.
//
// GUIDE
//   Entries R1–R5 and W1–W2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function with a hole below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::thread::{spawn, JoinHandle};

verus! {

// BEGIN SPEC
spec fn sum(s: Seq<u32>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { sum(s.drop_last()) + s.last() }
}

spec fn front(s: Seq<u32>) -> Seq<u32> {
    s.subrange(0, s.len() as int / 2)
}

spec fn back(s: Seq<u32>) -> Seq<u32> {
    s.subrange(s.len() as int / 2, s.len() as int)
}

// Given: the sequential sum.
fn seq_sum(v: &Vec<u32>) -> (r: u64)
    requires
        v.len() <= 1_000_000,
    ensures
        r == sum(v@),
{
    let mut acc: u64 = 0;
    for i in 0..v.len()
        invariant
            v.len() <= 1_000_000,
            acc == sum(v@.subrange(0, i as int)),
            acc <= i * 0xFFFF_FFFF,
    {
        assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));
        acc = acc + v[i] as u64;
    }
    assert(v@.subrange(0, v.len() as int) =~= v@);
    acc
}

// Given: cutting a sequence at m cuts its sum in two.
proof fn lemma_sum_split(s: Seq<u32>, m: int)
    requires
        0 <= m <= s.len(),
    ensures
        sum(s) == sum(s.subrange(0, m)) + sum(s.subrange(m, s.len() as int)),
    decreases s.len(),
{
    if m == s.len() {
        assert(s.subrange(0, m) =~= s);
    } else {
        lemma_sum_split(s.drop_last(), m);
        assert(s.drop_last().subrange(0, m) =~= s.subrange(0, m));
        assert(s.drop_last().subrange(m, s.len() - 1) =~= s.subrange(m, s.len() as int).drop_last());
    }
}
// END SPEC

/* SKELETON · spawn_halves
  1. Give the Vec a name you may change: let mut left = v;                                    R1
  2. Cut it at half of its length with split_off. left keeps the front half, and the call
     returns the back half as a new Vec.                                                      R1
  3. Spawn a thread that owns left: one `move` closure with a named result, an ensures that
     says whose sum the result is, and a body that calls seq_sum.                             R2
  4. The same for the back half. Return the two handles as a pair, front first.           R2, W1
  Checkpoints (try them on a copy with tools/check-file <copy>).
  Without one closure's ensures: "postcondition not satisfied" on the forall about that handle.
  With an ensures but the body { 0 }: "unable to prove post-condition of closure".
  With the handles returned in the wrong order: "postcondition not satisfied" on both clauses.
  With v.split_off(..) on the parameter itself: E0596 "cannot borrow `v` as mutable".
  No checkpoint catches work done in the wrong place: calling seq_sum twice before the spawns, and
  only handing the results to the threads, verifies.
*/
// BEGIN SPEC
fn spawn_halves(v: Vec<u32>) -> (r: (JoinHandle<u64>, JoinHandle<u64>))
    requires
        v.len() <= 1_000_000,
    ensures
        forall|x: u64| #[trigger] r.0.predicate(x) ==> x == sum(front(v@)),
        forall|x: u64| #[trigger] r.1.predicate(x) ==> x == sum(back(v@)),
// END SPEC
{
    let mut left = v;
    let mid = left.len() / 2;
    let right = left.split_off(mid);
    let h0 = spawn(
        move || -> (x: u64)
            ensures x == sum(left@),
        { seq_sum(&left) },
    );
    let h1 = spawn(
        move || -> (x: u64)
            ensures x == sum(right@),
        { seq_sum(&right) },
    );
    (h0, h1)
}

/* SKELETON · lemma_sum_bound
  sum peels off the last element, so induct the same way.
  1. When s is not empty, call the lemma on s without its last element. Verus unfolds sum(s)
     once by itself and knows that s.last() is a u32.                                         R3
  2. The empty case needs nothing: sum(s) unfolds to 0.
  Checkpoints. Without the call: "postcondition not satisfied" on the ensures. With the call but
  no test that s is not empty: "could not prove termination" at the call.
*/
// BEGIN SPEC
proof fn lemma_sum_bound(s: Seq<u32>)
    ensures
        0 <= sum(s) <= s.len() * u32::MAX,
    decreases s.len(),
// END SPEC
{
    if s.len() > 0 {
        lemma_sum_bound(s.drop_last());
    }
}

/* SKELETON · add_halves
  1. In a proof block, relate the two halves to the whole: lemma_sum_split at the point where
     front ends and back begins.                                                              R4
  2. In the same block, bound the total with lemma_sum_bound: with s.len() <= 1_000_000 it is
     far below 2^64.                                                                      R5, W2
  3. Return the exec sum of a and b.
  Checkpoints. Without step 1: "postcondition not satisfied" on r == sum(s), and "possible
  arithmetic underflow/overflow" on a + b. Without step 2: only the overflow error.
  With a.wrapping_add(b) and no step 2: "postcondition not satisfied" on r == sum(s).
*/
// BEGIN SPEC
fn add_halves(a: u64, b: u64, Ghost(s): Ghost<Seq<u32>>) -> (r: u64)
    requires
        s.len() <= 1_000_000,
        a == sum(front(s)),
        b == sum(back(s)),
    ensures
        r == sum(s),
// END SPEC
{
    proof {
        lemma_sum_split(s, s.len() as int / 2);
        // WHY: a and b are known exactly, but only as sums; a + b < 2^64 needs a number.
        lemma_sum_bound(s);
    }
    a + b
}

// Given: fork, join both threads, add. In the Ok arm a and b are what the two threads promised.
// BEGIN SPEC
fn par_sum(v: Vec<u32>) -> (r: Option<u64>)
    requires
        v.len() <= 1_000_000,
    ensures
        r matches Some(x) ==> x == sum(v@),
{
    let ghost all = v@;
    let (h0, h1) = spawn_halves(v);
    match (h0.join(), h1.join()) {
        (Ok(a), Ok(b)) => Some(add_halves(a, b, Ghost(all))),
        _ => None,
    }
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A caller knows about a thread's result only what the closure's ensures says (R2), so each
    closure must name the sum of the half that it owns. In add_halves the numbers a and b are
    exact, but nothing says yet that they are small (R5) or how they relate to sum(s) (R4).
H2. spawn_halves: rebind v as mut, split_off at half the length (R1), then two spawns (W1).
    lemma_sum_bound: induction on s.drop_last() (R3). add_halves: one proof block with
    lemma_sum_split at the middle and lemma_sum_bound on s, as in W2, then a + b.
H3. spawn_halves: let mut left = v; let mid = left.len() / 2; let right = left.split_off(mid);
      spawn(move || -> (x: u64) ensures x == sum(left@), { seq_sum(&left) }), the same for right.
    lemma_sum_bound: if s.len() > 0 { lemma_sum_bound(s.drop_last()); }
    add_halves: proof { lemma_sum_split(s, s.len() as int / 2); lemma_sum_bound(s); }
*/
