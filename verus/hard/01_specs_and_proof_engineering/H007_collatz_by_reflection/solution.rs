// H007 | Collatz below 1000 by reflection | 30-60 min | proof by reflection, by (compute_only), compute recursion depth, divide-and-conquer spec fn, assert forall bridge
// GOAL
//   next(n) is one Collatz step: n / 2 for even n, 3n + 1 for odd n. reaches_one(n, fuel) is true
//   when at most fuel steps of next take n to 1. Prove that every n with 1 <= n <= 1000 reaches 1
//   within 178 steps, and that 178 is tight: 871 does not reach 1 within 177 steps. The SMT solver
//   cannot try 1000 cases, and Verus's interpreter never enumerates a forall: never write
//   `by (compute)` or `by (compute_only)` on the forall goal, which unrolls symbolically and runs
//   past 90 s without an answer. Prove it by reflection instead: a checker spec fn that the
//   interpreter evaluates to true on a closed term, and a lemma that says what true means.
// BANNED: rlimit
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two lemmas below have SKELETONs: the order in which those entries are used. The first
//   also plans the three milestones at the end of the file, where the checker is built.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn next(n: nat) -> nat {
    if n % 2 == 0 { n / 2 } else { 3 * n + 1 }
}

spec fn reaches_one(n: nat, fuel: nat) -> bool
    decreases fuel,
{
    if n == 1 { true } else if fuel == 0 { false } else { reaches_one(next(n), (fuel - 1) as nat) }
}
// END SPEC

/* SKELETON · lemma_reaches_one_below_1000
  A. First the milestones at the end of the file.
  1. check(lo, hi): true when reaches_one(n, 178) holds for every n with lo <= n < hi. Split the
     range at mid = (lo + hi) / 2 and require both halves; an empty range is true, and a range
     of one element [lo, lo + 1) is reaches_one(lo, 178). Add `decreases hi - lo,` before the
     body. Do not peel one value per call: the interpreter then nests 1000 calls, plus up to
     178 per reaches_one, next to its depth limit. ./check cannot see the difference (a linear
     checker still passes at --rlimit 10); the last checkpoint shows how to see it.              R2
  2. lemma_check_true: check(1, 1001) is a closed term. One assert of it by (compute_only).      R1
  3. lemma_check_sound(lo, hi, n): an induction that follows check's recursion. After the
     ensures, `decreases hi - lo,`. When the range has more than one element, call the lemma on
     the half that contains n; a one-element range unfolds by itself.                           R3
  B. This lemma.
  4. Call lemma_check_true: now check(1, 1001) is known.                                         W1
  5. The bridge: assert forall|n: nat| 1 <= n <= 1000 implies #[trigger] reaches_one(n, 178)
     by { … }, with a lemma_check_sound call at the whole range inside the block.                R4
  Checkpoints. Without step 4: "precondition not satisfied" on lemma_check_sound's
  `requires check(lo, hi)`. Without the call inside step 5's block: "assertion failed" on
  reaches_one(n, 178) in the assert forall. Without the one-element case in step 1: "assert_by_compute
  exceeded maximum recursion depth", an error that stops Verus before any results line. Without
  step 2's assert: "postcondition not satisfied" on check(1, 1001). Without either recursive
  call in step 3: "postcondition not satisfied" on reaches_one(n, 178). Without step 3's
  decreases line: "recursive function must have a decreases clause" (nothing is verified).
  A linear checker in step 1 (one value per call, with its soundness lemma) passes ./check at
  --rlimit 10. The depth limit is a count that grows with --rlimit: from the repo root,
  `.toolchain/verus/verus --crate-type=lib --no-cheating --rlimit 5 <path to problem.rs>` (the
  limit the reference solution is checked at) stops it with "assert_by_compute exceeded maximum
  recursion depth"; the split checker passes there.
*/
// BEGIN SPEC
proof fn lemma_reaches_one_below_1000()
    ensures
        forall|n: nat| 1 <= n <= 1000 ==> #[trigger] reaches_one(n, 178),
// END SPEC
{
    lemma_check_true();
    // WHY: never `by (compute_only)` on this forall: the interpreter does not enumerate n.
    assert forall|n: nat| 1 <= n <= 1000 implies #[trigger] reaches_one(n, 178) by {
        lemma_check_sound(1, 1001, n);
    }
}

/* SKELETON · lemma_reaches_one_871_tight
  1. The goal is a closed term: one assert of it by (compute_only).                              R1
  Checkpoints. Without it: "postcondition not satisfied" on !reaches_one(871, 177).
*/
// BEGIN SPEC
proof fn lemma_reaches_one_871_tight()
    ensures
        !reaches_one(871, 177),
// END SPEC
{
    assert(!reaches_one(871, 177)) by (compute_only);
}

// MILESTONE (optional: change or delete)
// check(lo, hi): every n with lo <= n < hi reaches 1 within 178 steps, split in halves.
spec fn check(lo: nat, hi: nat) -> bool
    decreases hi - lo,
{
    if hi <= lo {
        true
    } else if hi - lo == 1 {
        reaches_one(lo, 178)
    } else {
        // WHY: two halves keep the interpreter's recursion about 10 calls deep; peeling one value
        // per call nests 1000 calls and runs into its depth limit.
        check(lo, (lo + hi) / 2) && check((lo + hi) / 2, hi)
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_check_true()
    ensures
        check(1, 1001),
{
    assert(check(1, 1001)) by (compute_only);
}

// MILESTONE (optional: change or delete)
proof fn lemma_check_sound(lo: nat, hi: nat, n: nat)
    requires
        check(lo, hi),
        lo <= n < hi,
    ensures
        reaches_one(n, 178),
    decreases hi - lo,
{
    if hi - lo > 1 {
        let mid = (lo + hi) / 2;
        if n < mid {
            lemma_check_sound(lo, mid, n);
        } else {
            lemma_check_sound(mid, hi, n);
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Neither the solver nor the interpreter can prove the forall directly. Reflect it into a
    closed term: a checker spec fn the interpreter evaluates (R1), split in halves so the
    evaluation stays shallow (R2), and a soundness lemma that turns "check is true" back into
    facts about each n (R3), used inside an assert forall (R4). W1 is the whole pipeline with a
    linear checker on a small range.
H2. check: empty range true; one element reaches_one(lo, 178); otherwise both halves at
    mid = (lo + hi) / 2, decreases hi - lo. lemma_check_sound: decreases hi - lo; with more than
    one element, recurse into the half that contains n. Main lemma: lemma_check_true(), then
    the bridge calling lemma_check_sound(1, 1001, n). The 871 lemma is one compute_only assert.
H3. spec fn check(lo: nat, hi: nat) -> bool
        decreases hi - lo,
    {
        if hi <= lo { true }
        else if hi - lo == 1 { reaches_one(lo, 178) }
        else { check(lo, (lo + hi) / 2) && check((lo + hi) / 2, hi) }
    }
    sound, body:  if hi - lo > 1 { let mid = (lo + hi) / 2;
                      if n < mid { lemma_check_sound(lo, mid, n); } else { lemma_check_sound(mid, hi, n); } }
    main, body:   lemma_check_true();
                  assert forall|n: nat| 1 <= n <= 1000 implies #[trigger] reaches_one(n, 178) by {
                      lemma_check_sound(1, 1001, n); }
*/
