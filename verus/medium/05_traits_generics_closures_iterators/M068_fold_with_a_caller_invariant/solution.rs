// M068 | Fold with a caller-supplied invariant | 15-20 min | Ghost spec_fn parameter, two-argument closure, quantified closure obligations, loop isolation, assert forall implies
// GOAL
//   fold(v, init, f, Ghost(inv)) runs acc = f(acc, v[i]) for i = 0, …, v.len() - 1 from acc = init
//   and returns acc; f is a closure on two u64s, and inv(i, acc) (a spec_fn(int, u64) -> bool the
//   caller picks) reads "acc is right after the first i elements". Write fold's body, then
//   max_by_fold: return maxs(v@), the largest element of v (0 if v is empty), by one call to fold.
//   A plain loop in max_by_fold also verifies, and teaches nothing.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · fold
  inv is a predicate you know nothing about: inside fold, the only facts about inv and f are
  fold's three requires.                                                                        R1
  1. acc: u64 starts at init. One loop, for i in 0..v.len(), whose body is acc = f(acc, v[i]).
     The call needs f.requires((acc, v[i])) for the current acc; afterwards f.ensures of that
     pair and the result is known.                                                              R2
  2. Invariants. The loop does not see the requires (loop isolation), so:
       the two requires about f, restated as they are                                          R4
         (each is a forall whose #[trigger] term the call needs or produces)                  R3
       the accumulator so far satisfies the caller's invariant at the current position         R4
         (work out the formula: fold's ensures, with v.len() replaced by i)
  3. After the loop the accumulator invariant at i = v.len() is the ensures. Return acc.
  Checkpoints. Without the restated f.requires line: "Call to non-static function fails to
  satisfy `callee.requires(args)`" on f(acc, v[i]). Without the restated step line (the one with
  f.ensures): "invariant not satisfied at end of loop body" on the accumulator invariant.
  Without the accumulator invariant: "postcondition not satisfied" on inv(v.len() as int, r),
  and the call error as well.
*/
// BEGIN SPEC
spec fn maxs(s: Seq<u64>) -> u64
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else if s.last() > maxs(s.drop_last()) {
        s.last()
    } else {
        maxs(s.drop_last())
    }
}

fn fold<F: Fn(u64, u64) -> u64>(
    v: &Vec<u64>,
    init: u64,
    f: F,
    Ghost(inv): Ghost<spec_fn(int, u64) -> bool>,
) -> (r: u64)
    requires
        inv(0, init),
        forall|i: int, acc: u64|
            0 <= i < v.len() && inv(i, acc) ==> #[trigger] f.requires((acc, v[i])),
        forall|i: int, acc: u64, nx: u64|
            0 <= i < v.len() && inv(i, acc) && #[trigger] f.ensures((acc, v[i]), nx)
                ==> inv(i + 1, nx),
    ensures
        inv(v.len() as int, r),
// END SPEC
{
    let mut acc = init;
    for i in 0..v.len()
        invariant
            inv(i as int, acc),
            // WHY: loops do not see the requires; the call and the step need these two
            forall|i: int, acc: u64|
                0 <= i < v.len() && inv(i, acc) ==> #[trigger] f.requires((acc, v[i])),
            forall|i: int, acc: u64, nx: u64|
                0 <= i < v.len() && inv(i, acc) && #[trigger] f.ensures((acc, v[i]), nx)
                    ==> inv(i + 1, nx),
    {
        acc = f(acc, v[i]);
    }
    acc
}

/* SKELETON · max_by_fold
  1. Bind a closure with let mx = |a: u64, b: u64| -> (c: u64) …, returning the larger of a and
     b. It needs no requires; its ensures says which value c is.                               R2
  2. Bind the invariant with let ghost inv = |i: int, acc: u64| …, a spec closure saying that
     acc is maxs of the first i elements of v (a subrange).                                    R1
  3. Prove fold's third requires for these two with assert forall … implies … by { … }: the
     step from i to i + 1. Inside, maxs must unfold one element on the longer prefix (the
     drop_last step of M037). The first two requires come by themselves: maxs of an empty
     prefix is 0, and the closure has no requires.                                             R5, W1
  4. let m = fold(v, 0, the closure, Ghost(the invariant)); then turn v@.subrange(0, v.len())
     into v@ with =~= and return m.                                                            W1
  Checkpoints. Without step 3: "precondition not satisfied" at the call of fold, pointing at its
  third requires (✘ inv(i + 1, nx)). Step 3 without the drop_last assert inside: "assertion
  failed" on the `implies` side. A closure with no ensures: the same. Without the =~= of step 4:
  "postcondition not satisfied" on m == maxs(v@).
*/
// BEGIN SPEC
fn max_by_fold(v: &Vec<u64>) -> (m: u64)
    ensures
        m == maxs(v@),
// END SPEC
{
    let mx = |a: u64, b: u64| -> (c: u64)
        ensures
            c == if a >= b { a } else { b },
        { if a >= b { a } else { b } };
    let ghost inv = |i: int, acc: u64| acc == maxs(v@.subrange(0, i));
    assert forall|i: int, acc: u64, nx: u64|
        0 <= i < v.len() && inv(i, acc) && mx.ensures((acc, v[i]), nx) implies inv(i + 1, nx) by {
        // WHY: maxs peels the last element; the solver does not see this prefix fact by itself
        assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i));
    }
    let m = fold(v, 0, mx, Ghost(inv));
    assert(v@.subrange(0, v.len() as int) =~= v@);
    m
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. fold is R4's loop with R3's indexed predicate: the position i of the loop is the first
    argument of inv. max_by_fold is W1 on maxs instead of evens, with fold instead of
    r3_two_steps.
H2. fold's invariant: inv at (i, acc), plus fold's two quantified requires copied as they are
    (R4). max_by_fold: a closure whose ensures is c == (the larger of a, b) (R2), the ghost
    invariant acc == maxs(first i elements) (R1), and an assert forall proving fold's third
    requires for them, with the drop_last step inside (R5, W1).
H3. fold:  invariant inv(i as int, acc), + the two requires about f;  body: acc = f(acc, v[i]);
    max_by_fold:
      let mx = |a: u64, b: u64| -> (c: u64) ensures c == if a >= b { a } else { b },
          { if a >= b { a } else { b } };
      let ghost inv = |i: int, acc: u64| acc == maxs(v@.subrange(0, i));
      assert forall|i: int, acc: u64, nx: u64|
          0 <= i < v.len() && inv(i, acc) && mx.ensures((acc, v[i]), nx) implies inv(i + 1, nx) by {
          assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i));
      }
*/
