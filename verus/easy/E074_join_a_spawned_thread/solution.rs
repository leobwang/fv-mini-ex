// E074 | Join a spawned thread | 2-3 min | vstd::thread::spawn, closure ensures, JoinHandle::join, Result
// GOAL
//   square_in_thread(a) starts a thread that computes a * a and returns its JoinHandle h, the
//   object that waits for the thread. h.predicate(v) is what is known about any value v the thread
//   returns. par_square(a, b) computes a * a on that thread and b * b on the calling thread, then
//   joins the thread (waits for its result), which may report failure (Err). square(x) is given.
//   The check does not see whether par_square uses a thread, only the two numbers: it also passes
//   with (square(a), square(b)).
//
// GUIDE
//   Entries R1–R2 (spawn, then join) and W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function with a hole below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::thread::{spawn, JoinHandle};

verus! {

// BEGIN SPEC
fn square(x: u32) -> (r: u64)
    ensures r == x * x,
{
    let y = x as u64;
    assert(y * y <= u64::MAX) by (nonlinear_arith) requires y <= u32::MAX;
    y * y
}
// END SPEC

/* SKELETON · square_in_thread
  1. A JoinHandle comes only from spawn: the body is one spawn call whose argument is a `move`
     closure returning square(a).                                                              R1
  2. Give the closure a named result and an ensures: `move || -> (r: u64) ensures … { … }`.
     spawn turns the closure's ensures into what h.predicate(v) implies.                       R1
  Checkpoints. With the stub's closure `move || 0u64` (no ensures): "postcondition not satisfied"
  on the forall … h.predicate(v) ensures. With the ensures but returning 0: Verus reports
  "unable to prove post-condition of closure" on the closure's ensures.
*/
// BEGIN SPEC
fn square_in_thread(a: u32) -> (h: JoinHandle<u64>)
    ensures forall|v: u64| h.predicate(v) ==> v == a * a,
// END SPEC
{
    spawn(move || -> (r: u64) ensures r == a * a { square(a) })
}

/* SKELETON · par_square
  1. Start the thread: h = square_in_thread(a).                                                R1
  2. While it runs, compute b * b here with square(b).
  3. Join: match h.join() { Ok(v) => …, Err(_) => … }. In the Ok arm v satisfies h.predicate,
     so square_in_thread's ensures gives v == a * a. In the Err arm nothing is known: compute
     a * a again on this thread.                                                               R2
  Checkpoints. With the Err arm returning (0, bb): "postcondition not satisfied" on r.0 == a * a.
*/
// BEGIN SPEC
fn par_square(a: u32, b: u32) -> (r: (u64, u64))
    ensures
        r.0 == a * a,
        r.1 == b * b,
// END SPEC
{
    let h = square_in_thread(a);
    let bb = square(b);
    match h.join() {
        Ok(aa) => (aa, bb),
        // WHY: join may fail; then nothing is known about a * a, so compute it here.
        Err(_) => (square(a), bb),
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Only spawn makes a JoinHandle. Its postcondition links h.predicate to the closure's ensures
    (R1). join returns a Result, and only its Ok value satisfies h.predicate (R2).
H2. square_in_thread: give the closure an ensures saying its result is a * a (R1). par_square:
    match on h.join(); the Ok value is a * a by square_in_thread's ensures, and the Err arm
    recomputes a * a with square (R2).
H3. spawn(move || -> (r: u64) ensures r == a * a { square(a) }) is the whole body of
    square_in_thread. In par_square: match h.join() { Ok(aa) => (aa, bb), Err(_) => (square(a), bb) }.
*/
