/* Guide for E074 (Join a spawned thread).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or overflow check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/easy/E074_join_a_spawned_thread/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E074` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no squares).
Assumed: Verus basics (fn, requires/ensures, u32/u64, match), E016 (Square of a u32) and E062
(Result and errors).
*/
use vstd::prelude::*;
use vstd::thread::{spawn, JoinHandle};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// triple(x) = 3 * x, widened to u64 so it cannot overflow.
fn triple(x: u32) -> (r: u64)
    ensures
        r == 3 * x,
{
    x as u64 * 3
}

// ==== Part R ==================================================================================

// R1 · `spawn(move || -> (r: T) ensures P(r) { … })` changes the CONTEXT: spawn runs the closure
// on a new thread and returns a JoinHandle h at once. What is known about h is spawn's ensures,
// `forall|v| h.predicate(v) ==> <the closure's ensures at v>`. So the closure's ensures is the
// only thing that will be known about the thread's result. The closure's ensures is itself a
// goal: its body must prove it. `move` copies x into the closure (the thread may outlive this
// function).
fn r1_spawn(x: u32) -> (handle: JoinHandle<u64>)
    ensures
        forall|v: u64| handle.predicate(v) ==> v == 3 * x,
{
    spawn(
        move || -> (r: u64)
            ensures r == 3 * x,  // ◀ R1
            // ? r == x,
        {
            triple(x)
        },
    )
}

// R2 · `h.join()` changes the CONTEXT by a case split: it waits for the thread and returns
// Result<T, ()>. In the Ok(v) arm, h.predicate(v) is known, and with what is known about h (R1)
// that gives the closure's ensures at v. In the Err(_) arm (the thread failed) nothing is known,
// so that arm must produce its answer another way. h.predicate itself is uninterpreted: you only
// know what it implies, never that it holds.
fn r2_join(h: JoinHandle<u64>, x: u32) -> (r: u64)
    requires
        forall|v: u64| h.predicate(v) ==> v == 3 * x,  // ◀ R2
    ensures
        r == 3 * x,
{
    // ? assert(h.predicate((3 * x) as u64));
    let res = h.join();
    // ? assert(res is Ok);
    match res {
        Ok(v) => {
            // ? assert(v == 3 * x);
            v
        },
        Err(_) => triple(x),
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 in one function: start a thread for 3 * x, compute 3 * y here meanwhile, then
// join and add. The Err arm recomputes 3 * x on this thread.
fn w1_sum_of_triples(x: u32, y: u32) -> (r: u64)
    ensures
        r == 3 * x + 3 * y,
{
    let h = spawn(
        move || -> (r: u64)
            ensures r == 3 * x,  // ◀ W1
        {
            triple(x)
        },
    );
    let b = triple(y);
    match h.join() {
        Ok(a) => a + b,
        Err(_) => triple(x) + b,
    }
}

} // verus!
