/* Guide for M257 (Consuming an adversarial avail ring).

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
  - From a terminal: `tools/check-file verus/medium/21_kernel_services/M257_vhost_avail_ring_consume/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M257` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a deli counter's ticket roll
stands in for the avail index and its u8 count for last_avail; no ring, no heads, no Errno).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, loop isolation, u8/u16,
Vec and v@, push, spec fn, Option/Result, match).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A deli counter hands out tickets from a roll numbered 0..=255 that starts again at 0. taken is
// the number of the last ticket handed out and served the number of the last one called; both
// are u8 and wrap at 256. waiting(taken, served) is how many customers wait: the difference
// mod 256, which stays right after the roll wraps (taken == 2, served == 250: 8 wait).
pub open spec fn waiting(taken: u8, served: u8) -> int {
    (taken - served) % 256
}

// Customers called are seated in order at a round table with SEATS places. The ghost count t of
// customers called since opening never wraps; the j-th customer after those t sits at place(t, j).
pub const SEATS: u8 = 4;

pub open spec fn place(t: nat, j: int) -> int {
    (t + j) % (SEATS as int)
}

// The guide's own error type.
pub enum DeskErr {
    Closed,
    Full,
}

// ==== Part R ==================================================================================

// R1 · `x.wrapping_sub(y)` changes the CONTEXT: no overflow goal, and the result is known to be
// (x - y) mod 2^8, the same number as waiting(taken, served). A plain `-` adds an overflow goal
// that fails whenever served > taken; a guarded "taken >= served" form is wrong after a wrap.
fn r1_waiting(taken: u8, served: u8) -> (w: u8)
    ensures
        w == waiting(taken, served),
{
    // ? let bad: u8 = taken - served;
    // ? return if taken >= served { taken - served } else { 0 };
    taken.wrapping_sub(served)
}

// R2 · a `Ghost(t): Ghost<nat>` parameter with `requires served == t % 256` changes the CONTEXT:
// the spec value t (the count that never wraps) and its link to the u8 that does are known in
// the body. Exec code cannot read t; it is there for the ensures. `wrapping_add` then keeps the
// link: served + 1 mod 256 is (t + 1) % 256.
fn r2_call_next(served: u8, Ghost(t): Ghost<nat>) -> (s: u8)
    requires
        served == t % 256,  // ◀ R2
    ensures
        s == (t + 1) % 256,
{
    // ? return served + 1;
    served.wrapping_add(1)
}

// R3 · `%` by a literal changes the CONTEXT: x % 4 is known to be in [0, 4), and the verifier
// reduces (t % 256) % 4 to t % 4 by itself, because 4 divides 256. So the u8 count mod SEATS is
// the place of the never-wrapping count.
fn r3_seat(served: u8, Ghost(t): Ghost<nat>) -> (p: usize)
    requires
        served == t % 256,
    ensures
        p == place(t, 0),
        p < 4,
{
    // ? assert((t % 256) % 4 == t % 4);
    (served % SEATS) as usize
}

// R4 · in a loop, the invariant `cur == (t + i) % 256` changes the GOAL LIST: it says what the
// running u8 is after i steps, in terms of the ghost count. Each pass's wrapping_add keeps it
// (R2), and after the loop it gives the ensures at i == k.
fn r4_call_k(served: u8, k: u8, Ghost(t): Ghost<nat>) -> (s: u8)
    requires
        served == t % 256,
    ensures
        s == (t + k) % 256,
{
    let mut cur: u8 = served;
    for i in 0..k
        invariant
            cur == (t + i) % 256,  // ◀ R4
    {
        // ? assert(cur % 4 == place(t, i as int));
        cur = cur.wrapping_add(1);
    }
    cur
}

// R5 · `assert(P(w));` before a return whose ensures is `exists|k| … P(k)` changes the CONTEXT:
// it puts the witness w in front of the verifier. The exec code read table[cur % 4], a term that
// does not mention place(t, 0); the ensures talks about place(t, k), so the verifier does not try
// k == 0 by itself.
fn r5_someone_seated(table: &Vec<u32>, served: u8, Ghost(t): Ghost<nat>) -> (b: bool)
    requires
        table.len() == SEATS,
        served == t % 256,
    ensures
        b ==> exists|k: int| 0 <= k < SEATS && table[place(t, k)] > 0,
{
    if table[(served % SEATS) as usize] > 0 {
        assert(table[place(t, 0)] > 0);  // ◀ R5
        return true;
    }
    false
}

// R6 · an ensures `match r { Ok((a, b)) => …, Err(e) => … }` on a `Result` with a pair payload
// changes the GOAL LIST: each return proves only the arm of the value it returns, with the pair
// pattern naming the two parts. Error values are compared with `==` in spec code.
fn r6_row_col(x: u8) -> (r: Result<(u8, u8), DeskErr>)
    ensures
        match r {
            Ok((row, col)) => x < 200 && row == x / 4 && col == x % 4,
            Err(e) => e == DeskErr::Full && x >= 200,
        },
{
    if x >= 200 { return Err(DeskErr::Full); }  // ◀ R6
    // ? return Ok((x % 4, x / 4));
    Ok((x / 4, x % 4))
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R4 + R6: call every waiting customer, or refuse if more wait than there are
//   SEATS. Count the waiting with wrapping_sub and reject more than SEATS (R1, R6's Err arm);
//   walk a running u8 cur that tracks t + i (R2, R4); return the pair (the new served, the place
//   the next customer gets), R6's Ok arm.
fn w1_call_all(taken: u8, served: u8, Ghost(t): Ghost<nat>) -> (r: Result<(u8, usize), DeskErr>)
    requires
        served == t % 256,
    ensures
        match r {
            Ok((s, p)) => waiting(taken, served) <= SEATS
                && s == (t + waiting(taken, served)) % 256
                && p == place(t, waiting(taken, served)),
            Err(e) => e == DeskErr::Full && waiting(taken, served) > SEATS,
        },
{
    let w = taken.wrapping_sub(served);
    if w > SEATS { return Err(DeskErr::Full); }  // ◀ W1
    let mut cur: u8 = served;
    for i in 0..w
        invariant
            cur == (t + i) % 256,  // ◀ W1
    {
        cur = cur.wrapping_add(1);
    }
    // ? assert(w == waiting(taken, served));
    Ok((cur, (cur % SEATS) as usize))
}

} // verus!
