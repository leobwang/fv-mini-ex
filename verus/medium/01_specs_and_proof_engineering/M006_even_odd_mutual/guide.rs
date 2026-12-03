/* Guide for M006 (Even/odd mutual recursion).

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
  - From a terminal: `tools/check-file verus/medium/01_specs_and_proof_engineering/M006_even_odd_mutual/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M006` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no parity).
Assumed: Verus basics (spec fn, proof fn, fn, requires/ensures, assert, nat and `as nat`, a while
  loop with invariant and decreases).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// dbl(n) = 2 * n, defined by recursion: dbl(n) is dbl(n - 1) + 2.
pub open spec fn dbl(n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else { dbl((n - 1) as nat) + 2 }
}

// ping and pong call EACH OTHER (mutual recursion): ping(n) is pong(n - 1) + 1, and pong(n) is
// ping(n - 1) + 1. Both are 0 at 0, so both equal n.
pub open spec fn ping(n: nat) -> nat
    decreases n,  // ◀ R2
{
    if n == 0 { 0 } else { pong((n - 1) as nat) + 1 }
}

pub open spec fn pong(n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else { ping((n - 1) as nat) + 1 }
}

// ==== Part R ==================================================================================

// R1 · a proof fn that calls itself on a smaller argument is a proof BY INDUCTION. The call
// changes the CONTEXT: its ensures at n - 1 (the induction hypothesis) become known. `decreases n`
// changes the GOAL LIST: every recursive call must make n smaller, so the call sits under
// `if n > 0` (at n == 0, `(n - 1) as nat` is 0 again). Without the call, dbl(n) unfolds only to
// dbl(n - 1) + 2, and nothing is known about dbl(n - 1).
proof fn r1_induction(n: nat)
    ensures
        dbl(n) == 2 * n,
    decreases n,  // ◀ R1
{
    // ? r1_induction((n - 1) as nat);
    if n > 0 {
        // ? assert(dbl((n - 1) as nat) == 2 * (n - 1));
        r1_induction((n - 1) as nat);  // ◀ R1
    }
}

// R2 · mutually recursive spec fns: each carries `decreases n`, and Verus checks the group's
// termination together (each call from one to the other must make n smaller). In a proof each
// function of the group unfolds ONCE per use (fuel 1): ping(n + 1) unfolds to pong(n) + 1 and that
// to ping(n - 1) + 2, but that ping is not unfolded again. So ping(1) == 1 is known and
// ping(2) == 2 is not: a fact for every n needs induction (R1, R3).
proof fn r2_unfold(n: nat)
    requires
        n > 0,
{
    // ? assert(ping(n) == pong((n - 1) as nat) + 1);
    // ? assert(ping(1) == 1);
    // ? assert(ping(2) == 2);
    // ? assert(ping(n + 1) == ping((n - 1) as nat) + 2);
}

// R3 · SIMULTANEOUS induction: when ping(n) needs a fact about pong(n - 1) and pong(n) one about
// ping(n - 1), one lemma ensures BOTH facts. The recursive call then changes the CONTEXT by both
// facts at n - 1, and each fact at n uses the other one. A lemma about ping alone, with a call on
// n - 1, has only ping(n - 1) in its induction hypothesis, which ping(n) does not mention after
// unfolding. (A call on n - 2 does verify: two unfoldings take ping(n) to ping(n - 2) + 2, as the
// R2 probe on ping(n + 1) shows.)
proof fn r3_both(n: nat)
    ensures
        ping(n) == n,
        pong(n) == n,  // ◀ R3
    decreases n,
{
    if n > 0 {
        r3_both((n - 1) as nat);  // ◀ R3
        // ? assert(pong((n - 1) as nat) == n - 1);
    }
}

// R4 · `proof { l(x); }` inside an exec fn changes the CONTEXT of the exec code: a lemma's ensures
// at x become known for the lines after it (its requires at x become a goal). Exec code cannot call
// a proof fn directly; the proof block is the bridge. Here the lemma links dbl to a closed form
// that the exec code can compute.
fn r4_exec(n: u32) -> (r: u64)
    ensures
        r == dbl(n as nat),
{
    // ? assert(dbl(n as nat) == 2 * n);
    proof { r1_induction(n as nat); }  // ◀ R4
    n as u64 * 2
}

// R5 · a loop invariant can name a recursive spec fn: `r == ping(i as nat)` says what the loop has
// computed so far. It changes the GOAL LIST: the invariant must hold again after each pass, at
// i + 1. ping(i + 1) unfolds to pong(i) + 1 (R2), and the invariant says nothing about pong(i), so
// the pass calls a lemma (R4) whose ensures at i link pong(i) to ping(i). Without the invariant line,
// nothing about r survives the loop. (`r <= i` only keeps `r + 1` in range.)
fn r5_loop(n: u32) -> (r: u64)
    ensures
        r == ping(n as nat),
{
    let mut r: u64 = 0;
    let mut i: u32 = 0;
    while i < n
        invariant
            i <= n,
            r <= i,
            r == ping(i as nat),  // ◀ R5
        decreases n - i,
    {
        // ? assert(ping((i + 1) as nat) == pong(i as nat) + 1);
        // ? assert(pong(i as nat) == r);
        proof { r3_both(i as nat); }  // ◀ R5
        r = r + 1;
        i = i + 1;
    }
    r
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 on ONE fact that mentions both functions: ping(n) == pong(n). Unfolding turns
// ping(n) into pong(n - 1) + 1 and pong(n) into ping(n - 1) + 1, so the fact at n is the fact at
// n - 1 read the other way round, and the one recursive call supplies it.
proof fn w1_same(n: nat)
    ensures
        ping(n) == pong(n),
    decreases n,
{
    if n > 0 {
        // ? assert(pong(n) == ping((n - 1) as nat) + 1);
        // ? assert(pong((n - 1) as nat) == ping((n - 1) as nat));
        w1_same((n - 1) as nat);  // ◀ W1
    }
}

// W2 · R1 on the SECOND argument (a stays fixed, b goes down), plus calls of another lemma (W1)
// where the unfolding needs a link. ping(a + b) unfolds to pong(a + b - 1) + 1, and ping(b) to
// pong(b - 1) + 1, but the induction hypothesis speaks of ping(a + b - 1) and ping(b - 1): w1_same
// at those two points links them. A lemma call adds its ensures at its argument, whichever lemma
// it is.
proof fn w2_add(a: nat, b: nat)
    ensures
        ping(a + b) == ping(a) + ping(b),
    decreases b,  // ◀ W2
{
    if b > 0 {
        w2_add(a, (b - 1) as nat);  // ◀ W2
        w1_same((a + b - 1) as nat);  // ◀ W2
        w1_same((b - 1) as nat);  // ◀ W2
    }
}

} // verus!
