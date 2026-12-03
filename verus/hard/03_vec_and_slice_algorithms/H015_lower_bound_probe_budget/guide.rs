/* Guide for H015 (Lower-bound search within a probe budget).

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
  - From a terminal: `tools/check-file verus/hard/03_vec_and_slice_algorithms/H015_lower_bound_probe_budget/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H015` runs every experiment and prints what it says.
  - `tools/guide_sync.py --verify FILE` (or `--folder PATH`) verifies a scratch copy;
    tools/check-file rejects copies. Otherwise the SKELETON's checkpoint experiments edit
    problem.rs in place: undo them afterwards.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no array, no probe, no
halving).
Assumed: Verus basics (fn, requires/ensures, while and for loops with invariants and decreases,
u64/usize, Vec and v@, spec fn, proof fn, proof blocks), `old(v)`/`final(v)` for a `&mut`
parameter, and M043's bisection (the window [lo, hi), its two regions, the midpoint).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// The module meter holds two things whose insides the rest of the file cannot see.
//   Tokens: a ghost allowance with t.count() tokens left; spend(Tracked(t)) uses one up.
//   Log: a list of sensor readings, seen from outside only as log.readings() (a Seq<u64>),
//   through log.size() and log.at(i).
pub mod meter {
    use vstd::prelude::*;

    pub tracked struct Tokens {
        ghost n: nat,
    }

    impl Tokens {
        pub closed spec fn count(&self) -> nat {
            self.n
        }
    }

    pub fn spend(Tracked(t): Tracked<&mut Tokens>)
        requires
            old(t).count() > 0,
        ensures
            final(t).count() == old(t).count() - 1,
    {
        proof {
            t.n = (t.n - 1) as nat;
        }
    }

    pub struct Log {
        entries: Vec<u64>,
    }

    impl Log {
        pub closed spec fn readings(&self) -> Seq<u64> {
            self.entries@
        }

        pub fn size(&self) -> (k: usize)
            ensures
                k == self.readings().len(),
        {
            self.entries.len()
        }

        pub fn at(&self, i: usize) -> (x: u64)
            requires
                i < self.readings().len(),
            ensures
                x == self.readings()[i as int],
        {
            self.entries[i]
        }
    }
}

use meter::{Tokens, Log, spend};

// digits(n) = how many decimal digits n has (0 has none). Like a halving recursion, it calls
// itself on n / 10: digits(n) == 1 + digits(n / 10) for n > 0.
pub open spec fn digits(n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else { 1 + digits(n / 10) }
}

// ==== Part R ==================================================================================

// R1 · a `pub closed spec fn` inside a `mod` changes the CONTEXT outside the module: there
// log.readings() is only a name, its body is unknown, and the field behind it is private. Every
// fact about it comes from the `ensures` of the module's fns: `let n = log.size();` gives
// n == log.readings().len(). A loop forgets that fact (loop isolation), so the invariant restates it.
fn r1_closed(log: &Log) -> (c: usize)
    ensures
        c <= log.readings().len(),
{
    let n = log.size();
    let mut c: usize = 0;
    for i in 0..n
        invariant
            n == log.readings().len(),  // ◀ R1
            c <= i,
    {
        // ? let raw = log.entries[i];
        if log.at(i) > 100 {
            c = c + 1;
        }
    }
    c
}

// R2 · a `Tracked(t): Tracked<&mut Tokens>` parameter is a ghost `&mut`: it costs nothing at run
// time. Passing it on, `spend(Tracked(t))`, adds spend's `requires` on old(t) to the GOAL LIST;
// afterwards t.count() is spend's final(t).count(). In the body `t` is the current value and
// `old(t)` the value at the call. Code outside meter cannot build a Tokens, so it cannot refill t.
fn r2_spend_two(Tracked(t): Tracked<&mut Tokens>)
    requires
        t.count() >= 2,
    ensures
        final(t).count() == old(t).count() - 2,
{
    spend(Tracked(t));
    // ? assert(t.count() == old(t).count() - 1);
    spend(Tracked(t));  // ◀ R2
    // ? proof { let tracked extra = Tokens { n: 5 }; }
}

// R3 · a BUDGET invariant changes the GOAL LIST: "the tokens left pay for the work left",
// t.count() >= (passes still to run). Each pass spends one token and leaves one pass fewer, so
// the invariant is kept, and it gives spend's `t.count() > 0` at every pass.
fn r3_budget(n: u64, Tracked(t): Tracked<&mut Tokens>)
    requires
        t.count() >= n,
{
    let mut i: u64 = 0;
    while i < n
        invariant
            i <= n,
            t.count() >= n - i,  // ◀ R3
        decreases n - i,
    {
        spend(Tracked(t));
        i = i + 1;
    }
}

// R4 · a recursive spec fn on nat changes the CONTEXT one level at a time: where digits(n)
// appears and n > 0 is known, digits(n) == 1 + digits(n / 10) is known. digits(n / 10) stays
// folded until a line mentions it, so a second level needs an assert that names it.
proof fn r4_unfold(n: nat)
    requires
        n >= 10,
    ensures
        digits(n) >= 2,
{
    // ? assert(digits(n) == 1 + digits(n / 10));
    assert(digits(n / 10) >= 1);  // ◀ R4
}

// R5 · an INDUCTION lemma changes the CONTEXT for every n: a proof fn that calls itself on a
// smaller argument (here n / 10), with `decreases n`, uses the fact for n / 10 to prove it for n.
// The base case (n == 0) unfolds by itself.
proof fn r5_bound(n: nat)
    ensures
        digits(n) <= n,
    decreases n,
{
    if n > 0 {
        r5_bound(n / 10);  // ◀ R5
    }
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 + R4: a loop that drops one decimal digit of y per pass and spends one token,
// with the budget t.count() >= digits(y). One pass turns digits(y) into digits(y / 10) exactly,
// which is the unfolding of R4, so nothing else is needed. A step to anything smaller than
// y / 10 is not covered by the unfolding: see the probe.
fn w1_count_digits(x: u64, Tracked(t): Tracked<&mut Tokens>)
    requires
        t.count() >= digits(x as nat),
{
    let mut y = x;
    while y > 0
        invariant
            t.count() >= digits(y as nat),  // ◀ W1
        decreases y,
    {
        spend(Tracked(t));
        y = y / 10;
        // ? y = y / 2;
    }
}

// W2 · R4 on two levels: n / 100 has at least one digit fewer than n. The ensures unfolds
// digits(n) once; naming digits(n / 10) unfolds it once more.
proof fn w2_drop_two(n: nat)
    requires
        n >= 1,
    ensures
        digits(n / 100) + 1 <= digits(n),
{
    assert(digits(n / 10) >= digits(n / 100));  // ◀ W2
}

// W3 · W1 + W2: drop two digits per pass and spend one token. The new y is y / 100, which the
// one-level unfolding does not cover, so the lemma is called in a proof block before the move.
fn w3_spend_by_hundreds(x: u64, Tracked(t): Tracked<&mut Tokens>)
    requires
        t.count() >= digits(x as nat),
{
    let mut y = x;
    while y > 0
        invariant
            t.count() >= digits(y as nat),
        decreases y,
    {
        proof {
            w2_drop_two(y as nat);  // ◀ W3
        }
        spend(Tracked(t));
        y = y / 100;
    }
}

} // verus!
