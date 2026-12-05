/* Guide for H114 (LRU has no Belady anomaly).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet).
  - When a postcondition fails, the ✔/✘ tree under the error (--expand-errors) shows which part
    the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/17_memory_hierarchy/H114_lru_no_belady_anomaly/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H114` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (a log of ticket
numbers, newest first: no LRU, no erase, no trunc).
Part W: the entries combined, on the same objects, in the shape of the exercise's run lemma.
Assumed: Verus basics (spec fn with decreases, proof fn, requires/ensures, assert), Seq,
seq![..] literals and s.drop_first(), E132 (a state threaded through a recursion over a trace).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A log is a Seq of ticket numbers (nat), newest first. Every recursion below peels the FRONT:
// f(s) is defined from s[0] and f(s.drop_first()).

// seen(s, p): ticket p is in the log s.
pub open spec fn seen(s: Seq<nat>, p: nat) -> bool
    decreases s.len(),
{
    s.len() > 0 && (s[0] == p || seen(s.drop_first(), p))
}

// fits(s, k): every ticket in s is below k.
pub open spec fn fits(s: Seq<nat>, k: nat) -> bool
    decreases s.len(),
{
    s.len() == 0 || (s[0] < k && fits(s.drop_first(), k))
}

// nodup(s): no ticket occurs twice.
pub open spec fn nodup(s: Seq<nat>) -> bool
    decreases s.len(),
{
    s.len() == 0 || (!seen(s.drop_first(), s[0]) && nodup(s.drop_first()))
}

// below(s, k): the tickets of s that are below k, in order.
pub open spec fn below(s: Seq<nat>, k: nat) -> Seq<nat>
    decreases s.len(),
{
    if s.len() == 0 {
        s
    } else if s[0] < k {
        seq![s[0]] + below(s.drop_first(), k)
    } else {
        below(s.drop_first(), k)
    }
}

// skip(s, n): s without its first n tickets.
pub open spec fn skip(s: Seq<nat>, n: nat) -> Seq<nat>
    decreases s.len(),
{
    if s.len() == 0 || n == 0 { s } else { skip(s.drop_first(), (n - 1) as nat) }
}

// tally(t, a): a running total that starts at a and adds the tickets of t, front first.
pub open spec fn tally(t: Seq<nat>, a: nat) -> nat
    decreases t.len(),
{
    if t.len() == 0 { a } else { tally(t.drop_first(), a + t[0]) }
}

// A log that records only tickets below k: log_step puts x in front when x < k. log_run replays
// a trace t onto the log s; log_hits counts the tickets of t already in the log when they come.
pub open spec fn log_step(s: Seq<nat>, x: nat, k: nat) -> Seq<nat> {
    if x < k { seq![x] + s } else { s }
}

pub open spec fn log_run(t: Seq<nat>, k: nat, s: Seq<nat>) -> Seq<nat>
    decreases t.len(),
{
    if t.len() == 0 { s } else { log_run(t.drop_first(), k, log_step(s, t[0], k)) }
}

pub open spec fn log_hits(t: Seq<nat>, k: nat, s: Seq<nat>) -> nat
    decreases t.len(),
{
    if t.len() == 0 {
        0
    } else {
        (if seen(s, t[0]) { 1nat } else { 0nat }) + log_hits(t.drop_first(), k, log_step(s, t[0], k))
    }
}

// A proved helper (R1 + R2 inside), used by R3, R7 and W1: a ticket of below(s, k) is in s.
proof fn seen_below(s: Seq<nat>, k: nat, y: nat)
    ensures
        seen(below(s, k), y) ==> seen(s, y),
    decreases s.len(),
{
    if s.len() > 0 {
        seen_below(s.drop_first(), k, y);
        assert((seq![s[0]] + below(s.drop_first(), k)).drop_first() =~= below(s.drop_first(), k));
    }
}

// ==== Part R ==================================================================================

// R1 · an induction lemma on a front-peeling recursion changes the CONTEXT: with
// `decreases s.len()`, the call r1_fits_up(s.drop_first(), k) is allowed (the Seq is shorter)
// and adds its ensures for the tail, fits(s.drop_first(), k + 1). The verifier unfolds fits(s, ..)
// one level by itself, so the tail fact is all it lacks. Without the call it knows nothing about
// the tail at k + 1: a fact about every Seq needs the induction.
proof fn r1_fits_up(s: Seq<nat>, k: nat)
    requires
        fits(s, k),
    ensures
        fits(s, k + 1),
    decreases s.len(),
{
    // ? assert(fits(s.drop_first(), k + 1));
    if s.len() > 0 {
        r1_fits_up(s.drop_first(), k);  // ◀ R1
    }
}

// R2 · `assert((seq![a] + r).drop_first() =~= r);` changes the CONTEXT. A front-peeling fn
// applied to seq![a] + r unfolds into (seq![a] + r)[0], which the verifier knows is a, and
// f((seq![a] + r).drop_first()), which it does NOT see is f(r): the two Seqs are equal only
// element by element. `=~=` asks for that comparison; afterwards the unfolding reaches r.
proof fn r2_unfold(a: nat, r: Seq<nat>, k: nat)
    requires
        a < k,
        fits(r, k),
    ensures
        fits(seq![a] + r, k),
{
    // ? assert((seq![a] + r)[0] == a);
    assert((seq![a] + r).drop_first() =~= r);  // ◀ R2
}

// R3 · a lemma call at the element you need changes the CONTEXT. The goal is
// nodup(below(s, k)). When s[0] < k, below(s, k) is s[0] followed by below(r, k), so the goal
// asks whether s[0] is still in below(r, k): it must not be. The call seen_below(r, k, s[0]),
// with the extra argument set to s[0], gives seen(below(r, k), s[0]) ==> seen(r, s[0]); the
// requires nodup(s) says the right side is false, so the left side is too (the implication read
// backwards). A recursive lemma can call itself the same way, at y = s[0] instead of its own y.
proof fn r3_nodup_below(s: Seq<nat>, k: nat)
    requires
        nodup(s),
    ensures
        nodup(below(s, k)),
    decreases s.len(),
{
    if s.len() > 0 {
        let r = s.drop_first();
        r3_nodup_below(r, k);
        assert((seq![s[0]] + below(r, k)).drop_first() =~= below(r, k));
        seen_below(r, k, s[0]);  // ◀ R3
    }
}

// R4 · a recursion that shrinks a nat argument as well changes the CONTEXT the same way as R1,
// with the nat argument stepped down too: (n - 1) as nat. `n - 1` is an int in spec code; under
// the guard n > 0 the cast keeps its value. The call's arguments must match the fn's own
// recursion (skip(s, n) is defined from skip(s.drop_first(), n - 1)), or the facts do not meet.
proof fn r4_fits_skip(s: Seq<nat>, n: nat, k: nat)
    requires
        fits(s, k),
    ensures
        fits(skip(s, n), k),
    decreases s.len(),
{
    if s.len() > 0 && n > 0 {
        // ? assert(skip(s, n) == skip(s.drop_first(), (n - 1) as nat));
        r4_fits_skip(s.drop_first(), (n - 1) as nat, k);  // ◀ R4
    }
}

// R5 · generalizing the start state changes the GOAL. tally(t, 0) unfolds to
// tally(t.drop_first(), t[0]): the tail starts from t[0], not 0, so an induction on the
// statement about 0 has no usable hypothesis. State the lemma for any start a (and a shift d),
// let the recursive call pass the next start a + t[0], and get the special case with one call.
proof fn r5_tally_shift(t: Seq<nat>, a: nat, d: nat)
    ensures
        tally(t, a) + d == tally(t, a + d),
    decreases t.len(),
{
    if t.len() > 0 {
        r5_tally_shift(t.drop_first(), a + t[0], d);  // ◀ R5
    }
}

proof fn r5_tally_from_zero(t: Seq<nat>)
    ensures
        tally(t, 0) + 5 == tally(t, 5),
{
    r5_tally_shift(t, 0, 5);  // ◀ R5
}

// R6 · a `requires` on the recursive call changes the GOAL LIST: the call is a goal, its
// requires at the NEXT state ("precondition not satisfied" when unknown). Here the next state is
// log_step(s, t[0], k); that it fits needs R2's lemma, called first.
proof fn r6_log_fits(t: Seq<nat>, k: nat, s: Seq<nat>)
    requires
        fits(s, k),
    ensures
        fits(log_run(t, k, s), k),
    decreases t.len(),
{
    if t.len() > 0 {
        // ? assert(fits(log_step(s, t[0], k), k));
        if t[0] < k {
            r2_unfold(t[0], s, k);  // ◀ R6
        }
        r6_log_fits(t.drop_first(), k, log_step(s, t[0], k));
    }
}

// R7 · comparing two counts changes the GOAL to arithmetic on `if` terms. From m <= n the
// verifier proves (if A {1} else {0}) + m <= (if B {1} else {0}) + n by itself once A ==> B is
// known; nothing else is missing. A lemma call supplies A ==> B (a hit on the left is a hit on
// the right).
proof fn r7_hit_count(x: nat, k: nat, s: Seq<nat>, m: nat, n: nat)
    requires
        m <= n,
    ensures
        (if seen(below(s, k), x) { 1nat } else { 0nat }) + m <= (if seen(s, x) { 1nat } else { 0nat }) + n,
{
    // ? assert(seen(below(s, k), x) ==> seen(s, x));
    seen_below(s, k, x);  // ◀ R7
}

// ==== Part W ==================================================================================

// W1 · R2 + R5 + R6 + R7: two logs replay the same trace, one recording tickets below k and one
// below k + 1. If the small log is the big log's tickets below k, that stays true after every
// ticket, and the small log never has more hits. The lemma is stated for any two start states
// related that way (R5); the recursive call at the stepped states has that relation as its
// requires (R6), which unfolds below(seq![x] + big, k) (R2); seen_below gives the hit (R7).
proof fn w1_log_filter(t: Seq<nat>, k: nat, small: Seq<nat>, big: Seq<nat>)
    requires
        small == below(big, k),
    ensures
        log_run(t, k, small) == below(log_run(t, k + 1, big), k),
        log_hits(t, k, small) <= log_hits(t, k + 1, big),
    decreases t.len(),
{
    if t.len() > 0 {
        let x = t[0];
        assert((seq![x] + big).drop_first() =~= big);  // ◀ W1
        seen_below(big, k, x);  // ◀ W1
        w1_log_filter(t.drop_first(), k, log_step(small, x, k), log_step(big, x, k + 1));  // ◀ W1
    }
}

proof fn w1_from_empty(t: Seq<nat>, k: nat)
    ensures
        log_hits(t, k, seq![]) <= log_hits(t, k + 1, seq![]),
{
    w1_log_filter(t, k, seq![], seq![]);  // ◀ W1
}

} // verus!
