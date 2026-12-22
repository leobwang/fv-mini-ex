/* Guide for M280 (Unbiased bounded draw by rejection).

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
  - From a terminal: `tools/check-file verus/medium/23_simulation_engine_kernels/M280_rejection_draw_below/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M280` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on an object that is not the exercise's (a lamp that fades, no random numbers).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, Option, Vec, spec fn, proof fn,
int arithmetic in spec code, forall/exists), and a spec fn that is a k-fold iterate (E149).
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_multiples_basic, lemma_mod_sub_multiples_vanish};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A lamp that fades: in every tick its brightness b loses a quarter, rounded down.
struct Lamp {
    b: u32,
}

spec fn dim(b: u32) -> u32 {
    (b - b / 4) as u32
}

// the brightness after k ticks, starting from b0
spec fn level(b0: u32, k: nat) -> u32
    decreases k,
{
    if k == 0 { b0 } else { dim(level(b0, (k - 1) as nat)) }
}

// after k ticks the lamp is darker than limit
spec fn dark_at(b0: u32, limit: u32, k: nat) -> bool {
    level(b0, k) < limit
}

fn tick(l: &mut Lamp)
    ensures
        final(l).b == dim(old(l).b),
{
    l.b = l.b - l.b / 4;
}

// ==== Part R ==================================================================================

// R1 · `x.wrapping_sub(y)` changes the GOAL LIST and the CONTEXT: unlike `x - y` it has no overflow
// goal, and its value is known: x - y when that is >= 0, otherwise x - y plus 2^(number of bits).
// Here a dial with 256 positions is at p and turns back by d, past 0.
fn r1_dial(p: u8, d: u8) -> (r: u8)
    requires
        p < d,
    ensures
        r == 256 + p - d,
{
    let mut r = p;
    // ? let bad = p - d;
    r = r.wrapping_sub(d);  // ◀ R1
    // ? assert(r == p - d);
    r
}

// R2 · `lemma_mod_sub_multiples_vanish(b, m);` changes the CONTEXT: the remainder modulo m does not
// change when m is taken away once. For a variable m the verifier knows little more than
// 0 <= b % m < m; this fact, like most others about `%`, comes from a lemma. A clock face with m
// hours is an example.
proof fn r2_one_turn_back(b: int, m: int)
    requires
        m > 0,
    ensures
        (b - m) % m == b % m,
{
    // ? assert(0 <= b % m < m);
    // ? assert((b - m) % m == b % m);
    lemma_mod_sub_multiples_vanish(b, m);  // ◀ R2
}

// R3 · an invariant `state == iterate(start, i as nat)` changes the GOAL LIST: it is proved at i = 0
// and kept by one pass, and at i = n it is the postcondition. The verifier unfolds the iterate by
// one step without help, because the body does exactly that step. `old(l)` is the lamp at the start
// of the function.
fn r3_fade(l: &mut Lamp, n: u32)
    ensures
        final(l).b == level(old(l).b, n as nat),
{
    for i in 0..n
        invariant
            l.b == level(old(l).b, i as nat),  // ◀ R3
    {
        tick(l);
        // ? assert(l.b == level(old(l).b, (i + 1) as nat));
    }
}

// R4 · an invariant `forall|k: int| 0 <= k < i ==> P(k)` changes the CONTEXT: it is the loop's memory of
// the passes that did not return. The branch not taken adds P(i). What a variable computed before the
// loop stands for (here top) is forgotten too, like the `requires`: restate it.
fn r4_all_below(v: &Vec<u32>, m: u32) -> (r: bool)
    requires
        m >= 1,
    ensures
        r ==> forall|k: int| 0 <= k < v.len() ==> v[k] < m,
{
    let top = m - 1;
    for i in 0..v.len()
        invariant
            top == m - 1,  // ◀ R4
            forall|k: int| 0 <= k < i ==> v[k] < m,  // ◀ R4
    {
        if v[i] > top {
            return false;
        }
        // ? assert(v[i as int] < m);
    }
    true
}

// R5 · `assert(P(w));` just before a `return` changes the CONTEXT: P(w) is known, and it proves a
// postcondition `exists|k| P(k)`. The verifier does not search for the witness w. It has to see the
// term marked `#[trigger]`, here dark_at(…, w), and the fact written out does not contain it.
fn r5_gets_dark(l: &mut Lamp, limit: u32, n: u32) -> (r: bool)
    ensures
        r ==> exists|k: nat| k <= n && #[trigger] dark_at(old(l).b, limit, k),
{
    for i in 0..n
        invariant
            l.b == level(old(l).b, i as nat),
    {
        if l.b < limit {
            // ? assert(level(old(l).b, i as nat) < limit);
            // ? assert(dark_at(old(l).b, limit, n as nat));
            assert(dark_at(old(l).b, limit, i as nat));  // ◀ R5
            return true;
        }
        tick(l);
    }
    false
}

// R6 · `lemma_fundamental_div_mod(b, m);` changes the CONTEXT: b == m * (b / m) + b % m. It connects
// `/` and `%`; for a variable m the verifier does not use this equation by itself. Here b eggs go
// into boxes of m: the full boxes hold no more eggs than there are.
proof fn r6_full_boxes(b: int, m: int)
    requires
        b >= 0,
        m > 0,
    ensures
        m * (b / m) <= b,
{
    lemma_fundamental_div_mod(b, m);  // ◀ R6
    // ? assert(b - m * (b / m) == b % m);
}

// R7 · `lemma_mod_multiples_basic(q, m);` changes the CONTEXT: (q * m) % m == 0. The first argument
// is the factor, the second the modulus. Here q full boxes of m eggs, sorted into boxes of m again,
// leave no egg over.
proof fn r7_no_egg_over(q: int, m: int)
    requires
        m > 0,
    ensures
        (q * m) % m == 0,
{
    // ? assert((q * m) % m == 0);
    lemma_mod_multiples_basic(q, m);  // ◀ R7
}

// ==== Part W ==================================================================================

// W1 · R3 + R4: the first tick at which the lamp is dark, looking at most n times. The result is the
// number of that tick, so the postcondition needs no `exists`. The loop looks BEFORE it ticks: in
// pass i the lamp has made i ticks. The lamp stays as it was when the search stopped.
fn w1_first_dark(l: &mut Lamp, limit: u32, n: u32) -> (r: Option<u32>)
    ensures
        match r {
            Some(k) => {
                &&& k < n
                &&& final(l).b == level(old(l).b, k as nat)
                &&& final(l).b < limit
                &&& forall|j: nat| j < k ==> #[trigger] level(old(l).b, j) >= limit
            },
            None => {
                &&& final(l).b == level(old(l).b, n as nat)
                &&& forall|j: nat| j < n ==> #[trigger] level(old(l).b, j) >= limit
            },
        },
{
    for i in 0..n
        invariant
            l.b == level(old(l).b, i as nat),  // ◀ W1
            forall|j: nat| j < i ==> #[trigger] level(old(l).b, j) >= limit,  // ◀ W1
    {
        if l.b < limit {
            return Some(i);
        }
        tick(l);
        // ? assert(level(old(l).b, i as nat) >= limit);
    }
    None
}

} // verus!
