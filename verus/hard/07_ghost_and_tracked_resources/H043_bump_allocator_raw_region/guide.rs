/* Guide for H043 (Bump allocator over a raw region with marks).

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
  - From a terminal: `tools/check-file verus/hard/07_ghost_and_tracked_resources/H043_bump_allocator_raw_region/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H043` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Bump, no align_up, no
marks; the Spool is cut from its far end).
Assumed: Verus basics (fn, proof fn, requires/ensures, int/nat and `as`, exec overflow checks)
and E071, M086, M087, M091 (tracked values, `let tracked`, Tracked fields and wf, PointsToRaw
split/join/empty/is_range, Set::range).
*/
use vstd::prelude::*;
use vstd::raw_ptr::{PointsToRaw, Provenance};
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_div_multiples_vanish_fancy, lemma_mod_multiples_basic};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Spool is a reel of ribbon, modeled as a raw region: the addresses [from, to) are still on
// the reel, and `left` is the tracked permission for exactly those addresses. ok() says the two
// agree. In M091 the permissions were parameters; here one sits in a field of an exec struct.
struct Spool {
    from: usize,
    to: usize,
    left: Tracked<PointsToRaw>,
}

impl Spool {
    spec fn ok(&self) -> bool {
        &&& self.from <= self.to
        &&& self.left@.is_range(self.from as int, self.to - self.from)
    }
}

// ==== Part R ==================================================================================

// R1 · `vstd::modes::tracked_swap(a, b)` changes the CONTEXT: afterwards *a holds b's old value
// and *b holds a's. It is the way to get a tracked value out from behind `&mut`: a by-value
// move (`*slot`) is E0507, so swap a replacement in. It is not in the prelude: call it by its
// full path, inside proof code.
proof fn r1_exchange(tracked slot: &mut PointsToRaw, tracked fresh: PointsToRaw) -> (tracked was: PointsToRaw)
    ensures
        was == *old(slot),
        *final(slot) == fresh,
{
    let tracked mut q = fresh;
    vstd::modes::tracked_swap(slot, &mut q);  // ◀ R1
    // ? assert(q.dom() == old(slot).dom());
    q
}

// R2 · `s.left.borrow_mut()` (on a Tracked field of a struct behind &mut) changes the CONTEXT:
// it lends the tracked value in the field to a `tracked &mut` parameter of a proof fn, in
// proof code, and afterwards s.left@ is the changed value. The value stays in the field: it is
// lent, not moved out.
fn r2_trade(s: &mut Spool, Tracked(p): Tracked<PointsToRaw>) -> (out: Tracked<PointsToRaw>)
    ensures
        out@ == old(s).left@,
        final(s).left@ == p,
{
    let tracked mut q = p;
    proof {
        vstd::modes::tracked_swap(s.left.borrow_mut(), &mut q);  // ◀ R2
    }
    // ? assert(s.left@ == p);
    Tracked(q)
}

// R3 · `s.left = Tracked(v);` changes the CONTEXT: s.left@ == v afterwards. A tracked value
// owned by the function goes into the field; whatever was there before is dropped, which
// Verus allows (tracked values are affine). Exec fields change by plain assignment, so ok()
// may be false in between and must hold again at the end.
fn r3_rewind(s: &mut Spool, Tracked(p): Tracked<PointsToRaw>, f: usize, t: usize)
    requires
        f <= t,
        p.is_range(f as int, t - f),
    ensures
        final(s).ok(),
        final(s).from == f,
        final(s).to == t,
{
    s.from = f;
    s.to = t;
    // ? assert(s.ok());
    s.left = Tracked(p);  // ◀ R3
}

// R4 · `lemma_fundamental_div_mod(x, d)` (d != 0) changes the CONTEXT: x == d * (x / d) + x % d.
// For a divisor that is a variable, the verifier knows only bounds on x / d and x % d; this
// equation ties them to x.
proof fn r4_round_trip(x: int, d: int)
    requires
        0 <= x,
        1 <= d,
    ensures
        d * (x / d) <= x,
{
    lemma_fundamental_div_mod(x, d);  // ◀ R4
    // ? assert(x - x % d == d * (x / d));
}

// R5 · `lemma_div_multiples_vanish_fancy(q, b, d)` (0 < d, 0 <= b < d) changes the CONTEXT:
// (d * q + b) / d == q. Its fact is about that exact term: a division written another way (q * d
// in place of d * q) is a different term to the verifier, so first make the term you have look
// like (d * q + b) / d.
proof fn r5_exact(q: int, d: int)
    requires
        0 <= q,
        2 <= d,
    ensures
        (d * q + 1) / d == q,
{
    lemma_div_multiples_vanish_fancy(q, 1, d);  // ◀ R5
    // ? assert((q * d + 1) / d == q);
}

// R6 · `assert(F) by (nonlinear_arith) requires A;` changes the CONTEXT: F is known afterwards.
// It proves F from A alone, with nonlinear reasoning (distributing and reordering products) that
// the verifier does not do by itself. The function's requires are not visible inside: what F
// needs goes in A.
proof fn r6_regroup(y: int, q: int, d: int)
    requires
        y == d * q + d + 3,
    ensures
        y == d * (q + 1) + 3,
{
    assert(y == d * (q + 1) + 3) by (nonlinear_arith) requires y == d * q + d + 3;  // ◀ R6
    // ? assert(y == d * (q + 1) + 3) by (nonlinear_arith);
}

// R7 · `lemma_mod_multiples_basic(k, d)` (d > 0) changes the CONTEXT: (k * d) % d == 0. A
// multiple of a variable is not known to leave remainder 0 without it.
proof fn r7_no_remainder(k: int, d: int)
    requires
        1 <= d,
    ensures
        (k * d) % d == 0,
{
    lemma_mod_multiples_basic(k, d);  // ◀ R7
}

// R8 · a size test written as a subtraction changes the GOAL LIST: `used + n <= cap` adds the
// overflow goal used + n <= usize::MAX, which nothing gives for an arbitrary n. `n <= cap - used`
// asks the same question with no overflow: its subtraction needs only used <= cap.
fn r8_room(used: usize, cap: usize, n: usize) -> (fits: bool)
    requires
        used <= cap,  // ◀ R8
    ensures
        fits == (used + n <= cap),
{
    // ? let bad = used + n <= cap;
    n <= cap - used
}

// R9 · a result `Option<(usize, Tracked<PointsToRaw>)>` changes the CONTEXT of the caller only
// through its ensures: `r is Some` and `r matches Some((a, t)) ==> P(a, t)` (t@ is the
// permission). The caller matches on `Some((a, t))` and unwraps with `let Tracked(c) = t;`: a
// `Tracked(c)` pattern inside the tuple pattern is E0532. The callee builds the result as
// `Some((a, Tracked(c)))`.
fn r9_upper_half(k: usize, Tracked(p): Tracked<PointsToRaw>) -> (r: Option<(usize, Tracked<PointsToRaw>)>)
    requires
        p.is_range(k as int, 16),
        k + 16 <= usize::MAX,
    ensures
        r is Some,  // ◀ R9
        r matches Some((a, t)) ==> a == k + 8 && t@.is_range(a as int, 8),  // ◀ R9
{
    let tracked (lo, hi) = p.split(Set::range(k as int, k + 8));
    Some((k + 8, Tracked(hi)))
}

fn r9_caller(k: usize, Tracked(p): Tracked<PointsToRaw>) -> (ok: bool)
    requires
        p.is_range(k as int, 16),
        k + 16 <= usize::MAX,
    ensures
        ok,
{
    match r9_upper_half(k, Tracked(p)) {
        None => false,
        Some((a, t)) => {
            let Tracked(c) = t;
            // ? assert(c.dom().contains(a + 7));
            // ? assert(c.dom().contains(k as int));
            a > k
        },
    }
}

// ==== Part W ==================================================================================

// W1 · R2 + R1 + R3: snip n bytes off the FAR end of a Spool. The permission in s.left cannot be
// split where it sits (split takes it by value): swap it out against a blank (R2, R1), split off
// [to - n, to) (M091), put the rest back (R3), and move `to` down. The test n <= to - from in
// the requires is the R8 shape.
fn w1_snip(s: &mut Spool, n: usize) -> (piece: Tracked<PointsToRaw>)
    requires
        old(s).ok(),
        n <= old(s).to - old(s).from,
    ensures
        final(s).ok(),
        final(s).from == old(s).from,
        final(s).to == old(s).to - n,
        piece@.is_range(final(s).to as int, n as int),
{
    let cut = s.to - n;
    let tracked mut all = PointsToRaw::empty(s.left@.provenance());
    proof {
        vstd::modes::tracked_swap(s.left.borrow_mut(), &mut all);  // ◀ W1
    }
    let tracked (piece, keep) = all.split(Set::range(cut as int, s.to as int));
    s.left = Tracked(keep);  // ◀ W1
    s.to = cut;
    Tracked(piece)
}

// W2 · R4 + R6 + R7: rounding DOWN to a multiple of d. x / d * d is a multiple of d (R7), at most
// x and more than x - d (R4, with the product reordered by R6 so that R4's term appears).
proof fn w2_round_down(x: int, d: int)
    requires
        0 <= x,
        1 <= d,
    ensures
        (x / d * d) % d == 0,
        x - d < x / d * d <= x,
{
    lemma_fundamental_div_mod(x, d);  // ◀ W2
    assert(x / d * d == d * (x / d)) by (nonlinear_arith);  // ◀ W2
    lemma_mod_multiples_basic(x / d, d);  // ◀ W2
}

} // verus!
