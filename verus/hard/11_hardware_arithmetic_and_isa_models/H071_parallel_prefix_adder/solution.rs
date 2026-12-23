// H071 | Kogge-Stone adder at any width | 1-2 h | Seq::new levels, induction on the level number, window span invariant, CLA merge rule, assert forall, =~=, milestones [R34]
// GOAL
//   Bits are a Seq<bool>, least significant bit first. b2n(x) is 1 for true and 0 for false;
//   val(s) = b2n(s[0]) + 2 * val(s without its first bit), val(empty) = 0; pow2(n) = 2^n.
//   full_add(a, b, c) = (sum bit a xor b xor c, carry: at least two of a, b, c true), and
//   ripple(a, b, cin) chains a.len() full adders from bit 0 up and returns (sum bits, carry out),
//   as in M132. A block of bit positions generates (g) when it sends out a carry with carry-in
//   false, and propagates (p) when a carry-in passes through it; GP { g, p } is the pair.
//   comb(hi, lo) is the pair of block lo with block hi above it: g = hi.g || (hi.p && lo.g),
//   p = hi.p && lo.p. pg(a, b) lists the one-position pairs: g = a[i] && b[i], p = a[i] xor b[i].
//   ks(x, k) is the Kogge-Stone prefix network (Kogge and Stone, 1973) after k levels: level k
//   (k >= 1) replaces node i by comb(node i, node i - 2^(k-1)) when i >= 2^(k-1) and keeps it
//   otherwise. scan(x, acc) is the sequential scan: it keeps a running pair, acc at first, puts
//   x[0], x[1], .. above it one at a time, and returns the running pair after each step. Started
//   at { g: false, p: true }, the pair of the empty block, its node i is the pair of positions
//   0..i. ks_carry(a, b, levels, i), the carry into bit i, is false at i = 0 and node i - 1's g
//   after `levels` levels otherwise; at i = a.len() it is the carry out. ks_sum(a, b, levels)
//   has sum bit i = a[i] xor b[i] xor ks_carry(a, b, levels, i).
//   Prove two theorems. ks_is_scan: when 2^levels >= x.len(), the network computes the same
//   prefixes as the sequential scan. ks_adder_correct: for a.len() == b.len() = n and
//   2^levels >= n, the Kogge-Stone sum is the ripple adder's sum with carry-in false, and
//   val(sum) + b2n(carry out) * 2^n == val(a) + val(b). The proof fn comb_assoc (comb is
//   associative, which is why the network may regroup the pairs) is a frozen check, not an
//   exercise: its empty body verifies.
//
// GUIDE
//   Entries R1–R7 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   ks_is_scan and ks_adder_correct each have a SKELETON: the order in which those entries and the
//   milestones are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn b2n(x: bool) -> nat {
    if x { 1 } else { 0 }
}

spec fn val(s: Seq<bool>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { b2n(s[0]) + 2 * val(s.drop_first()) }
}

spec fn pow2(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 2 * pow2((n - 1) as nat) }
}

spec fn full_add(a: bool, b: bool, c: bool) -> (bool, bool) {
    (a ^ b ^ c, (a && b) || (c && (a ^ b)))
}

spec fn ripple(a: Seq<bool>, b: Seq<bool>, cin: bool) -> (Seq<bool>, bool)
    decreases a.len(),
{
    if a.len() == 0 {
        (Seq::empty(), cin)
    } else {
        let (s, c) = full_add(a[0], b[0], cin);
        let (rest, cout) = ripple(a.drop_first(), b.drop_first(), c);
        (seq![s] + rest, cout)
    }
}

struct GP {
    g: bool,
    p: bool,
}

spec fn comb(hi: GP, lo: GP) -> GP {
    GP { g: hi.g || (hi.p && lo.g), p: hi.p && lo.p }
}

// A check, not an exercise: the empty body verifies.
proof fn comb_assoc(u: GP, v: GP, w: GP)
    ensures
        comb(comb(u, v), w) == comb(u, comb(v, w)),
{
}

spec fn scan(x: Seq<GP>, acc: GP) -> Seq<GP>
    decreases x.len(),
{
    if x.len() == 0 {
        Seq::empty()
    } else {
        let t = comb(x[0], acc);
        seq![t] + scan(x.drop_first(), t)
    }
}

spec fn pg(a: Seq<bool>, b: Seq<bool>) -> Seq<GP> {
    Seq::new(a.len(), |i: int| GP { g: a[i] && b[i], p: a[i] ^ b[i] })
}

spec fn ks(x: Seq<GP>, k: nat) -> Seq<GP>
    decreases k,
{
    if k == 0 {
        x
    } else {
        let y = ks(x, (k - 1) as nat);
        let d = pow2((k - 1) as nat);
        Seq::new(y.len(), |i: int| if i >= d { comb(y[i], y[i - d]) } else { y[i] })
    }
}

spec fn ks_carry(a: Seq<bool>, b: Seq<bool>, levels: nat, i: int) -> bool {
    i > 0 && ks(pg(a, b), levels)[i - 1].g
}

spec fn ks_sum(a: Seq<bool>, b: Seq<bool>, levels: nat) -> Seq<bool> {
    Seq::new(a.len(), |i: int| (a[i] ^ b[i]) ^ ks_carry(a, b, levels, i))
}
// END SPEC

/* SKELETON · ks_is_scan
  Work bottom-up through the milestones fold_concat, ks_span and scan_window below the spec;
  ks_is_scan is the last step. fold_comb(s), given there, is the pair of the block s (s[0]
  lowest); the window [lo, hi) of x is the block x.subrange(lo, hi).
  1. ks_len is given with its proof, an induction on the level number k. Read it: ks_span is
     an induction on k too, and steps 3 and 5 call ks_len.                                     R1
  2. fold_concat, the carry-lookahead merge rule: the pair of s followed by t (t above) is
     comb(fold_comb(t), fold_comb(s)). An induction on s; fold_comb peels off the first
     element, so say what s + t drops to. It needs comb's associativity, which is automatic,
     as in the frozen check comb_assoc: no call is needed.                                     R2
  3. ks_span, the span invariant: after k levels node i is the pair of the window of the
     (at most) pow2(k) positions ending at i. An induction on k.
       base: a window of one position. Its unfolding leaves fold_comb of the empty rest
         folded until a line mentions it.                                                      R3
       step: node i is read from a Seq::new built on ks(x, (k - 1) as nat), which needs i
         below that level's length (ks_len). Then the hypothesis at i and, where node i
         combines two nodes (i >= d with d = pow2((k - 1) as nat)), also at i - d.          R4, W1
       step: the two windows are adjacent. Split the window of level k where they meet and
         merge the halves with fold_concat.                                                    R5
  4. scan_window: node i of the scan started at acc is the window [0, i + 1) with acc below
     it. An induction on x in which the running pair changes, as in scan itself (W2's shape).
     Prove the forall node by node. Node 0's window has one position, as in ks_span's base
     case; for i > 0 the window [0, i + 1) of x, without its first element, is a window of
     the tail.                                                                         R3, R6, W2
  5. ks_is_scan: the two sequences have the same length, and node by node both are the window
     [0, i + 1): the network by step 3, since pow2(levels) >= x.len(), the scan by step 4.     R6
  Checkpoints. In ks_is_scan: without ks_len, "postcondition not satisfied" on its ensures;
  without the ks_span call, "assertion failed" on the assert forall; without the scan_window
  call, both. In ks_span: without any one of its steps, "postcondition not satisfied" on its
  ensures. In scan_window: without the window fact, or without the empty rest at i == 0,
  "assertion failed" on its assert forall; without the hypothesis call, or with acc in place of
  the new running pair in it, "postcondition not satisfied" on the length clause and
  "assertion failed" on the assert forall. Try a checkpoint on a copy of this file:
  `tools/check-file <copy>` verifies it as it stands.
*/
// BEGIN SPEC
proof fn ks_is_scan(x: Seq<GP>, levels: nat)
    requires
        pow2(levels) >= x.len(),
    ensures
        ks(x, levels) == scan(x, GP { g: false, p: true }),
// END SPEC
{
    ks_len(x, levels);
    scan_window(x, GP { g: false, p: true });
    assert forall|i: int| 0 <= i < x.len() implies #[trigger] ks(x, levels)[i] == scan(x, GP { g: false, p: true })[i] by {
        // WHY: 2^levels >= x.len(), so node i's window starts at 0: it is the prefix 0..i.
        ks_span(x, levels, i);
    }
}

/* SKELETON · ks_adder_correct
  The milestones ripple_lookahead and ripple_value come first. ks_span, from the first proof,
  is used again. lookahead(s, cin) is the carry out of the block s.
  1. ripple_lookahead, carry = generate of the prefix block: an induction on a in which the
     carry-in changes, as in ripple itself. Relate pg of the tails to pg(a, b). The bit
     clause is a forall, proved bit by bit; each window [0, i) of pg(a, b), without its
     first element, is a window of pg of the tails.                                   R6, R7, W2
  2. ripple_value is M132's theorem: M132's proof works unchanged.
  3. ks_adder_correct: bit by bit, the ripple bit (step 1) against node i - 1 of the network
     (ks_span). Then assert that the two sums are equal: the value clause needs that inside
     val(..). For the carry out, the window of node a.len() - 1 is the whole word: say so
     with =~=. The rest comes from step 2.                                                     R6
  Checkpoints. In ks_adder_correct: without the ks_span call in the per-bit block: "assertion
  failed" on the assert forall. Without the =~= of the two sums, the ks_span call for the
  carry out, or the whole-word =~=: "postcondition not satisfied" on the value clause only.
  In ripple_lookahead: without the pg fact, "postcondition not satisfied" on the carry-out
  clause; without the window fact, "assertion failed" on its assert forall; with cin in place
  of bit 0's carry in the hypothesis call, "postcondition not satisfied" on the length clause
  and "assertion failed" on the assert forall.
*/
// BEGIN SPEC
proof fn ks_adder_correct(a: Seq<bool>, b: Seq<bool>, levels: nat)
    requires
        a.len() == b.len(),
        pow2(levels) >= a.len(),
    ensures
        ks_sum(a, b, levels) == ripple(a, b, false).0,
        val(ks_sum(a, b, levels)) + b2n(ks_carry(a, b, levels, a.len() as int)) * pow2(a.len() as nat)
            == val(a) + val(b),
// END SPEC
{
    let x = pg(a, b);
    let n = a.len() as int;
    ripple_lookahead(a, b, false);
    ripple_value(a, b, false);
    assert forall|i: int| 0 <= i < n implies #[trigger] ks_sum(a, b, levels)[i] == ripple(a, b, false).0[i] by {
        if i > 0 {
            // WHY: 2^levels >= n, so node i - 1's window starts at 0: it is the prefix block below bit i.
            ks_span(x, levels, i - 1);
        }
    }
    // WHY: the ensures' `==` is checked bit by bit, but inside val(..) the two sums must be equal.
    assert(ks_sum(a, b, levels) =~= ripple(a, b, false).0);
    if n > 0 {
        ks_span(x, levels, n - 1);
        // WHY: ks_span gives the window x.subrange(0, n); lookahead in ripple_lookahead is about x.
        assert(x.subrange(0, n) =~= x);
    }
}

// Helpers for the milestones (change them if you like).
// fold_comb(s): the (g, p) pair of the block s, s[0] lowest; the empty block passes its carry-in.
spec fn fold_comb(s: Seq<GP>) -> GP
    decreases s.len(),
{
    if s.len() == 0 { GP { g: false, p: true } } else { comb(fold_comb(s.drop_first()), s[0]) }
}

// lookahead(s, cin): the carry out of the block s for carry-in cin.
spec fn lookahead(s: Seq<GP>, cin: bool) -> bool {
    fold_comb(s).g || (fold_comb(s).p && cin)
}

// ks_len, given with its proof: every level keeps the number of nodes.
proof fn ks_len(x: Seq<GP>, k: nat)
    ensures
        ks(x, k).len() == x.len(),
    decreases k,
{
    if k > 0 {
        ks_len(x, (k - 1) as nat);
    }
}

// MILESTONE (optional: change or delete)
// The carry-lookahead merge rule: block s with block t above it.
proof fn fold_concat(s: Seq<GP>, t: Seq<GP>)
    ensures
        fold_comb(s + t) == comb(fold_comb(t), fold_comb(s)),
    decreases s.len(),
{
    if s.len() > 0 {
        fold_concat(s.drop_first(), t);
        // WHY: fold_comb peels the first element; without this, fold_comb(s + t) does not reach t.
        assert((s + t).drop_first() =~= s.drop_first() + t);
    }
}

// MILESTONE (optional: change or delete)
// The span invariant: after k levels, node i is the pair of the window of the (at most) 2^k
// positions ending at i.
proof fn ks_span(x: Seq<GP>, k: nat, i: int)
    requires
        0 <= i < x.len(),
    ensures
        ks(x, k)[i] == fold_comb(x.subrange(if i + 1 >= pow2(k) { i + 1 - pow2(k) } else { 0int }, i + 1)),
    decreases k,
{
    if k == 0 {
        // WHY: the unfolding of fold_comb on the one-position window leaves this call folded.
        assert(fold_comb(x.subrange(i, i + 1).drop_first()) == GP { g: false, p: true });
    } else {
        let k1 = (k - 1) as nat;
        let d = pow2(k1);
        // WHY: node i of level k is read from a Seq::new of level k - 1's length.
        ks_len(x, k1);
        ks_span(x, k1, i);
        if i >= d {
            ks_span(x, k1, i - d);
            let lo = if i + 1 >= 2 * d { i + 1 - 2 * d } else { 0int };
            fold_concat(x.subrange(lo, i + 1 - d), x.subrange(i + 1 - d, i + 1));
            assert(x.subrange(lo, i + 1) =~= x.subrange(lo, i + 1 - d) + x.subrange(i + 1 - d, i + 1));
        }
    }
}

// MILESTONE (optional: change or delete)
// The sequential scan started at acc: node i is the pair of the block of positions 0..i with a
// block of pair acc below it.
proof fn scan_window(x: Seq<GP>, acc: GP)
    ensures
        scan(x, acc).len() == x.len(),
        forall|i: int| 0 <= i < x.len() ==>
            #[trigger] scan(x, acc)[i] == comb(fold_comb(x.subrange(0, i + 1)), acc),
    decreases x.len(),
{
    if x.len() > 0 {
        // WHY: scan passes the new running pair to the tail, so the hypothesis is at it, not acc.
        scan_window(x.drop_first(), comb(x[0], acc));
        assert forall|i: int| 0 <= i < x.len() implies
            #[trigger] scan(x, acc)[i] == comb(fold_comb(x.subrange(0, i + 1)), acc) by {
            if i == 0 {
                // WHY: as in ks_span's base case, the one-position window leaves this call folded.
                assert(fold_comb(x.subrange(0, 1).drop_first()) == GP { g: false, p: true });
            } else {
                assert(x.subrange(0, i + 1).drop_first() =~= x.drop_first().subrange(0, i));
            }
        }
    }
}

// MILESTONE (optional: change or delete)
// The ripple adder's carries are lookahead carries: the carry into bit i is the carry out of the
// block below bit i, and the carry out is that of the whole word.
proof fn ripple_lookahead(a: Seq<bool>, b: Seq<bool>, cin: bool)
    requires
        a.len() == b.len(),
    ensures
        ripple(a, b, cin).0.len() == a.len(),
        ripple(a, b, cin).1 == lookahead(pg(a, b), cin),
        forall|i: int| 0 <= i < a.len() ==>
            #[trigger] ripple(a, b, cin).0[i] == ((a[i] ^ b[i]) ^ lookahead(pg(a, b).subrange(0, i), cin)),
    decreases a.len(),
{
    if a.len() > 0 {
        let c = full_add(a[0], b[0], cin).1;
        let (a1, b1) = (a.drop_first(), b.drop_first());
        // WHY: ripple passes bit 0's carry c to the tails, so the hypothesis is at c, not cin.
        ripple_lookahead(a1, b1, c);
        assert(pg(a, b).drop_first() =~= pg(a1, b1));
        assert forall|i: int| 0 <= i < a.len() implies
            #[trigger] ripple(a, b, cin).0[i] == ((a[i] ^ b[i]) ^ lookahead(pg(a, b).subrange(0, i), cin)) by {
            if i > 0 {
                assert(pg(a, b).subrange(0, i).drop_first() =~= pg(a1, b1).subrange(0, i - 1));
            }
        }
    }
}

// MILESTONE (optional: change or delete)
// M132's theorem: the ripple adder adds.
proof fn ripple_value(a: Seq<bool>, b: Seq<bool>, cin: bool)
    requires
        a.len() == b.len(),
    ensures
        ripple(a, b, cin).0.len() == a.len(),
        val(ripple(a, b, cin).0) + b2n(ripple(a, b, cin).1) * pow2(a.len() as nat)
            == val(a) + val(b) + b2n(cin),
    decreases a.len(),
{
    if a.len() == 0 {
    } else {
        let (s, c) = full_add(a[0], b[0], cin);
        let (rest, cout) = ripple(a.drop_first(), b.drop_first(), c);
        ripple_value(a.drop_first(), b.drop_first(), c);
        assert((seq![s] + rest).drop_first() =~= rest);
        let m = (a.len() - 1) as nat;
        assert(b2n(cout) * pow2(a.len() as nat) == 2 * (b2n(cout) * pow2(m))) by (nonlinear_arith)
            requires pow2(a.len() as nat) == 2 * pow2(m);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Bottom-up: fold_concat (R2), ks_span (R1, R3, R4, R5 on W1's shape), scan_window (W2's
    shape), then ks_is_scan (R6). After that ripple_lookahead (W2's shape with R7),
    ripple_value (M132), then ks_adder_correct (R6).
H2. ks_span: induct on k. Base: mention fold_comb of the empty rest of the one-position window.
    Step: call ks_len at k - 1 and the hypothesis at i; when i >= d also at i - d, then split
    x.subrange(lo, i + 1) at i + 1 - d and call fold_concat on the two pieces (lo is the window
    start at level k). scan_window: call it on the tail with the running pair comb(x[0], acc),
    and in an assert forall mention fold_comb of the empty rest for i == 0, and for i > 0 show
    that the window [0, i + 1) of x drops to the tail's window [0, i). ks_is_scan: ks_len,
    scan_window, and an assert forall that calls ks_span at i. ripple_lookahead: call it on the
    tails with carry-in full_add(a[0], b[0], cin).1, show that pg(a, b) drops to pg of the
    tails, and in an assert forall, for i > 0, that its window [0, i) drops to the tails' window [0, i - 1).
    ks_adder_correct: an assert forall over the bits, then =~= of the two sums, then the carry out.
H3. ks_span step, with k1 = (k - 1) as nat and d = pow2(k1), for i >= d with
    lo = if i + 1 >= 2 * d { i + 1 - 2 * d } else { 0int }:
        ks_span(x, k1, i - d);
        fold_concat(x.subrange(lo, i + 1 - d), x.subrange(i + 1 - d, i + 1));
        assert(x.subrange(lo, i + 1) =~= x.subrange(lo, i + 1 - d) + x.subrange(i + 1 - d, i + 1));
    scan_window, after its hypothesis call, inside the assert forall for i > 0:
        assert(x.subrange(0, i + 1).drop_first() =~= x.drop_first().subrange(0, i));
    ks_is_scan, with e = GP { g: false, p: true }, after ks_len(x, levels) and scan_window(x, e):
        assert forall|i: int| 0 <= i < x.len() implies #[trigger] ks(x, levels)[i] == scan(x, e)[i]
            by { ks_span(x, levels, i); }
    ripple_lookahead, with the tails a1 = a.drop_first() and b1 = b.drop_first(), inside the
    assert forall for i > 0:
        assert(pg(a, b).subrange(0, i).drop_first() =~= pg(a1, b1).subrange(0, i - 1));
    ks_adder_correct, with x = pg(a, b) and n = a.len() as int, after calling ripple_lookahead and
    ripple_value with carry-in false:
        assert forall|i: int| 0 <= i < n implies #[trigger] ks_sum(a, b, levels)[i] == ripple(a, b, false).0[i]
            by { if i > 0 { ks_span(x, levels, i - 1); } }
        assert(ks_sum(a, b, levels) =~= ripple(a, b, false).0);
        if n > 0 { ks_span(x, levels, n - 1); assert(x.subrange(0, n) =~= x); }
*/
