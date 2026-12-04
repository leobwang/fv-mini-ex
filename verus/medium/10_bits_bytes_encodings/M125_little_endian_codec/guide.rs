/* Guide for M125 (Little-endian n-byte codec).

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
  - From a terminal: `tools/check-file verus/medium/10_bits_bytes_encodings/M125_little_endian_codec/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M125` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (hexadecimal digits, least
significant first, instead of bytes; a digit sum instead of a value).
Assumed: Verus basics (fn, requires/ensures, for and while loops with invariants and decreases,
u8/u16/u64, Vec and v@, slices and s@, spec fn, proof fn, a lemma call in a proof block).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// pow16(n) = 16^n.
pub open spec fn pow16(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 16 * pow16((n - 1) as nat) }
}

// hex_val(s) = the number whose hexadecimal digits are s, least significant first: s[0] is the
// ones digit, s[1] the sixteens digit, and so on. Like the exercise's value function it peels off
// the FIRST element. Any u8 counts as a digit here; the functions below keep them below 16.
pub open spec fn hex_val(s: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { s[0] as nat + 16 * hex_val(s.subrange(1, s.len() as int)) }
}

// total(s) = s[0] + s[1] + ... + s[len - 1], also peeling off the first element.
pub open spec fn total(s: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { s[0] as nat + total(s.subrange(1, s.len() as int)) }
}

// lemma_hex_push: one more digit d at the END adds d at its weight 16^len. hex_val peels digits
// off the front, so this needs an induction. Given and proved, as the exercise's push lemma is.
proof fn lemma_hex_push(s: Seq<u8>, d: u8)
    ensures
        hex_val(s.push(d)) == hex_val(s) + pow16(s.len()) * d,
    decreases s.len(),
{
    if s.len() == 0 {
        assert(s.push(d).subrange(1, 1) =~= s);
        assert(pow16(0) == 1);
    } else {
        let tail = s.subrange(1, s.len() as int);
        assert(s.push(d).subrange(1, s.len() as int + 1) =~= tail.push(d));
        lemma_hex_push(tail, d);
        assert(16 * (pow16(tail.len()) * d) == pow16(s.len()) * d) by (nonlinear_arith)
            requires
                pow16(s.len()) == 16 * pow16(tail.len()),
                ;
    }
}

// ==== Part R ==================================================================================

// R1 · `assert(pow16(0) == 1);` changes the CONTEXT. A recursive spec fn call is unfolded where it
// appears, but not when its only use is as a factor of a product with a variable: in
// `pow16(0) * y` the verifier never works out that pow16(0) is 1. Asserting the value on its own
// makes the call appear, and afterwards the product is known to be y.
proof fn r1_factor(y: nat)
    ensures
        pow16(0) * y == y,
{
    // ? assert(pow16(0) * y == y);
    assert(pow16(0) == 1);  // ◀ R1
}

// R2 · `assert(F) by (nonlinear_arith) requires A;` changes the GOAL: F is proved with
// multiplication facts (distributing p * (u + 3 * v)) that the verifier otherwise does not use.
// The nonlinear solver sees only A and F: not the fn's requires, not earlier facts. So every fact
// F needs goes into A, and A is first proved where the assert stands.
proof fn r2_nonlinear(p: nat, u: nat, v: nat, w: nat)
    requires
        w == u + 3 * v,
    ensures
        p * w == p * u + 3 * p * v,
{
    // ? assert(p * w == p * u + 3 * p * v);
    // ? assert(p * w == p * u + 3 * p * v) by (nonlinear_arith);
    assert(p * w == p * u + 3 * p * v) by (nonlinear_arith) requires w == u + 3 * v;  // ◀ R2
}

// R3 · a lemma call about `w@.push(d)`, made BEFORE `w.push(d)`, changes the CONTEXT. The lemma's
// ensures speaks about the sequence it is given with d appended. Called on the old w@, it describes
// exactly the w@ that the push produces. Called after the push, it would describe w@.push(d).push(d).
// `(y % 16) as u8` is an exact cast: y % 16 < 16 is known, so d == y % 16.
fn r3_append(v: Vec<u8>, y: u64) -> (w: Vec<u8>)
    ensures
        w@.len() == v@.len() + 1,
        hex_val(w@) == hex_val(v@) + pow16(v@.len()) * (y % 16),
{
    let mut w = v;
    let d: u8 = (y % 16) as u8;
    // ? assert(y as u8 == y % 16);
    proof {
        lemma_hex_push(w@, d);  // ◀ R3
    }
    w.push(d);
    w
}

// R4 · induction on a nat parameter changes the GOAL LIST: `decreases m` (after the ensures), and
// a recursive call on m - 1 under m > 0. The call's ensures at m - 1 is the induction hypothesis.
// Each recursive call adds the goal that its m is smaller: a call on m itself fails with
// "could not prove termination".
proof fn r4_induction(m: nat)
    ensures
        pow16(m) > m,
    decreases m,
{
    if m > 0 {
        // ? r4_induction(m);
        r4_induction((m - 1) as nat);  // ◀ R4
    }
}

// R5 · inside a loop the function's `requires` are NOT known (loop isolation): the body and the
// invariant see only the invariant and the loop's own facts. A bound the body needs is restated
// in the invariant; it holds trivially at the start and nothing in the loop changes it.
fn r5_restate(n: u32) -> (c: u32)
    requires
        n <= 1000,
    ensures
        c == n * 1000,
{
    let mut c: u32 = 0;
    let mut k: u32 = n;
    while k > 0
        invariant
            k <= n,
            n <= 1000,  // ◀ R5
            c == (n - k) * 1000,
        decreases k,
    {
        k = k - 1;
        c = c + 1000;
    }
    c
}

// R6 · `assert(s.subrange(k, n).subrange(1, n - k) =~= s.subrange(k + 1, n));` changes the CONTEXT.
// hex_val of the suffix s[k..n] unfolds into its first digit s[k] and hex_val of its tail, and that
// tail is written s.subrange(k, n).subrange(1, n - k). The verifier does not see by itself that
// this is the suffix s[k+1..n]: `=~=` compares the two element by element.
proof fn r6_suffix(s: Seq<u8>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        hex_val(s.subrange(k, s.len() as int)) == s[k] + 16 * hex_val(s.subrange(k + 1, s.len() as int)),
{
    // ? assert(hex_val(s.subrange(k, s.len() as int)) == s[k] + 16 * hex_val(s.subrange(k + 1, s.len() as int)));
    assert(s.subrange(k, s.len() as int).subrange(1, s.len() - k) =~= s.subrange(k + 1, s.len() as int));  // ◀ R6
}

// R7 · `assert(e == v) by (compute);` changes the GOAL: Verus evaluates the closed term e (no
// variables), unfolding the recursive spec fn as often as needed, and checks that it equals v.
// Without it the verifier unfolds pow16(8) only one level and never learns its value, so a bound
// `< pow16(8)` says nothing about overflow. In spec code a literal is an int, so it may be larger
// than any machine type: 0x1_0000_0000 is 2^32, one more than u32::MAX.
fn r7_compute(y: u32, d: u32) -> (z: u32)
    requires
        d + 16 * y < pow16(8),
    ensures
        z == d + 16 * y,
{
    // ? assert(pow16(8) == 0x1_0000_0000);
    assert(pow16(8) == 0x1_0000_0000) by (compute);  // ◀ R7
    d + 16 * y
}

// R8 · `assert(s.subrange(0, s.len() as int) =~= s);` changes the CONTEXT. After a loop that ends
// at k = 0, the invariant speaks about the suffix s.subrange(0, s.len()), and the postcondition
// about s. They are the same sequence, but the verifier sees that only by extensionality.
proof fn r8_whole(s: Seq<u8>, c: nat)
    requires
        c == total(s.subrange(0, s.len() as int)),
    ensures
        c == total(s),
{
    // ? assert(c == total(s));
    assert(s.subrange(0, s.len() as int) =~= s);  // ◀ R8
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: split x into its n lowest hexadecimal digits w (least significant first)
// and the rest, so that x == hex_val(w) + 16^n * rest. The loop keeps
// "digits written + the rest at its weight == x". Before the loop: R1 (pow16(0) is a factor).
// In the body, before the push: R3 on the old w@, then R2 splits pow16(i) * y into the digit's
// part and the rest's part, the rest's part written 16 * pow16(i) * (y / 16): that is
// pow16(i + 1) unfolded times the next y, the product the next pass's invariant mentions.
fn w1_split_hex(x: u64, n: usize) -> (r: (Vec<u8>, u64))
    ensures
        r.0.len() == n,
        hex_val(r.0@) + pow16(n as nat) * r.1 == x,
{
    let mut w: Vec<u8> = Vec::new();
    let mut y: u64 = x;
    assert(pow16(0) == 1);  // ◀ W1
    for i in 0..n
        invariant
            w.len() == i,
            hex_val(w@) + pow16(i as nat) * y == x,  // ◀ W1
    {
        let d: u8 = (y % 16) as u8;
        proof {
            lemma_hex_push(w@, d);  // ◀ W1
            assert(pow16(i as nat) * y == pow16(i as nat) * d + 16 * pow16(i as nat) * (y / 16)) by (nonlinear_arith) requires y == 16 * (y / 16) + d;  // ◀ W1
        }
        w.push(d);
        y = y / 16;
    }
    (w, y)
}

// W2 · R5 + R6 + R8: the digit sum of a slice, read from the last element down (k = len, len - 1,
// ..., 0), in a u16. Invariant: the length bound restated (R5), t is the total of the suffix read
// so far, and t <= 255 * (len - k) bounds it for the `+`. Body: unfold the suffix one element (R6).
// After the loop the suffix is all of s (R8).
fn w2_digit_sum(s: &[u8]) -> (t: u16)
    requires
        s.len() <= 200,
    ensures
        t == total(s@),
{
    let mut t: u16 = 0;
    let mut k: usize = s.len();
    while k > 0
        invariant
            k <= s.len(),
            s.len() <= 200,  // ◀ W2
            t == total(s@.subrange(k as int, s.len() as int)),
            t <= 255 * (s.len() - k),
        decreases k,
    {
        k = k - 1;
        assert(s@.subrange(k as int, s.len() as int).subrange(1, s.len() - k) =~= s@.subrange(k + 1, s.len() as int));  // ◀ W2
        t = t + s[k] as u16;
    }
    assert(s@.subrange(0, s.len() as int) =~= s@);  // ◀ W2
    t
}

} // verus!
