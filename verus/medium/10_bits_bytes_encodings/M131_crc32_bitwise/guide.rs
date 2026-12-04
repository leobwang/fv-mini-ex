/* Guide for M131 (CRC-32, bit by bit).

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
  - From a terminal: `tools/check-file verus/medium/10_bits_bytes_encodings/M131_crc32_bitwise/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M131` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a rotate-right register and a
toy rotate-and-xor hash, instead of a shift-and-xor register).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u32, slices and s@,
spec fn, proof fn), unfolding a last-element spec fn on a prefix with `=~=` (M037), that
`&`, `|`, `^`, `>>` mean nothing to the ordinary solver outside `by (bit_vector)` (M121),
`let ghost` (M020, M031) and a loop inside a loop (M120).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// rot(x) rotates the 32-bit word x right by one bit: every bit moves down one place, and bit 0
// (the least significant bit) moves to bit 31. It is written with a test of bit 0.
pub open spec fn rot(x: u32) -> u32 {
    if x & 1 == 1 { (x >> 1) | 0x8000_0000 } else { x >> 1 }
}

// rot_n(x, k) is k rotations. It peels from the FRONT: the first rotation is applied to x, and
// k - 1 more follow.
pub open spec fn rot_n(x: u32, k: nat) -> u32
    decreases k,
{
    if k == 0 { x } else { rot_n(rot(x), (k - 1) as nat) }
}

// mix(h, s) is a toy hash of the bytes of s, from the start value h: for each byte, rotate, then
// xor the byte in. It peels the LAST byte, like most recursive spec fns on sequences.
pub open spec fn mix(h: u32, t: Seq<u8>) -> u32
    decreases t.len(),
{
    if t.len() == 0 { h } else { rot(mix(h, t.drop_last())) ^ (t.last() as u32) }
}

// ==== Part R ==================================================================================

// R1 · an exec `if` with the SAME test as the spec fn's `if` changes the CONTEXT: in each branch
// the test is known, so the spec fn's body reduces to that branch's expression, and the code
// computes the very same terms. Nothing about bits has to be proved. A different test that means
// the same (`x % 2 == 1`), or a branch-free formula, does need bit_vector: the ordinary solver
// knows nothing about `&`, `%` against `&`, `<<` or `|`.
fn r1_rot_once(x: u32) -> (r: u32)
    ensures
        r == rot(x),
{
    // ? if x % 2 == 1 { return (x >> 1) | 0x8000_0000; }
    // ? return (x >> 1) | (x << 31);
    if x & 1 == 1 {
        (x >> 1) | 0x8000_0000
    } else {
        x >> 1
    }
}

// R2 · a recursive spec fn peeled from the FRONT changes the CONTEXT where it is mentioned:
// rot_n(x, k + 1) unfolds (fuel 1) to rot_n(rot(x), k), the first step applied first. What it does
// NOT give is the step applied last, rot_n(x, k + 1) == rot(rot_n(x, k)): that is a lemma by
// induction on k.
proof fn r2_front(x: u32, k: nat) {
    // ? assert(rot_n(x, k + 1) == rot_n(rot(x), k));
    // ? assert(rot_n(x, k + 1) == rot(rot_n(x, k)));
}

// R3 · a REMAINING-WORK invariant changes the GOAL LIST of a loop that applies the steps of a
// front-peeled spec fn: `rot_n(c, (n - k) as nat) == rot_n(x, n as nat)` says "the n - k steps
// still to come, applied to the current c, give the answer". One pass turns c into rot(c), and
// R2's unfolding is exactly that, so the invariant is kept with no lemma. At k = n it says
// rot_n(c, 0) == answer, which unfolds to c == answer. The DONE-WORK form `c == rot_n(x, k as nat)`
// is true too, but keeping it needs the step applied last (R2's second probe): it is not kept.
fn r3_rotate_n(x: u32, n: u32) -> (r: u32)
    ensures
        r == rot_n(x, n as nat),
{
    let mut c = x;
    for k in 0..n
        invariant
            rot_n(c, (n - k) as nat) == rot_n(x, n as nat),  // ◀ R3
            // ? c == rot_n(x, k as nat),
    {
        c = r1_rot_once(c);
    }
    c
}

// R4 · the target of an inner invariant changes the GOAL LIST: it must name the register's value
// from BEFORE the loop, by terms the loop does not change. Here c starts as rot(x), so the target
// can be written rot_n(rot(x), 2); `let ghost c0 = c;` is a shorter spec-only name for the same
// value (a convenience: later assignments to c leave c0 alone). A target written with the current
// c is not kept by a pass. Inside a loop, facts from before it are NOT known (loop isolation), not
// even about c0; after the loop they are known again, because the loop does not modify c0.
fn r4_target(x: u32) -> (r: u32)
    ensures
        r == rot_n(rot(x), 2),
{
    let mut c = r1_rot_once(x);
    let ghost c0 = c;
    for k in 0..2u32
        invariant
            rot_n(c, (2 - k) as nat) == rot_n(c0, 2),
            // ? rot_n(c, (2 - k) as nat) == rot_n(c, 2),
            // ? rot_n(c, (2 - k) as nat) == rot_n(rot(x), 2),
    {
        // ? assert(c0 == rot(x));
        c = r1_rot_once(c);
    }
    // ? assert(c0 == rot(x) && c == rot_n(c0, 2));
    c
}

// R5 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` changes the CONTEXT: it
// unfolds a last-element spec fn (mix) on a prefix one element (as in M037).
proof fn r5_unfold(h: u32, s: Seq<u8>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        mix(h, s.subrange(0, k + 1)) == rot(mix(h, s.subrange(0, k))) ^ (s[k] as u32),
{
    assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));  // ◀ R5
}

// ==== Part W ==================================================================================

// W1 · R5 over a slice: mix of all of s, one byte per pass. Invariant: c is mix of the prefix
// read so far; body: unfold mix one byte (R5); after the loop: the prefix is all of s.
fn w1_mix(h: u32, s: &[u8]) -> (r: u32)
    ensures
        r == mix(h, s@),
{
    let mut c = h;
    for i in 0..s.len()
        invariant
            c == mix(h, s@.subrange(0, i as int)),  // ◀ W1
    {
        assert(s@.subrange(0, i + 1).drop_last() =~= s@.subrange(0, i as int));  // ◀ W1
        c = r1_rot_once(c) ^ (s[i] as u32);
    }
    assert(s@.subrange(0, s.len() as int) =~= s@);  // ◀ W1
    c
}

// W2 · R1 + R3: or a byte into x, then rotate 8 times with the `if` written inline. The register
// is changed before the loop, so the invariant's target names the start value x | b.
fn w2_or_then_rotate(x: u32, b: u8) -> (r: u32)
    ensures
        r == rot_n(x | (b as u32), 8),
{
    let mut c = x | (b as u32);
    for k in 0..8u32
        invariant
            rot_n(c, (8 - k) as nat) == rot_n(x | (b as u32), 8),  // ◀ W2
    {
        // ? assert(c & 1 == 1 ==> rot(c) == (c >> 1) | 0x8000_0000);
        if c & 1 == 1 {
            c = (c >> 1) | 0x8000_0000;
        } else {
            c = c >> 1;
        }
    }
    c
}

} // verus!
