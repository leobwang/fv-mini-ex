/* Guide for M130 (Adler-32).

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
  - From a terminal: `tools/check-file verus/medium/10_bits_bytes_encodings/M130_adler32_simple/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M130` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (one odd-byte count, no Adler-32).
Assumed: Verus basics (fn, requires/ensures, for and while loops with invariants, u8/u32, slices
and s@, spec fn, proof fn), unfolding a last-element spec fn with drop_last and =~= (M037), and
`assert(F) by (bit_vector) requires A;` (M121).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// odd(s) = how many bytes of s are odd. It peels off the LAST byte: odd(s) is defined from
// odd(s.drop_last()).
pub open spec fn odd(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { odd(s.drop_last()) + (s.last() % 2) as int }
}

// acc(s) = odd(p) added up over every non-empty prefix p of s. It also peels off the last byte,
// and what it adds, odd(s), is taken on the LONGER sequence s.
pub open spec fn acc(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { acc(s.drop_last()) + odd(s) }
}

// ==== Part R ==================================================================================

// R1 · an invariant `x == F % m` on a REDUCED running value changes the GOAL LIST: the loop keeps
// x equal to the unreduced F only mod m. It also adds to the CONTEXT that x < m, which is what
// makes the next exec `+` safe.
fn r1_count_mod(n: u32) -> (c: u32)
    ensures
        c == n % 7,
{
    let mut c: u32 = 0;
    for i in 0..n
        invariant
            c == i % 7,  // ◀ R1
    {
        // ? assert(c < 7);
        c = (c + 1) % 7;
    }
    c
}

// R1 (continued) · with a LITERAL modulus the verifier knows by itself that reducing early
// changes nothing, for any addend y: (x % 7 + y) % 7 == (x + y) % 7. With a variable modulus m it
// does not.
proof fn r1_mod_facts(x: int, y: int, m: int)
    requires
        m > 0,
{
    // ? assert((x % 7 + y) % 7 == (x + y) % 7);
    // ? assert((x % m + y) % m == (x + y) % m);
}

// R2 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` changes the CONTEXT: every
// last-element spec fn applied to the longer prefix now unfolds one byte, here odd AND acc. acc's
// unfolding adds odd of the LONGER prefix, so a loop computing both must add the new odd value,
// not the old one: update odd's running value first.
proof fn r2_unfold(s: Seq<u8>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        acc(s.subrange(0, k + 1)) == acc(s.subrange(0, k)) + odd(s.subrange(0, k)) + (s[k] % 2) as int,
{
    assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));  // ◀ R2
    // ? assert(acc(s.subrange(0, k + 1)) == acc(s.subrange(0, k)) + odd(s.subrange(0, k)));
}

// R3 · `assert(s.subrange(0, s.len() as int) =~= s);` changes the CONTEXT. A loop invariant speaks
// about the prefix read so far; after the loop that prefix is the whole sequence, but the verifier
// does not see that the two are the same until `=~=` compares them element by element.
proof fn r3_whole(s: Seq<u8>)
    ensures
        acc(s.subrange(0, s.len() as int)) == acc(s),
{
    assert(s.subrange(0, s.len() as int) =~= s);  // ◀ R3
}

// R4 · packing two fields with `(hi << k) | lo` changes the GOAL: outside bit_vector the solver
// knows nothing about `<<` and `|`, so `r == hi * 2^k + lo` needs a bit_vector assert. That
// solver sees only the assert's own requires: the definition of r, a bound keeping lo below bit k
// (so `|` adds instead of merging bits), and a bound keeping hi << k from dropping bits of hi.
// Here a 32-bit word holds a 24-bit hi above an 8-bit lo.
fn r4_pack(hi: u32, lo: u32) -> (r: u32)
    requires
        hi < 0x100_0000,
        lo < 256,
    ensures
        r == hi * 256 + lo,
{
    let r = (hi << 8) | lo;
    // ? assert(r == hi * 256 + lo);
    assert(r == hi * 256 + lo) by (bit_vector)
        requires
            r == (hi << 8) | lo,  // ◀ R4
            hi < 0x100_0000,  // ◀ R4
            lo < 256,  // ◀ R4
    ;
    r
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4: return odd(v@) % 7 packed above a tag byte. One reduced running
// value c (R1), unfolded one byte per pass (R2), turned from the prefix into v@ after the loop
// (R3), then packed with one bit_vector assert (R4) whose bound on c, c < 7, the invariant gives.
fn w1_tagged_count(v: &[u8], tag: u8) -> (r: u32)
    ensures
        r == (odd(v@) % 7) * 256 + tag,
{
    let mut c: u32 = 0;
    for i in 0..v.len()
        invariant
            c == odd(v@.subrange(0, i as int)) % 7,  // ◀ W1
    {
        assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));  // ◀ W1
        c = (c + (v[i] % 2) as u32) % 7;
    }
    assert(v@.subrange(0, v.len() as int) =~= v@);  // ◀ W1
    let t = tag as u32;
    let r = (c << 8) | t;
    // The bound comes from the invariant (R1); the bit-vector solver only receives it.
    assert(c < 7);
    assert(r == c * 256 + t) by (bit_vector)
        requires
            r == (c << 8) | t,
            c < 7,  // ◀ W1
            t < 256,
    ;
    r
}

} // verus!
