/* Guide for H069 (Table-driven CRC-32).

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
  - From a terminal: `tools/check-file verus/hard/10_bits_bytes_encodings/H069_crc32_table_driven/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H069` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a rotate-right register, a
16-entry table indexed by 4 bits, and or instead of xor, instead of CRC steps and a byte table).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u32, Vec and v@, slices
and s@, spec fn, proof fn), unfolding a last-element spec fn on a prefix with `=~=` and the
"every entry pushed so far is right" invariant (M037), the remaining-work invariant for a
front-peeled spec fn (M131), and bit_vector asserts with requires, sub and masks (M121).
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

// fold4(s) xors together rot_n(b & 0xF, 4) for the bytes b of s: each byte's low 4 bits, rotated
// 4 times. It peels the LAST byte.
pub open spec fn fold4(s: Seq<u8>) -> u32
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { fold4(s.drop_last()) ^ rot_n((s.last() & 0xF) as u32, 4) }
}

// ==== Part R ==================================================================================

// R1 · `assert(F) by (bit_vector);` with F about a NON-recursive spec fn changes the GOAL: the
// bit-vector solver puts the body of rot in by itself, `if` included, and proves F for all 2^64
// pairs (a, b). The ordinary solver knows nothing about `^`, `&`, `>>` or `|`, so plain
// `assert(F);` fails. A recursive spec fn at a LITERAL count is unfolded too (the second probe).
proof fn r1_rot_xor(a: u32, b: u32)
    ensures
        rot(a ^ b) == rot(a) ^ rot(b),
{
    // ? assert(rot(a ^ b) == rot(a) ^ rot(b));
    // ? assert(rot_n(a ^ b, 4) == rot_n(a, 4) ^ rot_n(b, 4)) by (bit_vector);
    assert(rot(a ^ b) == rot(a) ^ rot(b)) by (bit_vector);  // ◀ R1
}

// R2 · a recursive call of the lemma itself is the INDUCTION HYPOTHESIS: it changes the CONTEXT
// with the lemma's ensures at the call's arguments. Here rot_n(x, m + n) and rot_n(x, m) both
// unfold at the front, to terms about rot(x) and m - 1; the hypothesis at (rot(x), m - 1, n) is
// exactly about those terms. `decreases m` makes Verus check m - 1 < m at the call. For m == 0
// the unfolding of rot_n(x, 0) alone proves it.
proof fn r2_compose(x: u32, m: nat, n: nat)
    ensures
        rot_n(x, m + n) == rot_n(rot_n(x, m), n),
    decreases m,
{
    if m > 0 {
        r2_compose(rot(x), (m - 1) as nat, n);  // ◀ R2
    }
}

// R3 · a bit_vector assert sees ONLY its own requires (and the variables): not a `let`'s value,
// not the branch condition, not the fn's requires. Restate each one it needs, one per line. A
// shift by a VARIABLE amount k is fine inside bit_vector; sub(k, 1) is k - 1 computed in u32. Even
// x >> 0 == x is unknown to the ordinary solver.
proof fn r3_shift(x: u32, k: u32)
    ensures
        k > 0 ==> (x >> 1) >> sub(k, 1) == x >> k,
        k == 0 ==> x >> k == x,
{
    if k > 0 {
        let y = x >> 1;
        assert(y >> sub(k, 1) == x >> k) by (bit_vector)
            requires
                y == x >> 1,  // ◀ R3
                0 < k,  // ◀ R3
            ;
    } else {
        // ? assert(x >> 0u32 == x);
        assert(x >> 0u32 == x) by (bit_vector);  // ◀ R3
    }
}

// R4 · `let p = e;` before a bit_vector assert changes what it SEES: p is a plain 32-bit
// variable there, whatever e is. So a fact such as "xor commutes", which the ordinary solver does
// not know, can be proved about terms the bit-vector solver could not unfold (rot_n with a
// variable count k). Outside, the ordinary solver knows p == e and carries the fact back.
proof fn r4_commute(x: u32, k: nat)
    ensures
        rot_n(x, k) ^ x == x ^ rot_n(x, k),
{
    let p = rot_n(x, k);
    // ? assert(p ^ x == x ^ p);
    assert(p ^ x == x ^ p) by (bit_vector);  // ◀ R4
}

// R5 · a variable-width mask: sub(1u32 << k, 1) has ones in bits 0 .. k-1 (in spec code
// `(1u32 << k) - 1` is an int, and `&` does not take an int). One bit_vector assert splits x into
// its low k bits lo and the rest hi = x & !mask, and states what it needs about them. Here: the
// two parts have no common bit, so or-ing them gives x back.
proof fn r5_split(x: u32, k: u32)
    ensures
        (x & !sub(1u32 << k, 1)) | (x & sub(1u32 << k, 1)) == x,
        (x & !sub(1u32 << k, 1)) & (x & sub(1u32 << k, 1)) == 0,
{
    let lo = x & sub(1u32 << k, 1);
    let hi = x & !sub(1u32 << k, 1);
    assert(hi | lo == x && hi & lo == 0) by (bit_vector)
        requires
            lo == x & sub(1u32 << k, 1),  // ◀ R5
            hi == x & !sub(1u32 << k, 1),  // ◀ R5
        ;
}

// R6 · an index computed with a mask, `x & 0xF`, is below 16, but only bit_vector knows it. The
// assert adds idx < 16 to the CONTEXT: it discharges the index goal of t[idx as usize], and it
// makes the requires' forall fire at i = idx (its trigger t[i] matches the read), which gives
// the entry's value.
fn r6_lookup(t: &Vec<u32>, x: u32) -> (r: u32)
    requires
        t.len() == 16,
        forall|i: int| 0 <= i < 16 ==> t[i] == rot_n(i as u32, 4),
    ensures
        r == rot_n(x & 0xF, 4),
{
    let idx = x & 0xF;
    assert(idx < 16) by (bit_vector) requires idx == x & 0xF;  // ◀ R6
    // ? assert(t[idx as int] == rot_n(idx, 4));
    t[idx as usize]
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 with `|` instead of `^`: k rotations distribute over or. The one-step fact is a
// bit_vector assert (R1, as a lemma here); the k-step fact is induction (R2) whose hypothesis is
// taken at the ROTATED words and k - 1, the arguments the front unfolding produces.
proof fn w1_rot_or(a: u32, b: u32)
    ensures
        rot(a | b) == rot(a) | rot(b),
{
    assert(rot(a | b) == rot(a) | rot(b)) by (bit_vector);
}

proof fn w1_rot_n_or(a: u32, b: u32, k: nat)
    ensures
        rot_n(a | b, k) == rot_n(a, k) | rot_n(b, k),
    decreases k,
{
    if k > 0 {
        w1_rot_or(a, b);  // ◀ W1
        w1_rot_n_or(rot(a), rot(b), (k - 1) as nat);  // ◀ W1
    }
}

// W2 · a 16-entry table t[i] == rot_n(i, 4), built with nested loops: the outer loop pushes one
// entry per pass with the "every entry so far is right" invariant (M037); the inner loop
// computes rot_n(i, 4) with a remaining-work invariant (M131). The inner loop does not modify t,
// so the outer facts about t are known again after it, with nothing restated.
fn w2_table() -> (t: Vec<u32>)
    ensures
        t.len() == 16,
        forall|i: int| 0 <= i < 16 ==> t[i] == rot_n(i as u32, 4),
{
    let mut t: Vec<u32> = Vec::new();
    for n in 0..16u32
        invariant
            t.len() == n,  // ◀ W2
            forall|i: int| 0 <= i < n ==> t[i] == rot_n(i as u32, 4),  // ◀ W2
    {
        let mut c = n;
        for k in 0..4u32
            invariant
                rot_n(c, (4 - k) as nat) == rot_n(n, 4),  // ◀ W2
        {
            if c & 1 == 1 {
                c = (c >> 1) | 0x8000_0000;
            } else {
                c = c >> 1;
            }
        }
        t.push(c);
    }
    t
}

// W3 · R6 inside a loop over a byte slice: fold4 of all of s, one table lookup per byte. The
// table's requires are not known inside the loop (loop isolation), so both are restated in the
// invariant; the body unfolds fold4 one byte (M037).
fn w3_fold(t: &Vec<u32>, s: &[u8]) -> (r: u32)
    requires
        t.len() == 16,
        forall|i: int| 0 <= i < 16 ==> t[i] == rot_n(i as u32, 4),
    ensures
        r == fold4(s@),
{
    let mut h: u32 = 0;
    for j in 0..s.len()
        invariant
            t.len() == 16,  // ◀ W3
            forall|i: int| 0 <= i < 16 ==> t[i] == rot_n(i as u32, 4),  // ◀ W3
            h == fold4(s@.subrange(0, j as int)),
    {
        assert(s@.subrange(0, j + 1).drop_last() =~= s@.subrange(0, j as int));
        let b = s[j];
        let idx = b & 0xF;
        assert(idx < 16) by (bit_vector) requires idx == b & 0xF;  // ◀ W3
        h = h ^ t[idx as usize];
    }
    assert(s@.subrange(0, s.len() as int) =~= s@);
    h
}

} // verus!
