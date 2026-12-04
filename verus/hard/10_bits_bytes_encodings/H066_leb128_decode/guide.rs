/* Guide for H066 (LEB128 decode, canonical).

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
  - From a terminal: `tools/check-file verus/hard/10_bits_bytes_encodings/H066_leb128_decode/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H066` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (hexadecimal digit strings,
least significant digit first, read into a 32-bit word; no continuation bit, no 7-bit groups).
Assumed: Verus basics (fn, requires/ensures, loops with invariants and decreases, assert, spec fn,
proof fn), u32/u64, that spec arithmetic is on int, `assert(F) by (bit_vector) requires …;` (M121),
`assert(F) by (compute);` and proof by induction with a recursive proof fn (M127).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// hex(x) is the hexadecimal digits of x, least significant first, one digit value (0..15) per
// byte: hex(0x1A3) == [3, 10, 1]. Its last digit is never 0, except for hex(0) == [0].
pub open spec fn hex(x: nat) -> Seq<u8>
    decreases x,
{
    if x < 16 {
        seq![x as u8]
    } else {
        seq![(x % 16) as u8] + hex(x / 16)
    }
}

// hval(t) reads t back: the number whose hex digits, least significant first, are the bytes of t
// taken % 16. It peels off the FIRST byte: hval(t) is defined from hval(t.drop_first()).
pub open spec fn hval(t: Seq<u8>) -> nat
    decreases t.len(),
{
    if t.len() == 0 { 0 } else { (t[0] % 16) as nat + 16 * hval(t.drop_first()) }
}

// pow16(k) is 16^k.
pub open spec fn pow16(k: nat) -> nat
    decreases k,
{
    if k == 0 { 1 } else { 16 * pow16((k - 1) as nat) }
}

// unary(k) is the unary code of k: k bytes 1, then one byte 0. unary(3) == [1, 1, 1, 0].
pub open spec fn unary(k: nat) -> Seq<u8> {
    Seq::new(k, |_j: int| 1u8).push(0u8)
}

// hex_digits_small(x): every digit of hex(x) is < 16. A lemma the entries below call.
proof fn hex_digits_small(x: nat)
    ensures
        forall|j: int| 0 <= j < hex(x).len() ==> #[trigger] hex(x)[j] < 16,
    decreases x,
{
    if x >= 16 {
        hex_digits_small(x / 16);
        assert forall|j: int| 0 <= j < hex(x).len() implies #[trigger] hex(x)[j] < 16 by {
            if j > 0 {
                assert(hex(x)[j] == hex(x / 16)[j - 1]);
            }
        }
    }
}

// ==== Part R ==================================================================================

// R1 · `assert(F) by (bit_vector) requires …;` with F = "or-ing in bits that do not overlap is
// adding". It changes the CONTEXT: afterwards a | (d << k) is known as the number a + d * 2^k.
// To the ordinary solver `|` and `<<` mean nothing. The bit-vector solver sees only the requires,
// and needs all three: a's bits lie below k, d fits in 4 bits, and d << k loses no bits.
proof fn r1_or_is_add(a: u32, d: u32, k: u32)
    requires
        a < 1u32 << k,
        d < 16,
        k <= 28,
    ensures
        (a | (d << k)) == a + d * (1u32 << k),
{
    // ? assert((a | (d << k)) == a + d * (1u32 << k));
    assert((a | (d << k)) == a + d * (1u32 << k)) by (bit_vector)
        requires
            a < 1u32 << k,  // ◀ R1
            d < 16,  // ◀ R1
            k <= 28,  // ◀ R1
    ;
}

// R2 · a loop invariant that ties a SPEC power to an EXEC shift, pow16(i) == 1u32 << k with
// k == 4 * i, changes the GOAL LIST: it must hold before the loop and after each pass. Neither
// half is known by itself, because the ordinary solver knows nothing about `<<`: a bit_vector
// fact gives the start (1 << 0 == 1) and one gives each step (1 << (k + 4) == (1 << k) * 16).
fn r2_place_value(n: u32) -> (p: u32)
    requires
        n <= 7,
    ensures
        p == pow16(n as nat),
{
    let mut i: u32 = 0;
    let mut k: u32 = 0;
    assert(1u32 << 0u32 == 1) by (bit_vector);  // ◀ R2
    while i < n
        invariant
            i <= n,
            n <= 7,
            k == 4 * i,
            pow16(i as nat) == 1u32 << k,
        decreases n - i,
    {
        assert(1u32 << (k + 4) == (1u32 << k) * 16) by (bit_vector) requires k <= 24;  // ◀ R2
        i = i + 1;
        k = k + 4;
    }
    1u32 << k
}

// R3 · induction on a sequence that peels off the FIRST element, when the claim is about
// t.push(b). hval unfolds t.push(b) through (t.push(b)).drop_first(), and the induction
// hypothesis speaks of (t.drop_first()).push(b). They are the same sequence, but the verifier
// does not see that by itself: `=~=` compares them element by element (CONTEXT), and then the
// recursive call (the induction hypothesis) applies.
proof fn r3_push_grows(t: Seq<u8>, b: u8)
    ensures
        hval(t) <= hval(t.push(b)),
    decreases t.len(),
{
    if t.len() > 0 {
        assert(t.push(b).drop_first() =~= t.drop_first().push(b));  // ◀ R3
        r3_push_grows(t.drop_first(), b);  // ◀ R3
    }
}

// R4 · `assert(F) by (nonlinear_arith) requires A;` changes the GOAL: the solver proves F with
// products of variables (y * pow16(n - 1)), which it does not regroup by itself. It knows spec fn
// definitions, but not the facts around it: here pow16(n) unfolds only under n >= 1, a fact of the
// function's requires, so the unfolding itself goes in the assert's requires.
proof fn r4_regroup(y: nat, n: nat)
    requires
        n >= 1,
    ensures
        16 * (y * pow16((n - 1) as nat)) == y * pow16(n),
{
    // ? assert(16 * (y * pow16((n - 1) as nat)) == y * pow16(n));
    // ? assert(16 * (y * pow16((n - 1) as nat)) == y * pow16(n)) by (nonlinear_arith);
    assert(16 * (y * pow16((n - 1) as nat)) == y * pow16(n)) by (nonlinear_arith) requires pow16(n) == 16 * pow16((n - 1) as nat);  // ◀ R4
}

// R5 · a recursive spec fn unfolds ONE level where it appears. Unfolding hval(seq![b]) gives
// (b % 16) + 16 * hval(seq![b].drop_first()), and that second call stays folded. Two mentions
// change the CONTEXT: the tail is the empty sequence (`=~=`), and hval of the empty sequence is 0
// (an assert that names it, so it unfolds).
proof fn r5_one_digit(b: u8)
    requires
        b < 16,
    ensures
        hval(seq![b]) == b,
{
    assert(seq![b].drop_first() =~= Seq::<u8>::empty());  // ◀ R5
    assert(hval(Seq::<u8>::empty()) == 0);  // ◀ R5
}

// R6 · `assert forall|x: T| P(x) implies Q(x) by { lemma(x); }` changes the CONTEXT: it proves
// Q(x) for an arbitrary x, where the block may call a lemma AT that x, and afterwards
// forall x. P(x) ==> Q(x) is known. With Q(x) == false it says that no x satisfies P: here, no
// number has the hex digits [3, 16] (16 is not a hex digit). A lemma cannot be called "for every
// x" outside such a block.
proof fn r6_no_number(s: Seq<u8>)
    requires
        s =~= seq![3u8, 16u8],
    ensures
        forall|x: nat| #[trigger] hex(x) != s,
{
    assert forall|x: nat| #[trigger] hex(x) == s implies false by {
        hex_digits_small(x);  // ◀ R6
    }
}

// R7 · a loop invariant about every CANDIDATE answer, forall|k| unary(k) is a prefix of s ==>
// i <= k ("every possible answer is still ahead of i"), changes the GOAL LIST: it must hold at
// the start (where i == 0) and after each pass. In exchange, every exit can use it: when the input
// runs out or a wrong byte appears, no candidate can exist, and at a 0 byte the only candidate is
// i itself. Each exit's `assert forall` (R6) names byte i of the candidate, unary(k)[i], so the
// prefix fact reaches it. `t.is_prefix_of(s)` (vstd) means t.len() <= s.len() and s starts with t.
fn r7_unary_decode(s: &[u8]) -> (r: Option<usize>)
    ensures
        r matches Some(k) ==> unary(k as nat).is_prefix_of(s@),
        forall|k: nat| #[trigger] unary(k).is_prefix_of(s@) ==> r == Some(k as usize),
{
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            forall|j: int| 0 <= j < i ==> s@[j] == 1,
            forall|k: nat| #[trigger] unary(k).is_prefix_of(s@) ==> i <= k,  // ◀ R7
        decreases s.len() - i,
    {
        if s[i] == 0 {
            assert(unary(i as nat) =~= s@.subrange(0, i + 1));
            assert forall|k: nat| #[trigger] unary(k).is_prefix_of(s@) implies k == i by {
                assert(unary(k)[i as int] == 0);  // ◀ R7
            }
            return Some(i);
        }
        if s[i] != 1 {
            assert forall|k: nat| #[trigger] unary(k).is_prefix_of(s@) implies false by {
                assert(unary(k)[i as int] == s@[i as int]);  // ◀ R7
            }
            return None;
        }
        assert forall|k: nat| #[trigger] unary(k).is_prefix_of(s@) implies i + 1 <= k by {
            assert(unary(k)[i as int] == 1);  // ◀ R7
        }
        i = i + 1;
    }
    None
}

// R8 · `assert(F) by (compute);` changes the GOAL: Verus's interpreter evaluates the closed term
// pow16(7) to any depth, and the solver proves what is left. Without it the solver unfolds pow16(7)
// one level and knows nothing about pow16(6). (M127 R5.)
proof fn r8_top_place()
    ensures
        pow16(7) == 0x1000_0000,
{
    // ? assert(pow16(7) == 0x1000_0000);
    assert(pow16(7) == 0x1000_0000) by (compute);  // ◀ R8
}

// ==== Part W ==================================================================================

// W1 · R3 + R4 + R5: appending a digit b at position t.len() adds b * 16^(t.len()). Induction
// peeling the first element (R3); in the step the hypothesis's b * pow16(n - 1) is multiplied by
// 16, regrouped by nonlinear_arith (R4); at the base the tail is empty (R5), and b * pow16(0) is
// b only by nonlinear_arith again.
proof fn w1_hval_push(t: Seq<u8>, b: u8)
    ensures
        hval(t.push(b)) == hval(t) + (b % 16) as nat * pow16(t.len()),
    decreases t.len(),
{
    if t.len() == 0 {
        assert(t.push(b).drop_first() =~= t);  // ◀ W1
        assert((b % 16) as nat * pow16(0) == (b % 16) as nat) by (nonlinear_arith);  // ◀ W1
    } else {
        assert(t.push(b).drop_first() =~= t.drop_first().push(b));  // ◀ W1
        w1_hval_push(t.drop_first(), b);  // ◀ W1
        let n = t.len();
        assert(16 * ((b % 16) as nat * pow16((n - 1) as nat)) == (b % 16) as nat * pow16(n)) by (nonlinear_arith) requires pow16(n) == 16 * pow16((n - 1) as nat);  // ◀ W1
    }
}

// W2 · R1 + R2 + W1: read up to 7 hex digits into a u32 the way a parser does, acc | (d << k)
// with k == 4 * i. Invariants: the place value (R2), a bound that keeps acc's bits below k (R1's
// first requires), and the ghost value acc == hval(s[0..i]). In the body one bit_vector assert ties
// `|` and `<<` to arithmetic (R1) and gives the next place value (R2); W1 and one `=~=` carry the
// ghost value one digit further.
fn w2_read_hex(s: &[u8]) -> (r: u32)
    requires
        s.len() <= 7,
    ensures
        r == hval(s@),
{
    let mut acc: u32 = 0;
    let mut i: usize = 0;
    let mut k: u32 = 0;
    assert(1u32 << 0u32 == 1) by (bit_vector);
    while i < s.len()
        invariant
            s.len() <= 7,
            i <= s.len(),
            k == 4 * i,
            pow16(i as nat) == 1u32 << k,
            acc < 1u32 << k,
            acc == hval(s@.subrange(0, i as int)),  // ◀ W2
        decreases s.len() - i,
    {
        let b = s[i];
        let d = (b & 0xF) as u32;
        assert(d == b % 16
            && (acc | (d << k)) == acc + d * (1u32 << k)
            && (acc | (d << k)) < (1u32 << k) * 16
            && 1u32 << (k + 4) == (1u32 << k) * 16) by (bit_vector)
            requires
                d == (b & 0xF) as u32,
                acc < 1u32 << k,
                k <= 24,  // ◀ W2
        ;
        proof {
            w1_hval_push(s@.subrange(0, i as int), b);  // ◀ W2
            assert(s@.subrange(0, i as int).push(b) =~= s@.subrange(0, i + 1));  // ◀ W2
        }
        acc = acc | (d << k);
        i = i + 1;
        k = k + 4;
    }
    assert(s@.subrange(0, s.len() as int) =~= s@);  // ◀ W2
    acc
}

} // verus!
