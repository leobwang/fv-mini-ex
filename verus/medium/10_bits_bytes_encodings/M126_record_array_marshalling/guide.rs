/* Guide for M126 (Marshal an array of records).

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
  - From a terminal: `tools/check-file verus/medium/10_bits_bytes_encodings/M126_record_array_marshalling/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M126` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (u16 words in little-endian
order, 2 bytes each, instead of 7-byte big-endian records; no tag byte).
Assumed: Verus basics (fn, requires/ensures, while and for loops with invariants, u8/u16/usize,
Vec and v@, &[u8] slices and s@, spec fn, proof fn, Option), `assert(s =~= t);` and the
drop_last unfolding of a recursive spec fn on a prefix (M037), and `assert(F) by (bit_vector)
requires …;` (M121).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// le16(x) is the 2-byte LITTLE-endian encoding of a u16: the low byte first. (The exercise's
// records are big-endian, most significant byte first.)
pub open spec fn le16(x: u16) -> Seq<u8> {
    seq![(x % 256) as u8, (x / 256) as u8]
}

// le16_all(v) is the words of v encoded back to back. Like most recursive spec fns on sequences
// it peels off the LAST element.
pub open spec fn le16_all(v: Seq<u16>) -> Seq<u8>
    decreases v.len(),
{
    if v.len() == 0 { Seq::empty() } else { le16_all(v.drop_last()) + le16(v.last()) }
}

// high_at(buf, k): word k of the buffer buf (bytes 2k and 2k+1) has its top bit set.
pub open spec fn high_at(buf: Seq<u8>, k: int) -> bool {
    buf[2 * k + 1] >= 0x80
}

// ==== Part R ==================================================================================

// R1 · `r.push(a); r.push(b);` changes the CONTEXT: afterwards r@ is the old r@ followed by a, b,
// so r@ == old(r)@ + seq![a, b], and an `ensures` with `==` between sequences is checked element
// by element. When a and b are written with the same `/`, `%` and `as u8` as the spec (here
// le16), the two sides are the same terms: no proof at all. Written another way (a shift instead
// of `/ 256`), the ordinary solver no longer sees that they are equal.
fn r1_put(r: &mut Vec<u8>, x: u16)
    ensures
        final(r)@ == old(r)@ + le16(x),
{
    r.push((x % 256) as u8);
    r.push((x / 256) as u8);  // ◀ R1
    // ? assert(r@.len() == old(r)@.len() + 2);
    // ? assert((x / 256) as u8 == (x >> 8) as u8);
}

// R2 · `assert(v.subrange(0, k + 1).drop_last() =~= v.subrange(0, k));` changes the CONTEXT: it
// lets le16_all(v.subrange(0, k + 1)) unfold one element, into le16_all of the shorter prefix
// plus le16(v[k]). The verifier does not see by itself that the longer prefix without its last
// element is the shorter prefix; `=~=` makes it compare them element by element.
proof fn r2_unfold(v: Seq<u16>, k: int)
    requires
        0 <= k < v.len(),
    ensures
        le16_all(v.subrange(0, k + 1)) == le16_all(v.subrange(0, k)) + le16(v[k]),
{
    assert(v.subrange(0, k + 1).drop_last() =~= v.subrange(0, k));  // ◀ R2
}

// R3 · `assert(v.subrange(0, v.len() as int) =~= v);` changes the CONTEXT: afterwards the whole
// prefix IS v, so le16_all(the whole prefix) is le16_all(v). A loop invariant about the prefix
// done so far reaches i == v.len() at the end; this turns it into a statement about v. An `==`
// written directly in an assert is also checked element by element; inside a function argument
// (le16_all(…) == le16_all(v)) it is not.
proof fn r3_whole(v: Seq<u16>)
    ensures
        le16_all(v.subrange(0, v.len() as int)) == le16_all(v),
{
    // ? assert(v.subrange(0, v.len() as int) == v);
    assert(v.subrange(0, v.len() as int) =~= v);  // ◀ R3
}

// R4 · building a number from bytes with `<<` and `|` and relating it to the spec's `/` and `%`
// is ONE bit_vector assert, whose requires restate the `let` (the bit-vector solver sees nothing
// else). Widen each byte before shifting it: on a u8 a shift by 8 is a shift-amount error. Then
// (lo as u16) as u8 is lo: two casts of equal values are equal. The exercise's given parse_header
// is proved this way.
fn r4_join(lo: u8, hi: u8) -> (x: u16)
    ensures
        le16(x) == seq![lo, hi],
{
    // ? let bad: u16 = (hi << 8) as u16;
    let x: u16 = (lo as u16) | ((hi as u16) << 8);
    // ? assert(x % 256 == lo as u16);
    // ? assert(x % 256 == lo as u16 && x / 256 == hi as u16) by (bit_vector);
    assert(x % 256 == lo as u16 && x / 256 == hi as u16) by (bit_vector) requires x == (lo as u16) | ((hi as u16) << 8);  // ◀ R4
    x
}

// R5 · loop isolation: inside a `while` loop, facts from before it are not known, also a `let`
// such as n = s.len() / 2. Restated in the invariant, n == s.len() / 2 with i < n gives
// 2 * i + 1 < s.len() (division by a literal is understood), so the reads are in bounds and
// 2 * i cannot overflow.
fn r5_count_high(s: &[u8]) -> (c: usize)
    ensures
        c <= s.len() / 2,
{
    let n = s.len() / 2;
    let mut c: usize = 0;
    let mut i: usize = 0;
    while i < n
        invariant
            n == s.len() / 2,  // ◀ R5
            i <= n,
            c <= i,
        decreases n - i,
    {
        if s[2 * i + 1] >= 0x80 {
            c = c + 1;
        }
        i = i + 1;
    }
    c
}

// R6 · a GOAL `exists|j| P(j)` is proved only when a term matching its trigger is known for some
// witness. Here the trigger is high_at(s, j); the requires mention s[2 * i + 1] but not
// high_at(s, i), so the verifier has nothing to try. `assert(high_at(s, i));` names the witness:
// high_at's body is known, so the assert holds, and then the exists does too.
proof fn r6_witness(s: Seq<u8>, i: int)
    requires
        0 <= i < s.len() / 2,
        s[2 * i + 1] >= 0x80,
    ensures
        exists|j: int| 0 <= j < s.len() / 2 && #[trigger] high_at(s, j),
{
    assert(high_at(s, i));  // ◀ R6
}

// R7 · after `v.push(x)`, `assert(v@.drop_last() =~= old_v);` changes the CONTEXT: with old_v the
// view before the push (a `let ghost`), it lets le16_all(v@) unfold into le16_all(old_v) +
// le16(x). `v.push(x)` gives v@ == old_v.push(x), but not that dropping the last element gives
// old_v back.
fn r7_push(v: &mut Vec<u16>, x: u16)
    ensures
        le16_all(final(v)@) == le16_all(old(v)@) + le16(x),
{
    let ghost old_v = v@;
    v.push(x);
    // ? assert(v@.last() == x);
    assert(v@.drop_last() =~= old_v);  // ◀ R7
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: encode a Vec of u16 words, little-endian, back to back.
//   invariant: r is the encoding of the words done so far; in the body: push one word's bytes
//   (R1), then unfold le16_all on the longer prefix (R2); after the loop: the prefix is v (R3).
fn w1_encode(v: &Vec<u16>) -> (r: Vec<u8>)
    ensures
        r@ == le16_all(v@),
{
    let mut r: Vec<u8> = Vec::new();
    for i in 0..v.len()
        invariant
            r@ == le16_all(v@.subrange(0, i as int)),  // ◀ W1
    {
        r.push((v[i] % 256) as u8);
        r.push((v[i] / 256) as u8);
        assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));  // ◀ W1
    }
    assert(v@.subrange(0, v.len() as int) =~= v@);  // ◀ W1
    r
}

// W2 · R4 + R5 + R7: decode a buffer into u16 words; None only for an odd length.
//   early return on a bad length; invariants: n restated (R5), i <= n, and "v decodes the first
//   2 * i bytes"; in the body: one word by r4_join (R4), push, unfold le16_all on the pushed v (R7).
fn w2_decode(s: &[u8]) -> (r: Option<Vec<u16>>)
    ensures
        r matches Some(v) ==> le16_all(v@) == s@,
        r is None ==> s.len() % 2 != 0,
{
    if s.len() % 2 != 0 {
        return None;
    }
    let n = s.len() / 2;
    let mut v: Vec<u16> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            n == s.len() / 2,
            i <= n,  // ◀ W2
            le16_all(v@) == s@.subrange(0, 2 * i),  // ◀ W2
        decreases n - i,
    {
        let x = r4_join(s[2 * i], s[2 * i + 1]);
        let ghost old_v = v@;
        v.push(x);
        assert(v@.drop_last() =~= old_v);  // ◀ W2
        i = i + 1;
    }
    Some(v)
}

} // verus!
