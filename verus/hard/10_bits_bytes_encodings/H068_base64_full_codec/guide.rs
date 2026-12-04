/* Guide for H068 (Base64 with padding).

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
  - From a terminal: `tools/check-file verus/hard/10_bits_bytes_encodings/H068_base64_full_codec/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H068` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (Base16 hex digits and Base32
groups, RFC 4648 §8 and §6, not Base64).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, Vec and v@, Seq,
spec fn, proof fn, recursive spec fns with decreases), M037 (`=~=`), M121 and M128
(`by (bit_vector)` with requires, the group codec, an Option helper with `?`).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// hex_char(v): the Base16 alphabet (RFC 4648 §8) for a digit v < 16: '0'..'9' for 0-9, 'A'..'F'
// for 10-15. is_hex(c): c is one of those 16 characters.
pub open spec fn hex_char(v: u8) -> u8 {
    if v < 10 {
        (0x30 + v) as u8
    } else {
        (0x41 + (v - 10)) as u8
    }
}

pub open spec fn is_hex(c: u8) -> bool {
    (0x30 <= c <= 0x39) || (0x41 <= c <= 0x46)
}

// hex(s): Base16 of a whole buffer, from the front: each byte gives two digits, high digit first.
pub open spec fn hex(s: Seq<u8>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        seq![hex_char(s[0] / 16), hex_char(s[0] % 16)] + hex(s.subrange(1, s.len() as int))
    }
}

// Exec helpers, already verified (no steps): the value of one hex character, and the byte of two
// hex characters (None exactly when one of them is not a hex digit).
fn hex_value(c: u8) -> (r: Option<u8>)
    ensures
        r matches Some(v) ==> v < 16 && hex_char(v) == c,
        r is None <==> !is_hex(c),
{
    if 0x30 <= c && c <= 0x39 {
        Some(c - 0x30)
    } else if 0x41 <= c && c <= 0x46 {
        Some(c - 0x41 + 10)
    } else {
        None
    }
}

fn hex_byte(c0: u8, c1: u8) -> (r: Option<u8>)
    ensures
        r matches Some(b) ==> hex_char(b / 16) == c0 && hex_char(b % 16) == c1,
        r is None <==> !(is_hex(c0) && is_hex(c1)),
{
    let v0 = hex_value(c0)?;
    let v1 = hex_value(c1)?;
    Some(v0 * 16 + v1)
}

// b32_char(v): the Base32 alphabet (RFC 4648 §6) for v < 32: 'A'..'Z' for 0-25, '2'..'7' for
// 26-31. b32_group: the 8 characters of 5 bytes, read as one 40-bit number n (bit 0 = least
// significant), 5 bits per character, most significant first. b32(s): every whole 5-byte group.
pub open spec fn b32_char(v: u8) -> u8 {
    if v < 26 {
        (0x41 + v) as u8
    } else {
        (0x32 + (v - 26)) as u8
    }
}

pub open spec fn b32_group(a: u8, b: u8, c: u8, d: u8, e: u8) -> Seq<u8> {
    let n = a * 0x1_0000_0000 + b * 0x100_0000 + c * 0x1_0000 + d * 0x100 + e;
    seq![b32_char((n / 0x8_0000_0000) as u8), b32_char(((n / 0x4000_0000) % 32) as u8),
        b32_char(((n / 0x200_0000) % 32) as u8), b32_char(((n / 0x10_0000) % 32) as u8),
        b32_char(((n / 0x8000) % 32) as u8), b32_char(((n / 0x400) % 32) as u8),
        b32_char(((n / 0x20) % 32) as u8), b32_char((n % 32) as u8)]
}

pub open spec fn b32(s: Seq<u8>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() < 5 {
        Seq::empty()
    } else {
        b32_group(s[0], s[1], s[2], s[3], s[4]) + b32(s.subrange(5, s.len() as int))
    }
}

// Exec helpers, already verified (no steps): one Base32 character, and the 8 characters of a
// group (shifts and masks, one bit_vector assert, as in the medium Base64 group codec).
fn b32_digit(v: u8) -> (c: u8)
    requires
        v < 32,
    ensures
        c == b32_char(v),
{
    if v < 26 { 0x41 + v } else { 0x32 + (v - 26) }
}

fn b32_encode_group(a: u8, b: u8, c: u8, e: u8, f: u8) -> (d: Vec<u8>)
    ensures
        d@ == b32_group(a, b, c, e, f),
{
    let n: u64 = ((a as u64) << 32) | ((b as u64) << 24) | ((c as u64) << 16) | ((e as u64) << 8) | (f as u64);
    assert(n == a * 0x1_0000_0000 + b * 0x100_0000 + c * 0x1_0000 + e * 0x100 + f
        && n >> 35 == n / 0x8_0000_0000 && (n >> 30) & 31 == (n / 0x4000_0000) % 32
        && (n >> 25) & 31 == (n / 0x200_0000) % 32 && (n >> 20) & 31 == (n / 0x10_0000) % 32
        && (n >> 15) & 31 == (n / 0x8000) % 32 && (n >> 10) & 31 == (n / 0x400) % 32
        && (n >> 5) & 31 == (n / 0x20) % 32 && n & 31 == n % 32) by (bit_vector)
        requires
            n == ((a as u64) << 32) | ((b as u64) << 24) | ((c as u64) << 16) | ((e as u64) << 8) | (f as u64),
            ;
    let mut d = Vec::new();
    d.push(b32_digit((n >> 35) as u8));
    d.push(b32_digit(((n >> 30) & 31) as u8));
    d.push(b32_digit(((n >> 25) & 31) as u8));
    d.push(b32_digit(((n >> 20) & 31) as u8));
    d.push(b32_digit(((n >> 15) & 31) as u8));
    d.push(b32_digit(((n >> 10) & 31) as u8));
    d.push(b32_digit(((n >> 5) & 31) as u8));
    d.push(b32_digit((n & 31) as u8));
    d
}

// ==== Part R ==================================================================================

// R1 · a proof fn that calls itself on s.subrange(1, s.len() as int) (induction from the front)
// changes the CONTEXT: the call puts its ensures for the shorter sequence, the induction
// hypothesis, into the context. hex(s) unfolds one level by itself (two digits, then hex of the
// rest), and nothing more: without the hypothesis the length of the rest is unknown.
proof fn r1_hex_len(s: Seq<u8>)
    ensures
        hex(s).len() == 2 * s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        r1_hex_len(s.subrange(1, s.len() as int));  // ◀ R1
    }
}

// R2 · a fact about u + w, by induction on u, changes the CONTEXT twice. b32(u + w) unfolds to
// the first group of u, then b32 of (u + w) minus its first 5 bytes. The hypothesis is about
// u.subrange(5, ..) + w, a different-looking sequence: `=~=` proves the two equal element by
// element, so that the hypothesis (the recursive call) applies to the unfolded term. (The hide
// line is R3. Here it is optional: without it the lemma still verifies, and only a missing step
// shows as "rlimit exceeded" instead of a postcondition. Do not copy that freedom: in the
// exercise, lemma_b64_rest and lemma_b64_injective run out of resources without it.)
proof fn r2_b32_concat(u: Seq<u8>, w: Seq<u8>)
    requires
        u.len() % 5 == 0,
    ensures
        b32(u + w) == b32(u) + b32(w),
    decreases u.len(),
{
    hide(b32_group);
    if u.len() > 0 {
        // ? assert(b32(u + w) == b32(u) + b32(w));
        assert((u + w).subrange(5, (u + w).len() as int) =~= u.subrange(5, u.len() as int) + w);  // ◀ R2
        r2_b32_concat(u.subrange(5, u.len() as int), w);  // ◀ R2
    }
}

// R3 · `hide(f);` changes the CONTEXT: from that line to the end of the function, the body of
// the non-recursive spec fn f is unknown, and f is only a name. Without it the solver unfolds f
// at every call it meets, and b32_group's `/` and `%` on a 40-bit number make it lose its way on
// arithmetic it does need, here the invariant `i % 5 == 0`: "rlimit exceeded" on the loop. The
// loop never needs the 8 characters: the helper's ensures and R2 speak of b32_group(…) whole.
fn r3_b32(data: &[u8]) -> (out: Vec<u8>)
    ensures
        out@ == b32(data@.subrange(0, data.len() - data.len() % 5)),
{
    hide(b32_group);  // ◀ R3
    let n = data.len();
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while n - i >= 5
        invariant
            n == data.len(),
            i <= n,
            i % 5 == 0,
            out@ == b32(data@.subrange(0, i as int)),
        decreases n - i,
    {
        let mut d = b32_encode_group(data[i], data[i + 1], data[i + 2], data[i + 3], data[i + 4]);
        proof {
            let s = data@.subrange(i as int, i + 5);
            assert(b32(s.subrange(5, 5)).len() == 0);
            r2_b32_concat(data@.subrange(0, i as int), s);
            assert(data@.subrange(0, i as int) + s =~= data@.subrange(0, i + 5));
        }
        out.append(&mut d);
        i = i + 5;
    }
    out
}

// R4 · at `return None;` the completeness ensures `forall|v| hex(v) == t@ ==> r is Some` becomes
// the GOAL "no v has hex(v) == t@". `assert forall|v| … implies false by { … }` proves it for an
// arbitrary v, and the block may call lemmas at that v. Here the length lemma says every hex(v)
// has even length.
fn r4_odd_length(t: &[u8]) -> (r: Option<u8>)
    ensures
        forall|v: Seq<u8>| #[trigger] hex(v) == t@ ==> r is Some,
{
    if t.len() % 2 == 1 {
        proof {
            // ? assert(forall|v: Seq<u8>| #[trigger] hex(v) == t@ ==> false);
            assert forall|v: Seq<u8>| #[trigger] hex(v) == t@ implies false by {
                r1_hex_len(v);  // ◀ R4
            }
        }
        return None;
    }
    Some(0)
}

// R5 · injectivity, hex(u) == hex(v) ==> u == v, by induction on both at once: one recursive
// call on both tails. The hypothesis needs hex of the tails to be equal: each is the text after
// the first two digits (`=~=` against the subrange of the common text). The first bytes agree
// because their two digits agree.
proof fn r5_hex_injective(u: Seq<u8>, v: Seq<u8>)
    requires
        hex(u) == hex(v),
    ensures
        u == v,
    decreases u.len(),
{
    r1_hex_len(u);
    r1_hex_len(v);
    if u.len() > 0 {
        let t = hex(u);
        assert(hex(u.subrange(1, u.len() as int)) =~= t.subrange(2, t.len() as int));  // ◀ R5
        assert(hex(v.subrange(1, v.len() as int)) =~= t.subrange(2, t.len() as int));  // ◀ R5
        r5_hex_injective(u.subrange(1, u.len() as int), v.subrange(1, v.len() as int));  // ◀ R5
        assert(t[0] == hex_char(v[0] / 16) && t[1] == hex_char(v[0] % 16));  // ◀ R5
        assert(u =~= u.subrange(0, 1) + u.subrange(1, u.len() as int));
        assert(v =~= v.subrange(0, 1) + v.subrange(1, v.len() as int));
        assert(u.subrange(0, 1) =~= v.subrange(0, 1));
    }
}

// R6 · at a Some exit, the completeness ensures asks that the result equal EVERY v with
// hex(v) == t@. Soundness (hex(w@) == t@) plus injectivity gives it: for an arbitrary such v,
// hex(v) == hex(w@), so v == w@.
fn r6_some_exit(t: &[u8], w: Vec<u8>) -> (r: Option<Vec<u8>>)
    requires
        hex(w@) == t@,
    ensures
        forall|v: Seq<u8>| #[trigger] hex(v) == t@ ==> (r matches Some(x) && x@ == v),
{
    proof {
        assert forall|v: Seq<u8>| #[trigger] hex(v) == t@ implies w@ == v by {
            r5_hex_injective(v, w@);  // ◀ R6
        }
    }
    Some(w)
}

// R7 · in exec code an Option is tested with d.is_none() (`d is None` is spec only: "cannot test
// variant in exec mode"), and d.unwrap() has the precondition d is Some. In `A || B`, B is
// checked knowing !A, so `d.is_none() || d.unwrap() == 0` is safe; the other order is not.
// In a proof block d.unwrap() (or d->0) is the spec form: no precondition, it just reads the value.
fn r7_nonzero(c0: u8, c1: u8) -> (r: Option<u8>)
    ensures
        r matches Some(b) ==> b != 0 && hex_char(b / 16) == c0,
{
    let d = hex_byte(c0, c1);
    // ? let bad = d.unwrap();
    // ? proof { let x = d.unwrap(); }
    if d.is_none() || d.unwrap() == 0 {
        return None;  // ◀ R7
    }
    d
}

// R8 · `a.append(&mut b)` changes the CONTEXT: afterwards a@ is the old a@ followed by the old
// b@, and b is empty. Keep the old values in `let ghost` names if a later proof needs them.
fn r8_join(a: Vec<u8>, b: Vec<u8>) -> (r: Vec<u8>)
    ensures
        r@ == a@ + b@,
{
    let mut r = a;
    let mut b = b;
    r.append(&mut b);  // ◀ R8
    // ? assert(b@.len() == 0);
    r
}

// R9 · `let ghost mut g: int = 0;` and `proof { g = g + 1; }` keep a counter that exists only for
// the proof. Invariants written with it (i == 4 * g, out.len() == 3 * g) are linear: no `/` or
// `%` for the solver to struggle with, and i % 4 == 0 is not needed at all.
fn r9_quads(t: &[u8]) -> (out: Vec<u8>)
    requires
        t.len() % 4 == 0,
    ensures
        4 * out.len() == 3 * t.len(),
{
    let n = t.len();
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    let ghost mut g: int = 0;
    while i < n
        invariant
            n == t.len(),
            n % 4 == 0,
            i <= n,
            i == 4 * g,
            out.len() == 3 * g,
        decreases n - i,
    {
        out.push(0);
        out.push(0);
        out.push(0);
        i = i + 4;
        proof { g = g + 1; }  // ◀ R9
    }
    out
}

// ==== Part W ==================================================================================

// W1 · R6 + R7: decode exactly two hex characters, sound and complete. With a text this short
//   the None exit needs no proof: the solver unfolds hex(v) for a one-byte v, sees two digits,
//   and they are hex characters, so hex_byte would have been Some (a longer text needs R4). Soundness needs
//   hex(w@) unfolded down to the empty rest, and completeness is R6.
fn w1_decode_one(t: &[u8]) -> (res: Option<Vec<u8>>)
    requires
        t.len() == 2,
    ensures
        res matches Some(w) ==> hex(w@) == t@,
        forall|v: Seq<u8>| #[trigger] hex(v) == t@ ==> (res matches Some(w) && w@ == v),
{
    let d = hex_byte(t[0], t[1]);
    if d.is_none() {
        return None;
    }
    let mut w: Vec<u8> = Vec::new();
    w.push(d.unwrap());
    assert(hex(w@.subrange(1, 1)).len() == 0);  // ◀ W1
    proof {
        assert forall|v: Seq<u8>| #[trigger] hex(v) == t@ implies w@ == v by {
            r5_hex_injective(v, w@);  // ◀ W1
        }
    }
    Some(w)
}

} // verus!
