/* Guide for H067 (UTF-8 decode with validation).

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
    Experiments edit this file in place; `git restore` it to start over.
  - From a terminal: `tools/check-file verus/hard/10_bits_bytes_encodings/H067_utf8_decode_validate/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H067` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (UTF-16, not UTF-8).
Assumed: Verus basics (fn, requires/ensures, spec fn, proof fn, `proof { }` blocks, Option),
`assert forall|x| … implies … by { … }` (ANNOTATION_EFFECTS.md), E109 (the frozen utf8 and
is_scalar; shifts and masks bridged by bit_vector), M121 (bit_vector requires, one per line).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// utf16(c) = the UTF-16 encoding (RFC 2781) of a code point c, in 16-bit units: one unit below
// 0x1_0000; otherwise v = c - 0x1_0000 has 20 bits, and the two units are the high surrogate
// 0xD800 + (top 10 bits of v) and the low surrogate 0xDC00 + (low 10 bits of v).
spec fn utf16(c: u32) -> Seq<u16> {
    if c < 0x1_0000 {
        seq![c as u16]
    } else {
        seq![(0xD800 + (c - 0x1_0000) / 1024) as u16, (0xDC00 + (c - 0x1_0000) % 1024) as u16]
    }
}

// is_cp(c): c is a code point that is not itself a surrogate (0xD800..0xE000), below 0x11_0000.
spec fn is_cp(c: u32) -> bool {
    (c < 0xD800 || 0xE000 <= c) && c < 0x11_0000
}

// ==== Part R ==================================================================================

// R1 · `assert(F) by (bit_vector) requires A1, A2, …;` changes the GOAL: a decoder assembles a
// value with masks, widening casts and shifts, and the spec speaks of `-`, `*` and `+`. Outside
// bit_vector the two have no relation. The bit-vector solver proves F from the A's alone (one per
// line, so each can be toggled): `hi & 0x3FF == hi - 0xD800` only for hi in 0xD800..=0xDBFF, so
// the bands are hypotheses, and so is the definition of v.
proof fn r1_pair(hi: u16, lo: u16, v: u32)
    requires
        0xD800 <= hi <= 0xDBFF,
        0xDC00 <= lo <= 0xDFFF,
        v == ((hi & 0x3FF) as u32) << 10 | (lo & 0x3FF) as u32,
    ensures
        v == (hi - 0xD800) * 1024 + (lo - 0xDC00),
{
    // ? assert(v == (hi - 0xD800) * 1024 + (lo - 0xDC00));
    assert(v == (hi - 0xD800) * 1024 + (lo - 0xDC00)) by (bit_vector)
        requires
            0xD800 <= hi <= 0xDBFF,  // ◀ R1
            0xDC00 <= lo <= 0xDFFF,  // ◀ R1
            v == ((hi & 0x3FF) as u32) << 10 | (lo & 0x3FF) as u32,  // ◀ R1
    ;
}

// R2 · `assert forall|i: int| 0 <= i < t.len() implies #[trigger] s[i] == t[i] by {}` changes the
// CONTEXT.
// Known: s.subrange(0, t.len()) == t, with t == utf16(c). A goal about s[0] needs s[0] == t[0],
// and the library fact that would give it fires only on a term t[i] (or
// s.subrange(0, n)[i]). Nothing mentions one, so the equality gives no unit. This forall creates
// the terms: its trigger is s[i], so each s[i] the goal mentions is matched with utf16(c)[i]
// (without the #[trigger] Verus picks s[i] itself and prints a low-confidence note). Here,
// inside an `assert forall` over every code point c, it shows that no encoding starts with a low
// surrogate.
proof fn r2_no_low_first(s: Seq<u16>)
    ensures
        forall|c: u32| is_cp(c) && #[trigger] utf16(c).len() <= s.len()
            && s.subrange(0, utf16(c).len() as int) == utf16(c) ==> !(0xDC00 <= s[0] <= 0xDFFF),
{
    assert forall|c: u32| is_cp(c) && #[trigger] utf16(c).len() <= s.len()
        && s.subrange(0, utf16(c).len() as int) == utf16(c) implies !(0xDC00 <= s[0] <= 0xDFFF) by {
        // ? assert(s[0] == utf16(c)[0]);
        assert forall|i: int| 0 <= i < utf16(c).len() implies #[trigger] s[i] == utf16(c)[i] by {}  // ◀ R2
    }
}

// R3 · `proof { lemma(s@); }` on a lemma whose ensures is a forall changes the CONTEXT for the
// rest of the function: the forall is known at every later return. A forall in the fn's own
// ensures is proved by taking an arbitrary c; its term `utf16(c).len()` matches the lemma's
// trigger, so the lemma's fact is used for that c. One call at the top serves every exit.
fn r3_low_first(s: &[u16]) -> (b: bool)
    ensures
        b ==> forall|c: u32| is_cp(c) && #[trigger] utf16(c).len() <= s.len()
            ==> s@.subrange(0, utf16(c).len() as int) != utf16(c),
{
    proof { r2_no_low_first(s@); }  // ◀ R3
    s.len() > 0 && 0xDC00 <= s[0] && s[0] <= 0xDFFF
}

// R4 · a reverse bridge called in exec code, `proof { r1_pair(hi, lo, v); }`, changes the CONTEXT:
// the masked v becomes the spec's sum, so v < 2^20 is known (the `+` cannot overflow) and the
// spec fn's arm `utf16(c)` evaluates to exactly the units that were read.
fn r4_pair(hi: u16, lo: u16) -> (c: u32)
    requires
        0xD800 <= hi <= 0xDBFF,
        0xDC00 <= lo <= 0xDFFF,
    ensures
        is_cp(c),
        utf16(c) == seq![hi, lo],
{
    let v: u32 = ((hi & 0x3FF) as u32) << 10 | (lo & 0x3FF) as u32;
    proof { r1_pair(hi, lo, v); }  // ◀ R4
    0x1_0000 + v
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4: a UTF-16 decoder, sound and complete. w1_lead says what the units of s
//   tell about any code point whose encoding starts s (R2 inside an `assert forall`); one call at
//   the top serves the completeness clause at every return (R3); the pair branch calls the
//   reverse bridge r1_pair before its Some (R4, with R1 inside).
proof fn w1_lead(s: Seq<u16>)
    ensures
        forall|c: u32| is_cp(c) && #[trigger] utf16(c).len() <= s.len()
            && s.subrange(0, utf16(c).len() as int) == utf16(c) ==> {
            &&& !(0xDC00 <= s[0] <= 0xDFFF)
            &&& s[0] < 0xD800 || 0xE000 <= s[0] ==> utf16(c).len() == 1 && c == s[0]
            &&& 0xD800 <= s[0] <= 0xDBFF ==> utf16(c).len() == 2 && 0xDC00 <= s[1] <= 0xDFFF
                && c == 0x1_0000 + (s[0] - 0xD800) * 1024 + (s[1] - 0xDC00)
        },
{
    assert forall|c: u32| is_cp(c) && #[trigger] utf16(c).len() <= s.len()
        && s.subrange(0, utf16(c).len() as int) == utf16(c) implies {
            &&& !(0xDC00 <= s[0] <= 0xDFFF)
            &&& s[0] < 0xD800 || 0xE000 <= s[0] ==> utf16(c).len() == 1 && c == s[0]
            &&& 0xD800 <= s[0] <= 0xDBFF ==> utf16(c).len() == 2 && 0xDC00 <= s[1] <= 0xDFFF
                && c == 0x1_0000 + (s[0] - 0xD800) * 1024 + (s[1] - 0xDC00)
        } by {
        assert forall|i: int| 0 <= i < utf16(c).len() implies #[trigger] s[i] == utf16(c)[i] by {}  // ◀ W1
    }
}

fn w1_utf16_decode(s: &[u16]) -> (r: Option<(u32, usize)>)
    ensures
        r matches Some((c, n)) ==> is_cp(c) && n == utf16(c).len() && n <= s.len()
            && s@.subrange(0, n as int) == utf16(c),
        forall|c: u32| is_cp(c) && #[trigger] utf16(c).len() <= s.len()
            && s@.subrange(0, utf16(c).len() as int) == utf16(c) ==> r == Some((c, utf16(c).len() as usize)),
{
    proof { w1_lead(s@); }  // ◀ W1
    if s.len() == 0 {
        return None;
    }
    let hi = s[0];
    if hi < 0xD800 || hi > 0xDFFF {
        return Some((hi as u32, 1));
    }
    if hi > 0xDBFF || s.len() < 2 {
        return None;
    }
    let lo = s[1];
    if lo < 0xDC00 || lo > 0xDFFF {
        return None;
    }
    let v: u32 = ((hi & 0x3FF) as u32) << 10 | (lo & 0x3FF) as u32;
    proof { r1_pair(hi, lo, v); }  // ◀ W1
    Some((0x1_0000 + v, 2))
}

} // verus!
