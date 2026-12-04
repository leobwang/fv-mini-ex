/* Guide for H134 (MoldUDP64 packet: parse, sequence numbers, round trip).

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
  - From a terminal: `tools/check-file verus/hard/20_trading_systems/H134_itch_packet_parse/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H134` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no market-data messages, no
packet header, no sequence numbers).
Assumed: M240 and M241 (bounds checks, early return None, widened byte arithmetic,
reveal_with_fuel, >> and `as u8` with by (bit_vector)), and Verus loops with invariants.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// frames(s) cuts s into frames. A frame is a length byte k, then k payload bytes. frames(s) is
// the list of payloads in order, or None when a frame runs past the end of s. It peels off the
// FIRST frame: frames(s) is defined from frames of the bytes after it.
spec fn frames(s: Seq<u8>) -> Option<Seq<Seq<u8>>>
    decreases s.len(),
{
    if s.len() == 0 {
        Some(seq![])
    } else if s.len() < 1 + s[0] {
        None
    } else {
        match frames(s.subrange(1 + s[0], s.len() as int)) {
            Some(t) => Some(seq![s.subrange(1, 1 + s[0])] + t),
            None => None,
        }
    }
}

// frame(p) writes the payload p (p.len() < 256) as one frame; enc(ps) writes every payload of
// ps as a frame, in order. enc peels off the FIRST payload.
spec fn frame(p: Seq<u8>) -> Seq<u8> {
    seq![p.len() as u8] + p
}

spec fn enc(ps: Seq<Seq<u8>>) -> Seq<u8>
    decreases ps.len(),
{
    if ps.len() == 0 { seq![] } else { frame(ps[0]) + enc(ps.drop_first()) }
}

fn first_of(p: &[u8]) -> (r: u8)
    requires
        p.len() > 0,
    ensures
        r == p@[0],
{
    p[0]
}

// ==== Part R ==================================================================================

// R1 · `&s[a..b]` adds a GOAL to the GOAL LIST, then changes the CONTEXT. The goal is
// a <= b <= s.len() (a precondition failure otherwise). Afterwards the sub-slice's view is
// s@.subrange(a, b), so what a callee's ensures says about its p@ is about that subrange of s.
fn r1_slice(s: &[u8], a: usize) -> (r: u8)
    requires
        a < s.len(),  // ◀ R1
    ensures
        r == s@[a as int],
{
    let t = &s[a..a + 1];
    // ? assert(t@ == s@.subrange(a as int, a + 1));
    first_of(t)
}

// R2 · `assert(t.subrange(c, d) =~= s.subrange(a + c, a + d));` for t = s.subrange(a, ..)
// changes the CONTEXT. The verifier knows each element of a subrange of a subrange, but when the
// subrange is the argument of a spec fn (frames(..) here), it does not compare it with the other
// subrange by itself. =~= makes it compare them element by element; afterwards the two calls are
// known to be equal.
proof fn r2_nested(s: Seq<u8>, a: int)
    requires
        0 <= a,
        a + 3 <= s.len(),
    ensures
        frames(s.subrange(a, s.len() as int).subrange(1, 3)) == frames(s.subrange(a + 1, a + 3)),
{
    // ? assert(s.subrange(a, s.len() as int).subrange(1, 3)[0] == s[a + 1]);
    assert(s.subrange(a, s.len() as int).subrange(1, 3) =~= s.subrange(a + 1, a + 3));  // ◀ R2
}

// R3 · `let ghost mut acc: Seq<T> = seq![];` with `proof { acc = acc.push(x); }` changes the
// CONTEXT: acc is a sequence that exists only for the proof, extended once per pass. An
// invariant about acc says what it holds; without the push, that invariant breaks.
fn r3_ghost_seq(s: &[u8]) {
    let ghost mut acc: Seq<u8> = seq![];
    for i in 0..s.len()
        invariant
            acc == s@.subrange(0, i as int),
    {
        proof { acc = acc.push(s@[i as int]); }  // ◀ R3
    }
    // ? assert(acc == s@);
    assert(acc =~= s@);
}

// R4 · `assert((x + y).subrange(x.len() as int, (x + y).len() as int) =~= y);` changes the
// CONTEXT, as R2 does, for a concatenation: the verifier knows each element of x + y, but a part
// of it passed to a spec fn is equal to y only after =~=.
proof fn r4_concat(x: Seq<u8>, y: Seq<u8>)
    ensures
        frames((x + y).subrange(x.len() as int, (x + y).len() as int)) == frames(y),
{
    // ? assert(forall|k: int| 0 <= k < y.len() ==> (x + y)[x.len() + k] == y[k]);
    assert((x + y).subrange(x.len() as int, (x + y).len() as int) =~= y);  // ◀ R4
}

// R5 · induction on a sequence: a proof fn with `decreases ps.len()` that calls itself on
// ps.drop_first() changes the CONTEXT: the call's ensures for the shorter sequence becomes known
// (the induction hypothesis). decreases adds the GOAL that ps.drop_first() is shorter.
proof fn r5_induction(ps: Seq<Seq<u8>>)
    ensures
        enc(ps).len() >= ps.len(),
    decreases ps.len(),
{
    if ps.len() > 0 {
        r5_induction(ps.drop_first());  // ◀ R5
    }
}

// R6 · a u16 cut into 2 bytes and read back. `>>` and `as u8` have no arithmetic meaning for the
// solver, so the fact that the bytes (x >> 8) as u8 and x as u8 spell x is a GOAL only
// `by (bit_vector)` proves; afterwards it is in the CONTEXT.
proof fn r6_u16(x: u16)
    ensures
        ((x >> 8u16) as u8) * 256 + (x as u8) == x,
{
    // ? assert(x >> 8u16 == x / 256);
    assert(((x >> 8u16) as u8) * 256 + (x as u8) == x) by (bit_vector);  // ◀ R6
}

// R6, 4 bytes: the same fact for a u32 cut into 4 bytes, each byte widened back to u32 and
// multiplied by its weight 0x100_0000, 0x1_0000, 0x100, 1. With 8 bytes, u64 and the weights
// 0x100_0000_0000_0000 … 0x100, 1 it has the same shape and is proved the same way.
proof fn r6_u32(x: u32)
    ensures
        x == ((x >> 24u32) as u8) as u32 * 0x100_0000 + ((x >> 16u32) as u8) as u32 * 0x1_0000
            + ((x >> 8u32) as u8) as u32 * 0x100 + (x as u8) as u32,
{
    assert(x == ((x >> 24u32) as u8) as u32 * 0x100_0000 + ((x >> 16u32) as u8) as u32 * 0x1_0000 + ((x >> 8u32) as u8) as u32 * 0x100 + (x as u8) as u32) by (bit_vector);  // ◀ R6
}

// ==== Part W ==================================================================================

// W1 · R2 + R3: count the frames of s, or None when one runs past the end. The invariant says
// "frames(s@) is acc followed by frames of the rest": at off == s.len() the rest is empty and
// frames of it is Some([]). Each pass unfolds frames at the rest once (by itself), and R2 lines up
// the rest's tail with s@.subrange(off + 1 + k, ..), where the next pass starts.
fn w1_count(s: &[u8]) -> (r: Option<usize>)
    ensures
        match frames(s@) {
            None => r is None,
            Some(t) => r == Some(t.len() as usize),
        },
{
    let mut off: usize = 0;
    let mut c: usize = 0;
    let ghost mut acc: Seq<Seq<u8>> = seq![];
    assert(s@.subrange(0, s.len() as int) =~= s@);  // ◀ W1
    while off < s.len()
        invariant
            off <= s.len(),
            c == acc.len(),
            c <= off,  // ◀ W1
            frames(s@) == match frames(s@.subrange(off as int, s.len() as int)) { Some(t) => Some(acc + t), None => None },  // ◀ W1
        decreases s.len() - off,
    {
        let ghost rest = s@.subrange(off as int, s.len() as int);
        let k = s[off] as usize;
        if s.len() - off - 1 < k {
            return None;
        }
        proof {
            assert(rest.subrange(1 + k, rest.len() as int) =~= s@.subrange(off + 1 + k, s.len() as int));  // ◀ W1
            acc = acc.push(rest.subrange(1, 1 + k));  // ◀ W1
        }
        off = off + 1 + k;
        c = c + 1;
    }
    Some(c)
}

// W2 · R4: one frame in front of any bytes. frames unfolds once at frame(p) + rest by
// itself; it then needs the payload and the tail as subranges, each lined up by =~= (R4). The
// length byte p.len() as u8 is p.len() itself, because p.len() < 256 is known (no bit_vector for
// a 1-byte length).
proof fn w2_frame(p: Seq<u8>, rest: Seq<u8>)
    requires
        p.len() < 256,
    ensures
        frames(frame(p) + rest) == match frames(rest) {
            Some(t) => Some(seq![p] + t),
            None => None,
        },
{
    let s = frame(p) + rest;
    assert(s.subrange(1, 1 + p.len() as int) =~= p);  // ◀ W2
    assert(s.subrange(1 + p.len() as int, s.len() as int) =~= rest);  // ◀ W2
}

} // verus!
