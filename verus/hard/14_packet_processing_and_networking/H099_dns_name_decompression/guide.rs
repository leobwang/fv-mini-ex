/* Guide for H099 (DNS name decompression).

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
  - From a terminal: `tools/check-file verus/hard/14_packet_processing_and_networking/H099_dns_name_decompression/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H099` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a chain of data bytes with
one-byte back-links: no labels, no length bytes, no two-byte pointers).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, u8/usize,
slices and b@, Vec and v@, spec fn, proof fn, Seq::subrange, Option and match), H094's "decoded
so far, then the rest" invariant.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// chain(s, i, bound) reads a chain of data bytes in the buffer s from offset i. A byte 0 ends
// the chain. A byte 1..=127 is a data byte: it belongs to the result, and the chain goes on at
// i + 1. A byte b >= 128 is a back-link to the offset b - 128, followed only when that offset
// is below bound, the offset where the current run of the chain started; the target then starts
// the next run. None when the chain runs off the end of s or a back-link is not below bound.
pub open spec fn chain(s: Seq<u8>, i: int, bound: int) -> Option<Seq<u8>>
    decreases
        bound,  // ◀ R1
        s.len() - i,
{
    if i < 0 || i >= s.len() {
        None
    } else if s[i] == 0 {
        Some(seq![])
    } else if s[i] < 128 {
        match chain(s, i + 1, bound) {
            Some(t) => Some(seq![s[i]] + t),
            None => None,
        }
    } else if s[i] - 128 < bound {
        chain(s, s[i] - 128, s[i] - 128)
    } else {
        None
    }
}

// ==== Part R ==================================================================================

// R1 · `decreases a, b` (lexicographic) on a recursive spec fn changes the GOAL LIST: each
// recursive call must make the pair smaller in order, `a` smaller, or `a` the same and `b`
// smaller. `b` may grow when `a` shrinks. chain's back-link moves i backward (s.len() - i grows)
// but makes bound smaller; a data byte keeps bound and moves i forward. R1 has no function of
// its own: its step is the line `bound,` in chain's `decreases` at the top of this file. Without
// it the measure is s.len() - i alone, and the back-link call is not shown to terminate.

// R2 · `decreases a, b` on a `while` loop changes the GOAL LIST the same way: at the end of every
// pass that goes round again, the pair must be smaller in order. A loop that follows chain moves
// pos forward on a data byte (bound unchanged) and jumps back on a back-link (bound smaller).
fn r2_walk(s: &[u8], first: usize) -> (found: bool)
    requires
        first < s.len(),
{
    let n = s.len();
    let mut pos = first;
    let mut bound = first;
    while pos < n
        invariant
            n == s.len(),
        decreases
            bound,  // ◀ R2
            n - pos,
    {
        let b = s[pos];
        if b == 0 {
            return true;
        } else if b < 128 {
            pos = pos + 1;
        } else if ((b - 128) as usize) < bound {
            pos = (b - 128) as usize;
            bound = pos;
        } else {
            return false;
        }
    }
    false
}

// R3 · the invariant "the whole answer is what is written so far, then the answer for the rest",
// with a match on the Option (H094's R3), changes the GOAL LIST of a loop that jumps: here the
// rest is chain at (pos, bound), and both move at a back-link. At a back-link chain at (pos,
// bound) unfolds to chain at the target, with the target as the new bound, so setting
// pos = bound = target keeps the invariant with nothing to add (the probe).
fn r3_collect(s: &[u8], first: usize) -> (r: Option<Vec<u8>>)
    requires
        first < s.len(),
    ensures
        match chain(s@, first as int, first as int) {
            Some(t) => r matches Some(v) && v@ == t,
            None => r is None,
        },
{
    let n = s.len();
    let mut pos = first;
    let mut bound = first;
    let mut out: Vec<u8> = Vec::new();
    while pos < n
        invariant
            n == s.len(),
            chain(s@, first as int, first as int) == match chain(s@, pos as int, bound as int) { Some(t) => Some(out@ + t), None => None },  // ◀ R3
        decreases bound, n - pos,
    {
        let b = s[pos];
        if b == 0 {
            return Some(out);
        } else if b < 128 {
            out.push(b);
            pos = pos + 1;
        } else if ((b - 128) as usize) < bound {
            // ? assert(chain(s@, pos as int, bound as int) == chain(s@, b - 128, b - 128));
            pos = (b - 128) as usize;
            bound = pos;
        } else {
            return None;
        }
    }
    None
}

// R4 · a recursive proof fn with `decreases a, b` changes the CONTEXT: a call at arguments where
// the pair is smaller gives the lemma's `ensures` there, the induction hypothesis. chain unfolds
// one level by itself; each case that recurses needs the call at the same arguments chain uses.
// The lemma: bytes appended after s do not change a chain that s already reads to the end.
proof fn r4_extend(s: Seq<u8>, extra: Seq<u8>, pos: int, bound: int)
    requires
        chain(s, pos, bound) is Some,
    ensures
        chain(s + extra, pos, bound) == chain(s, pos, bound),
    decreases bound, s.len() - pos,
{
    if s[pos] != 0 && s[pos] < 128 {
        r4_extend(s, extra, pos + 1, bound);  // ◀ R4
    } else if s[pos] >= 128 {
        r4_extend(s, extra, s[pos] - 128, s[pos] - 128);  // ◀ R4
    }
}

// R5 · `assert(F) by (bit_vector) requires A;` changes the CONTEXT: `&`, `<<` and `|` have no
// arithmetic meaning, and this assert gives F, proved by the bit-vector solver from A alone. The
// field: an IPv4 flags-and-fragment-offset pair of bytes b0 b1 whose top three bits are 010 (Don't
// Fragment set), so 0x40 <= b0 < 0x60, and the offset is the low 13 bits. Without `requires`
// the solver does not know the top bits, and the assert is false at some b0 (the probe).
// R5 is optional for the exercise: its arithmetic form `* 256 +` needs no step.
fn r5_frag_offset(b0: u8, b1: u8) -> (o: u16)
    requires
        0x40 <= b0 < 0x60,
    ensures
        o == (b0 - 0x40) * 256 + b1,
{
    // ? assert(((b0 & 0x1F) as u16) << 8 | b1 as u16 == ((b0 - 0x40) as u16) * 256 + b1 as u16) by (bit_vector);
    assert(((b0 & 0x1F) as u16) << 8 | b1 as u16 == ((b0 - 0x40) as u16) * 256 + b1 as u16) by (bit_vector) requires 0x40 <= b0 < 0x60;  // ◀ R5
    ((b0 & 0x1F) as u16) << 8 | b1 as u16
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 and a cap: collect the chain, but answer None when it has more than 100 data
// bytes. The invariant out.len() <= 100 keeps the final `return Some(out)` inside the cap, and
// the early exit keeps that invariant: a 101st data byte means the whole chain is too long.
fn w1_collect_capped(s: &[u8], first: usize) -> (r: Option<Vec<u8>>)
    requires
        first < s.len(),
    ensures
        match chain(s@, first as int, first as int) {
            Some(t) => if t.len() <= 100 { r matches Some(v) && v@ == t } else { r is None },
            None => r is None,
        },
{
    let n = s.len();
    let mut pos = first;
    let mut bound = first;
    let mut out: Vec<u8> = Vec::new();
    while pos < n
        invariant
            n == s.len(),
            out.len() <= 100,  // ◀ W1
            chain(s@, first as int, first as int) == match chain(s@, pos as int, bound as int) { Some(t) => Some(out@ + t), None => None },
        decreases bound, n - pos,
    {
        let b = s[pos];
        if b == 0 {
            return Some(out);
        } else if b < 128 {
            if out.len() == 100 { return None; }  // ◀ W1
            out.push(b);
            pos = pos + 1;
        } else if ((b - 128) as usize) < bound {
            pos = (b - 128) as usize;
            bound = pos;
        } else {
            return None;
        }
    }
    None
}

} // verus!
