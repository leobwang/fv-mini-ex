// H099 | DNS name decompression | 1-2 h | lexicographic decreases on a spec fn, a while loop and a proof fn, whole-equals-written-plus-rest invariant across backward jumps, match on Option in a loop invariant, output-length bound with early exit, bit_vector bridge for a mask and shift (optional), append loop with a ghost snapshot, induction along a pointer chain
// GOAL
//   Expand a domain name in a DNS message into its uncompressed wire form (RFC 1035 §4.1.4,
//   message compression). Subset: a message m of at most 512 bytes (DNS over UDP, no EDNS);
//   m@ is m as a Seq<u8>. A name read from offset pos is a run of labels, each a length byte L
//   in 1..=63 followed by L bytes; a byte 0 ends the name. A byte c >= 0xC0 (top two bits 11)
//   and the byte d after it form a pointer to the offset t = (c - 0xC0) * 256 + d (the low 14
//   bits): the name goes on at t. Length bytes 64..=191 are invalid. A segment is the part of a
//   name read from one offset (the start, or a pointer's target) up to its 0 or its pointer.
//   Stricter than RFC 1035, as in hardened resolvers: a pointer must point strictly before the
//   start of its own segment (so only backward, and a pointer chain cannot loop).
//   name_at(m, pos, bound) is the expanded name read from pos, where bound is the start of the
//   current segment: every length byte and label, then the final 0. It is None when the name is
//   malformed or runs past the end of m.
//   Return name_at(m@, start, start) when it is Some and at most 255 bytes long (the RFC 1035
//   §2.3.4 limit on a name), and None otherwise. Never panic.
//
// GUIDE
//   Entries R1–R5 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//   R5 (optional) is the mask-and-shift form of pointer_target; plain `* 256 +` needs no step.
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · decompress
  1. n = m.len(); a cursor pos and the current segment's start bound, both start; the result
     out: Vec<u8>, empty.
  2. One loop: while pos < n. A pointer moves pos backward, so n - pos alone does not shrink.
     A pointer does make bound smaller, and a label keeps bound and moves pos forward: the
     measure is the pair (bound, n - pos), in that order.                                    R2
  3. Invariants, in words:
       n is m's length                       restated: the reads m[pos] and m[pos + 1]
       out has fewer than 255 bytes          room for the final 0 inside the limit, and   W1
                                             no overflow in the room test of step 4
       name_at of the whole name is "out,    what is written so far, then the rest. Across  R3
         then name_at at (pos, bound)" when  a pointer it holds with nothing to add: name_at
         that is Some, and None when it is   at the pointer is name_at at its target, with
         None                                the target as the new bound
  4. In the body, follow name_at's cases in order:
       0          push it, return Some(out)
       1..=63     L is the byte. Return None unless the label fits (test without adding to
                  pos). Return None when out, the length byte and the label leave no room for
                  the final 0: the rest of the name is at least one byte, by the milestone
                  lemma_name_nonempty at the label's end (R4). Else append the length byte
                  and the label (the milestone append_label) and step 1 + L.            W1
       >= 0xC0    return None unless a second byte exists. t is the milestone
                  pointer_target (R5 optional). Return None unless t < bound; then pos = t,
                  bound = t.
       otherwise  return None.
  5. After the loop pos >= n, where name_at is None: return None.
  Checkpoints (try them on a copy with tools/check-file <copy>). Without the restated length:
  the note "while loop: not all errors may have been reported; rerun with a higher value for
  --multiple-errors", then "precondition not met: index in bounds for this access" on m[pos]
  and on m[pos + 1]. Without the bound on out: the note, then "postcondition not satisfied" at
  return Some(out), and "possible arithmetic underflow/overflow" on the room test. Without the
  room test: "invariant not satisfied at end of loop body" on the bound on out. Without the
  lemma call: "postcondition not satisfied" at that return None. Without the name_at invariant:
  the note, then "postcondition not satisfied" at return Some(out), at the first return None
  and at the final None. With the measure n - pos alone: "decreases not satisfied at end of
  loop". Accepting t == bound: the note, then "decreases not satisfied at end of loop" and
  "invariant not satisfied at end of loop body" on the name_at invariant. Writing the fits test
  as pos + 1 + L > n: "possible arithmetic underflow/overflow". Reading m[pos + 1] before the
  test: "precondition not met: index in bounds for this access".
*/
// BEGIN SPEC
spec fn name_at(m: Seq<u8>, pos: int, bound: int) -> Option<Seq<u8>>
    decreases bound, m.len() - pos,
{
    if pos < 0 || pos >= m.len() {
        None
    } else if m[pos] == 0 {
        Some(seq![0u8])
    } else if m[pos] <= 63 {
        let end = pos + 1 + m[pos];
        if end > m.len() {
            None
        } else {
            match name_at(m, end, bound) {
                Some(rest) => Some(m.subrange(pos, end) + rest),
                None => None,
            }
        }
    } else if m[pos] >= 0xC0 && pos + 1 < m.len() {
        let t = (m[pos] - 0xC0) * 256 + m[pos + 1];
        if t < bound { name_at(m, t, t) } else { None }
    } else {
        None
    }
}

fn decompress(m: &[u8], start: usize) -> (r: Option<Vec<u8>>)
    requires
        m.len() <= 512,
        start < m.len(),
    ensures
        match name_at(m@, start as int, start as int) {
            Some(n) => if n.len() <= 255 { r matches Some(v) && v@ == n } else { r is None },
            None => r is None,
        },
// END SPEC
{
    let n = m.len();
    let mut pos = start;
    let mut bound = start;
    let mut out: Vec<u8> = Vec::new();
    while pos < n
        invariant
            n == m.len(),
            out.len() < 255,
            name_at(m@, start as int, start as int) == match name_at(m@, pos as int, bound as int) {
                Some(rest) => Some(out@ + rest),
                None => None,
            },
        // WHY: a pointer moves pos backward, so n - pos alone can grow; bound shrinks there.
        decreases bound, n - pos,
    {
        let c = m[pos];
        if c == 0 {
            out.push(0);
            return Some(out);
        } else if c <= 63 {
            let l = c as usize;
            // WHY: not `pos + 1 + l > n`, which may overflow (the CVE pattern).
            if l >= n - pos {
                return None;
            }
            if out.len() + 1 + l >= 255 {
                // WHY: the rest of the name has at least its final 0, so the whole is > 255.
                proof { lemma_name_nonempty(m@, (pos + 1 + l) as int, bound as int); }
                return None;
            }
            append_label(&mut out, m, pos, l);
            pos = pos + 1 + l;
        } else if c >= 0xC0 {
            if n - pos < 2 {
                return None;
            }
            let t = pointer_target(c, m[pos + 1]);
            // WHY: `>=`, not `>`: a pointer to its own segment's start would loop forever.
            if t >= bound {
                return None;
            }
            pos = t;
            bound = t;
        } else {
            return None;
        }
    }
    None
}

// MILESTONE (optional: change or delete)
// Append the 1 + l bytes of m that start at pos (a length byte and its label) to out.
fn append_label(out: &mut Vec<u8>, m: &[u8], pos: usize, l: usize)
    requires
        pos + 1 + l <= m.len(),
    ensures
        final(out)@ == old(out)@ + m@.subrange(pos as int, pos + 1 + l),
{
    let ghost base = out@;
    let mut j = pos;
    while j < pos + 1 + l
        invariant
            pos <= j <= pos + 1 + l,
            pos + 1 + l <= m.len(),
            out@ == base + m@.subrange(pos as int, j as int),
        decreases pos + 1 + l - j,
    {
        out.push(m[j]);
        j = j + 1;
    }
}

// MILESTONE (optional: change or delete)
// The offset in a pointer whose two bytes are hi and lo: its low 14 bits.
fn pointer_target(hi: u8, lo: u8) -> (t: usize)
    requires
        hi >= 0xC0,
    ensures
        t == (hi - 0xC0) * 256 + lo,
        t < 0x4000,
{
    // WHY: `&`, `<<` and `|` mean nothing arithmetic without bit_vector; the plain
    // ((hi - 0xC0) as usize) * 256 + lo as usize would verify with no assert.
    assert(((hi & 0x3F) as u16) << 8 | lo as u16 == ((hi - 0xC0) as u16) * 256 + lo as u16)
        by (bit_vector)
        requires hi >= 0xC0;
    (((hi & 0x3F) as u16) << 8 | lo as u16) as usize
}

// MILESTONE (optional: change or delete)
// A name that name_at reads is never empty: it has its final 0 at least.
proof fn lemma_name_nonempty(m: Seq<u8>, pos: int, bound: int)
    ensures
        name_at(m, pos, bound) matches Some(s) ==> s.len() >= 1,
    decreases bound, m.len() - pos,
{
    if 0 <= pos < m.len() && m[pos] >= 0xC0 && pos + 1 < m.len() {
        let t = (m[pos] - 0xC0) * 256 + m[pos + 1];
        if t < bound {
            // WHY: a label adds its own bytes, so only the pointer case needs the hypothesis.
            lemma_name_nonempty(m, t, t);
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. One cursor loop that writes the name left to right (R3) and jumps back at pointers (R2),
    with a cap on out like W1's. The milestones: append_label is a push loop with a ghost
    snapshot of out, pointer_target is R5's mask-and-shift (or plain `* 256 +`), and
    lemma_name_nonempty is an induction along the pointer chain (R4).
H2. decompress: invariants n == m.len(), out.len() < 255 and the R3 match invariant over
    name_at(m@, pos, bound); decreases bound, n - pos. Label: test l >= n - pos, then
    out.len() + 1 + l >= 255 (call the lemma at pos + 1 + l before that return None).
    Pointer: test n - pos < 2, then t >= bound. append_label: a loop j from pos to pos + 1 + l
    with the requires restated and out@ == base + the bytes copied so far.
    lemma_name_nonempty: only the pointer case needs the recursive call.
H3. decompress:
        invariant n == m.len(), out.len() < 255,
            name_at(m@, start as int, start as int) == match name_at(m@, pos as int, bound as int) {
                Some(rest) => Some(out@ + rest), None => None },
        decreases bound, n - pos,
        label:   if out.len() + 1 + l >= 255 {
                     proof { lemma_name_nonempty(m@, (pos + 1 + l) as int, bound as int); }
                     return None; }
        pointer: let t = pointer_target(c, m[pos + 1]); if t >= bound { return None; }
                 pos = t; bound = t;
    append_label (ghost base = out@, j from pos):
        invariant pos <= j <= pos + 1 + l, pos + 1 + l <= m.len(),
                  out@ == base + m@.subrange(pos as int, j as int),
    pointer_target:
        assert(((hi & 0x3F) as u16) << 8 | lo as u16 == ((hi - 0xC0) as u16) * 256 + lo as u16)
            by (bit_vector) requires hi >= 0xC0;
    lemma_name_nonempty, in the pointer case with t < bound: lemma_name_nonempty(m, t, t);
*/
