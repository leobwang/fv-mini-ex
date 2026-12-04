// H105 | DER SEQUENCE children stay inside their parent | 35-60 min | nested TLV inside a parent window, recursive decomposition spec over Seq of tuples, prefix-free DER lengths, uniqueness lemma, two-direction loop invariant, #![trigger] on an invariant, =~= on cons and concat
// GOAL
//   DER (the Distinguished Encoding Rules of X.690) writes every value as TLV: one tag byte, a
//   length, then that many value bytes. A SEQUENCE's value is its children, TLVs back to back.
//   The caller has read the SEQUENCE's own header: its value is the window buf[start .. end).
//   Split the window into its children. A child is a triple c = (tag, vs, ve): the tag byte is
//   buf[s] at the child's first position s, the length header der_len(ve - vs) (M185's minimal
//   form, lengths < 65536: [n], [0x81, n] or [0x82, hi, lo] with hi = n / 256, lo = n % 256)
//   fills buf[s + 1 .. vs), and the value is buf[vs .. ve). Tags are single bytes:
//   tag & 31 != 31 (low 5 bits all set would start a multi-byte tag). This is a subset of DER:
//   any other tag byte is accepted, even 0x00 with length 0 (X.690's end-of-contents marker,
//   which real DER never contains). child_at(buf, s, e, c) says c is such a child at s that ends
//   inside the window [s, e), so ve <= e. decomp(buf, s, e, cs) says [s, e) is exactly the
//   children cs, back to back. Return Some(cs) only when decomp(buf, start, end, cs) holds, and
//   None only when no cs makes it hold. The trap is a child whose length points past end but
//   still inside buf: test it against the parent's end, never buf.len(). Nested-length bugs of
//   this kind let parsers of ASN.1 (Abstract Syntax Notation One, the type language that DER
//   serializes) read a sibling's or the next object's bytes as a child's value.
//
// GUIDE
//   Entries R1–R6 and the worked combination W1: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · parse_children
  The work is split over the three milestones below the spec; do them first, then the loop.
  1. lemma_der_len_unique: two lengths whose encodings both start at p are equal (DER lengths
     are prefix-free). One assert naming der_len(n)[0] as buf[p] is enough: the verifier then
     splits der_len's cases for both lengths itself.                                          R3
  2. lemma_child_unique: at most one child starts at s. Call step 1 at s + 1.
  3. parse_child, one child at pos inside the window [pos, end): M185's header logic, with
     every room test a subtraction from end, never from buf.len():
       end - pos >= 2            the tag byte and the first length byte
       the tag test              tag & 31 != 31: the same term as in child_at, no bit_vector
       the three length forms    with M185's minimality tests, the room again from end
       the window test           n <= end - vs: the child ends inside its parent            R1
     Each Some needs one =~= between the header bytes and der_len(n as nat): child_at is a
     spec fn, and an == inside a spec fn is not compared entry by entry for you.              R2
     Every rejection falls through to one None, proved by
       assert forall|c| child_at(buf@, pos as int, end as int, c) implies false by { … }
     whose body names the first length byte, buf@[pos + 1] == der_len(…)[0] (M185's R4, R5).
     That one line also rules out a 0x81 form with n < 128 and a 0x82 form with
     hi * 256 + lo < 256: no lemma about * 256, / 256 or % 256 is needed.
  4. The loop: parsed: Vec<(u8, usize, usize)> and pos, from start; `while pos < end` with
     `decreases end - pos`. Besides start <= pos <= end <= buf.len(), two invariants:
       back   every decomposition rest of [pos, end) extends parsed to a decomposition of
              [start, end); trigger it on the [start, end) side                     W1, R6
       fwd    every decomposition cs of [start, end) has at least parsed.len() children, and
              its tail after them decomposes [pos, end)                                     W1
     Before the loop, fwd needs cs.subrange(0, cs.len()) =~= cs, inside an assert forall.
  5. Body: match parse_child(buf, pos, end).
       None     return None. Nothing to prove: fwd plus parse_child's None rule out every cs.
       Some(c)  re-prove both invariants for c.2 BEFORE parsed.push(c) and pos = c.2, each
                with an assert forall:
                  back  cons c onto rest, and re-associate parsed + (c + rest)             R4
                  fwd   the tail's first child is c: lemma_child_unique in the by block (R5);
                        then the tail without it is the shorter tail                        R4
  6. After the loop: parsed@ + empty =~= parsed@, so back gives the Some ensures.
  Checkpoints. Without the R6 trigger on back: "postcondition not satisfied" on the Some
  ensures, and "assertion failed" on the back assert forall. Without the assert forall before the
  loop: "invariant not satisfied before loop" on fwd. Without the lemma_child_unique call:
  "assertion failed" on the fwd assert forall. Without step 6: "postcondition not satisfied"
  on the Some ensures. In parse_child, the window test against buf.len() instead of end:
  "postcondition not satisfied" on the Some ensures, at the Some exits; without a Some's =~=:
  "postcondition not satisfied" on the Some ensures, at that Some; with the None assert
  forall's body empty: "assertion failed" on that assert forall.
*/
// BEGIN SPEC
spec fn der_len(n: nat) -> Seq<u8> {
    if n < 128 {
        seq![n as u8]
    } else if n < 256 {
        seq![0x81u8, n as u8]
    } else {
        seq![0x82u8, (n / 256) as u8, (n % 256) as u8]
    }
}

spec fn child_at(buf: Seq<u8>, s: int, e: int, c: (u8, usize, usize)) -> bool {
    let tag = c.0;
    let vs = c.1 as int;
    let ve = c.2 as int;
    &&& s < e
    &&& buf[s] == tag
    &&& tag & 31 != 31
    &&& vs <= ve <= e
    &&& ve - vs < 65536
    &&& vs == s + 1 + der_len((ve - vs) as nat).len()
    &&& buf.subrange(s + 1, vs) == der_len((ve - vs) as nat)
}

spec fn decomp(buf: Seq<u8>, s: int, e: int, cs: Seq<(u8, usize, usize)>) -> bool
    decreases cs.len(),
{
    if cs.len() == 0 {
        s == e
    } else {
        child_at(buf, s, e, cs[0]) && decomp(buf, cs[0].2 as int, e, cs.drop_first())
    }
}

fn parse_children(buf: &[u8], start: usize, end: usize) -> (r: Option<Vec<(u8, usize, usize)>>)
    requires
        start <= end <= buf.len(),
    ensures
        r matches Some(cs) ==> decomp(buf@, start as int, end as int, cs@),
        r is None ==> forall|cs: Seq<(u8, usize, usize)>| !decomp(buf@, start as int, end as int, cs),
// END SPEC
{
    let mut parsed: Vec<(u8, usize, usize)> = Vec::new();
    let mut pos = start;
    assert forall|cs: Seq<(u8, usize, usize)>| decomp(buf@, start as int, end as int, cs)
        implies decomp(buf@, start as int, end as int, cs.subrange(0, cs.len() as int)) by {
        assert(cs.subrange(0, cs.len() as int) =~= cs);
    }
    while pos < end
        invariant
            start <= pos <= end <= buf.len(),
            // WHY: the automatic trigger would be the left side, decomp(.., pos, ..), a term that
            // neither the back step nor the code after the loop mentions.
            forall|rest: Seq<(u8, usize, usize)>|
                #![trigger decomp(buf@, start as int, end as int, parsed@ + rest)]
                decomp(buf@, pos as int, end as int, rest)
                ==> decomp(buf@, start as int, end as int, parsed@ + rest),
            forall|cs: Seq<(u8, usize, usize)>| #[trigger] decomp(buf@, start as int, end as int, cs)
                ==> parsed@.len() <= cs.len()
                && decomp(buf@, pos as int, end as int, cs.subrange(parsed@.len() as int, cs.len() as int)),
        decreases end - pos,
    {
        match parse_child(buf, pos, end) {
            None => {
                return None;
            },
            Some(c) => {
                assert forall|rest: Seq<(u8, usize, usize)>| decomp(buf@, c.2 as int, end as int, rest)
                    implies #[trigger] decomp(buf@, start as int, end as int, parsed@.push(c) + rest) by {
                    assert((seq![c] + rest).drop_first() =~= rest);
                    assert(parsed@ + (seq![c] + rest) =~= parsed@.push(c) + rest);
                }
                assert forall|cs: Seq<(u8, usize, usize)>| #[trigger] decomp(buf@, start as int, end as int, cs)
                    implies parsed@.len() + 1 <= cs.len()
                    && decomp(buf@, c.2 as int, end as int, cs.subrange(parsed@.len() + 1 as int, cs.len() as int)) by {
                    let tail = cs.subrange(parsed@.len() as int, cs.len() as int);
                    lemma_child_unique(buf@, pos as int, end as int, tail[0], c);
                    assert(tail.drop_first() =~= cs.subrange(parsed@.len() + 1 as int, cs.len() as int));
                }
                parsed.push(c);
                pos = c.2;
            },
        }
    }
    assert(parsed@ + Seq::<(u8, usize, usize)>::empty() =~= parsed@);
    Some(parsed)
}

// MILESTONE (optional: change or delete)
// DER lengths are prefix-free: two lengths whose encodings both start at p are equal.
proof fn lemma_der_len_unique(buf: Seq<u8>, p: int, n: nat, m: nat)
    requires
        0 <= p,
        n < 65536,
        m < 65536,
        p + der_len(n).len() <= buf.len(),
        p + der_len(m).len() <= buf.len(),
        buf.subrange(p, p + der_len(n).len()) == der_len(n),
        buf.subrange(p, p + der_len(m).len()) == der_len(m),
    ensures
        n == m,
{
    // WHY: naming one entry makes the verifier compare the two encodings with buf at all.
    assert(der_len(n)[0] == buf[p]);
}

// MILESTONE (optional: change or delete)
// At most one child starts at s: its tag, value start and value end are fixed by the bytes.
proof fn lemma_child_unique(buf: Seq<u8>, s: int, e: int, c1: (u8, usize, usize), c2: (u8, usize, usize))
    requires
        0 <= s,
        e <= buf.len(),
        child_at(buf, s, e, c1),
        child_at(buf, s, e, c2),
    ensures
        c1 == c2,
{
    lemma_der_len_unique(buf, s + 1, (c1.2 - c1.1) as nat, (c2.2 - c2.1) as nat);
}

// MILESTONE (optional: change or delete)
// One child at pos inside the window [pos, end), or None when no child fits there.
fn parse_child(buf: &[u8], pos: usize, end: usize) -> (r: Option<(u8, usize, usize)>)
    requires
        pos <= end <= buf.len(),
    ensures
        r matches Some(c) ==> child_at(buf@, pos as int, end as int, c),
        r is None ==> forall|c: (u8, usize, usize)| !child_at(buf@, pos as int, end as int, c),
{
    if end - pos >= 2 {
        let tag = buf[pos];
        if tag & 31 != 31 {
            let b0 = buf[pos + 1];
            if b0 < 0x80 {
                let n = b0 as usize;
                // WHY: end, not buf.len(): the child must end inside its parent.
                if n <= end - pos - 2 {
                    assert(buf@.subrange(pos + 1, pos + 2) =~= der_len(n as nat));
                    return Some((tag, pos + 2, pos + 2 + n));
                }
            } else if b0 == 0x81 && end - pos >= 3 && buf[pos + 2] >= 0x80 {
                let n = buf[pos + 2] as usize;
                if n <= end - pos - 3 {
                    assert(buf@.subrange(pos + 1, pos + 3) =~= der_len(n as nat));
                    return Some((tag, pos + 3, pos + 3 + n));
                }
            } else if b0 == 0x82 && end - pos >= 4 && buf[pos + 2] != 0 {
                let n = buf[pos + 2] as usize * 256 + buf[pos + 3] as usize;
                if n <= end - pos - 4 {
                    assert(buf@.subrange(pos + 1, pos + 4) =~= der_len(n as nat));
                    return Some((tag, pos + 4, pos + 4 + n));
                }
            }
        }
    }
    assert forall|c: (u8, usize, usize)| child_at(buf@, pos as int, end as int, c) implies false by {
        assert(buf@[pos + 1] == der_len((c.2 - c.1) as nat)[0]);
    }
    None
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do the milestones first. parse_child is M185 with a second bound: room and the child's
    length are measured against end (R1). The loop walks children like W1's items, and its
    invariant has two halves: "anything after pos extends parsed" (for Some) and "anything
    from start passes through pos after parsed" (for None).
H2. lemma_der_len_unique: one assert naming der_len(n)[0] (R3). lemma_child_unique: call it at
    s + 1. parse_child: one =~= per Some (R2), and M185's assert forall for None. Loop: the two
    invariants of W1 with decomp for items, back triggered on its right side (R6); in the
    body, cons/concat =~= for back (R4), and for fwd the lemma_child_unique call on the tail's
    first child (R5) plus a drop_first =~=.
H3. invariant start <= pos <= end <= buf.len(),
      forall|rest| #![trigger decomp(buf@, start as int, end as int, parsed@ + rest)]
          decomp(buf@, pos as int, end as int, rest) ==> decomp(buf@, start as int, end as int, parsed@ + rest),
      forall|cs| #[trigger] decomp(buf@, start as int, end as int, cs) ==> parsed@.len() <= cs.len()
          && decomp(buf@, pos as int, end as int, cs.subrange(parsed@.len() as int, cs.len() as int)),
    fwd step: let tail = cs.subrange(parsed@.len() as int, cs.len() as int);
              lemma_child_unique(buf@, pos as int, end as int, tail[0], c);
              assert(tail.drop_first() =~= cs.subrange(parsed@.len() + 1 as int, cs.len() as int));
*/
