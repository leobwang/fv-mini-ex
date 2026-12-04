// H097 | IPv4 fragmentation and reassembly | 1-2 h | struct with a Vec field and a map_values view, Seq::flatten and lemma_flatten_push, extend_from_slice, offsets in 8-byte units with a u16 bound, take and subrange =~=, decoder loop with a match invariant, induction over a suffix from a running length, three holes linked by spec predicates, milestones
// GOAL
//   IPv4 fragmentation (RFC 791 §2.3 and §3.2): a router splits the payload p (bytes) of a
//   datagram that does not fit the next link into fragments, and the destination joins them
//   back. Subset: one datagram; fragments arrive in order, none lost, duplicated or overlapping
//   (no reordering, no RFC 5722); of the header only the 13-bit Fragment Offset and the MF (More
//   Fragments) flag. A fragment is a Frag { off, mf, data }: off counts 8-byte units (a fragment
//   whose data starts at byte b of p has off * 8 == b) and must be < 8192 (13 bits). k is the
//   fragment size in 8-byte units (set by the link's MTU): a full fragment carries 8 * k bytes.
//   datas(f) is the list of the fragments' data; s.flatten() joins a list of byte sequences in
//   order; len_before(f, i) is the number of data bytes in fragments 0 .. i - 1.
//   frag_ok(p, k, f): f is nonempty and its data joined is p; every fragment has 1 ..= 8k bytes,
//   off < 8192 and off * 8 == len_before(f, i); all but the last are full (8k bytes) with MF set;
//   the last has MF clear.
//   reasm(f) == reasm_from(f, 0) is the destination's check, from the front, with pos the length
//   of the data so far: off < 8192 and off * 8 == pos; the last fragment has MF clear; every
//   other has MF set and a length that is a multiple of 8. It is the data joined, or None at the
//   first failed check, and None for no fragments. The multiple-of-8 check is RFC 791's rule but
//   never decides the result here: offsets are checked against pos, which is then a multiple of
//   8, so a wrong length already fails the next fragment's offset check.
//   1. fragment(p, k) returns fragments with frag_ok(p@, k, r@), for k >= 1 and
//      1 <= p.len() <= 8 * 8191 (a sufficient bound: every offset is then at most 8190, within
//      13 bits).
//   2. reassemble(f) returns None exactly when reasm(f@) is None, and otherwise its bytes.
//   3. lemma_reasm_frag: for any f with frag_ok(p, k, f), reasm(f) == Some(p): the destination
//      accepts what the router sent and gets p back.
//
// GUIDE
//   Entries R1–R7 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The functions below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · fragment
  1. n = p.len(); size = 8 * k, the bytes of a full fragment (widen k to usize first); r, an
     empty Vec<Frag>; pos: usize, the next byte of p to send; off: u16, the same position in
     8-byte units. pos and off start at 0.
  2. One loop: while more than size bytes remain after pos, `n - pos > size` (decreases
     n - pos). Each pass sends one full fragment; the last fragment, 1 ..= size bytes, is sent
     after the loop. Invariants, in words:
       n is p's length, p's bound, k >= 1     restated (loop isolation): the copy's bounds, off's
                                              range, and a measure that goes down (M037 R3)
       size is 8 * k                          ties bytes to 8-byte units
       pos < n                                the guard `n - pos` cannot underflow           R7
       pos is 8 * off                         off follows pos: with pos < n, off < 8192; with
                                              the guard (pos + size < n), off + k fits a u16 R7
       the data pushed so far, joined, are    frag_ok's data clause for the part sent         W1
         the first pos bytes of p
       every fragment so far has size bytes;  one invariant each: frag_ok's clauses for a
       has MF set; has off < 8192; has        full fragment                                  R5
         off * 8 == len_before at its index
  3. In the body: copy p[pos .. pos + size] into a new Vec (R1) and build the Frag (MF set).
     In a proof block before the push, call the milestone lemma_push_frag on r@ and the new
     fragment. Push it, then move pos by size and off by k.                                    R1
  4. After the loop: the same for p[pos .. n], MF clear. frag_ok says "the data joined is p"
     inside a spec fn, so add one `=~=`: the first pos bytes of p followed by the last
     fragment's data are p. Name the fragment's data (x.data@) in it: it is
     Seq::empty() + p@.subrange(pos, n), not the term p@.subrange(pos, n).                 R1, R3
  The milestone lemma_push_frag: the data list of r.push(x) is r's data list with x's data
  pushed (`=~=`, W1), then the library lemma (R2). For the earlier fragments an assert forall
  whose block shows that the first i entries of the two data lists agree (R5). For the length
  in front of x, one `=~=`: the first r.len() entries of r.push(x)'s data list are r's (R3).
  Checkpoints (try them on a copy with `tools/check-file <copy>`). Without the lemma call in the
  loop: the note "while loop: not all errors may have been reported; rerun with a higher value
  for --multiple-errors", then "invariant not satisfied at end of loop body" on the joined-data
  invariant and on the off * 8 invariant. Without the call after the loop, or without the final
  `=~=`: "postcondition not satisfied" on frag_ok. Without pos < n: "possible arithmetic
  underflow/overflow" on `n - pos` and "postcondition not satisfied". Without pos == 8 * off:
  "possible arithmetic underflow/overflow" on off + k, "invariant not satisfied at end of loop
  body" on off < 8192, and "postcondition not satisfied". Without the restated n == p.len():
  the note, then "precondition not satisfied" on the copy and "invariant not satisfied at end
  of loop body" on the joined data. Without k >= 1: "decreases not satisfied at end of loop".
  In lemma_push_frag, without any one step: "postcondition not satisfied" (for the step inside
  the assert forall: "assertion failed").
*/
// BEGIN SPEC
pub struct Frag {
    pub off: u16,
    pub mf: bool,
    pub data: Vec<u8>,
}

spec fn datas(f: Seq<Frag>) -> Seq<Seq<u8>> {
    f.map_values(|x: Frag| x.data@)
}

spec fn len_before(f: Seq<Frag>, i: int) -> int {
    datas(f).take(i).flatten().len() as int
}

spec fn frag_ok(p: Seq<u8>, k: int, f: Seq<Frag>) -> bool {
    &&& f.len() >= 1
    &&& datas(f).flatten() == p
    &&& !f.last().mf
    &&& forall|i: int| 0 <= i < f.len() ==> {
        &&& 1 <= #[trigger] f[i].data@.len() <= 8 * k
        &&& f[i].off < 8192
        &&& f[i].off * 8 == len_before(f, i)
        &&& (i < f.len() - 1 ==> f[i].mf && f[i].data@.len() == 8 * k)
    }
}

fn fragment(p: &Vec<u8>, k: u16) -> (r: Vec<Frag>)
    requires
        1 <= k,
        1 <= p.len() <= 8 * 8191,
    ensures
        frag_ok(p@, k as int, r@),
// END SPEC
{
    let n = p.len();
    let size: usize = 8 * (k as usize);
    let mut r: Vec<Frag> = Vec::new();
    let mut pos: usize = 0;
    let mut off: u16 = 0;
    // WHY: `n - pos > size`, with pos < n in the invariant, is the guard that cannot underflow.
    while n - pos > size
        invariant
            n == p.len(),
            n <= 8 * 8191,
            1 <= k,
            size == 8 * k,
            pos < n,
            pos == 8 * off,
            datas(r@).flatten() == p@.take(pos as int),
            forall|i: int| 0 <= i < r.len() ==> #[trigger] r@[i].data@.len() == size,
            forall|i: int| 0 <= i < r.len() ==> #[trigger] r@[i].mf,
            forall|i: int| 0 <= i < r.len() ==> #[trigger] r@[i].off < 8192,
            forall|i: int| 0 <= i < r.len() ==> #[trigger] r@[i].off * 8 == len_before(r@, i),
        decreases n - pos,
    {
        let mut data: Vec<u8> = Vec::new();
        data.extend_from_slice(&p[pos..pos + size]);
        let x = Frag { off, mf: true, data };
        proof {
            lemma_push_frag(r@, x);
        }
        r.push(x);
        pos = pos + size;
        off = off + k;
    }
    let mut data: Vec<u8> = Vec::new();
    data.extend_from_slice(&p[pos..n]);
    let x = Frag { off, mf: false, data };
    proof {
        lemma_push_frag(r@, x);
        // WHY: frag_ok compares the joined data with p inside a spec fn: no automatic =~= there.
        assert(p@.take(pos as int) + x.data@ =~= p@);
    }
    r.push(x);
    r
}

// MILESTONE (optional: change or delete)
// Pushing a fragment x: the joined data grow by x's data, the length in front of x is the old
// joined length, and the lengths in front of the earlier fragments do not change.
proof fn lemma_push_frag(r: Seq<Frag>, x: Frag)
    ensures
        datas(r.push(x)).flatten() == datas(r).flatten() + x.data@,
        len_before(r.push(x), r.len() as int) == datas(r).flatten().len(),
        forall|i: int| 0 <= i < r.len() ==> #[trigger] len_before(r.push(x), i) == len_before(r, i),
{
    assert(datas(r.push(x)) =~= datas(r).push(x.data@));
    datas(r).lemma_flatten_push(x.data@);
    assert forall|i: int| 0 <= i < r.len() implies #[trigger] len_before(r.push(x), i)
        == len_before(r, i) by {
        assert(datas(r.push(x)).take(i) =~= datas(r).take(i));
    }
    assert(datas(r.push(x)).take(r.len() as int) =~= datas(r));
}

/* SKELETON · reassemble
  1. n = f.len(); out, an empty Vec<u8>. Before the loop, one `=~=`: the suffix of f@ at 0 is
     f@ itself.                                                                                W2
  2. One loop: for i in 0..n. Invariants, in words:
       n is f's length                        restated: the read f[i]
       reasm of all of f@ is "out, then the   a match on reasm_from of the suffix of f@ at i,
         rest": reasm_from of the suffix at   started at out's length: Some(t) gives Some(out
         i, started at out's length           followed by t), None gives None               W2
  3. In the body, first the `=~=` that the suffix at i without its first fragment is the
     suffix at i + 1 (W2). Then follow reasm_from's cases in order, with x = &f[i]:
       a bad offset (off >= 8192, or off * 8, computed in usize, is not out.len()): None;
       the last fragment (i == n - 1): None if MF is set, otherwise append its data (R1) and
         return Some(out);
       any other: None if MF is clear or its length is not a multiple of 8, otherwise append
         its data (R1) and go on. (The length test follows the RFC; dropping it still
         verifies, since a wrong length fails the next offset test.)                           R1
  4. After the loop, which ends there only when f is empty: None.
  Checkpoints (try them on a copy with `tools/check-file <copy>`). Without the step-1 `=~=`:
  "invariant not satisfied before loop" on the reasm invariant. Without the body's `=~=`:
  "invariant not satisfied at end of loop body" on the reasm invariant. Without the restated
  n == f.len(): "precondition not satisfied" on f[i] and "assertion failed" on the body's
  `=~=`.
*/
// BEGIN SPEC
spec fn reasm_from(f: Seq<Frag>, pos: int) -> Option<Seq<u8>>
    decreases f.len(),
{
    if f.len() == 0 {
        None
    } else if f[0].off >= 8192 || f[0].off * 8 != pos {
        None
    } else if f.len() == 1 {
        if f[0].mf { None } else { Some(f[0].data@) }
    } else if !f[0].mf || f[0].data@.len() % 8 != 0 {
        None
    } else {
        match reasm_from(f.drop_first(), pos + f[0].data@.len()) {
            Some(t) => Some(f[0].data@ + t),
            None => None,
        }
    }
}

spec fn reasm(f: Seq<Frag>) -> Option<Seq<u8>> {
    reasm_from(f, 0)
}

fn reassemble(f: &Vec<Frag>) -> (r: Option<Vec<u8>>)
    ensures
        match reasm(f@) {
            Some(s) => r matches Some(v) && v@ == s,
            None => r is None,
        },
// END SPEC
{
    let n = f.len();
    let mut out: Vec<u8> = Vec::new();
    assert(f@.subrange(0, n as int) =~= f@);
    for i in 0..n
        invariant
            n == f.len(),
            reasm(f@) == match reasm_from(f@.subrange(i as int, n as int), out@.len() as int) {
                Some(t) => Some(out@ + t),
                None => None,
            },
    {
        assert(f@.subrange(i as int, n as int).drop_first() =~= f@.subrange(i + 1, n as int));
        let x = &f[i];
        if x.off >= 8192 || (x.off as usize) * 8 != out.len() {
            return None;
        }
        if i == n - 1 {
            if x.mf {
                return None;
            }
            out.extend_from_slice(x.data.as_slice());
            return Some(out);
        }
        // WHY: the % 8 test is RFC 791's rule and mirrors reasm_from; it never changes the result,
        // since a wrong length makes the next fragment's offset test fail.
        if !x.mf || x.data.len() % 8 != 0 {
            return None;
        }
        out.extend_from_slice(x.data.as_slice());
    }
    None
}

/* SKELETON · lemma_reasm_frag
  reasm starts at fragment 0 with length 0. The proof generalizes that start to any fragment j
  with the length in front of it, len_before(f, j), and runs an induction from the last
  fragment back (the milestone lemma_suffix).
  1. The milestone lemma_len_before_step: fragment j adds its length to the length in front
     of it. The first j + 1 entries of the data list are the first j with f[j]'s data pushed
     (`=~=`, R3), then the library lemma (R2).                                                 R2
  2. The milestone lemma_suffix; `decreases f.len() - j` is in its statement. Write s for the
     suffix f.subrange(j, f.len()).                                                            R6
     a. j is the last fragment: reasm_from of s unfolds once by itself, but s's data list
        joined is its first entry followed by the join of an empty list: one `=~=` with the
        empty sequence.                                                                        R4
     b. Otherwise: the recursive call at j + 1, lemma_len_before_step at j (the running
        length), and two `=~=`: s without its first fragment is the suffix at j + 1, and the
        same for their data lists. A full fragment's 8k bytes are a multiple of 8 with no
        step.                                                                                  R6
  3. lemma_reasm_frag: lemma_suffix at 0, and one `=~=`: the suffix of f at 0 is f (W2's start
     step). len_before(f, 0) == 0 needs no step.                                               W2
  Checkpoints (try them on a copy with `tools/check-file <copy>`). Without the lemma_suffix
  call, or without the `=~=`: "postcondition not satisfied" on reasm(f) == Some(p). In
  lemma_suffix, without any one of its steps: "postcondition not satisfied". In
  lemma_len_before_step, without either step: "postcondition not satisfied".
*/
// BEGIN SPEC
proof fn lemma_reasm_frag(p: Seq<u8>, k: int, f: Seq<Frag>)
    requires
        frag_ok(p, k, f),
    ensures
        reasm(f) == Some(p),
// END SPEC
{
    lemma_suffix(p, k, f, 0);
    assert(f.subrange(0, f.len() as int) =~= f);
}

// MILESTONE (optional: change or delete)
// Fragment j adds its own length to the length in front of it.
proof fn lemma_len_before_step(f: Seq<Frag>, j: int)
    requires
        0 <= j < f.len(),
    ensures
        len_before(f, j + 1) == len_before(f, j) + f[j].data@.len(),
{
    assert(datas(f).take(j + 1) =~= datas(f).take(j).push(f[j].data@));
    datas(f).take(j).lemma_flatten_push(f[j].data@);
}

// MILESTONE (optional: change or delete)
// The round trip from fragment j on, started at the length in front of fragment j.
proof fn lemma_suffix(p: Seq<u8>, k: int, f: Seq<Frag>, j: int)
    requires
        frag_ok(p, k, f),
        0 <= j < f.len(),
    ensures
        reasm_from(f.subrange(j, f.len() as int), len_before(f, j))
            == Some(datas(f.subrange(j, f.len() as int)).flatten()),
    decreases f.len() - j,
{
    let s = f.subrange(j, f.len() as int);
    if j == f.len() - 1 {
        // WHY: flatten unfolds one level; the join of the rest (empty) stays folded without this.
        assert(datas(s).drop_first().flatten() =~= Seq::<u8>::empty());
    } else {
        lemma_suffix(p, k, f, j + 1);
        lemma_len_before_step(f, j);
        assert(s.drop_first() =~= f.subrange(j + 1, f.len() as int));
        assert(datas(s).drop_first() =~= datas(f.subrange(j + 1, f.len() as int)));
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three holes, three milestones. fragment sends full fragments while more than 8k bytes
    remain and the last one after the loop; its invariants follow frag_ok clause by clause for
    the part sent so far. reassemble is W2 with the running length in place of the tag. The
    round trip generalizes reasm's start (fragment 0, length 0) to any fragment j with
    len_before(f, j), and is an induction from the last fragment back (R6).
H2. fragment: pos < n and pos == 8 * off (R7), the joined data are p@.take(pos) (W1), one forall
    per full-fragment clause (R5); lemma_push_frag before each push; after the loop the R3 `=~=`
    on p@. lemma_push_frag: W1's two steps, an R5 assert forall over take(i), an R3 `=~=` on
    take(r.len()). reassemble: n == f.len() and the match invariant started at out@.len(); the
    two W2 `=~=`. lemma_suffix: base case the R4 `=~=`; otherwise the call at j + 1,
    lemma_len_before_step(f, j) and two `=~=` (R6). lemma_reasm_frag: lemma_suffix(p, k, f, 0)
    and the start `=~=`.
H3. fragment: while n - pos > size
        invariant n == p.len(), n <= 8 * 8191, 1 <= k, size == 8 * k, pos < n, pos == 8 * off,
            datas(r@).flatten() == p@.take(pos as int),
            forall|i: int| 0 <= i < r.len() ==> #[trigger] r@[i].data@.len() == size,
            (the same for r@[i].mf, r@[i].off < 8192, r@[i].off * 8 == len_before(r@, i)),
        body: data.extend_from_slice(&p[pos..pos + size]); let x = Frag { off, mf: true, data };
              proof { lemma_push_frag(r@, x); } r.push(x); pos = pos + size; off = off + k;
        after: proof { lemma_push_frag(r@, x); assert(p@.take(pos as int) + x.data@ =~= p@); }
    lemma_push_frag: assert(datas(r.push(x)) =~= datas(r).push(x.data@));
        datas(r).lemma_flatten_push(x.data@);
        in the assert forall: assert(datas(r.push(x)).take(i) =~= datas(r).take(i));
        assert(datas(r.push(x)).take(r.len() as int) =~= datas(r));
    reassemble: invariant n == f.len(),
            reasm(f@) == match reasm_from(f@.subrange(i as int, n as int), out@.len() as int) {
                Some(t) => Some(out@ + t), None => None },
        body: assert(f@.subrange(i as int, n as int).drop_first() =~= f@.subrange(i + 1, n as int));
    lemma_len_before_step: assert(datas(f).take(j + 1) =~= datas(f).take(j).push(f[j].data@));
        datas(f).take(j).lemma_flatten_push(f[j].data@);
    lemma_suffix, s = f.subrange(j, f.len() as int):
        last: assert(datas(s).drop_first().flatten() =~= Seq::<u8>::empty());
        else: lemma_suffix(p, k, f, j + 1); lemma_len_before_step(f, j);
              assert(s.drop_first() =~= f.subrange(j + 1, f.len() as int));
              assert(datas(s).drop_first() =~= datas(f.subrange(j + 1, f.len() as int)));
*/
