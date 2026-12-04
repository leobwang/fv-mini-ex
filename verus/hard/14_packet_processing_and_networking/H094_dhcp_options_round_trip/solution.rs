// H094 | DHCP options encode/decode round trip | 1-1.5 h | struct with a Vec field and a map_values view, front-recursive spec encoder and decoder, whole-equals-written-plus-rest loop invariant, match on Option in a loop invariant, cursor jump by a length byte, subrange and drop_first of a concatenation =~=, induction on a Seq and on a buffer, both round-trip directions
// GOAL
//   The options field of a DHCP message (RFC 2132 §2, the BOOTP vendor-extension format), as a
//   byte buffer. Subset: the buffer starts after the 4-byte magic cookie 99.130.83.99 that opens
//   the field; code 0 (Pad) is one byte and is skipped; code 255 (End) ends the field and the
//   bytes after it are ignored; every other code c is followed by a length byte L and
//   then L data bytes (L counts the data only, unlike TCP options). No option overloading (code
//   52), no long options split over several entries (RFC 3396), no meaning given to any code.
//   An option is a pair (code, data) of a u8 and a Seq<u8>. A list x of options is well formed,
//   wf(x), when every code is in 1..=254 and every data has at most 255 bytes.
//   enc(x) writes each option as code, length, data (no Pads), and then End. dec(b) reads b from
//   the front: it skips Pads, stops at End with the options read so far, and is None when an
//   option runs past the end of b or b ends before an End. canonical(b): b has no Pad where an
//   option starts, and the End that dec stops at is b's last byte.
//   An exec option is an Opt { code, data: Vec<u8> }; opts_view turns a Seq<Opt> into the pairs.
//   1. encode(opts) returns enc of the options' view, for a well-formed list.
//   2. decode(b) returns None exactly when dec(b@) is None, and otherwise options whose view is
//      dec(b@). It never panics.
//   3. lemma_dec_enc: decoding the encoding of a well-formed list gives the list back.
//   4. lemma_enc_dec: a canonical buffer decodes to some list x, and enc(x) is the buffer again.
//
// GUIDE
//   Entries R1–R7 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The functions below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · encode
  1. A ghost name x for opts_view(opts@), n = opts.len(), and out: Vec<u8>, empty. Before the
     loop, assert that the suffix of x at 0 is x itself (M170's start step).
  2. One loop: for i in 0..n. Invariants, in words:
       n is opts's length                     restated: the read opts[i]
       x is still opts_view(opts@)            loop isolation forgets ghost facts too
       enc of all of x is out followed by     what is written so far, then what the     R2
         enc of the suffix of x at i          rest will write
  3. In the body: push the code, push the data's length as u8, then the data bytes (the
     milestone append). Before the pass ends, connect the suffix of x at i without its first
     option to the suffix at i + 1 with `=~=`.                                                R1
  4. After the loop the suffix is empty, and enc of it is End alone: push 255.
  Checkpoints (try them on a copy with `tools/check-file <copy>`). Every failure in encode
  comes with the note "recommendation not met: value may be out of range of the target type"
  on the `as u8` cast: it is not the error. Without the step-1 assert: "invariant not
  satisfied before loop" on the enc invariant. Without the step-3 assert: "invariant not
  satisfied at end of loop body" on the enc invariant. Without the restated length: the note
  "while loop: not all errors may have been reported; rerun with a higher value for
  --multiple-errors", then "precondition not satisfied" on opts[i] and "assertion failed" on
  the step-3 assert. Without x == opts_view(opts@): the same note, then "invariant not
  satisfied at end of loop body" on the enc invariant and "assertion failed" on the step-3
  assert. In both of these runs a bare note "recommendation not met" also points at
  x.subrange(i as int, n as int), in the enc invariant and in the step-3 assert: the
  subrange's bounds are not known (x.len() == n is lost). It is not the error either, and it
  goes away with the restated fact.
*/
// BEGIN SPEC
pub struct Opt {
    pub code: u8,
    pub data: Vec<u8>,
}

spec fn opts_view(v: Seq<Opt>) -> Seq<(u8, Seq<u8>)> {
    v.map_values(|o: Opt| (o.code, o.data@))
}

spec fn wf(x: Seq<(u8, Seq<u8>)>) -> bool {
    forall|i: int| 0 <= i < x.len() ==> 1 <= #[trigger] x[i].0 <= 254 && x[i].1.len() <= 255
}

spec fn enc_one(o: (u8, Seq<u8>)) -> Seq<u8> {
    seq![o.0, o.1.len() as u8] + o.1
}

spec fn enc(x: Seq<(u8, Seq<u8>)>) -> Seq<u8>
    decreases x.len(),
{
    if x.len() == 0 { seq![255u8] } else { enc_one(x[0]) + enc(x.drop_first()) }
}

spec fn dec(b: Seq<u8>) -> Option<Seq<(u8, Seq<u8>)>>
    decreases b.len(),
{
    if b.len() == 0 {
        None
    } else if b[0] == 0 {
        dec(b.drop_first())
    } else if b[0] == 255 {
        Some(seq![])
    } else if b.len() < 2 || b.len() < 2 + b[1] {
        None
    } else {
        match dec(b.subrange(2 + b[1], b.len() as int)) {
            None => None,
            Some(t) => Some(seq![(b[0], b.subrange(2, 2 + b[1]))] + t),
        }
    }
}

spec fn canonical(b: Seq<u8>) -> bool
    decreases b.len(),
{
    if b.len() == 0 {
        false
    } else if b[0] == 255 {
        b.len() == 1
    } else if b[0] == 0 || b.len() < 2 || b.len() < 2 + b[1] {
        false
    } else {
        canonical(b.subrange(2 + b[1], b.len() as int))
    }
}

fn encode(opts: &Vec<Opt>) -> (r: Vec<u8>)
    requires
        wf(opts_view(opts@)),
    ensures
        r@ == enc(opts_view(opts@)),
// END SPEC
{
    let ghost x = opts_view(opts@);
    let n = opts.len();
    let mut out: Vec<u8> = Vec::new();
    assert(x.subrange(0, n as int) =~= x);
    for i in 0..n
        invariant
            n == opts.len(),
            // WHY: x is a ghost name from before the loop; loop isolation forgets what it is.
            x == opts_view(opts@),
            enc(x) == out@ + enc(x.subrange(i as int, n as int)),
    {
        let o = &opts[i];
        out.push(o.code);
        // WHY: the spec's `o.1.len() as u8` and this cast truncate the same value the same way.
        out.push(o.data.len() as u8);
        append(&mut out, &o.data);
        // WHY: enc of the suffix unfolds to enc of its drop_first, a different term from the
        // suffix at i + 1 until =~= compares them.
        assert(x.subrange(i as int, n as int).drop_first() =~= x.subrange(i + 1, n as int));
    }
    out.push(255);
    out
}

// MILESTONE (optional: change or delete)
// Append the bytes of d to out.
fn append(out: &mut Vec<u8>, d: &Vec<u8>)
    ensures
        final(out)@ == old(out)@ + d@,
{
    let ghost base = out@;
    for j in 0..d.len()
        invariant
            out@ == base + d@.subrange(0, j as int),
    {
        out.push(d[j]);
    }
}

/* SKELETON · decode
  1. n = b.len(), the result out: Vec<Opt> (empty), and a cursor i: usize (start 0) at the next
     byte to read. Before the loop, assert that the suffix of b@ at 0 is b@ itself.
  2. One loop: while i < n, decreases n - i. Invariants, in words:
       n is b's length                        restated: the reads b[i] and b[i + 1]
       i has not passed the end               the exit is then exactly i == n
       dec of all of b@ is "the view of out, then dec of the suffix of b@ at i": a match on
       dec of the suffix, Some(t) => Some(the view of out followed by t), None => None    R3
  3. In the body, with a ghost name s for the suffix at i, follow dec's cases in order:
       Pad    connect s without its first byte to the suffix at i + 1 (`=~=`), step 1      R1
       End    return Some(out)
       other  return None unless two bytes remain, then read L and return None unless the
              L data bytes fit (test without adding to i). Copy the data (the milestone
              read_range) and push the Opt: the view of out grows by the pair (R4). Then two
              `=~=`, both a subrange of the subrange s (as in M170): s's data part against
              the copied data's view, and s's tail after the option against the suffix at
              the new cursor. Step 2 + L.                                                    R4
  4. After the loop i == n: b ended before an End, so return None.
  Checkpoints (try them on a copy with `tools/check-file <copy>`). Without the step-1 assert:
  "invariant not satisfied before loop" on the dec invariant. Without the Pad's `=~=`, or
  without either `=~=` after the push: "invariant not satisfied at end of loop body" on the
  dec invariant. Without the restated length: the note "while loop: not all errors may have
  been reported; rerun with a higher value for --multiple-errors", then "precondition not met:
  index in bounds for this access" on b[i] and "assertion failed" on the Pad's `=~=`, with two
  bare notes "recommendation not met" on b@.subrange(i as int, n as int) (in the dec invariant
  and at `let ghost s`): the subrange's bounds are not known, and the notes go away with the
  restated length. Without i <= n: "postcondition not satisfied" at the final None.
*/
// BEGIN SPEC
fn decode(b: &[u8]) -> (r: Option<Vec<Opt>>)
    ensures
        match dec(b@) {
            None => r is None,
            Some(x) => r matches Some(v) && opts_view(v@) == x,
        },
// END SPEC
{
    let n = b.len();
    let mut out: Vec<Opt> = Vec::new();
    let mut i: usize = 0;
    assert(b@.subrange(0, n as int) =~= b@);
    while i < n
        invariant
            n == b.len(),
            i <= n,
            dec(b@) == match dec(b@.subrange(i as int, n as int)) {
                Some(t) => Some(opts_view(out@) + t),
                None => None,
            },
        decreases n - i,
    {
        let ghost s = b@.subrange(i as int, n as int);
        let c = b[i];
        if c == 0 {
            assert(s.drop_first() =~= b@.subrange(i + 1, n as int));
            i = i + 1;
        } else if c == 255 {
            return Some(out);
        } else {
            if n - i < 2 {
                return None;
            }
            let len = b[i + 1] as usize;
            // WHY: i + 2 + len > n could overflow; n - i - 2 cannot (n - i >= 2 here).
            if n - i - 2 < len {
                return None;
            }
            let data = read_range(b, i + 2, len);
            out.push(Opt { code: c, data });
            assert(s.subrange(2, 2 + len) =~= data@);
            assert(s.subrange(2 + len, s.len() as int) =~= b@.subrange(i + 2 + len, n as int));
            i = i + 2 + len;
        }
    }
    // WHY: dec of the empty suffix is None: the buffer ended before an End.
    None
}

// MILESTONE (optional: change or delete)
// A new Vec holding the len bytes of b that start at start.
fn read_range(b: &[u8], start: usize, len: usize) -> (d: Vec<u8>)
    requires
        start <= b.len(),
        len <= b.len() - start,
    ensures
        d@ == b@.subrange(start as int, start + len),
{
    let mut d: Vec<u8> = Vec::new();
    for j in 0..len
        invariant
            start <= b.len(),
            len <= b.len() - start,
            d@ == b@.subrange(start as int, start + j),
    {
        d.push(b[start + j]);
    }
    d
}

// MILESTONE (optional: change or delete)
// One encoded option in front of any bytes: dec reads the option and goes on with the rest.
proof fn lemma_dec_prefix(o: (u8, Seq<u8>), rest: Seq<u8>)
    requires
        1 <= o.0 <= 254,
        o.1.len() <= 255,
    ensures
        dec(enc_one(o) + rest) == match dec(rest) {
            Some(t) => Some(seq![o] + t),
            None => None,
        },
{
    let s = enc_one(o) + rest;
    let l = o.1.len() as int;
    assert(s.subrange(2, 2 + l) =~= o.1);
    assert(s.subrange(2 + l, s.len() as int) =~= rest);
}

/* SKELETON · lemma_dec_enc
  1. Induction on x: decreases x.len() is in the spec. An empty x needs nothing: enc(x) is End
     alone.                                                                                  R6
  2. Otherwise, with t = x.drop_first(): the recursive call on t, which gives dec(enc(t)).   R6
  3. The milestone lemma_dec_prefix(x[0], enc(t)): enc(x) is enc_one(x[0]) followed by
     enc(t). Its requires come from wf(x) at index 0. Inside it, two `=~=`: the subrange of
     enc_one(o) + rest from 2 to 2 + L is o's data, and the subrange after that is rest.     R5
  Checkpoints (try them on a copy with `tools/check-file <copy>`). Without the recursive call,
  or without the lemma_dec_prefix call: "postcondition not satisfied" on dec(enc(x)) ==
  Some(x). In lemma_dec_prefix without either `=~=`: "postcondition not satisfied" on its
  ensures.
*/
// BEGIN SPEC
proof fn lemma_dec_enc(x: Seq<(u8, Seq<u8>)>)
    requires
        wf(x),
    ensures
        dec(enc(x)) == Some(x),
    decreases x.len(),
// END SPEC
{
    if x.len() > 0 {
        let t = x.drop_first();
        lemma_dec_enc(t);
        lemma_dec_prefix(x[0], enc(t));
    }
}

/* SKELETON · lemma_enc_dec
  1. Induction on b: decreases b.len() is in the spec. canonical(b) and dec(b) unfold one
     level by themselves. When b[0] is End, b is End alone and dec(b) is the empty list.     R6
  2. Otherwise, with L = b[1] and rest = the suffix of b after the option: the recursive call
     on rest. Name t = dec(rest)->0 (it is Some by the call) and o = (b[0], the L data bytes
     of b). Then dec(b) is Some(seq![o] + t).                                                 R6
  3. enc(seq![o] + t) unfolds only when the verifier sees that seq![o] + t without its first
     element is t: one `=~=`.                                                                 R7
  Checkpoints (try them on a copy with `tools/check-file <copy>`). Without the recursive call,
  or without the step-3 assert: "postcondition not satisfied" on dec(b) matches Some(x) &&
  enc(x) == b.
*/
// BEGIN SPEC
proof fn lemma_enc_dec(b: Seq<u8>)
    requires
        canonical(b),
    ensures
        dec(b) matches Some(x) && enc(x) == b,
    decreases b.len(),
// END SPEC
{
    if b[0] != 255 {
        let l = b[1] as int;
        let rest = b.subrange(2 + l, b.len() as int);
        lemma_enc_dec(rest);
        let t = dec(rest)->0;
        let o = (b[0], b.subrange(2, 2 + l));
        let x = seq![o] + t;
        assert(x.drop_first() =~= t);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two exec loops and two inductions. encode writes enc left to right with R2's invariant
    (written so far, then the rest), and decode is R3's decoder loop with M170's jump. The
    lemmas are R6 inductions: lemma_dec_enc is W1 with one option instead of one byte, and
    lemma_enc_dec walks the buffer the same way, by the length of b.
H2. encode: invariants n == opts.len(), x == opts_view(opts@) and the enc invariant; in the body
    the =~= of R1 on x. decode: invariants n == b.len(), i <= n and the match invariant (R3);
    Pad: the R1 =~= on b@; option: test n - i < 2, then n - i - 2 < len, then two =~= of
    subranges of s. lemma_dec_prefix: two R5 =~= on s = enc_one(o) + rest. lemma_dec_enc: the
    recursive call on x.drop_first() and lemma_dec_prefix(x[0], enc(x.drop_first())).
    lemma_enc_dec: when b[0] != 255, the recursive call on rest and the R7 =~= on seq![o] + t.
H3. encode:
        assert(x.subrange(0, n as int) =~= x);
        for i in 0..n invariant n == opts.len(), x == opts_view(opts@),
                                enc(x) == out@ + enc(x.subrange(i as int, n as int)),
        body: out.push(o.code); out.push(o.data.len() as u8); append(&mut out, &o.data);
              assert(x.subrange(i as int, n as int).drop_first() =~= x.subrange(i + 1, n as int));
    decode, with ghost s = b@.subrange(i as int, n as int):
        invariant n == b.len(), i <= n,
            dec(b@) == match dec(b@.subrange(i as int, n as int)) {
                Some(t) => Some(opts_view(out@) + t), None => None },
        after out.push(Opt { code: c, data }):
            assert(s.subrange(2, 2 + len) =~= data@);
            assert(s.subrange(2 + len, s.len() as int) =~= b@.subrange(i + 2 + len, n as int));
    lemma_dec_prefix (s = enc_one(o) + rest, l = o.1.len() as int):
        assert(s.subrange(2, 2 + l) =~= o.1); assert(s.subrange(2 + l, s.len() as int) =~= rest);
    lemma_enc_dec: let t = dec(rest)->0; let x = seq![o] + t; assert(x.drop_first() =~= t);
*/
