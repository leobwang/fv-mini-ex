// H117 | SECDED (72,64) decoder | 1-2 h | XOR fold over Seq<bool>, induction on Seq::update, XOR algebra by (bit_vector) on u64 parameters, exec loop with subrange invariant, &mut Vec in-place correction, Seq extensionality, milestones, ECC
// GOAL
//   Memory ECC with the textbook extended Hamming (72,64) SECDED code. (x72 ECC DIMMs carry 8
//   check bits per 64 data bits; real memory controllers often use an equivalent Hsiao code,
//   whose syndrome is not the error's position.) 64 data bits are stored as a 72-bit codeword
//   c: Seq<bool> (exec: Vec<bool>), c.len() == 72. Position k is index k, 0 <= k < 72, and its
//   number is k as u64. The layout: the overall parity bit at position 0, Hamming parity bits at
//   positions 1, 2, 4, 8, 16, 32, 64, data at the other 64 positions. The encoder is not part of
//   the problem: codeword(c) states what it guarantees. `^` is XOR: bitwise on u64; on bool, true
//   when exactly one side is.
//   syn(c), the syndrome: the XOR of the numbers k of the positions with c[k] true (position 0
//   adds 0). par(c): the XOR of all the bits. Both peel off the LAST bit (drop_last/last).
//   codeword(c): c.len() == 72, syn(c) == 0 and !par(c). flip(c, p): c with bit p inverted, an
//   error at position p. dec_spec(c), the verdict: par false and syn 0 → Clean; par false and
//   syn != 0 → DoubleError; par true and syn < 72 → Corrected(syn), the error's position; par true
//   and syn >= 72 → DoubleError (no such position; from a codeword: an odd number of flips, three
//   or more). DoubleError thus names every uncorrectable verdict. correct(c): c with the bit that
//   Corrected names flipped back; c itself for any other verdict.
//   1. decode: one pass over the 72 bits computes syn and par, then the verdict; on Corrected(k)
//      it also flips bit k of c in place, so c ends as correct(c).
//   2. secded: for a codeword w and positions p != q below 72, w decodes Clean; flip(w, p) decodes
//      Corrected(p) and correcting it gives back w; flip(flip(w, p), q) decodes DoubleError (two
//      errors are never "corrected" into a wrong word).
//
// GUIDE
//   Entries R1–R7 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two functions below with a hole have SKELETONs: the order in which those entries are used.
//   Most of the work is in the four milestones at the end of the file.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub enum Decoded {
    Clean,
    Corrected(u64),
    DoubleError,
}

pub open spec fn syn(c: Seq<bool>) -> u64
    decreases c.len(),
{
    if c.len() == 0 {
        0
    } else if c.last() {
        syn(c.drop_last()) ^ ((c.len() - 1) as u64)
    } else {
        syn(c.drop_last())
    }
}

pub open spec fn par(c: Seq<bool>) -> bool
    decreases c.len(),
{
    if c.len() == 0 { false } else { par(c.drop_last()) ^ c.last() }
}

pub open spec fn flip(c: Seq<bool>, p: int) -> Seq<bool> {
    c.update(p, !c[p])
}

pub open spec fn codeword(c: Seq<bool>) -> bool {
    c.len() == 72 && syn(c) == 0 && !par(c)
}

pub open spec fn dec_spec(c: Seq<bool>) -> Decoded {
    if !par(c) {
        if syn(c) == 0 { Decoded::Clean } else { Decoded::DoubleError }
    } else if syn(c) < 72 {
        Decoded::Corrected(syn(c))
    } else {
        Decoded::DoubleError
    }
}

pub open spec fn correct(c: Seq<bool>) -> Seq<bool> {
    match dec_spec(c) {
        Decoded::Corrected(k) => flip(c, k as int),
        _ => c,
    }
}
// END SPEC

/* SKELETON · decode
  One pass keeps syn and par of the scanned prefix c@.subrange(0, i); after it, dec_spec's
  if-chain runs on the two results. The stub has no loop: write it.
  1. Accumulators let mut s: u64 = 0; let mut b: bool = false; and for i in 0..72usize.          R2
  2. Invariants (loop isolation: the `requires` is not known inside the loop):
       c.len() == 72                         restated from `requires`                            R2
       s == syn(c@.subrange(0, i as int))    the syndrome of the scanned prefix                  R2
       b == par(c@.subrange(0, i as int))    its parity                                          R2
  3. Body: first proof { lemma_prefix_step(c@, i as int); } (milestone 2, below), then, when
     c[i] is set, XOR the position i into s and negate b. Write the XOR in syn's order,
     syn(drop_last) ^ position, so the unfolded spec and the exec value match with no swap.  R1 R2
  4. After the loop: one =~= assert that the prefix of length 72 is c@ itself turns the
     prefix facts into s == syn(c@) and b == par(c@).                                         R2
  5. dec_spec's if-chain on b and s, returning Decoded values. In the Corrected branch flip
     bit s of c in place: cast s to usize only there (s < 72 is known, so the narrowing cast
     keeps the value), read the bit, set its negation. correct(old(c)@) unfolds to the same
     update.                                                                                    R3
  Milestone 2, lemma_prefix_step(c, i): one R1 assert, "the prefix of length i + 1 without its
     last bit is the prefix of length i". The longer prefix's last bit, c[i], is known without
     it.                                                                                        R1
  Checkpoints (try them on a copy with tools/check-file <copy>.rs). Where two errors are listed,
  Verus also prints the note "not all errors may have been reported" (prefixed "while loop:" or
  "function body check:"): it stops at two errors per function or loop. Marked "+ note" below.
  Without step 3's lemma_prefix_step call: "invariant not satisfied at end of loop body" on the
  s invariant and on the b invariant, + note. Without the invariant c.len() == 72:
  "precondition not satisfied" at the lemma_prefix_step call and at the read c[i], + note, plus
  harmless "recommendation not met" notes at the two subrange invariants. Without step 4's
  assert: "postcondition not satisfied" on r == dec_spec(old(c)@) and on
  final(c)@ == correct(old(c)@), + note. Without the set: "postcondition not satisfied" on
  final(c)@ == correct(old(c)@) only. lemma_prefix_step without its assert: "postcondition not
  satisfied" on both its clauses, + note, plus a harmless "recommendation not met: value may be
  out of range of the target type" at i as u64 (the lemma puts no bound on c.len()).
*/
// BEGIN SPEC
fn decode(c: &mut Vec<bool>) -> (r: Decoded)
    requires
        old(c).len() == 72,
    ensures
        r == dec_spec(old(c)@),
        final(c)@ == correct(old(c)@),
// END SPEC
{
    let mut s: u64 = 0;
    let mut b: bool = false;
    for i in 0..72usize
        invariant
            // WHY: loop isolation hides `requires`; without the length, c[i] is not in bounds.
            c.len() == 72,
            s == syn(c@.subrange(0, i as int)),
            b == par(c@.subrange(0, i as int)),
    {
        proof {
            lemma_prefix_step(c@, i as int);
        }
        if c[i] {
            s = s ^ (i as u64);
            b = !b;
        }
    }
    proof {
        assert(c@.subrange(0, 72) =~= c@);
    }
    if !b {
        if s == 0 { Decoded::Clean } else { Decoded::DoubleError }
    } else if s < 72 {
        let k = s as usize;
        let v = c[k];
        c.set(k, !v);
        Decoded::Corrected(s)
    } else {
        Decoded::DoubleError
    }
}

/* SKELETON · secded
  Each clause is about what one flip, or two, does to syn and par. Milestones 3 and 4 say it
  for any bit sequence; milestone 1 supplies the XOR algebra on u64 that the ordinary solver
  does not know (R6). Let w1 = flip(w, p) and w2 = flip(w1, q) below; in the code write them out,
  or name them with let (an ordinary proof sees lets; only by (bit_vector) does not).
                                                                                     clause
  1. Nothing to add: codeword(w) unfolds into dec_spec's first branch.                   Clean
  2. The two flip lemmas at (w, p) give syn(w1) == syn(w) ^ (p as u64), that is 0 ^ (p as u64),
     and par(w1). The verdict needs the payload to be p as u64 itself: an XOR fact. Then
     p < 72 gives syn(w1) < 72.                                                         R6  Corrected
  3. Nothing more: with step 2, correct(w1) unfolds to flip(w1, (p as u64) as int), which is
     flip(w1, p) because 0 <= p < 72, and an `==` between two Seqs written in an ensures is
     proved element by element, as if by =~=.                                                   correct
  4. The two flip lemmas at (w1, q) (w1.len() == 72 is known, so their requires hold) give
     syn(w2) == (0 ^ (p as u64)) ^ (q as u64) and !par(w2). The verdict needs that syndrome
     nonzero: a second XOR fact, from p as u64 != q as u64 (distinct ints below 72 give
     distinct u64s with no step).                                                       R6 R7  DoubleError
     One lemma_xor call can supply both XOR facts. Write each fact down, then choose the
     arguments (a, x, y) so that one clause of lemma_xor reads exactly as that fact.
  Milestone 1, lemma_xor(a, x, y): its four ensures, by (bit_vector). One by (bit_vector) assert
     may carry several facts joined with &&. The bit-vector solver sees only its own formula, so
     the hypothesis x != y must be inside it: as the implication itself, or in the assert's
     requires (R7).                                                                       R6 R7
  Milestones 3 and 4, lemma_flip_syn(c, p) and lemma_flip_par(c, p): induction on c, peeling the
     last bit as syn and par do (the decreases is in their signatures). Name d = c.drop_last()
     and n = c.len() - 1. Two cases, as in R4, each opening with one =~= assert that says what
     flip(c, p).drop_last() is:
       p == n:  the flip is gone from the shorter sequence. No recursive call (p is not an
                index of d).                                                                R4
       p < n:   the flip survives in the shorter sequence, as a flip of d at p; the recursive
                call on it is the induction hypothesis.                                  R4 R5
     par needs nothing more: bool ^ is known to the ordinary solver. For syn, unfold both sides
     of the goal by hand in each case. syn adds a position only when that bit is set (c[p] in
     case p == n, c.last() in case p < n), so each case has two sub-cases. In one of them the
     two sides are already the same expression; in the other they differ by XOR algebra (a
     cancellation in case p == n, a reordering in case p < n), which one lemma_xor call per
     case supplies. Choose its arguments as in secded step 4.                                R6
  Checkpoints (try them on a copy with tools/check-file <copy>.rs). "+ note" marks the note
  "not all errors may have been reported" that comes with two errors, as in decode.
  secded: without lemma_flip_syn at (w, p), without lemma_flip_par at (w, p), or without the
  lemma_xor call: "postcondition not satisfied" on the Corrected clause and the correct clause,
  + note. Without lemma_flip_syn or lemma_flip_par at (w1, q): on the DoubleError clause only.
  lemma_xor proved by two asserts, the first three clauses joined with && in the first and the
  implication in the second. Without the first: "postcondition not satisfied" on the 0 ^ x == x
  and (a ^ x) ^ x == a clauses, + note; the swap clause fails too (the ✔/✘ tree marks all three
  ✘). Without the second: on the x != y ==> x ^ y != 0 clause.
  lemma_flip_syn (lemma_flip_par) without the recursive call, without the =~= assert of either
  case, or (syn only) without either lemma_xor call: "postcondition not satisfied" on its
  ensures. The notes "recommendation not met: value may be out of range of the target type"
  at p as u64 or n as u64 that come with it are harmless (these lemmas put no bound on c.len());
  the missing step is the one to look for.
  Not a checkpoint, a trap: a by (bit_vector) assert that mentions syn (a recursive spec fn)
  does not come back at all (measured: still running after 90 s); stop it and use lemma_xor.
*/
// BEGIN SPEC
proof fn secded(w: Seq<bool>, p: int, q: int)
    requires
        codeword(w),
        0 <= p < 72,
        0 <= q < 72,
        p != q,
    ensures
        dec_spec(w) == Decoded::Clean,
        dec_spec(flip(w, p)) == Decoded::Corrected(p as u64),
        correct(flip(w, p)) == w,
        dec_spec(flip(flip(w, p), q)) == Decoded::DoubleError,
// END SPEC
{
    lemma_flip_syn(w, p);
    lemma_flip_par(w, p);
    lemma_flip_syn(flip(w, p), q);
    lemma_flip_par(flip(w, p), q);
    // WHY: 0 ^ p == p for the Corrected payload, and p ^ q != 0 because p != q.
    lemma_xor(0, p as u64, q as u64);
}

// MILESTONE (optional: change or delete)
proof fn lemma_xor(a: u64, x: u64, y: u64)
    ensures
        0 ^ x == x,
        (a ^ x) ^ x == a,
        (a ^ x) ^ y == (a ^ y) ^ x,
        x != y ==> x ^ y != 0,
{
    assert(0 ^ x == x && (a ^ x) ^ x == a && (a ^ x) ^ y == (a ^ y) ^ x) by (bit_vector);
    assert(x != y ==> x ^ y != 0) by (bit_vector);
}

// MILESTONE (optional: change or delete)
proof fn lemma_prefix_step(c: Seq<bool>, i: int)
    requires
        0 <= i < c.len(),
    ensures
        syn(c.subrange(0, i + 1)) == if c[i] {
            syn(c.subrange(0, i)) ^ (i as u64)
        } else {
            syn(c.subrange(0, i))
        },
        par(c.subrange(0, i + 1)) == (par(c.subrange(0, i)) ^ c[i]),
{
    assert(c.subrange(0, i + 1).drop_last() =~= c.subrange(0, i));
}

// MILESTONE (optional: change or delete)
proof fn lemma_flip_syn(c: Seq<bool>, p: int)
    requires
        0 <= p < c.len(),
    ensures
        syn(flip(c, p)) == syn(c) ^ (p as u64),
    decreases c.len(),
{
    let d = c.drop_last();
    let n = c.len() - 1;
    if p == n {
        // WHY: flipping the last bit leaves the shorter prefix d untouched.
        assert(flip(c, p).drop_last() =~= d);
        lemma_xor(syn(d), p as u64, p as u64);
    } else {
        assert(flip(c, p).drop_last() =~= flip(d, p));
        lemma_flip_syn(d, p);
        lemma_xor(syn(d), p as u64, n as u64);
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_flip_par(c: Seq<bool>, p: int)
    requires
        0 <= p < c.len(),
    ensures
        par(flip(c, p)) == !par(c),
    decreases c.len(),
{
    let d = c.drop_last();
    if p == c.len() - 1 {
        assert(flip(c, p).drop_last() =~= d);
    } else {
        assert(flip(c, p).drop_last() =~= flip(d, p));
        lemma_flip_par(d, p);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Everything rests on two facts about one flip: syn(flip(c, p)) == syn(c) ^ (p as u64) and
    par(flip(c, p)) == !par(c). Both are inductions on c that peel the last bit (R5), where the
    update meets drop_last in two cases (R4). The XOR steps go through a u64 lemma (R6, R7).
H2. Order: lemma_xor, then lemma_flip_par (no XOR algebra), lemma_flip_syn, secded, and last
    lemma_prefix_step plus the decode loop (R1, R2, R3). In secded, flip twice and use lemma_xor
    for 0 ^ p == p and p ^ q != 0.
H3. lemma_xor: assert(0 ^ x == x && (a ^ x) ^ x == a && (a ^ x) ^ y == (a ^ y) ^ x) by (bit_vector);
        assert(x != y ==> x ^ y != 0) by (bit_vector);
    lemma_flip_syn: let d = c.drop_last(); let n = c.len() - 1;
        if p == n { assert(flip(c, p).drop_last() =~= d); lemma_xor(syn(d), p as u64, p as u64); }
        else { assert(flip(c, p).drop_last() =~= flip(d, p)); lemma_flip_syn(d, p);
               lemma_xor(syn(d), p as u64, n as u64); }
    secded: lemma_flip_syn(w, p); lemma_flip_par(w, p); lemma_flip_syn(flip(w, p), q);
        lemma_flip_par(flip(w, p), q); lemma_xor(0, p as u64, q as u64);
    decode loop: invariant c.len() == 72, s == syn(c@.subrange(0, i as int)),
        b == par(c@.subrange(0, i as int)); body proof { lemma_prefix_step(c@, i as int); }
*/
