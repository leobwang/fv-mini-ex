// M064 | Chunked reduction over a monoid | 15-20 min | generic induction lemma over trait laws, =~= on concatenation, lemma call in a proof block, subrange loop, newtype law impls, by (bit_vector)
// GOAL
//   A Monoid is a type with an operation op and an identity element id(). Its laws are proof fns
//   of the trait, which every impl proves and generic code calls: assoc (op is associative),
//   id_l and id_r (id() on either side changes nothing). combine and identity compute op and id()
//   in exec code. mconcat(s) folds op over the sequence s from the left, starting at id():
//   mconcat([x0, x1, ..., xn]) == op(...op(op(id(), x0), x1)..., xn).
//   1. Prove lemma_mconcat_split: the fold of a + b (a followed by b) is op of the two folds.
//   2. Write reduce_range: the fold of v[lo..hi), by a loop.
//   3. reduce_two_chunks folds v[0..k) and v[k..len) separately, as two workers would, then
//      combines the two partial results (all frozen). Write its proof block, using the lemma.
//   4. Prove the three laws for AndU8: op is bitwise and of the bytes, id() is AndU8(0xFF)
//      (frozen, with combine and identity).
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma, reduce_range, reduce_two_chunks's proof block and AndU8's laws each have a
//   SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
trait Monoid: Sized + Copy {
    spec fn op(a: Self, b: Self) -> Self;

    spec fn id() -> Self;

    proof fn assoc(a: Self, b: Self, c: Self)
        ensures
            Self::op(Self::op(a, b), c) == Self::op(a, Self::op(b, c)),
    ;

    proof fn id_l(a: Self)
        ensures
            Self::op(Self::id(), a) == a,
    ;

    proof fn id_r(a: Self)
        ensures
            Self::op(a, Self::id()) == a,
    ;

    fn combine(a: Self, b: Self) -> (r: Self)
        ensures
            r == Self::op(a, b),
    ;

    fn identity() -> (r: Self)
        ensures
            r == Self::id(),
    ;
}

spec fn mconcat<M: Monoid>(s: Seq<M>) -> M
    decreases s.len(),
{
    if s.len() == 0 { M::id() } else { M::op(mconcat(s.drop_last()), s.last()) }
}

#[derive(Clone, Copy)]
struct AndU8(u8);
// END SPEC

/* SKELETON · lemma_mconcat_split
  A proof by induction: a recursive proof fn (R2). mconcat peels off the LAST element, and the
  last element of a + b is b's, so induct on b. Write the `decreases` line yourself, on its own
  line between `// END SPEC` and the `{`. The body is an if on b.len() == 0.                   R2
  1. b empty: the verifier sees by itself that a + b is a and that mconcat(b) is id(). What is
     left is op(mconcat(a), id()) == mconcat(a): call the law that says so.                    R1
  2. b not empty: mconcat(a + b) unfolds one element only once the verifier knows what a + b
     without its last element is. Say it with one =~= (work out its right side: a sequence
     built from a and b.drop_last()).                                                          R3
  3. The claim for b.drop_last() (the recursive call), then one regrouping by M::assoc: the two
     sides of the goal now differ only in where the parentheses go.                        R2, R1
  Checkpoints. Without any one of the four calls of steps 1-3 (the id_r call, the =~=, the
  recursive call, or the assoc call): "postcondition not satisfied" on `mconcat(a + b) == M::op(mconcat(a), mconcat(b))`.
  Without the `decreases` line: "recursive function must have a decreases clause". With
  `decreases a.len()`: "could not prove termination" at the recursive call.
*/
// BEGIN SPEC
proof fn lemma_mconcat_split<M: Monoid>(a: Seq<M>, b: Seq<M>)
    ensures
        mconcat(a + b) == M::op(mconcat(a), mconcat(b)),
// END SPEC
    decreases b.len(),  // WHY: mconcat peels b's last element, so the induction is on b
{
    if b.len() == 0 {
        M::id_r(mconcat(a));
    } else {
        // WHY: without this, mconcat(a + b) does not unfold to mconcat(a + b.drop_last())
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_mconcat_split(a, b.drop_last());
        M::assoc(mconcat(a), mconcat(b.drop_last()), b.last());
    }
}

/* SKELETON · reduce_range
  Generic exec code: all it knows about M is the trait. M::identity() and M::combine(x, y) give
  exec values whose spec meaning is their ensures.                                              R4
  1. acc starts at M::identity(); one loop, for i in lo..hi.                                     R5
  2. Invariants:
       the bound on hi, restated from `requires` (not known inside the loop)                    R5
       acc is the fold of the part scanned so far, v[lo..i), as a subrange of v@                R5
  3. Body: unfold mconcat one element with R5's =~= step (from lo, not 0), then
     acc = M::combine(acc, v[i]).                                                           R5, R4
  4. After the loop i == hi, and the fold invariant is the ensures.
  Checkpoints. Without the restated bound: "precondition not satisfied" at `v[i]` and
  "assertion failed" on the =~= step. Without the =~= step: "invariant not satisfied at end of
  loop body" on the fold invariant. Without the fold invariant: "postcondition not satisfied".
*/
// BEGIN SPEC
fn reduce_range<M: Monoid>(v: &Vec<M>, lo: usize, hi: usize) -> (r: M)
    requires
        lo <= hi <= v.len(),
    ensures
        r == mconcat(v@.subrange(lo as int, hi as int)),
// END SPEC
{
    let mut acc = M::identity();
    for i in lo..hi
        invariant
            hi <= v.len(),  // WHY: the requires are not known inside the loop; v[i] needs it
            acc == mconcat(v@.subrange(lo as int, i as int)),
    {
        assert(v@.subrange(lo as int, i + 1).drop_last() =~= v@.subrange(lo as int, i as int));
        acc = M::combine(acc, v[i]);
    }
    acc
}

/* SKELETON · reduce_two_chunks's proof block
  The code is frozen: x is the fold of v[0..k) and y the fold of v[k..v.len()), by reduce_range,
  and the result is M::combine(x, y), that is op(x, y) (R4). The proof block in between must
  show that op(x, y) is mconcat(v@).                                                            W3
  1. The lemma on the two pieces, as Seqs (v@.subrange(…)): op(x, y) is the fold of the two
     pieces glued with +.                                                                       W3
  2. R3's =~= step: the two pieces glued are v@.                                                R3
  Checkpoints. Without the lemma call, or without the =~= step: "postcondition not satisfied"
  on `r == mconcat(v@)`.
*/
// BEGIN SPEC
fn reduce_two_chunks<M: Monoid>(v: &Vec<M>, k: usize) -> (r: M)
    requires
        k <= v.len(),
    ensures
        r == mconcat(v@),
{
    let x = reduce_range(v, 0, k);
    let y = reduce_range(v, k, v.len());
    // END SPEC
    proof {
        lemma_mconcat_split(v@.subrange(0, k as int), v@.subrange(k as int, v.len() as int));
        assert(v@.subrange(0, k as int) + v@.subrange(k as int, v.len() as int) =~= v@);
    }
    // BEGIN SPEC
    M::combine(x, y)
}
// END SPEC

/* SKELETON · AndU8's assoc, id_l and id_r
  op, id(), combine and identity are frozen below. Each law is a proof fn whose goal is the
  trait's ensures with op and id() unfolded to bytes; the impl does not restate the contract.
  Write the bodies.                                                                             R6
  1. Each law: bind the bytes to locals (let x = a.0; …), then one
     `assert(<a fact about x, y, z>) by (bit_vector);`.                                         R6
  Checkpoints. With a law's body empty: "postcondition not satisfied", pointing at that law's
  ensures in the trait. With a field (a.0) inside the bit_vector assert: Verus stops with
  "unsupported for bit-vector: expression conversion".
*/
impl Monoid for AndU8 {
    // BEGIN SPEC
    spec fn op(a: Self, b: Self) -> Self {
        AndU8(a.0 & b.0)
    }

    spec fn id() -> Self {
        AndU8(0xFF)
    }

    fn combine(a: Self, b: Self) -> (r: Self) {
        AndU8(a.0 & b.0)
    }

    fn identity() -> (r: Self) {
        AndU8(0xFF)
    }
    // END SPEC

    proof fn assoc(a: Self, b: Self, c: Self) {
        let (x, y, z) = (a.0, b.0, c.0);  // WHY: bit_vector accepts plain integer variables, not fields
        assert((x & y) & z == x & (y & z)) by (bit_vector);
    }

    proof fn id_l(a: Self) {
        let x = a.0;
        assert(0xFFu8 & x == x) by (bit_vector);
    }

    proof fn id_r(a: Self) {
        let x = a.0;
        assert(x & 0xFFu8 == x) by (bit_vector);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The lemma is W1's induction, on sequences: induct on b (R2), calling the laws (R1).
    reduce_range is W2's loop over v[lo..hi) with R5's invariants and =~= step. reduce_two_chunks's
    proof block is W3, plus R3's rejoin. AndU8's laws are R6, with & for ^.
H2. Lemma: base case M::id_r(mconcat(a)); step: one =~= about (a + b).drop_last(), the recursive
    call on (a, b.drop_last()), then M::assoc. reduce_range: invariants hi <= v.len() and acc ==
    the mconcat of v@ from lo to i. reduce_two_chunks: the lemma on v@.subrange(0, k) and
    v@.subrange(k, len), then =~= that the two glue back to v@.
H3. lemma:  decreases b.len(),
            else branch: assert((a + b).drop_last() =~= a + b.drop_last());
                         lemma_mconcat_split(a, b.drop_last());
                         M::assoc(mconcat(a), mconcat(b.drop_last()), b.last());
    loop:   invariant hi <= v.len(), acc == mconcat(v@.subrange(lo as int, i as int)),
            body: assert(v@.subrange(lo as int, i + 1).drop_last() =~= v@.subrange(lo as int, i as int));
    laws:   let (x, y, z) = (a.0, b.0, c.0); assert((x & y) & z == x & (y & z)) by (bit_vector);
*/
