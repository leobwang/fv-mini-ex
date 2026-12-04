// H043 | Bump allocator over a raw region with marks | 45-90 min | PointsToRaw split/join, vstd::modes::tracked_swap, Tracked field borrow_mut and reassignment, Option<(usize, Tracked<_>)> results, vstd::arithmetic::div_mod lemmas, by (nonlinear_arith), overflow-free bounds
// GOAL
//   A bump allocator hands out memory from one raw region [base, end) by moving a pointer `top`
//   up: [base, top) is handed out, [top, end) is free. A PointsToRaw (vstd::raw_ptr, M091) is a
//   tracked permission for the byte addresses p.dom(), all in one allocation p.provenance();
//   p.is_range(s, n) says p.dom() is exactly [s, s + n). A Bump keeps the permission for its
//   free part in the field `rest`. wf() (frozen) says base <= top <= end and rest covers exactly
//   [top, end); prov() is rest's provenance, and every permission handed out or taken back has
//   it. align_up(x, a) (frozen) is x rounded up to the next multiple of a. alloc(size, align)
//   puts the block at a = align_up(top, align), moves top to a + size, and returns
//   Some((a, chunk)): chunk is the permission for [old top, a + size), the padding in front of a
//   included. It returns None, changing nothing, exactly when a + size would pass end. align is
//   any value in 1..=4096, not only a power of two (as Rust's Layout requires), so bit masks do
//   not apply. A mark is a saved top; release_to(m, p) takes back the permission p for [m, top)
//   and moves top down to m. alloc_pair is a client: a 16-byte header (align 8), then a 100-byte
//   body (align 64), all or nothing: Some((h, a, both)), both the permission for
//   [old top, a + 100), or None with top where it was. new and mark are given. old(self) and
//   final(self) are self at the start and at the return. usize arithmetic in exec code must not
//   overflow and stays in usize: u128 and i128 are banned (wider integers would let alloc
//   compute align_up by its own formula and skip the arithmetic this problem is about).
// BANNED: u128, i128
//
// GUIDE
//   Entries R1–R9: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The three functions below have a SKELETON each: the order in which those entries are used.

use vstd::prelude::*;
use vstd::raw_ptr::{PointsToRaw, Provenance};
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_div_multiples_vanish_fancy, lemma_mod_multiples_basic};

verus! {

// BEGIN SPEC
pub open spec fn align_up(x: int, a: int) -> int {
    (x + a - 1) / a * a
}

struct Bump {
    base: usize,
    top: usize,
    end: usize,
    rest: Tracked<PointsToRaw>,
}

impl Bump {
    spec fn wf(&self) -> bool {
        &&& self.base <= self.top <= self.end
        &&& self.rest@.is_range(self.top as int, self.end - self.top)
    }

    spec fn prov(&self) -> Provenance {
        self.rest@.provenance()
    }

    // Given: a bump allocator over [base, base + len), all of it free.
    fn new(base: usize, len: usize, Tracked(p): Tracked<PointsToRaw>) -> (b: Bump)
        requires
            p.is_range(base as int, len as int),
            base + len <= usize::MAX,
        ensures
            b.wf(),
            b.base == base,
            b.top == base,
            b.end == base + len,
            b.prov() == p.provenance(),
    {
        Bump { base, top: base, end: base + len, rest: Tracked(p) }
    }

    // Given: the current mark.
    fn mark(&self) -> (m: usize)
        ensures
            m == self.top,
    {
        self.top
    }
// END SPEC

    /* SKELETON · alloc
      Outside vstd, dom() and provenance() are only names: what you know about a PointsToRaw
      comes from the ensures of split, join and empty (M091). The free part's permission sits in
      the Tracked field self.rest, behind &mut self: it can be lent with .borrow_mut(), not moved
      out, and split takes its permission by value.
      1. The padding: pad = align_up(top, align) - top, computed in exec code by the milestone
         pad_to from top % align. Its milestone lemma_align_up is where the arithmetic is.  R4–R7
      2. None exactly when the block does not fit. Compare pad, then size, against the room
         left, end - top, so that nothing overflows; return None before anything changes.    R8
      3. Take the whole free permission out of self.rest with the milestone take_all, lending
         the field with .borrow_mut(); a blank stays behind.                            R2 → R1
      4. split it at Set::range(old top, a + size): (the chunk, the new free part) (M091 R1).
      5. Put the free part back with `self.rest = Tracked(..)` and set top to a + size.        R3
      6. Return Some((a, Tracked(chunk))). `a % align == 0` needs lemma_align_up in a proof
         block.                                                                         R9, R7
      Checkpoints (measured on the solution). Without the lemma_align_up call: "postcondition
      not satisfied" on the `r matches Some((a, chunk))` clause (✘ `a % old(align) == 0`). With
      `self.top + pad + size > self.end` as the test: "possible arithmetic underflow/overflow".
      Without step 5's `self.rest = ..`: "postcondition not satisfied" on `final(self).wf()`
      and on `final(self).prov() == old(self).prov()` (the blank is still there). With
      `let Tracked(all) = self.rest;`: E0507 "cannot move out of `self.rest` which is behind a
      mutable reference"; its help line ("consider borrowing here", `&self.rest`) is E0507
      again, "cannot move out of a shared reference". With `self.rest.borrow_mut().split(..)`:
      E0507 "cannot move out of a mutable reference" (split takes the permission by value).
      With `self.rest@.split(..)`: "expression has mode spec, expected mode proof", and with
      `take_all(&mut self.rest@)`: "cannot take mutable borrow of ghost-mode place" (`@` is a
      spec copy, not the tracked value).
    */
// BEGIN SPEC
    fn alloc(&mut self, size: usize, align: usize) -> (r: Option<(usize, Tracked<PointsToRaw>)>)
        requires
            old(self).wf(),
            1 <= align <= 4096,
        ensures
            final(self).wf(),
            final(self).base == old(self).base,
            final(self).end == old(self).end,
            final(self).prov() == old(self).prov(),
            r is None <==> align_up(old(self).top as int, align as int) + size > old(self).end,
            r is None ==> final(self).top == old(self).top,
            r matches Some((a, chunk)) ==> {
                &&& a == align_up(old(self).top as int, align as int)
                &&& a % align == 0
                &&& chunk@.is_range(old(self).top as int, a + size - old(self).top)
                &&& chunk@.provenance() == old(self).prov()
                &&& final(self).top == a + size
            },
// END SPEC
    {
        let pad = pad_to(self.top, align);
        proof {
            lemma_align_up(self.top as int, align as int);
        }
        // WHY: top + pad + size could overflow usize; compare against the room left instead.
        if pad > self.end - self.top || size > self.end - self.top - pad {
            return None;
        }
        let a = self.top + pad;
        let new_top = a + size;
        let tracked all = take_all(self.rest.borrow_mut());
        let tracked (chunk, free) = all.split(Set::range(self.top as int, new_top as int));
        self.rest = Tracked(free);
        self.top = new_top;
        Some((a, Tracked(chunk)))
    }

    /* SKELETON · release_to
      p is owned here (passed by value); the free part is again behind &mut self in self.rest.
      1. Take the free permission out of self.rest with take_all, as in alloc.         R2 → R1
      2. Join p and the free part: p covers [m, top), the free part [top, end), and the join
         needs equal provenances, which the requires and wf give (M091 R5).
      3. Put the joined permission back with `self.rest = Tracked(..)` and set top to m.      R3
      Checkpoints (measured on the solution). Without the join (putting back the free part
      alone, or p alone): "postcondition not satisfied" on `final(self).wf()`. Without
      `self.top = m;`: "postcondition not satisfied" on `final(self).wf()` and on
      `final(self).top == m`. With `self.rest = Tracked(p.join(self.rest@));`: "expression has
      mode spec, expected mode proof".
    */
// BEGIN SPEC
    fn release_to(&mut self, m: usize, Tracked(p): Tracked<PointsToRaw>)
        requires
            old(self).wf(),
            old(self).base <= m <= old(self).top,
            p.is_range(m as int, old(self).top - m),
            p.provenance() == old(self).prov(),
        ensures
            final(self).wf(),
            final(self).top == m,
            final(self).base == old(self).base,
            final(self).end == old(self).end,
            final(self).prov() == old(self).prov(),
// END SPEC
    {
        let tracked free = take_all(self.rest.borrow_mut());
        self.rest = Tracked(p.join(free));
        self.top = m;
    }
}

/* SKELETON · alloc_pair
  b is borrowed; the chunks that alloc returns are owned by alloc_pair, inside Tracked wrappers
  in an Option. A caller knows about them only what alloc's `r matches Some(..)` clause says.
  1. Save the mark m.
  2. alloc(16, 8), and match on the result. None: nothing to give back; return None. (Here
     the alignments are literals, 8 and 64, and the verifier handles `/ 64` by itself: no lemma
     is needed to see that the body would not have fitted either.)                           R9
  3. Some((h, t1)): unwrap the chunk with `let Tracked(c1) = t1;` (a Tracked(..) pattern
     cannot sit inside the tuple pattern), then alloc(100, 64) and match again.             R9
  4. None: all or nothing, so give c1 back with release_to(m, Tracked(c1)); return None.
  5. Some((a, t2)): unwrap c2 and join c1 and c2 into one permission for [m, a + 100) (M091
     R5: both have prov(), from alloc's ensures). Return Some((h, a, Tracked(..))).          R9
  Checkpoints (measured on the solution). With `Some((h, Tracked(c1))) =>`: E0532 "expected
  tuple struct or tuple variant, found struct `Tracked`". Without the release in step 4:
  "postcondition not satisfied" on `r is None ==> final(b).top == old(b).top`. Returning
  `Some((h, a, Tracked(c2)))` in step 5 (c1 dropped): "postcondition not satisfied" on the
  `r matches Some((h, a, both))` clause (✘ on `is_range`). The join's order does not matter:
  c2.join(c1) works too.
*/
// BEGIN SPEC
fn alloc_pair(b: &mut Bump) -> (r: Option<(usize, usize, Tracked<PointsToRaw>)>)
    requires
        old(b).wf(),
    ensures
        final(b).wf(),
        final(b).base == old(b).base,
        final(b).end == old(b).end,
        final(b).prov() == old(b).prov(),
        r is None <==> align_up(align_up(old(b).top as int, 8) + 16, 64) + 100 > old(b).end,
        r is None ==> final(b).top == old(b).top,
        r matches Some((h, a, both)) ==> {
            &&& h == align_up(old(b).top as int, 8)
            &&& a == align_up(h + 16, 64)
            &&& both@.is_range(old(b).top as int, a + 100 - old(b).top)
            &&& both@.provenance() == old(b).prov()
            &&& final(b).top == a + 100
        },
// END SPEC
{
    let m = b.mark();
    match b.alloc(16, 8) {
        None => None,
        Some((h, t1)) => {
            let Tracked(c1) = t1;
            match b.alloc(100, 64) {
                None => {
                    b.release_to(m, Tracked(c1));
                    None
                },
                Some((a, t2)) => {
                    let Tracked(c2) = t2;
                    Some((h, a, Tracked(c1.join(c2))))
                },
            }
        },
    }
}

// MILESTONE (optional: change or delete)
// align_up(x, a) is a multiple of a, at least x and below x + a. It is x itself when a divides
// x, and otherwise x plus the distance to the next multiple, a - x % a. Write x = a q + r (R4),
// split on r == 0, and bring x + a - 1 into the shape a q' + b with 0 <= b < a (R6, R5).
proof fn lemma_align_up(x: int, a: int)
    requires
        0 <= x,
        1 <= a,
    ensures
        align_up(x, a) % a == 0,
        x <= align_up(x, a) < x + a,
        x % a == 0 ==> align_up(x, a) == x,
        x % a != 0 ==> align_up(x, a) == x + (a - x % a),
{
    let q = x / a;
    let r = x % a;
    lemma_fundamental_div_mod(x, a);
    if r == 0 {
        lemma_div_multiples_vanish_fancy(q, a - 1, a);
        assert(q * a == a * q) by (nonlinear_arith);
    } else {
        // WHY: the lemma below fires only on the literal shape (a * q' + b) / a.
        assert(x + a - 1 == a * (q + 1) + (r - 1)) by (nonlinear_arith)
            requires
                x == a * q + r,
        ;
        lemma_div_multiples_vanish_fancy(q + 1, r - 1, a);
        assert((q + 1) * a == a * q + a) by (nonlinear_arith);
    }
    lemma_mod_multiples_basic((x + a - 1) / a, a);
}

// MILESTONE (optional: change or delete)
// The padding from top up to align_up(top, align), computed from top % align without overflow.
fn pad_to(top: usize, align: usize) -> (pad: usize)
    requires
        1 <= align,
    ensures
        top + pad == align_up(top as int, align as int),
{
    let rem = top % align;
    proof {
        lemma_align_up(top as int, align as int);
    }
    if rem == 0 {
        0
    } else {
        align - rem
    }
}

// MILESTONE (optional: change or delete)
// Move the permission out of a borrowed slot, leaving a blank one (no address) behind.
proof fn take_all(tracked slot: &mut PointsToRaw) -> (tracked p: PointsToRaw)
    ensures
        p == *old(slot),
{
    let tracked mut p = PointsToRaw::empty(slot.provenance());
    vstd::modes::tracked_swap(slot, &mut p);
    p
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. alloc and release_to work like M091's carve and reassemble, but on a permission that sits
    in a field behind &mut self: swap it out against a blank (R1, R2), split or join it, and
    put the result back (R3). The arithmetic is the real work: align_up divides by a variable,
    so the verifier needs the div_mod lemmas (R4–R7) to know what it is, and the usize sums
    around it must be kept from overflowing without a wider type (R8).
H2. lemma_align_up: write x = a q + r (R4) and split on r == 0. Rewrite x + a - 1 into the
    shape a q' + b with 0 <= b < a (q' = q, b = a - 1; or q' = q + 1, b = r - 1) so that R5
    gives (x + a - 1) / a == q'. Products need R6 to reorder; R7 gives the % a == 0. pad_to: 0
    when top % align == 0, else align - top % align. alloc tests pad and size against end - top
    (R8). alloc_pair: match each alloc's result, unwrap its chunk with `let Tracked(c) = t;`,
    and on the second None give the first chunk back to the mark (R9).
H3. lemma_align_up, case r != 0:
        assert(x + a - 1 == a * (q + 1) + (r - 1)) by (nonlinear_arith) requires x == a * q + r;
        lemma_div_multiples_vanish_fancy(q + 1, r - 1, a);
        assert((q + 1) * a == a * q + a) by (nonlinear_arith);
    alloc:  if pad > self.end - self.top || size > self.end - self.top - pad { return None; }
            let tracked all = take_all(self.rest.borrow_mut());
            let tracked (chunk, free) = all.split(Set::range(self.top as int, new_top as int));
            self.rest = Tracked(free);
    alloc_pair, both fitted:  Some((h, a, Tracked(c1.join(c2))))
*/
