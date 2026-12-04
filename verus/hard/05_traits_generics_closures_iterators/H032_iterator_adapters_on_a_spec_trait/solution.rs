// H032 | Iterator adapters with a ghost view | 1-2 h | user iterator trait, associated type, Iter<Item = u64> bound, non-prophetic ghost view, generic struct over trait + closure + Ghost<spec_fn>, Seq::filter (opaque), reveal_with_fuel, loop in &mut self with decreases on a view
// GOAL
//   Iter is an iterator trait with a ghost view: rest() is the sequence of items the iterator will
//   still produce (a Seq<Self::Item>, a spec value read from the current state, never from the
//   future), and inv() is its well-formedness. next() returns Some(rest()[0]) and drops that item
//   from rest(), or None when rest() is empty. Four frozen adapters implement it, each with a
//   frozen rest() and inv():
//     VecIter    the items v[pos..] of a Vec<u64>;
//     Map        the items of an inner iterator, each passed through the closure f; the ghost
//                sf (a spec_fn, a function value) is f's result, and inv() says so;
//     Filter     the items of an inner u64 iterator that the closure p accepts: the ghost sp is
//                p's answer, and rest() is inner.rest().filter(sp);
//     Take       the first n items of an inner iterator (all of them when it has fewer).
//   Write next for all four, then collect(it): drain any Iter<Item = u64> into a Vec equal to the
//   rest() it had at entry. Seq::filter is opaque (its body is hidden), which is what the two
//   milestone lemmas are for. The frozen client chains all four adapters and collects [2, 4, 6].
//
// GUIDE
//   Entries R1–R7: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each impl and collect below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
trait Iter: Sized {
    type Item;

    spec fn inv(&self) -> bool;

    spec fn rest(&self) -> Seq<Self::Item>;

    fn next(&mut self) -> (r: Option<Self::Item>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            old(self).rest().len() == 0 ==> r is None && final(self).rest() == old(self).rest(),
            old(self).rest().len() > 0 ==> r == Some(old(self).rest()[0]) && final(self).rest()
                == old(self).rest().drop_first(),
    ;
}

struct VecIter {
    v: Vec<u64>,
    pos: usize,
}
// END SPEC

/* SKELETON · VecIter's next
  The impl's spec fns (frozen, just above next) are known inside the impl: rest() is
  v@.subrange(pos, v.len()). next must meet the trait's ensures with them.                    R1
  1. pos < v.len(): read v[pos], move pos on by one, return Some of what you read.            R1
  2. Otherwise return None: rest() is empty and nothing changes.
  The verifier sees by itself that the new subrange is the old one's drop_first(): an `==`
  between sequences written in an ensures is checked element by element.
  Checkpoints. Without moving pos: "postcondition not satisfied" pointing at the last ensures of
  next in the trait, ✘ `(mut_ref_future(old(self))).rest() =~= (mut_ref_current(old(self))).rest().drop_first()`.
*/
impl Iter for VecIter {
    // BEGIN SPEC
    type Item = u64;

    spec fn inv(&self) -> bool {
        self.pos <= self.v.len()
    }

    spec fn rest(&self) -> Seq<u64> {
        self.v@.subrange(self.pos as int, self.v.len() as int)
    }
    // END SPEC

    fn next(&mut self) -> (r: Option<u64>) {
        if self.pos < self.v.len() {
            let x = self.v[self.pos];
            self.pos = self.pos + 1;
            Some(x)
        } else {
            None
        }
    }
}

// BEGIN SPEC
struct Map<I: Iter, F: Fn(I::Item) -> u64> {
    inner: I,
    f: F,
    sf: Ghost<spec_fn(I::Item) -> u64>,
}
// END SPEC

/* SKELETON · Map's next
  rest() is inner.rest().map_values(sf): the inner items, each replaced by sf of it.
  1. Ask the inner iterator for its next item and match the Option. None: return None.        R1
  2. Some(x): return Some of f applied to x. A field that holds a closure is called with
     parentheses around the field. inv() gives f's requires at every x, and ties f's result
     to sf(x), the front item of rest().                                                       R2
  No proof is needed.
  Checkpoints. Writing self.f(x): rustc error E0599, "no method named `f` found" (field, not a
  method).
*/
impl<I: Iter, F: Fn(I::Item) -> u64> Iter for Map<I, F> {
    // BEGIN SPEC
    type Item = u64;

    spec fn inv(&self) -> bool {
        &&& self.inner.inv()
        &&& forall|x: I::Item| #[trigger] self.f.requires((x,))
        &&& forall|x: I::Item, y: u64| #[trigger] self.f.ensures((x,), y) ==> y == (self.sf@)(x)
    }

    spec fn rest(&self) -> Seq<u64> {
        self.inner.rest().map_values(self.sf@)
    }
    // END SPEC

    fn next(&mut self) -> (r: Option<u64>) {
        match self.inner.next() {
            None => None,
            Some(x) => Some((self.f)(x)),
        }
    }
}

// BEGIN SPEC
struct Filter<I: Iter<Item = u64>, P: Fn(&u64) -> bool> {
    inner: I,
    p: P,
    sp: Ghost<spec_fn(u64) -> bool>,
}
// END SPEC

// MILESTONE (optional: change or delete)
// The filter of a one-element sequence: the element if p accepts it, else nothing.
proof fn lemma_filter_one(x: u64, p: spec_fn(u64) -> bool)
    ensures
        seq![x].filter(p) == (if p(x) { seq![x] } else { Seq::<u64>::empty() }),
{
    reveal_with_fuel(Seq::filter, 2);  // WHY: plain reveal unfolds one level, and seq![x] needs two
}

// MILESTONE (optional: change or delete)
// The filter of a non-empty sequence, read from its first element.
proof fn lemma_filter_head(s: Seq<u64>, p: spec_fn(u64) -> bool)
    requires
        s.len() > 0,
    ensures
        s.filter(p) == (if p(s[0]) {
            seq![s[0]] + s.drop_first().filter(p)
        } else {
            s.drop_first().filter(p)
        }),
{
    lemma_filter_one(s[0], p);
    assert(s =~= seq![s[0]] + s.drop_first());  // WHY: lets filter_distributes_over_add fire
}

/* SKELETON · Filter's next
  rest() is inner.rest().filter(sp), and Seq::filter is opaque: nothing about it is known until
  the milestones say it. Prove lemma_filter_one first (unfold filter far enough, R4), then
  lemma_filter_head from it (split the sequence after its first element, R5, W1).
  1. A `loop` that asks the inner iterator for items until p accepts one or the items run out:
     None → return None; Some(x) → if p accepts x, return Some(x), else go round. Call p as
     (self.p)(&x).                                                                             R2, R6
  2. Before each inner next, while the inner rest() is non-empty, call lemma_filter_head on it
     in a proof block: it says what the filter is, from the item that next is about to return.  R5
  3. Invariants. The loop changes self, so only the invariant describes it:                    R6
       the trait's requires, restated for the current self                                     R6
       a rejected item changes nothing that Filter promises: one equation between Filter's
       own rest() now and at entry                                                             W2
  4. decreases: the length of the inner rest(), a spec value that each pass shrinks.           R6
  The `return None` exit needs no lemma: vstd's lemma_filter_len, on by default, gives
  s.filter(p).len() <= s.len(), so an empty inner rest() has an empty filter (R4's probe).
  Checkpoints. Without step 2: "postcondition not satisfied" on the two rest() ensures of next
  in the trait, at the `return Some(x)` exit. Its tree has four ✘ lines: `%return is None`,
  `%return =~= Some((mut_ref_current(old(self))).rest().index(0))`, `%return.0 =~= …index(0)`
  and `(mut_ref_future(old(self))).rest() =~= (mut_ref_current(old(self))).rest().drop_first()`.
  Without the length test around the call: "precondition not satisfied" at the call, pointing at
  `s.len() > 0`. Without the first invariant: "precondition not satisfied" at self.inner.next()
  (pointing at `old(self).inv()` in the trait; its tree is the one line
  `(mut_ref_current(tmp%)).inv()` with "expand-errors is currently limited in its support for
  resolving generic trait functions", so it does not split) and "postcondition not satisfied" on
  `final(self).inv()`. Without the second: "postcondition not satisfied" on the last ensures, at
  both returns. In the milestones: reveal(Seq::filter) instead of the fuel, or lemma_filter_head
  without its call of lemma_filter_one or without its =~= step, gives "postcondition not
  satisfied" on that lemma's ensures.
*/
impl<I: Iter<Item = u64>, P: Fn(&u64) -> bool> Iter for Filter<I, P> {
    // BEGIN SPEC
    type Item = u64;

    spec fn inv(&self) -> bool {
        &&& self.inner.inv()
        &&& forall|x: u64| #[trigger] self.p.requires((&x,))
        &&& forall|x: u64, b: bool| #[trigger] self.p.ensures((&x,), b) ==> b == (self.sp@)(x)
    }

    spec fn rest(&self) -> Seq<u64> {
        self.inner.rest().filter(self.sp@)
    }
    // END SPEC

    fn next(&mut self) -> (r: Option<u64>) {
        loop
            invariant
                self.inv(),
                self.rest() == old(self).rest(),  // WHY: skipping a rejected item keeps the filter
            decreases self.inner.rest().len(),
        {
            proof {
                if self.inner.rest().len() > 0 {
                    lemma_filter_head(self.inner.rest(), self.sp@);
                }
            }
            match self.inner.next() {
                None => {
                    return None;
                },
                Some(x) => {
                    if (self.p)(&x) {
                        return Some(x);
                    }
                },
            }
        }
    }
}

// BEGIN SPEC
struct Take<I: Iter> {
    inner: I,
    n: usize,
}
// END SPEC

/* SKELETON · Take's next
  rest() is the inner rest() cut to its first n items, or all of it when it has fewer than n.
  1. n == 0: return None at once. rest() is then empty whatever the inner iterator holds, so
     the contract cannot see whether you called the inner next first (that also verifies, if
     the decrement stays guarded). Returning first is the lazy Rust habit, and it is what keeps
     `self.n - 1` from underflowing.                                                           R1
  2. Otherwise call the inner next and return what it gives; on Some, decrement n (decrementing
     on None too also verifies).                                                               R1
  No proof is needed: the verifier sees by itself that cutting to n and dropping the first item
  is dropping the first item and cutting to n - 1.
  Checkpoints. Without step 1: "possible arithmetic underflow/overflow" on `self.n - 1`. Without
  the decrement: "postcondition not satisfied" on the last ensures of next in the trait,
  ✘ `(mut_ref_future(old(self))).rest() =~= (mut_ref_current(old(self))).rest().drop_first()`.
*/
impl<I: Iter> Iter for Take<I> {
    // BEGIN SPEC
    type Item = I::Item;

    spec fn inv(&self) -> bool {
        self.inner.inv()
    }

    spec fn rest(&self) -> Seq<I::Item> {
        if self.n <= self.inner.rest().len() {
            self.inner.rest().take(self.n as int)
        } else {
            self.inner.rest()
        }
    }
    // END SPEC

    fn next(&mut self) -> (r: Option<I::Item>) {
        if self.n == 0 {
            return None;
        }
        let r = self.inner.next();
        if r.is_some() {
            self.n = self.n - 1;
        }
        r
    }
}

/* SKELETON · collect
  collect is generic: it knows only Iter's contracts, for an unknown I.
  1. An empty Vec r, and a `loop` that calls it.next(): Some(x) → push x; None → return r.    R6
  2. Invariants:
       the requires, restated for the current it                                               R6
       what r holds, followed by what it still has, is what it had at entry (old(it))          R7
  3. decreases: the length of it.rest().
  At the None the second invariant, with an empty rest(), is the ensures: nothing to add.
  Checkpoints. Without the first invariant: "precondition not satisfied" at it.next(). Without
  the second: "postcondition not satisfied" on `r@ == old(it).rest()`.
*/
// BEGIN SPEC
fn collect<I: Iter<Item = u64>>(it: &mut I) -> (r: Vec<u64>)
    requires
        old(it).inv(),
    ensures
        r@ == old(it).rest(),
// END SPEC
{
    let mut r: Vec<u64> = Vec::new();
    loop
        invariant
            it.inv(),
            r@ + it.rest() == old(it).rest(),
        decreases it.rest().len(),
    {
        match it.next() {
            None => {
                return r;
            },
            Some(x) => {
                r.push(x);
            },
        }
    }
}

// Given: a client that chains the four adapters. Halve 3, 4, 7, 8, 12, 16, 21, keep the even
// halves, take three of them: 2, 4, 6.
// BEGIN SPEC
fn client() {
    let v: Vec<u64> = vec![3, 4, 7, 8, 12, 16, 21];
    let base = VecIter { v, pos: 0 };
    assert(base.rest() == seq![3u64, 4, 7, 8, 12, 16, 21]);
    let halves = Map {
        inner: base,
        f: |x: u64| -> (y: u64) ensures y == x / 2 { x / 2 },
        sf: Ghost(|x: u64| x / 2),
    };
    assert(halves.rest() == seq![1u64, 2, 3, 4, 6, 8, 10]);
    let evens = Filter {
        inner: halves,
        p: |x: &u64| -> (b: bool) ensures b == (*x % 2 == 0) { *x % 2 == 0 },
        sp: Ghost(|x: u64| x % 2 == 0),
    };
    assert(evens.rest() == seq![2u64, 4, 6, 8, 10]) by {
        reveal_with_fuel(Seq::filter, 8);
    }
    let mut first3 = Take { inner: evens, n: 3 };
    let r = collect(&mut first3);
    assert(r@ == seq![2u64, 4, 6]);
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. VecIter, Map and Take need no proof: each next is a few lines that follow the frozen rest()
    (R1, R2). The work is in Filter, where Seq::filter is opaque: prove the milestones first
    (R4, R5), then a loop that skips rejected items (R6, W2). collect is the same loop shape with
    a "collected + left" invariant (R7).
H2. lemma_filter_one: unfold filter two levels (R4). lemma_filter_head: lemma_filter_one at
    s[0], then split s after its first element with =~= so the library's
    filter_distributes_over_add applies (R5). Filter's loop keeps inv() and "rest() is the one at
    entry", and calls lemma_filter_head on the inner rest before each inner next; decreases is
    the inner rest's length (R6). Take returns None when n == 0. collect keeps it.inv() and
    "what r holds, followed by what it has left, is its rest() at entry" (R7).
H3. lemma_filter_one:  reveal_with_fuel(Seq::filter, 2);
    lemma_filter_head: lemma_filter_one(s[0], p); assert(s =~= seq![s[0]] + s.drop_first());
    Filter::next:      loop invariant self.inv(), self.rest() == old(self).rest(),
                            decreases self.inner.rest().len(),
                       first in the body: proof { if self.inner.rest().len() > 0 {
                                              lemma_filter_head(self.inner.rest(), self.sp@); } }
    collect:           loop invariant it.inv(), r@ + it.rest() == old(it).rest(),
                            decreases it.rest().len(),
*/