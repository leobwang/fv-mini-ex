// H028 | Generic sorted container | 1-1.5 h | generic struct over a law trait, wf predicate, closed View, law calls in assert forall, guarded law call, binary search over an abstract order, Vec::insert/remove, to_multiset, milestones
// GOAL
//   TotalOrder (M063's trait, now also Copy): le(x, y), "x is at most y", is a spec fn with no
//   body; the proof fns le_refl, le_trans, le_total are its laws; leq is its exec test.
//   sorted(s) says s[i] le s[j] for every pair i < j. SortedVec<T> holds a Vec v; its view q@ (a
//   closed spec fn) is v@, and q.wf() (well-formed) is sorted(q@). s.to_multiset() is the bag of
//   s's elements, counting repeats. new is given. For every T: TotalOrder, write
//     insert(x)     keeps wf, and the bag gains exactly x;
//     contains(&x)  true exactly when some element is le-equivalent to x (le both ways);
//     pop_min()     None exactly when q is empty (q unchanged); else Some(m) with m le every old
//                   element and old bag == new bag + m. wf is kept.
//   The milestones give a binary search, lower_bound, for insert and contains; a linear scan
//   also verifies (O(log n) is not checked). Ticket (priority, then seq) is a frozen client type
//   with its laws proved; the frozen client inserts three tickets and knows which pops first.
//
// GUIDE
//   Entries R1–R5, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The three methods below each have a SKELETON: the order in which those entries are used,
//   and which milestones each one calls.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
trait TotalOrder: Sized + Copy {
    spec fn le(self, other: Self) -> bool;

    proof fn le_refl(x: Self)
        ensures
            x.le(x),
    ;

    proof fn le_trans(x: Self, y: Self, z: Self)
        requires
            x.le(y),
            y.le(z),
        ensures
            x.le(z),
    ;

    proof fn le_total(x: Self, y: Self)
        ensures
            x.le(y) || y.le(x),
    ;

    fn leq(&self, other: &Self) -> (b: bool)
        ensures
            b == self.le(*other),
    ;
}

spec fn sorted<T: TotalOrder>(s: Seq<T>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i].le(s[j])
}

struct SortedVec<T: TotalOrder> {
    v: Vec<T>,
}

impl<T: TotalOrder> View for SortedVec<T> {
    type V = Seq<T>;

    closed spec fn view(&self) -> Seq<T> {
        self.v@
    }
}
// END SPEC

impl<T: TotalOrder> SortedVec<T> {
    // BEGIN SPEC
    spec fn wf(&self) -> bool {
        sorted(self@)
    }

    fn new() -> (q: Self)
        ensures
            q.wf(),
            q@ == Seq::<T>::empty(),
    {
        SortedVec { v: Vec::new() }
    }
    // END SPEC

    /* SKELETON · insert (with the milestones lower_bound, lemma_insert_sorted, lemma_insert_multiset)
      Inside impl<T: TotalOrder> SortedVec<T> the closed view is known: self@ is self.v@. le has
      no body here: every fact about it comes from a law call in proof { } or from leq.
      1. Milestone lower_bound(v, x): a binary search for the first position at or above x.
         It is W1 with the order turned around: lo, hi, mid = lo + (hi - lo) / 2,
         `decreases hi - lo`.                                                                  W1
           invariants (four): the bounds lo <= hi <= v.len(); sorted(v@), restated because the
           loop forgets the requires; everything before lo is strictly below x, written
           !x.le(v@[k]); and the element at hi, when there is one, is at or above x.
           body: if x.leq(&v[mid]), hi = mid with nothing to prove. Otherwise lo = mid + 1,
           and every k < mid must be shown "not x le v[k]": a law call guarded by `if`.        R2
      2. Milestone lemma_insert_sorted: Verus splits the pairs of s.insert(i, x) by itself;
         the only pair it cannot do is x against an element s[k] after position i: x le s[i]
         le s[k], one le_trans per k in an assert forall.                                      R1
      3. Milestone lemma_insert_multiset: one line, the to_multiset library group.             R4
      4. insert: i = lower_bound(&self.v, &x). lower_bound says "not x le self@[k]" before i,
         and lemma_insert_sorted wants "self@[k] le x": le_total per k in an assert forall.    R3
         Call both lemmas on self@ BEFORE self.v.insert(i, x), as W2 does before its push:
         afterwards self@ is the new sequence, and the insert itself adds nothing to prove.    W2
      Checkpoints. lower_bound without the guarded le_trans call: "assertion failed" on its
      assert forall; without sorted(v@) in the invariant: "precondition not satisfied" at that
      call, pointing at `y.le(z)` in the trait; without the invariant about hi:
      "postcondition not satisfied" on `lo < v.len() ==> x.le(v@[lo as int])`.
      lemma_insert_sorted without its le_trans call: "assertion failed" on its assert forall.
      insert without the le_total call: "assertion failed" on that assert forall; without the
      lemma_insert_sorted call: "postcondition not satisfied" on `final(self).wf()`; without the
      lemma_insert_multiset call: the same on the bag ensures. With the lemma calls moved after
      self.v.insert(i, x): "precondition not satisfied" at the lemma_insert_sorted call (its
      requires now talk about the new sequence), and "postcondition not satisfied" on the bag
      ensures.
    */
    // BEGIN SPEC
    fn insert(&mut self, x: T)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@.to_multiset() == old(self)@.to_multiset().insert(x),
    // END SPEC
    {
        let i = lower_bound(&self.v, &x);
        proof {
            assert forall|k: int| 0 <= k < i implies self@[k].le(x) by {
                T::le_total(x, self@[k]);  // WHY: lower_bound gave only "not x le self@[k]"
            }
            lemma_insert_sorted(self@, i as int, x);
            lemma_insert_multiset(self@, i as int, x);
        }
        self.v.insert(i, x);
    }

    /* SKELETON · contains (with the milestone lower_bound)
      1. lo = lower_bound(&self.v, x). If lo == self.v.len(), return false: lower_bound's ensures
         already rule out every element.
      2. Otherwise b = self.v[lo].leq(x). When b holds, self@[lo] is the witness of the exists,
         and Verus finds it by itself.
      3. When b is false, show that no element works: every self@[i] that is le x is not at or
         above x. Before lo, lower_bound says so; at lo, b says so (self@[lo] le x is false);
         after lo, there is no such element: self@[lo] le self@[i] by sorted and self@[i] le x
         by the premise give self@[lo] le x through le_trans, which contradicts b. One le_trans
         call in an assert forall over i, guarded by `if lo < i`: as in R1, the guard only
         keeps the call where its requires hold.                                               R1
      Checkpoints. Without that assert forall: "postcondition not satisfied" on the exists
      ensures. Without the le_trans call inside it: "assertion failed" on the assert forall.
      Without the guard: "precondition not satisfied" at the le_trans call, pointing at
      `x.le(y)` in the trait (at i <= lo, sorted gives no self@[lo] le self@[i]).
    */
    // BEGIN SPEC
    fn contains(&self, x: &T) -> (b: bool)
        requires
            self.wf(),
        ensures
            b == exists|i: int| 0 <= i < self@.len() && self@[i].le(*x) && x.le(self@[i]),
    // END SPEC
    {
        let lo = lower_bound(&self.v, x);
        if lo == self.v.len() {
            return false;
        }
        let b = self.v[lo].leq(x);
        proof {
            if !b {
                assert forall|i: int| 0 <= i < self@.len() && self@[i].le(*x) implies !x.le(
                    self@[i],
                ) by {
                    if lo < i {  // WHY: sorted gives self@[lo] le self@[i] only for lo < i
                        T::le_trans(self@[lo as int], self@[i], *x);
                    }
                }
            }
        }
        b
    }

    /* SKELETON · pop_min (with the milestone lemma_sorted_head_min)
      1. Milestone lemma_sorted_head_min: s[0] le every s[k]. sorted gives every k > 0; k == 0
         needs a law.                                                                          R5
      2. pop_min: if self.v is empty, return None (nothing changed). Otherwise call the lemma on
         self@ while it is still the old sequence, then m = self.v.remove(0): self@ becomes the
         old self@.remove(0), and m is the old self@[0]. The rest stays sorted by itself.
      3. The bag: one proof block after the remove holding only the to_multiset library group.
         That alone proves the bag ensures: s.remove(0)'s bag is s's bag minus s[0], and adding
         m back gives the old bag, with no other multiset lemma and no =~= assert.             R4
      Checkpoints. lemma_sorted_head_min with an empty body: "postcondition not satisfied".
      pop_min without the lemma call: "postcondition not satisfied" on the ensures
      `m.le(old(self)@[k])`; without the library group: the same on the bag ensures.
    */
    // BEGIN SPEC
    fn pop_min(&mut self) -> (r: Option<T>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            r is None <==> old(self)@.len() == 0,
            r is None ==> final(self)@ == old(self)@,
            r matches Some(m) ==> old(self)@.to_multiset() == final(self)@.to_multiset().insert(m),
            r matches Some(m) ==> forall|k: int| 0 <= k < old(self)@.len() ==> m.le(old(self)@[k]),
    // END SPEC
    {
        if self.v.len() == 0 {
            return None;
        }
        proof {
            lemma_sorted_head_min(self@);
        }
        let m = self.v.remove(0);
        proof {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;
        }
        Some(m)
    }
}

// MILESTONE (optional: change or delete)
// Binary search: lo is the first position whose element is at or above x.
fn lower_bound<T: TotalOrder>(v: &Vec<T>, x: &T) -> (lo: usize)
    requires
        sorted(v@),
    ensures
        lo <= v.len(),
        forall|k: int| 0 <= k < lo ==> !x.le(v@[k]),
        lo < v.len() ==> x.le(v@[lo as int]),
{
    let mut lo: usize = 0;
    let mut hi: usize = v.len();
    while lo < hi
        invariant
            lo <= hi <= v.len(),
            sorted(v@),  // WHY: a while loop forgets the requires
            forall|k: int| 0 <= k < lo ==> !x.le(v@[k]),
            hi < v.len() ==> x.le(v@[hi as int]),  // WHY: only hi itself is needed, not all after it
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        if x.leq(&v[mid]) {
            hi = mid;
        } else {
            proof {
                assert forall|k: int| 0 <= k < mid implies !x.le(v@[k]) by {
                    if x.le(v@[k]) {
                        T::le_trans(*x, v@[k], v@[mid as int]);  // WHY: would give x le v[mid]
                    }
                }
            }
            lo = mid + 1;
        }
    }
    lo
}

// MILESTONE (optional: change or delete)
proof fn lemma_insert_sorted<T: TotalOrder>(s: Seq<T>, i: int, x: T)
    requires
        sorted(s),
        0 <= i <= s.len(),
        forall|k: int| 0 <= k < i ==> s[k].le(x),
        i < s.len() ==> x.le(s[i]),
    ensures
        sorted(s.insert(i, x)),
{
    assert forall|k: int| i < k < s.len() implies x.le(s[k]) by {
        T::le_trans(x, s[i], s[k]);
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_insert_multiset<T>(s: Seq<T>, i: int, x: T)
    requires
        0 <= i <= s.len(),
    ensures
        s.insert(i, x).to_multiset() == s.to_multiset().insert(x),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
}

// MILESTONE (optional: change or delete)
proof fn lemma_sorted_head_min<T: TotalOrder>(s: Seq<T>)
    requires
        sorted(s),
        s.len() > 0,
    ensures
        forall|k: int| 0 <= k < s.len() ==> s[0].le(s[k]),
{
    T::le_refl(s[0]);
}

// BEGIN SPEC
#[derive(Clone, Copy)]
struct Ticket {
    priority: u8,
    seq: u32,
}

impl TotalOrder for Ticket {
    spec fn le(self, other: Self) -> bool {
        self.priority < other.priority || (self.priority == other.priority && self.seq
            <= other.seq)
    }

    proof fn le_refl(x: Self) {
    }

    proof fn le_trans(x: Self, y: Self, z: Self) {
    }

    proof fn le_total(x: Self, y: Self) {
    }

    fn leq(&self, other: &Self) -> (b: bool) {
        self.priority < other.priority || (self.priority == other.priority && self.seq
            <= other.seq)
    }
}

fn client() {
    let a = Ticket { priority: 2, seq: 1 };
    let b = Ticket { priority: 0, seq: 2 };
    let c = Ticket { priority: 0, seq: 3 };
    let mut q = SortedVec::new();
    q.insert(a);
    q.insert(b);
    q.insert(c);
    let ghost before = q@;
    let r = q.pop_min();
    proof {
        broadcast use {vstd::seq_lib::to_multiset_contains, vstd::seq_lib::to_multiset_len};

        assert(before.to_multiset().count(b) > 0);
        assert(before.to_multiset().count(r->Some_0) > 0);
    }
    assert(r == Some(b));
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The milestones do the work. lower_bound is W1 with the order turned around, plus R2's
    guarded call in the branch that moves lo; lemma_insert_sorted is R1; lemma_insert_multiset
    is R4; lemma_sorted_head_min is R5. insert is lower_bound + R3 + the two lemmas before the
    Vec insert (W2); contains is lower_bound + one leq + R1; pop_min is remove(0) + R5 + R4.
H2. lower_bound's invariant: lo <= hi <= v.len(), sorted(v@), every k < lo has !x.le(v@[k]),
    and hi < v.len() ==> x.le(v@[hi as int]). Moving lo past mid: x le v[k] for some k < mid
    would give x le v[mid] by le_trans, which leq denied. contains, when leq says no: an
    element after lo that is le x would make v[lo] le x by le_trans, against leq's answer.
H3. lower_bound, else branch:
      assert forall|k: int| 0 <= k < mid implies !x.le(v@[k]) by {
          if x.le(v@[k]) { T::le_trans(*x, v@[k], v@[mid as int]); } }
    insert: assert forall|k: int| 0 <= k < i implies self@[k].le(x) by { T::le_total(x, self@[k]); }
    contains (b false):
      assert forall|i: int| 0 <= i < self@.len() && self@[i].le(*x) implies !x.le(self@[i]) by {
          if lo < i { T::le_trans(self@[lo as int], self@[i], *x); } }
*/
