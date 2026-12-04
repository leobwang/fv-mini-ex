// M053 | Min-stack with a prefix-min column | 10-15 min | well_formed (Style W), auxiliary column, exists under forall, witness maintenance, Vec push/pop, mod privacy
// GOAL
//   `mod min_stack` holds a MinStack with two private Vec<i64> fields: items, the stack (top = last
//   element), and mins, a column with one entry per item. Its view s@ is items@. Write the body of
//   well_formed (stub: false), the invariant that push, pop, get_min and min_at require and that
//   new, push and pop ensure (Style W: `requires old(self).well_formed()`,
//   `ensures final(self).well_formed()`), saying that mins[i] is the minimum of items[0..=i]: no
//   larger than any of items[0], …, items[i], and one of them. The given occurs_in(s, i, v) says "v
//   is one of s[0], …, s[i]". Implement push(x), with final@ == old@.push(x), and pop(), which
//   returns None on an empty stack and otherwise Some(top) and drops it. new, occurs_in, get_min
//   (the minimum of the stack: its body reads the top of mins), min_at(i) (the minimum of
//   items[0..=i]: its body reads mins[i]) and the client below the module are frozen; the client
//   verifies from the contracts alone. min_at is what makes the whole column a requirement, not only
//   its top entry.
//   Aim for O(1) push and pop (push appends one mins entry, pop removes one). Verus does not
//   check running time: a pop that rescans items to rebuild mins also passes, but misses the
//   point of keeping the column.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The invariant and each method below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · well_formed
  1. One `&&&` line per fact about the two Vecs (R1):
       the column has one entry per item                    a length equation
       mins[i] is a lower bound of items[0..=i]             a forall over two indices, j <= i
       mins[i] is one of items[0..=i]                       a forall over i of the given occurs_in
     The third fact is an exists under a forall: write it through occurs_in, never with the
     exists spelled out (R2). It must hold for new's two empty Vecs, and it must give the frozen
     readers what they need: get_min, an entry of mins at the top index that bounds the whole
     view from below and is one of its elements; min_at(i), the same for every index i and the
     prefix items[0..=i].
  Checkpoints (measured with the solution's methods). With the stub's false: "postcondition not
  satisfied" on new's `s.well_formed()`, and nothing else (false makes every `requires` give
  anything). With true: get_min fails, with "possible arithmetic underflow/overflow" on
  `self.mins.len() - 1` and "postcondition not satisfied" on both of its clauses; min_at fails,
  with "precondition not satisfied" on `self.mins[i]` and "postcondition not satisfied" on both
  of its clauses; and push's two asserts give "assertion failed" (push's n is the old length of mins,
  `let n = self.mins.len();`, no longer known to be that of items). Without the length line: get_min's three errors, min_at's precondition
  only, push's two asserts, and "postcondition not satisfied" on pop's
  `final(self).well_formed()`. Without the lower-bound line: only the forall clauses of get_min
  and min_at. Without the occurs_in line: only get_min's `self@.contains(r)` and min_at's
  `occurs_in(self@, i as int, r)`. With the exists spelled out instead of occurs_in, as
  `forall|i: int| … ==> exists|j: int| 0 <= j <= i && self.items[j] == self.mins[i]`: "Could not
  automatically infer triggers for this quantifier", and Verus verifies nothing. Mark the
  trigger (`#[trigger] self.mins[i]`) and get_min and min_at verify, but push and pop fail on
  `final(self).well_formed()`, ✘ on that conjunct, whatever proof you add.
*/
// BEGIN SPEC
mod min_stack {
    use vstd::prelude::*;

    // Given: v is one of s[0], ..., s[i].
    pub open spec fn occurs_in(s: Seq<i64>, i: int, v: i64) -> bool {
        exists|j: int| 0 <= j <= i && s[j] == v
    }

    pub struct MinStack {
        items: Vec<i64>,
        mins: Vec<i64>,
    }

    impl View for MinStack {
        type V = Seq<i64>;

        closed spec fn view(&self) -> Seq<i64> {
            self.items@
        }
    }

    impl MinStack {
        pub closed spec fn well_formed(&self) -> bool
// END SPEC
        {
            &&& self.mins.len() == self.items.len()
            &&& forall|i: int, j: int| 0 <= j <= i < self.items.len() ==> self.mins[i] <= self.items[j]
            &&& forall|i: int| 0 <= i < self.items.len() ==> occurs_in(self.items@, i, self.mins[i])
        }

        /* SKELETON · push
          Given (frozen, nothing to write): new, two empty Vecs, and get_min and min_at, which
          read one entry of mins and need well_formed for the rest.
          1. Let n be the old length, `let n = self.mins.len();`. The new column entry m: x when
             n == 0 or x is below the old top mins[n - 1], otherwise that old top.
          2. Push x onto items and m onto mins (R3). well_formed is a goal only at the return,
             so the state between the two pushes need not satisfy it.
          3. Carry the old witnesses over: assert that the first n items are what they were at
             the start, old(self).items (R5).
          4. Name the new top's witness: assert what items holds at index n (R4).
          Checkpoints. Without step 3, or without step 4: "postcondition not satisfied" on
          `final(self).well_formed()`, ✘ on the occurs_in conjunct. With m = x always: the same
          error, ✘ on the lower-bound conjunct.
        */
// BEGIN SPEC
        pub fn new() -> (s: MinStack)
            ensures
                s.well_formed(),
                s@ == Seq::<i64>::empty(),
        {
            MinStack { items: Vec::new(), mins: Vec::new() }
        }

        pub fn get_min(&self) -> (r: i64)
            requires
                self.well_formed(),
                self@.len() > 0,
            ensures
                forall|i: int| 0 <= i < self@.len() ==> r <= self@[i],
                self@.contains(r),
        {
            self.mins[self.mins.len() - 1]
        }

        pub fn min_at(&self, i: usize) -> (r: i64)
            requires
                self.well_formed(),
                i < self@.len(),
            ensures
                forall|j: int| 0 <= j <= i ==> r <= self@[j],
                occurs_in(self@, i as int, r),
        {
            self.mins[i]
        }

        pub fn push(&mut self, x: i64)
            requires
                old(self).well_formed(),
            ensures
                final(self).well_formed(),
                final(self)@ == old(self)@.push(x),
// END SPEC
        {
            let n = self.mins.len();
            let m = if n == 0 || x < self.mins[n - 1] { x } else { self.mins[n - 1] };
            self.items.push(x);
            self.mins.push(m);
            assert(forall|k: int| 0 <= k < n ==> self.items[k] == old(self).items[k]);
            // WHY: occurs_in for the new top needs a witness term; when m == x it is index n.
            assert(self.items[n as int] == x);
        }

        /* SKELETON · pop
          1. Pop both Vecs (R3). Vec's pop already returns the Option the spec asks for, stated
             on items@: return items' result.
          2. Carry the remaining witnesses over, as in push's step 3 (R5).
          Checkpoints. Without step 2: "postcondition not satisfied" on
          `final(self).well_formed()`, ✘ on the occurs_in conjunct. Without the pop of mins:
          the same error, ✘ on the length conjunct.
        */
// BEGIN SPEC
        pub fn pop(&mut self) -> (r: Option<i64>)
            requires
                old(self).well_formed(),
            ensures
                final(self).well_formed(),
                old(self)@.len() == 0 ==> r is None && final(self)@ == old(self)@,
                old(self)@.len() > 0 ==> r == Some(old(self)@.last()) && final(self)@ == old(self)@.drop_last(),
// END SPEC
        {
            self.mins.pop();
            let r = self.items.pop();
            assert(forall|k: int| 0 <= k < self.items.len() ==> self.items[k] == old(self).items[k]);
            r
        }
    }
}

// Given: a client outside the module. It cannot see the fields, the view's body or the body of
// well_formed; it verifies from the ensures of new, push, pop, get_min and min_at alone.
// BEGIN SPEC
use min_stack::MinStack;

fn client() {
    let mut s = MinStack::new();
    s.push(5);
    s.push(2);
    s.push(7);
    assert(s@[1] == 2);
    let a = s.get_min();
    assert(a == 2);
    let _ = s.pop();
    let _ = s.pop();
    let b = s.get_min();
    assert(b == 5);
    let c = s.min_at(0);
    assert(c == 5);
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. well_formed: three `&&&` lines, the last through occurs_in (R1, R2). get_min and min_at are
    frozen, so they show what well_formed must give: min_at(i) needs mins[i] right for every i.
    push and pop change two Vecs (R3), and then every occurs_in fact needs a witness in the new
    items: old ones carried over (R5), a new one named (R4). W1 in the guide does both on a
    Playlist.
H2. The invariant: equal lengths; forall i, j with 0 <= j <= i < len, mins[i] <= items[j]; forall
    i < len, occurs_in(items@, i, mins[i]). push: m is x or the old top of mins, whichever is
    smaller (x on an empty stack); push both; then, with n the old length, assert the old prefix
    items[0..n] unchanged and items[n] == x. pop: pop both, return items' result, assert the remaining prefix unchanged.
H3. well_formed:
      &&& self.mins.len() == self.items.len()
      &&& forall|i: int, j: int| 0 <= j <= i < self.items.len() ==> self.mins[i] <= self.items[j]
      &&& forall|i: int| 0 <= i < self.items.len() ==> occurs_in(self.items@, i, self.mins[i])
    push: take `let n = self.mins.len();` before the two pushes, then after them:
      assert(forall|k: int| 0 <= k < n ==> self.items[k] == old(self).items[k]);
      assert(self.items[n as int] == x);
*/
