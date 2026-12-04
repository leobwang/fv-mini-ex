// H026 | Sparse set (Briggs-Torczon) | 45-90 min | #[verifier::type_invariant], garbage-tolerant invariant, IndexMut on unconstrained cells, swap-and-rebuild of tied fields, Set view via to_set, unique_seq_to_set, pigeonhole with lemma_len_subset, choose witnesses, lemma_push_to_set_commute, mod privacy, milestones
// GOAL
//   A sparse set (Briggs and Torczon, 1993) stores a set of numbers from the universe 0..u-1
//   (every x with 0 <= x < u) in two Vecs of length u plus a count n. dense[0..n) lists the
//   members, in any order. sparse[x] is the position of x in dense when x is a member, and
//   garbage otherwise, so the cells of sparse never need clearing. The frozen type invariant
//   is linked(dense@, sparse@, n): equal lengths, n <= the length, and for every live slot
//   i < n, dense[i] < the length and sparse[dense[i]] == i. Nothing constrains sparse[x] for a
//   non-member x, or dense[i] for i >= n. For a Seq t, t.subrange(a, b) is t[a..b) and
//   t.to_set() is the Set of its entries; the view s@ is dense@.subrange(0, n).to_set(), a
//   Set<usize>, and s.universe() is u. Set operations: S.contains(x), S.insert(x) (S with x
//   added), S.remove(x) (S without x), S.len() (the number of elements), Set::empty().
//   Implement new(u), len(), contains(x), insert(x), remove(x) and clear(), each specified on
//   the view; every mutator keeps universe(). Every operation except new is O(1) (new fills
//   both Vecs, O(u)); that is not verified. linked, the struct, the view, the invariant,
//   universe() and the client below the module are given and frozen; the client verifies from
//   the contracts alone.
//
// GUIDE
//   Entries R1–R7: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The milestones and each method below have a SKELETON: the order in which those entries are
//   used. Work bottom-up: the four milestone lemmas first, then the methods.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
mod sparse {
    use vstd::prelude::*;

    pub open spec fn linked(d: Seq<usize>, s: Seq<usize>, n: int) -> bool {
        &&& d.len() == s.len()
        &&& 0 <= n <= d.len()
        &&& forall|i: int| 0 <= i < n ==> #[trigger] d[i] < s.len() && s[d[i] as int] == i
    }

    pub struct SparseSet {
        dense: Vec<usize>,
        sparse: Vec<usize>,
        n: usize,
    }

    impl View for SparseSet {
        type V = Set<usize>;

        closed spec fn view(&self) -> Set<usize> {
            self.dense@.subrange(0, self.n as int).to_set()
        }
    }

    impl SparseSet {
        #[verifier::type_invariant]
        spec fn inv(self) -> bool {
            linked(self.dense@, self.sparse@, self.n as int)
        }

        pub closed spec fn universe(self) -> nat {
            self.dense.len() as nat
        }
    }
// END SPEC

    use vstd::set_lib::lemma_len_subset;

    /* SKELETON · milestones (the four lemmas below are about plain Seqs d, s and an int n,
       so the methods call them on the fields, or on the locals of a rebuild)
      lemma_len: d[0..n) has no duplicates (Verus proves that alone from linked, as in R1's
        probe: d[i] == d[j] gives i == s[d[i]] == j); one library call then turns the
        Seq's length into the size of its to_set.                                          R1
      lemma_room (pigeonhole): if x < d.len() is not a member, the members plus x are
        n + 1 distinct numbers below d.len(), so n + 1 <= d.len().
        1. lemma_len for the size of the member set.
        2. lemma_len_subset on (member set with x inserted, Set::<usize>::range(0, len)).
           range's two bounds have the element type (usize here), and d.len() is a nat, so
           cast it with `as usize` (exact under the requires d.len() <= usize::MAX). The
           subset fact needs no proof here.                                                R2
      lemma_member: x is a member exactly when its sparse cell points at a live slot that
        holds x. The direction "member ==> pointer" Verus proves alone from linked. For the
        other direction the member set's contains is an `exists` over d.subrange(0, n): give
        the witness s[x] as an entry of that very subrange, under an `if` on the right side. R3
      lemma_swap_remove: x sits at slot j = s[x] < n, and last = d[n - 1]. Moving last into
        slot j and pointing s[last] at j gives linked of the new Seqs with n - 1 (Verus
        proves that part alone) and the old members minus x (the set equality).
        1. Name j, last and d2 = d.update(j, last) with `let`.
        2. `assert forall|y: usize| d2.subrange(0, n - 1).contains(y) <==> (old members
           minus x).contains(y) by { … }` with one `if` per direction: choose y's slot k on
           the known side (R3), then assert y at the matching slot of the other side. The
           slot moves when it is j (new side) or n - 1 (old side).                     R3, W1
      Checkpoints (measured on the solution). Each lemma with an empty body: "postcondition
      not satisfied". In lemma_member, without the witness assert: "postcondition not
      satisfied". In lemma_room, without either lemma call: "postcondition not satisfied" on
      `n < d.len()`. In lemma_swap_remove, without any one of the four witness asserts:
      "assertion failed" on the `assert forall`; without the whole `assert forall`:
      "postcondition not satisfied" on the set equality.
    */
    // MILESTONE (optional: change or delete)
    // The set has exactly n members: the live slots hold distinct numbers.
    proof fn lemma_len(d: Seq<usize>, s: Seq<usize>, n: int)
        requires
            linked(d, s, n),
        ensures
            d.subrange(0, n).to_set().len() == n,
    {
        d.subrange(0, n).unique_seq_to_set();
    }

    // MILESTONE (optional: change or delete)
    // Pigeonhole: a non-member below the universe leaves room for one more live slot.
    proof fn lemma_room(d: Seq<usize>, s: Seq<usize>, n: int, x: usize)
        requires
            linked(d, s, n),
            d.len() <= usize::MAX,
            x < d.len(),
            !d.subrange(0, n).to_set().contains(x),
        ensures
            n < d.len(),
    {
        lemma_len(d, s, n);
        lemma_len_subset(d.subrange(0, n).to_set().insert(x), Set::<usize>::range(0, d.len() as usize));
    }

    // MILESTONE (optional: change or delete)
    // Membership is decided by the sparse cell: the O(1) test that tolerates garbage.
    proof fn lemma_member(d: Seq<usize>, s: Seq<usize>, n: int, x: usize)
        requires
            linked(d, s, n),
            x < s.len(),
        ensures
            d.subrange(0, n).to_set().contains(x) <==> (s[x as int] < n && d[s[x as int] as int] == x),
    {
        if s[x as int] < n && d[s[x as int] as int] == x {
            assert(d.subrange(0, n)[s[x as int] as int] == x);
        }
    }

    // MILESTONE (optional: change or delete)
    // Swap-remove on the raw Seqs: the last live entry fills x's slot, and n shrinks by one.
    proof fn lemma_swap_remove(d: Seq<usize>, s: Seq<usize>, n: int, x: usize)
        requires
            linked(d, s, n),
            x < s.len(),
            s[x as int] < n,
            d[s[x as int] as int] == x,
        ensures
            linked(d.update(s[x as int] as int, d[n - 1]), s.update(d[n - 1] as int, s[x as int]), n - 1),
            d.update(s[x as int] as int, d[n - 1]).subrange(0, n - 1).to_set()
                == d.subrange(0, n).to_set().remove(x),
    {
        let j = s[x as int] as int;
        let last = d[n - 1];
        let d2 = d.update(j, last);
        assert forall|y: usize|
            d2.subrange(0, n - 1).contains(y) <==> d.subrange(0, n).to_set().remove(x).contains(y) by {
            if d2.subrange(0, n - 1).contains(y) {
                let k = choose|k: int| 0 <= k < n - 1 && #[trigger] d2.subrange(0, n - 1)[k] == y;
                if k == j {
                    assert(d.subrange(0, n)[n - 1] == y);
                } else {
                    assert(d.subrange(0, n)[k] == y);
                }
            }
            if d.subrange(0, n).to_set().remove(x).contains(y) {
                let k = choose|k: int| 0 <= k < n && #[trigger] d.subrange(0, n)[k] == y;
                if k == n - 1 {
                    assert(d2.subrange(0, n - 1)[j] == y);
                } else {
                    assert(d2.subrange(0, n - 1)[k] == y);
                }
            }
        }
    }

    /* SKELETON · new
      1. One literal: two Vecs of u zeros (`vec![0usize; u]`) and n = 0. A literal adds the
         goal inv of its fields (E090), which holds with no live slot; the view of an empty
         subrange is the empty set without help.
      Checkpoints (measured on the solution). The stub's empty Vecs: "postcondition not
      satisfied" on `r.universe() == u`.
    */
// BEGIN SPEC
    impl SparseSet {
        pub fn new(u: usize) -> (r: SparseSet)
            ensures
                r@ == Set::<usize>::empty(),
                r.universe() == u,
// END SPEC
        {
            SparseSet { dense: vec![0usize; u], sparse: vec![0usize; u], n: 0 }
        }

        /* SKELETON · len
          1. Ask for inv of self (E089), then call lemma_len on the three fields
             (self.dense@, self.sparse@, self.n as int) in the same proof block.          R1
          2. Return n.
          Checkpoints. Without the lemma_len call: "postcondition not satisfied" on
          `r == self@.len()`. Without use_type_invariant: "precondition not satisfied" on the
          lemma call.
        */
// BEGIN SPEC
        pub fn len(&self) -> (r: usize)
            ensures
                r == self@.len(),
// END SPEC
        {
            proof {
                use_type_invariant(self);
                lemma_len(self.dense@, self.sparse@, self.n as int);
            }
            self.n
        }

        /* SKELETON · contains
          1. Ask for inv of self and call lemma_member at x (by inv, x < universe() is also
             below the sparse length).                                                    R3
          2. Read k = sparse[x], which may be garbage, then test `k < n && dense[k] == x`,
             the bound first, so dense[k] is read only in bounds.
          Checkpoints. Without the lemma_member call: "postcondition not satisfied" on
          `r == self@.contains(x)`. With the two tests swapped: "precondition not satisfied"
          on `self.dense[k]`. Without use_type_invariant: "precondition not satisfied" three
          times: on the lemma call, on `self.sparse[x]` and on `self.dense[k]`.
        */
// BEGIN SPEC
        pub fn contains(&self, x: usize) -> (r: bool)
            requires
                x < self.universe(),
            ensures
                r == self@.contains(x),
// END SPEC
        {
            proof {
                use_type_invariant(self);
                lemma_member(self.dense@, self.sparse@, self.n as int, x);
            }
            let k = self.sparse[x];
            k < self.n && self.dense[k] == x
        }

        /* SKELETON · insert
          In place: both cells written here are unconstrained at the moment of the write.
          1. If self.contains(x), return: the view is unchanged.
          2. Ask for inv of the `&mut self` with use_type_invariant(&*self) (E089), and call
             lemma_room: it gives n < dense.len(), so dense[n] is in bounds and n + 1 cannot
             overflow.                                                                    R2
          3. Show that no live slot holds x: `assert forall|i: int| 0 <= i < n implies
             self.dense[i] != x by { … }`; inside, name the subrange entry at i. This makes
             the cell sparse[x] unconstrained.                                           R5
          4. Write dense[n] = x, then sparse[x] = n (two IndexMut writes), then the count
             field n = n + 1, which re-checks inv with x live.                       R4, W2
          5. The new view: the new live subrange is the old one pushed with x (an `=~=`
             assert), and lemma_push_to_set_commute turns that into old@.insert(x).        R6
          Checkpoints. Without step 2's lemma_room call: "precondition not satisfied" on
          `self.dense[n] = x` (the index) and "possible arithmetic underflow/overflow" on
          `self.n = n + 1`. Without step 3: "value may fail to meet its declared type
          invariant after mutation (type invariant is checked at end of call to
          `vstd::std_specs::vec::vec_index_mut`)" on `self.sparse[x] = n`. Without the write
          to dense[n]: "value may fail to meet its declared type invariant after assignment"
          on `self.n = n + 1` (and "assertion failed" on the push assert). With the count
          assigned before sparse[x]: the same assignment error, plus the vec_index_mut error
          on `self.sparse[x] = n`. Without the push assert or without the lemma call:
          "postcondition not satisfied" on `final(self)@ == old(self)@.insert(x)`. With
          use_type_invariant(self) instead of the `&*self` form: "this type is not a
          datatype", and Verus stops before verifying.
        */
// BEGIN SPEC
        pub fn insert(&mut self, x: usize)
            requires
                x < old(self).universe(),
            ensures
                final(self)@ == old(self)@.insert(x),
                final(self).universe() == old(self).universe(),
// END SPEC
        {
            if self.contains(x) {
                return;
            }
            proof {
                use_type_invariant(&*self);
                lemma_room(self.dense@, self.sparse@, self.n as int, x);
            }
            let n = self.n;
            // WHY: sparse[x] may be written in place only if inv does not constrain it, that
            // is, if no live slot holds x.
            assert forall|i: int| 0 <= i < n implies self.dense[i] != x by {
                assert(self.dense@.subrange(0, n as int)[i] == self.dense[i]);
            }
            self.dense[n] = x;
            self.sparse[x] = n;
            self.n = n + 1;
            assert(self.dense@.subrange(0, n + 1) =~= old(self).dense@.subrange(0, n as int).push(x));
            proof {
                old(self).dense@.subrange(0, n as int).lemma_push_to_set_commute(x);
            }
        }

        /* SKELETON · remove
          The last live entry moves into x's slot j. The direct write `self.dense[j] = last;`
          hits a constrained cell (slot j is live) and is refused, whatever you assert first.
          Two routes work. In place: lower the count to j before the writes (R4), so slot j is
          not live and no live slot holds last; see the checkpoints. Or take the whole struct
          apart and rebuild it (R7, M052's swap-and-rebuild, here for two tied fields: taking
          out one field alone breaks the length conjunct). The steps below follow the rebuild.
          1. If !self.contains(x), return: the view is unchanged.
          2. Ask for inv of the `&mut self` (E089), before the swap.
          3. Swap self with a valid placeholder (empty Vecs, n = 0), then destructure the
             old value into locals dense, sparse, n.                                       R7
          4. j = sparse[x] and last = dense[n - 1]; call lemma_swap_remove on the locals'
             views. Then dense.set(j, last) and sparse.set(last, j) on the locals. No
             lemma_member call is needed: its requires s[x] < n && d[s[x]] == x follow from
             step 1's member fact plus inv (the "member ==> pointer" direction is automatic,
             cheatsheet Part 3), provided step 2 came before the swap. Adding the call also
             verifies.
          5. Rebuild with one literal, n - 1 live slots, checked against inv once.          R7
          Checkpoints. With in-place writes and the count lowered only at the end, `self.n =
          n - 1; self.sparse[last] = j; self.dense[j] = last;`: "value may fail to meet its
          declared type invariant after mutation (type invariant is checked at end of call to
          `vstd::std_specs::vec::vec_index_mut`)" on the dense write, the only constrained cell
          (in the order dense, sparse, n, the sparse write fails too). With the count lowered
          to j first, after step 2, `let n = self.n; let j = self.sparse[x]; let last =
          self.dense[n - 1];` and lemma_swap_remove on self's views: `self.n = j; self.dense[j]
          = last; self.sparse[last] = j; self.n = n - 1;` verifies (the in-place route; the
          last assignment re-checks inv once). With the Vecs taken out one field at a time
          (`std::mem::swap(&mut self.dense, &mut dense)`): the same message, "checked at end of
          call to `core::mem::swap`", ✘ on the length conjunct. Without step 2: "precondition
          not satisfied" on `sparse[x]` and on `dense[n - 1]`. Without the lemma call:
          "postcondition not satisfied" on `final(self)@ == old(self)@.remove(x)` (the
          rebuilt literal itself passes: linked of the new Seqs is automatic).
        */
// BEGIN SPEC
        pub fn remove(&mut self, x: usize)
            requires
                x < old(self).universe(),
            ensures
                final(self)@ == old(self)@.remove(x),
                final(self).universe() == old(self).universe(),
// END SPEC
        {
            if !self.contains(x) {
                return;
            }
            proof { use_type_invariant(&*self); }
            let mut tmp = SparseSet { dense: Vec::new(), sparse: Vec::new(), n: 0 };
            std::mem::swap(self, &mut tmp);
            let SparseSet { mut dense, mut sparse, n } = tmp;
            let j = sparse[x];
            let last = dense[n - 1];
            proof { lemma_swap_remove(dense@, sparse@, n as int, x); }
            dense.set(j, last);
            sparse.set(last, j);
            *self = SparseSet { dense, sparse, n: n - 1 };
        }

        /* SKELETON · clear
          1. Ask for inv of the `&mut self` (E089): the assignment below re-checks inv,
             including the length conjunct about the two fields it leaves alone.
          2. n = 0: every cell becomes garbage at once; nothing is cleared.
          Checkpoints. Without step 1: "value may fail to meet its declared type invariant
          after assignment" on `self.n = 0`, ✘ on the length conjunct `d.len() == s.len()`.
        */
// BEGIN SPEC
        pub fn clear(&mut self)
            ensures
                final(self)@ == Set::<usize>::empty(),
                final(self).universe() == old(self).universe(),
// END SPEC
        {
            proof { use_type_invariant(&*self); }
            self.n = 0;
        }
    }
}

// Given: a client outside the module. It cannot see the fields, the view's body or inv; it
// verifies from the ensures of the six methods alone.
// BEGIN SPEC
use sparse::SparseSet;

fn client() {
    let mut s = SparseSet::new(10);
    s.insert(3);
    s.insert(7);
    s.insert(3);
    s.remove(3);
    s.remove(5);
    let a = s.contains(7);
    let b = s.contains(3);
    let k = s.len();
    assert(a && !b && k == 1);
    s.clear();
    let e = s.len();
    assert(e == 0);
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Bottom-up. lemma_len is one library call (R1) and lemma_room is pigeonhole (R2).
    lemma_member and lemma_swap_remove prove set membership through `exists`: give a witness
    slot, or choose one (R3, W1). Then insert writes two unconstrained cells in place (R4, R5,
    W2). remove either lowers the count to x's slot before writing it (R4) or takes the whole
    struct apart and rebuilds it (R7).
H2. lemma_member: under `if s[x] < n && d[s[x]] == x`, assert that d.subrange(0, n) holds x at
    s[x]. lemma_room: lemma_len, then lemma_len_subset on the member set with x inserted and
    Set::<usize>::range(0, len). lemma_swap_remove: an assert forall over y with one `if` per
    direction, choosing y's slot. insert: contains, use_type_invariant(&*self), lemma_room,
    the assert forall that no live slot holds x, dense[n] = x, sparse[x] = n, n = n + 1, then
    the push `=~=` and lemma_push_to_set_commute (R6). remove: swap with a placeholder,
    destructure, lemma_swap_remove on the locals, two Vec::set calls, rebuild with n - 1.
H3. lemma_room: lemma_len(d, s, n);
        lemma_len_subset(d.subrange(0, n).to_set().insert(x), Set::<usize>::range(0, d.len() as usize));
    lemma_swap_remove, the old-to-new direction: let k = choose|k: int| 0 <= k < n &&
        #[trigger] d.subrange(0, n)[k] == y; then assert(d2.subrange(0, n - 1)[j] == y) when
        k == n - 1, else assert(d2.subrange(0, n - 1)[k] == y).
    insert: assert forall|i: int| 0 <= i < n implies self.dense[i] != x by {
        assert(self.dense@.subrange(0, n as int)[i] == self.dense[i]); }
      then self.dense[n] = x; self.sparse[x] = n; self.n = n + 1;
    remove: std::mem::swap(self, &mut tmp); let SparseSet { mut dense, mut sparse, n } = tmp;
      ... *self = SparseSet { dense, sparse, n: n - 1 };
*/
