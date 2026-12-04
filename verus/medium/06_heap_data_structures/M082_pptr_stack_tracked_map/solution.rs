// M082 | PPtr stack with a tracked permission map | 15-20 min | vstd::simple_pptr, Tracked<Map<nat, PointsTo>> field, tracked_insert, tracked_remove, Ghost field update, assert forall with a #[trigger] helper, into_inner
// GOAL
//   A stack of u64 values whose nodes live on the heap behind PPtr<Node> pointers (E095). Each
//   node holds val and next, the pointer to the node below it (None for the bottom node). The
//   Stack keeps an exec pointer top to the top node, a ghost sequence ptrs of all node pointers
//   (ptrs[0] the bottom, the last one the top), and a tracked map perms from each position
//   i: nat to the PointsTo permission of node i. wf_node(i): perms holds key i, that permission
//   is for ptrs[i] and is initialized, and its node's next is Some(ptrs[i - 1]) (None at
//   i == 0). well_formed: wf_node(i) for every i < |ptrs|, perms holds no other key, and top is
//   the last pointer (None when empty). view() is the values from bottom to top. push(x) puts x
//   on top; pop removes the top node, frees it and returns its value (None, changing nothing,
//   when the stack is empty). Both keep well_formed. old(self) and final(self) are self at the
//   start and at the return.
//   Freeing the node in pop is part of the exercise, but the verifier does not check it: a
//   tracked permission may be dropped unused (it is affine, not linear), so a pop that only
//   reads the node and drops its permission also verifies. Free it with into_inner.
//
// GUIDE
//   Entries R1–R5 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two functions below have a SKELETON each: the order in which those entries are used.

use vstd::prelude::*;
use vstd::simple_pptr::{PPtr, PointsTo};

verus! {

/* SKELETON · push
  1. Allocate the new node with PPtr::new (E095): its val is x and its next is the current
     top, which is exactly what wf_node asks of the node above the old top.
  2. In a `proof { }` block, put the new permission into the map at key |ptrs| (the next free
     position)                                                                                R1
     and append the new pointer to the ghost ptrs.                                            R3
  3. Exec code: top becomes the new pointer.
  4. Re-prove the forall in well_formed for the new self: an `assert forall` over every
     position of the new ptrs, implying `#[trigger] self.wf_node(i)`. Inside it, name the old
     stack's fact old(self).wf_node(i) only where it holds: the new position is proved by
     step 2 alone, and the old stack has no such position. The guard is yours to write (R5
     and W1 need none: every position there is an old one).                            R5, W1
  The rest arrives by itself: "perms holds no other key", the top clause, and the view
  (no `=~=` is needed: the ensures' `==` on sequences is compared element by element).
  Checkpoints (measured on the solution). Without the inner assert of step 4: "assertion
  failed" on `self.wf_node(i)` in the `assert forall`. Without the whole step 4:
  "postcondition not satisfied" on `final(self).well_formed()`. Without the R1 line of step 2:
  "assertion failed" on the `assert forall`, and "postcondition not satisfied" on the view.
*/
// BEGIN SPEC
struct Node {
    val: u64,
    next: Option<PPtr<Node>>,
}

struct Stack {
    top: Option<PPtr<Node>>,
    ptrs: Ghost<Seq<PPtr<Node>>>,
    perms: Tracked<Map<nat, PointsTo<Node>>>,
}

impl Stack {
    spec fn wf_node(&self, i: nat) -> bool {
        &&& self.perms@.dom().contains(i)
        &&& self.perms@[i].pptr() == self.ptrs@[i as int]
        &&& self.perms@[i].is_init()
        &&& self.perms@[i].value().next == if i == 0 { None } else { Some(self.ptrs@[i - 1]) }
    }

    spec fn well_formed(&self) -> bool {
        &&& forall|i: nat| i < self.ptrs@.len() ==> #[trigger] self.wf_node(i)
        &&& forall|i: nat| #[trigger] self.perms@.dom().contains(i) ==> i < self.ptrs@.len()
        &&& self.top == if self.ptrs@.len() == 0 { None } else { Some(self.ptrs@.last()) }
    }

    spec fn view(&self) -> Seq<u64> {
        Seq::new(self.ptrs@.len(), |i: int| self.perms@[i as nat].value().val)
    }

    fn push(&mut self, x: u64)
        requires
            old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self).view() == old(self).view().push(x),
// END SPEC
    {
        let (p, Tracked(perm)) = PPtr::new(Node { val: x, next: self.top });
        proof {
            self.perms.borrow_mut().tracked_insert(self.ptrs@.len(), perm);
            self.ptrs@ = self.ptrs@.push(p);
        }
        self.top = Some(p);
        proof {
            // WHY: well_formed's forall is about the whole self. For the new self it is a new
            // goal, and the old forall fires only at old(self).wf_node(i), so name that term.
            assert forall|i: nat| i < self.ptrs@.len() implies #[trigger] self.wf_node(i) by {
                if i < old(self).ptrs@.len() {
                    assert(old(self).wf_node(i));
                }
            }
        }
    }

    /* SKELETON · pop
      1. `match self.top`. None: the stack is empty (well_formed's top clause), so return None;
         nothing else is needed.
      2. Some(p): name the top position, `let ghost n = (self.ptrs@.len() - 1) as nat;`. The
         facts about node n sit in the forall of well_formed, which fires only at a term
         wf_node(n): bring it into the context with an assert.                               R4
      3. Take node n's permission out of the map (the map must not keep it: "perms holds no
         other key"), then free the node and get its fields in one call,
         `p.into_inner(Tracked(…))` (E095's Traps). The verifier would also accept reading the
         node with borrow and dropping the permission (GOAL); free it anyway.                 R2
      4. Exec: top becomes the freed node's next. Ghost: ptrs loses its last pointer.         R3
      5. Re-prove the forall in well_formed for the new self, as in push. Which positions get
         the old fact now, and is a guard needed?                                             R5
      6. Return Some of the freed node's val. The view's `drop_last` arrives by itself.
      Checkpoints (measured on the solution). Without the step 2 assert: "precondition not
      satisfied" at the tracked_remove call (and at into_inner). Without the inner assert of
      step 5: "assertion failed" on `self.wf_node(i)` in the `assert forall`.
    */
    // BEGIN SPEC
    fn pop(&mut self) -> (r: Option<u64>)
        requires
            old(self).well_formed(),
        ensures
            final(self).well_formed(),
            old(self).view().len() == 0 ==> r is None && final(self).view() == old(self).view(),
            old(self).view().len() > 0 ==> r == Some(old(self).view().last())
                && final(self).view() == old(self).view().drop_last(),
    // END SPEC
    {
        match self.top {
            None => None,
            Some(p) => {
                let ghost n = (self.ptrs@.len() - 1) as nat;
                // WHY: tracked_remove needs perms to hold key n, a fact that sits in the forall
                // of well_formed and fires only at the term wf_node(n).
                assert(self.wf_node(n));
                let tracked perm = self.perms.borrow_mut().tracked_remove(n);
                let node = p.into_inner(Tracked(perm));
                self.top = node.next;
                proof {
                    self.ptrs@ = self.ptrs@.drop_last();
                    assert forall|i: nat| i < self.ptrs@.len() implies #[trigger] self.wf_node(i) by {
                        assert(old(self).wf_node(i));
                    }
                }
                Some(node.val)
            },
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every change to the stack is two changes: one to the exec field top and the heap, one to
    the ghost ptrs and the tracked perms (R1, R2, R3). Then well_formed's forall has to be
    re-proved for the new self from the old one, position by position (R5); pop first needs one
    of its instances by name (R4).
H2. push: PPtr::new(Node { val: x, next: self.top }); in a proof block tracked_insert at
    self.ptrs@.len() and push onto ptrs@; set top; an assert forall that uses old(self).wf_node(i)
    only below the old length. pop: on Some(p), assert wf_node of the last position, tracked_remove
    it with `let tracked`, into_inner, top = node.next, ptrs@ = ptrs@.drop_last(), the same
    assert forall (now every new position is an old one), return Some(node.val).
H3. push:  proof { self.perms.borrow_mut().tracked_insert(self.ptrs@.len(), perm);
                   self.ptrs@ = self.ptrs@.push(p); }
           assert forall|i: nat| i < self.ptrs@.len() implies #[trigger] self.wf_node(i) by {
               if i < old(self).ptrs@.len() { assert(old(self).wf_node(i)); } }
    pop:   assert(self.wf_node(n));
           let tracked perm = self.perms.borrow_mut().tracked_remove(n);
           let node = p.into_inner(Tracked(perm));
*/
