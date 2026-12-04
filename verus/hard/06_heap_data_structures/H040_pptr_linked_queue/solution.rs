// H040 | Linked queue with head and tail PPtrs | 45-90 min | vstd::simple_pptr, two pointers into one chain, take/put through &mut PointsTo, tracked_borrow_mut, tracked_map_keys_in_place, Map::new over Set::range, shifted assert forall
// GOAL
//   A FIFO queue of u64 values whose nodes live on the heap behind PPtr<Node> pointers (E095,
//   M082). Each node holds val and next, the pointer to the node behind it (None for the last
//   node). The Queue keeps two exec pointers into the same chain: head to the first node (the
//   next to leave) and tail to the last (the newest), so enqueue reaches the end in one step. A
//   Box could not do this: a Box has exactly one owner, and the last node would need two (its
//   predecessor and tail). The ghost sequence ptrs lists the node pointers from head to tail, and
//   the tracked map perms sends each position i: nat to the PointsTo permission of node i.
//   wf_node(i): perms holds key i, that permission is for ptrs[i] and is initialized, and its
//   node's next is Some(ptrs[i + 1]) (None at the last position). well_formed: wf_node(i) at
//   every i < |ptrs|, perms holds no other key, head is ptrs[0] and tail the last pointer (both
//   None when empty). view() is the values from head to tail. new is given. enqueue(x) adds x at
//   the tail; dequeue removes the head node, frees it, and returns Some of its value (None,
//   changing nothing, when the queue is empty). Both keep well_formed. old(self) and final(self)
//   are self at the start and at the return. Ranges a ..= b include both ends.
//   Freeing the node in dequeue is part of the exercise, but the verifier does not check it: a
//   tracked permission may be dropped unused (it is affine, not linear), so a dequeue that only
//   reads the node and drops its permission also verifies. Free it with into_inner.
//
// GUIDE
//   Entries R1–R4 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two functions below have a SKELETON each: the order in which those entries are used.

use vstd::prelude::*;
use vstd::simple_pptr::{PPtr, PointsTo};

verus! {

// BEGIN SPEC
struct Node {
    val: u64,
    next: Option<PPtr<Node>>,
}

struct Queue {
    head: Option<PPtr<Node>>,
    tail: Option<PPtr<Node>>,
    ptrs: Ghost<Seq<PPtr<Node>>>,
    perms: Tracked<Map<nat, PointsTo<Node>>>,
}

impl Queue {
    spec fn wf_node(&self, i: nat) -> bool {
        &&& self.perms@.dom().contains(i)
        &&& self.perms@[i].pptr() == self.ptrs@[i as int]
        &&& self.perms@[i].is_init()
        &&& self.perms@[i].value().next == if i + 1 < self.ptrs@.len() {
            Some(self.ptrs@[i as int + 1])
        } else {
            None
        }
    }

    spec fn well_formed(&self) -> bool {
        &&& forall|i: nat| i < self.ptrs@.len() ==> #[trigger] self.wf_node(i)
        &&& forall|i: nat| #[trigger] self.perms@.dom().contains(i) ==> i < self.ptrs@.len()
        &&& self.head == if self.ptrs@.len() == 0 { None } else { Some(self.ptrs@[0]) }
        &&& self.tail == if self.ptrs@.len() == 0 { None } else { Some(self.ptrs@.last()) }
    }

    spec fn view(&self) -> Seq<u64> {
        Seq::new(self.ptrs@.len(), |i: int| self.perms@[i as nat].value().val)
    }

    // Given: an empty queue.
    fn new() -> (q: Queue)
        ensures
            q.well_formed(),
            q.view() == Seq::<u64>::empty(),
    {
        Queue {
            head: None,
            tail: None,
            ptrs: Ghost(Seq::empty()),
            perms: Tracked(Map::tracked_empty()),
        }
    }
// END SPEC

    /* SKELETON · enqueue
      1. Allocate the new node with PPtr::new (E095): val x, next None, since it becomes the last
         node.
      2. `match self.tail`. None: the queue is empty (well_formed's tail clause), so head becomes
         the new pointer as well.
      3. Some(t): t is the last node's pointer, at position n - 1 with n = |ptrs|. Its next must
         become the new pointer. Lend its permission out of the map with tracked_borrow_mut (R2)
         to the milestone set_next, which rewrites the node with take and put (R1). The facts
         both calls need sit in well_formed's forall: name wf_node(n - 1) first (M082 R4).  R1, R2
      4. In both arms tail becomes the new pointer.
      5. Proof block: insert the new permission at key n and push the new pointer onto ptrs
         (M082 R1, R3).
      6. Re-prove well_formed's forall for the new self (M082 R5). Each new position has one
         source: the new position n comes from step 5, the patched n - 1 from set_next's ensures
         (by itself, through the map tracked_borrow_mut left), and the rest from
         old(self).wf_node(i). The old queue has that fact only at its own positions: the guard
         is yours to write.
      The rest arrives by itself: "perms holds no other key", the head and tail clauses, and the
      view (no `=~=` needed).
      Checkpoints (measured on the solution). Without the step 3 assert: "precondition not
      satisfied" at the set_next call and at tracked_borrow_mut. Without the guard of step 6
      (naming the old fact at every new position, n included): "assertion failed" on
      `old(self).wf_node(i)`, ✘ on wf_node's `perms@.dom().contains(i)`: the old map has no
      key n. Without the inner assert of step 6: "assertion failed" on the `assert forall`
      line. Without step 5's insert: "assertion failed" on the `assert forall`
      and "postcondition not satisfied" on the view.
    */
// BEGIN SPEC
    fn enqueue(&mut self, x: u64)
        requires
            old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self).view() == old(self).view().push(x),
// END SPEC
    {
        let (p, Tracked(perm)) = PPtr::new(Node { val: x, next: None });
        match self.tail {
            None => {
                self.head = Some(p);
            },
            Some(t) => {
                let ghost k = (self.ptrs@.len() - 1) as nat;
                // WHY: tracked_borrow_mut needs perms to hold k, and set_next needs the
                // permission to be t's and initialized: facts of the forall at the term wf_node(k).
                assert(self.wf_node(k));
                set_next(t, Tracked(self.perms.borrow_mut().tracked_borrow_mut(k)), p);
            },
        }
        self.tail = Some(p);
        proof {
            self.perms.borrow_mut().tracked_insert(self.ptrs@.len(), perm);
            self.ptrs@ = self.ptrs@.push(p);
            assert forall|i: nat| i < self.ptrs@.len() implies #[trigger] self.wf_node(i) by {
                // WHY: the old queue has a fact only at its own positions; the new position n
                // comes from the insert, and the patched n - 1 from set_next's ensures.
                if i < old(self).ptrs@.len() {
                    assert(old(self).wf_node(i));
                }
            }
        }
    }

    /* SKELETON · dequeue
      1. `match self.head`. None: the queue is empty; return None.
      2. Some(h): name wf_node(0) (M082 R4), take key 0's permission out of the map
         (tracked_remove, M082 R2) and free node 0 with into_inner, which returns the node.
      3. Exec: head becomes the freed node's next. When that next is None the queue is now
         empty, and tail must become None as well; otherwise tail stays.
      4. Ghost: the remaining permissions sit at keys 1 ..= n - 1 (n = |ptrs|), and must move to
         0 ..= n - 2. The milestone lemma_shift does that (R3). Its own parameter counts the keys
         after the shift, so call it with n - 1, not n. Its requires is a forall of its own
         shape: prove it first with an `assert forall` that names the old wf_node facts (R4;
         which positions?). Then ptrs drops its first pointer.                              R3, R4
      5. Re-prove well_formed's forall for the new self (M082 R5): position i of the new queue
         was which position of the old one? (W1 shifts the other way.)                          W1
      6. Return Some of the freed node's val. The view's drop_first arrives by itself.
      Checkpoints (measured on the solution). Without the step 2 assert: "precondition not
      satisfied" at the tracked_remove and at into_inner. Without the step 4 `assert forall`
      (or without its inner assert): "precondition not satisfied" at the lemma_shift call (or
      "assertion failed" on that `assert forall`). Without the step 3 `tail = None`:
      "postcondition not satisfied" on `final(self).well_formed()`. Without the inner assert of
      step 5: "assertion failed" on the `assert forall` line.
    */
// BEGIN SPEC
    fn dequeue(&mut self) -> (r: Option<u64>)
        requires
            old(self).well_formed(),
        ensures
            final(self).well_formed(),
            old(self).view().len() == 0 ==> r is None && final(self).view() == old(self).view(),
            old(self).view().len() > 0 ==> r == Some(old(self).view()[0])
                && final(self).view() == old(self).view().drop_first(),
// END SPEC
    {
        match self.head {
            None => None,
            Some(h) => {
                assert(self.wf_node(0));
                let tracked ph = self.perms.borrow_mut().tracked_remove(0);
                let node = h.into_inner(Tracked(ph));
                self.head = node.next;
                if node.next.is_none() {
                    self.tail = None;
                }
                proof {
                    let ghost n = (self.ptrs@.len() - 1) as nat;
                    // WHY: lemma_shift's requires mentions only dom().contains(i); the old
                    // forall fires only at old(self).wf_node(i), so name it at every i.
                    assert forall|i: nat| 0 < i <= n implies #[trigger] self.perms@.dom().contains(i) by {
                        assert(old(self).wf_node(i));
                    }
                    lemma_shift(self.perms.borrow_mut(), n);
                    self.ptrs@ = self.ptrs@.drop_first();
                    assert forall|i: nat| i < self.ptrs@.len() implies #[trigger] self.wf_node(i) by {
                        // WHY: new position i was old position i + 1.
                        assert(old(self).wf_node(i + 1));
                    }
                }
                Some(node.val)
            },
        }
    }
}

// MILESTONE (optional: change or delete)
// Rewrite node t in place so that its next is Some(q), keeping its val.
fn set_next(t: PPtr<Node>, Tracked(perm): Tracked<&mut PointsTo<Node>>, q: PPtr<Node>)
    requires
        old(perm).pptr() == t,
        old(perm).is_init(),
    ensures
        final(perm).pptr() == t,
        final(perm).is_init(),
        final(perm).value().val == old(perm).value().val,
        final(perm).value().next == Some(q),
{
    let node = t.take(Tracked(perm));
    t.put(Tracked(perm), Node { val: node.val, next: Some(q) });
}

// MILESTONE (optional: change or delete)
// Move the entries at keys 1 ..= n down to keys 0 ..= n - 1; every other key is dropped.
proof fn lemma_shift(tracked m: &mut Map<nat, PointsTo<Node>>, n: nat)
    requires
        forall|i: nat| 0 < i <= n ==> #[trigger] old(m).dom().contains(i),
    ensures
        forall|i: nat| #[trigger] final(m).dom().contains(i) <==> i < n,
        forall|i: nat| i < n ==> #[trigger] final(m)[i] == old(m)[i + 1],
{
    let ghost key_map = Map::<nat, nat>::new(Set::<nat>::range(0, n), |i: nat| (i + 1) as nat);
    m.tracked_map_keys_in_place(key_map);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. enqueue is M082's push at the other end, plus one patch: the old last node's next must point
    to the new node. Lend its permission with tracked_borrow_mut (R2) to set_next, which rewrites
    the node with take and put (R1). dequeue is M082's pop at the front, plus a renumbering: the
    permissions left at keys 1 ..= n - 1 move down one key (R3, with its requires proved as in
    R4), and the forall re-proof names each old fact one position further on (W1, mirrored).
H2. enqueue: on Some(t), assert(self.wf_node(n - 1)) and call
    set_next(t, Tracked(self.perms.borrow_mut().tracked_borrow_mut(n - 1)), p); set tail; insert
    perm at n and push p; re-prove the forall, naming old(self).wf_node(i) only for i < n.
    dequeue: tracked_remove(0) and into_inner; head = node.next, and tail = None when it is None;
    prove `forall 0 < i <= n - 1: perms holds i` from old(self).wf_node(i); lemma_shift with
    n - 1; ptrs@ = ptrs@.drop_first(); re-prove the forall from old(self).wf_node(i + 1).
    set_next: take, then put a new Node. lemma_shift (its own n): a key map from new key i to
    old key i + 1 over keys 0 ..= n - 1.
H3. set_next:    let node = t.take(Tracked(perm));
                 t.put(Tracked(perm), Node { val: node.val, next: Some(q) });
    lemma_shift: let ghost key_map = Map::<nat, nat>::new(Set::<nat>::range(0, n), |i: nat| (i + 1) as nat);
                 m.tracked_map_keys_in_place(key_map);
    enqueue:     if i < old(self).ptrs@.len() { assert(old(self).wf_node(i)); }
    dequeue:     (n = |ptrs| - 1 here)
                 assert forall|i: nat| 0 < i <= n implies #[trigger] self.perms@.dom().contains(i) by {
                     assert(old(self).wf_node(i)); }
                 lemma_shift(self.perms.borrow_mut(), n);
                 … assert(old(self).wf_node(i + 1));
*/
