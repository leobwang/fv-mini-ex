// H039 | Arena doubly linked list with O(1) unlink | 1-2 h | arena list, doubly linked, usize links, NIL sentinel, Ghost<Seq> order, Vec IndexMut field writes, Seq::remove, distinctness, trigger on a named predicate, assert forall
// GOAL
//   A doubly linked list of u64 kept in an arena: nodes is a Vec<Node>, and a node's prev and
//   next are the arena indices of its neighbours, or NIL (usize::MAX) at the ends. head and tail
//   are the first and last node's indices, both NIL for the empty list. order is a ghost field
//   (visible to specs and proof code only): order@[p] is the arena index of the node at list
//   position p. distinct(o) says no index appears twice in o. link_ok(nodes, o, p) says o[p] is an
//   arena index, its node's next is o[p + 1] (NIL at the last position) and its prev is o[p - 1]
//   (NIL at position 0). well_formed (given) is: fewer than usize::MAX nodes, order distinct,
//   link_ok at every position, and head and tail as above. view() is the values in list order. A
//   handle is the arena index of a node on the list. Implement push_front (allocate the node with
//   nodes.push and return its handle), remove (unlink the node with handle h, at the ghost
//   position p, by rewriting at most two links: no walk) and pop_back (None exactly when the list
//   is empty; otherwise unlink the tail node, the last position, and return Some of its value).
//   A removed node stays in the arena, detached (there is no free list). O(1) is the intent, not
//   a theorem.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each method below has a SKELETON: the order in which those entries are used. The three
//   MILESTONE lemmas at the end carry the "every position is still linked" proofs.

use vstd::prelude::*;

verus! {

/* SKELETON · push_front
  1. Snapshots before any write: `let ghost o = self.order@;` and `let ghost a = self.nodes@;`.
     The new node's index is i = self.nodes.len().
  2. The empty test. head == NIL must mean "the list is empty", but well_formed says so only
     through link_ok at position 0 (o[0] is below nodes.len() < NIL), and the verifier uses
     that fact only once a line mentions link_ok(a, o, 0). Mention it, when o is non-empty,
     before you test head.                                                                     R1, R2
  3. The writes: push the new node (prev NIL, next the old head). If the old head is a node, its
     prev becomes i; otherwise the list was empty and tail becomes i. Then head becomes i and
     order becomes i in front of o.                                                            R3
  4. The links: call the milestone lemma_link_front on a, o, i and the new self.nodes@. Its
     `requires` (which fields changed, and to what) the verifier reads off the writes by itself.
  5. The view, position by position (an assert forall over q): position 0 holds x, and position
     q > 0 is node o[q - 1], whose value neither the push nor the prev write changed. That needs
     o[q - 1] < i, from link_ok(a, o, q - 1).                                                  R1
  lemma_link_front: one assert forall per ensures. Links: new position q > 0 is old position
  q - 1; fire the old fact there (the W2 pattern). distinct: an entry at q > 0 is o[q - 1] < i,
  so it is not i (W1), and two old entries differ by distinct(o) by itself (R5).          R1, R5, W1, W2
  Checkpoints (measured on the solution). Without step 2: "precondition not satisfied" at
  `self.nodes[old_head].prev = i`, and "postcondition not satisfied" on
  `final(self).well_formed()`. Without step 4: "postcondition not satisfied" on
  `final(self).well_formed()`. Without the assert inside step 5's forall: "assertion failed" on
  the assert forall; without the whole step: "postcondition not satisfied" on the view clause.
  In lemma_link_front, without the firing inside either forall: "assertion failed" on that
  assert forall.
*/
// BEGIN SPEC
const NIL: usize = usize::MAX;

struct Node {
    val: u64,
    prev: usize,
    next: usize,
}

struct Dll {
    nodes: Vec<Node>,
    head: usize,
    tail: usize,
    order: Ghost<Seq<usize>>,
}

spec fn distinct(o: Seq<usize>) -> bool {
    forall|p: int, q: int|
        0 <= p < o.len() && 0 <= q < o.len() && p != q ==> #[trigger] o[p] != #[trigger] o[q]
}

spec fn link_ok(nodes: Seq<Node>, o: Seq<usize>, p: int) -> bool {
    &&& o[p] < nodes.len()
    &&& nodes[o[p] as int].next == if p + 1 < o.len() { o[p + 1] } else { NIL }
    &&& nodes[o[p] as int].prev == if p > 0 { o[p - 1] } else { NIL }
}

impl Dll {
    spec fn well_formed(&self) -> bool {
        &&& self.nodes.len() < usize::MAX
        &&& distinct(self.order@)
        &&& forall|p: int| 0 <= p < self.order@.len() ==> #[trigger] link_ok(self.nodes@, self.order@, p)
        &&& self.head == if self.order@.len() == 0 { NIL } else { self.order@[0] }
        &&& self.tail == if self.order@.len() == 0 { NIL } else { self.order@.last() }
    }

    spec fn view(&self) -> Seq<u64> {
        Seq::new(self.order@.len(), |p: int| self.nodes@[self.order@[p] as int].val)
    }

    fn push_front(&mut self, x: u64) -> (h: usize)
        requires
            old(self).well_formed(),
            old(self).nodes.len() < usize::MAX - 1,
        ensures
            final(self).well_formed(),
            final(self).order@ == seq![h] + old(self).order@,
            final(self).view() == seq![x] + old(self).view(),
// END SPEC
    {
        let ghost o = self.order@;
        let ghost a = self.nodes@;
        let i = self.nodes.len();
        let old_head = self.head;
        // WHY: head == NIL means "empty" only once link_ok(a, o, 0) puts o[0] below nodes.len().
        proof { if o.len() > 0 { assert(link_ok(a, o, 0)); } }
        self.nodes.push(Node { val: x, prev: NIL, next: old_head });
        if old_head != NIL {
            self.nodes[old_head].prev = i;
        } else {
            self.tail = i;
        }
        self.head = i;
        self.order = Ghost(seq![i] + o);
        proof {
            lemma_link_front(a, o, i, self.nodes@);
            assert forall|q: int| 0 <= q < o.len() + 1 implies
                #[trigger] self.view()[q] == (seq![x] + old(self).view())[q] by {
                if q > 0 {
                    // WHY: node o[q - 1] is below i, so the push did not replace it.
                    assert(link_ok(a, o, q - 1));
                }
            }
        }
        i
    }

    /* SKELETON · remove
      1. Snapshots o and a, as in push_front.
      2. Before any read, fire link_ok at the positions involved: p (h is an arena index, and its
         prev and next are its neighbours), p - 1 when p > 0 and p + 1 when p + 1 < |o| (the
         neighbours are arena indices, so their fields can be written).                         R1
      3. Read pr = node h's prev and nx = node h's next. pr is NIL exactly when p == 0, and nx
         exactly when p is the last position: every listed index is below nodes.len() < NIL.    R2
      4. Bypass h: if pr is a node, its next becomes nx, else head becomes nx; if nx is a node,
         its prev becomes pr, else tail becomes pr. Then order becomes o.remove(p).             R3
      5. Call the milestone lemma_unlink(a, o, p, self.nodes@). Its `requires` (only those two
         fields changed) hold by themselves after the writes: distinct(o) keeps the two written
         nodes apart from every other one (R5). The view clause needs no step: no value
         changed, and an `==` between sequences in `ensures` is compared element by element.
      lemma_unlink: first fire the removed position's own fact (p): its neighbours inherit its
      links. Then an assert forall over the new positions q, as in W2. Inside it, name the old
      position of q (q itself before p, one more from p on) and fire link_ok there.      R1, R4, W2
      Checkpoints (measured on the solution). Without step 2's fact at p: "precondition not
      satisfied" at both reads of self.nodes[h]. Without the fact at p - 1 (or at p + 1):
      "precondition not satisfied" at the write to that node, and "postcondition not
      satisfied" on `final(self).well_formed()`. Without step 5: "postcondition not satisfied"
      on `final(self).well_formed()`. In lemma_unlink, without either assert: "assertion
      failed" on the assert forall.
    */
// BEGIN SPEC
    fn remove(&mut self, h: usize, Ghost(p): Ghost<int>)
        requires
            old(self).well_formed(),
            0 <= p < old(self).order@.len(),
            old(self).order@[p] == h,
        ensures
            final(self).well_formed(),
            final(self).order@ == old(self).order@.remove(p),
            final(self).view() == old(self).view().remove(p),
// END SPEC
    {
        let ghost o = self.order@;
        let ghost a = self.nodes@;
        proof {
            assert(link_ok(a, o, p));
            if p > 0 { assert(link_ok(a, o, p - 1)); }
            if p + 1 < o.len() { assert(link_ok(a, o, p + 1)); }
        }
        let pr = self.nodes[h].prev;
        let nx = self.nodes[h].next;
        if pr != NIL {
            self.nodes[pr].next = nx;
        } else {
            self.head = nx;
        }
        if nx != NIL {
            self.nodes[nx].prev = pr;
        } else {
            self.tail = pr;
        }
        self.order = Ghost(o.remove(p));
        proof { lemma_unlink(a, o, p, self.nodes@); }
    }

    /* SKELETON · pop_back
      1. Call the milestone lemma_tail(self) first: tail is NIL exactly when the list is empty,
         and otherwise tail is an arena index whose value is the view's last.                 R1, R2
      2. If tail is NIL, return None.
      3. Read the tail node's value, then remove it: its ghost position is the last one,
         self.order@.len() - 1, a spec value passed inside Ghost(..). Return Some(value). The
         view and order clauses need no step: remove at the last position is drop_last, and an
         `==` between sequences in `ensures` is compared element by element.
      lemma_tail: fire link_ok at the last position when the order is non-empty.                R1
      Checkpoints (measured on the solution). Without step 1: "postcondition not satisfied" on
      the `r is None ==> …` clause at `return None;`, and "precondition not satisfied" at the
      read of self.nodes[t]. In lemma_tail, without the assert: "postcondition not satisfied"
      on both `ensures` clauses.
    */
// BEGIN SPEC
    fn pop_back(&mut self) -> (r: Option<u64>)
        requires
            old(self).well_formed(),
        ensures
            final(self).well_formed(),
            r is None ==> old(self).view().len() == 0 && final(self).view() == old(self).view(),
            r is Some ==> old(self).view().len() > 0 && r->0 == old(self).view().last()
                && final(self).view() == old(self).view().drop_last(),
            r is None ==> final(self).order@ == old(self).order@,
            r is Some ==> final(self).order@ == old(self).order@.drop_last(),
// END SPEC
    {
        proof { lemma_tail(self); }
        if self.tail == NIL {
            return None;
        }
        let t = self.tail;
        let v = self.nodes[t].val;
        self.remove(t, Ghost(self.order@.len() - 1));
        Some(v)
    }
}

// MILESTONE (optional: change or delete)
// push_front's links. The new node i leads (prev NIL, next the old first node), the old first
// node's prev is i, and no other link changed.
proof fn lemma_link_front(a: Seq<Node>, o: Seq<usize>, i: usize, b: Seq<Node>)
    requires
        distinct(o),
        forall|q: int| 0 <= q < o.len() ==> #[trigger] link_ok(a, o, q),
        i == a.len(),
        b.len() == a.len() + 1,
        b[i as int].prev == NIL,
        b[i as int].next == if o.len() == 0 { NIL } else { o[0] },
        forall|k: int| 0 <= k < a.len() ==> #[trigger] b[k].next == a[k].next,
        forall|k: int|
            0 <= k < a.len() ==> #[trigger] b[k].prev == if o.len() > 0 && k == o[0] { i } else { a[k].prev },
    ensures
        distinct(seq![i] + o),
        forall|q: int| 0 <= q < o.len() + 1 ==> #[trigger] link_ok(b, seq![i] + o, q),
{
    let o2 = seq![i] + o;
    assert forall|q: int| 0 <= q < o2.len() implies #[trigger] link_ok(b, o2, q) by {
        if q > 0 {
            assert(link_ok(a, o, q - 1));
        }
    }
    assert forall|p: int, q: int| 0 <= p < o2.len() && 0 <= q < o2.len() && p != q implies
        #[trigger] o2[p] != #[trigger] o2[q] by {
        // WHY: an old entry is below i, so it is never the new one.
        if p > 0 { assert(link_ok(a, o, p - 1)); }
        if q > 0 { assert(link_ok(a, o, q - 1)); }
    }
}

// MILESTONE (optional: change or delete)
// remove's links. Position p leaves the order; its predecessor's next and its successor's prev
// take over the removed node's next and prev; no other link changed.
proof fn lemma_unlink(a: Seq<Node>, o: Seq<usize>, p: int, b: Seq<Node>)
    requires
        distinct(o),
        forall|q: int| 0 <= q < o.len() ==> #[trigger] link_ok(a, o, q),
        0 <= p < o.len(),
        b.len() == a.len(),
        forall|k: int|
            0 <= k < a.len() ==> #[trigger] b[k].next == if p > 0 && k == o[p - 1] { a[o[p] as int].next } else { a[k].next },
        forall|k: int|
            0 <= k < a.len() ==> #[trigger] b[k].prev == if p + 1 < o.len() && k == o[p + 1] { a[o[p] as int].prev } else { a[k].prev },
    ensures
        forall|q: int| 0 <= q < o.len() - 1 ==> #[trigger] link_ok(b, o.remove(p), q),
{
    // WHY: the neighbours inherit node o[p]'s links, which only link_ok(a, o, p) states.
    assert(link_ok(a, o, p));
    assert forall|q: int| 0 <= q < o.len() - 1 implies #[trigger] link_ok(b, o.remove(p), q) by {
        let oq = if q < p { q } else { q + 1 };
        assert(link_ok(a, o, oq));
    }
}

// MILESTONE (optional: change or delete)
// The tail field answers pop_back's two questions: is the list empty, and what is its last value.
proof fn lemma_tail(d: &Dll)
    requires
        d.well_formed(),
    ensures
        d.tail == NIL <==> d.order@.len() == 0,
        d.order@.len() > 0 ==> d.tail < d.nodes.len() && d.nodes@[d.tail as int].val == d.view().last(),
{
    if d.order@.len() > 0 {
        assert(link_ok(d.nodes@, d.order@, d.order@.len() - 1));
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Almost every proof step is the same move: mention link_ok(nodes, order, p) at the position
    you need (R1). well_formed's forall gives nothing about position p until a line mentions that
    term. NIL is never an arena index (R2). remove rewrites two links (R3) and the order loses
    position p (R4); distinct keeps the writes apart (R5). The milestones carry the "every
    position is still linked" proofs (W2's pattern).
H2. remove: fire link_ok at p, p - 1 and p + 1 before reading; bypass h; order = o.remove(p);
    call lemma_unlink. lemma_unlink: fire link_ok(a, o, p), then an assert forall over the new
    positions q that fires the old fact at q's old position. push_front: fire link_ok(a, o, 0)
    before testing head; push; patch the old head's prev or set tail; call lemma_link_front;
    then the view by an assert forall that fires link_ok(a, o, q - 1). lemma_link_front: the
    same firing in both of its foralls (W1 for distinct). pop_back: lemma_tail, then remove at
    the last position.
H3. lemma_unlink:
        assert(link_ok(a, o, p));
        assert forall|q: int| 0 <= q < o.len() - 1 implies #[trigger] link_ok(b, o.remove(p), q) by {
            let oq = if q < p { q } else { q + 1 };
            assert(link_ok(a, o, oq));
        }
    lemma_link_front, inside each forall: if q > 0 { assert(link_ok(a, o, q - 1)); } (and the
    same for p in the distinct forall).
    push_front's view: assert forall|q: int| 0 <= q < o.len() + 1 implies
        #[trigger] self.view()[q] == (seq![x] + old(self).view())[q] by { (the same if q > 0) }
    pop_back: self.remove(t, Ghost(self.order@.len() - 1));
*/
