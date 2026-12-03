// H035 | Linked stack | 45-90 min | Option<Box<Node>>, recursive view, take, struct invariant, list reversal
// GOAL
//   A singly linked stack of u64 with a cached length. Implement len, push, pop, to_vec and an
//   in-place reverse (relink the nodes; no Vec). The view is the Seq of values from the head.
//
// GUIDE
//   Entries R1–R8: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The five methods below have a SKELETON each: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · len
  1. well_formed() in `requires` says the cached field self.len equals self@.len() (R1), so
     return the field: no walk over the list.
  Checkpoint. With the stub's `0`: "postcondition not satisfied" on `r == self@.len()`.
*/
// BEGIN SPEC
struct Node {
    val: u64,
    next: Option<Box<Node>>,
}

struct Stack {
    head: Option<Box<Node>>,
    len: usize,
}

spec fn list_view(l: Option<Box<Node>>) -> Seq<u64>
    decreases l,
{
    match l {
        None => Seq::empty(),
        Some(n) => seq![n.val] + list_view(n.next),
    }
}

impl View for Stack {
    type V = Seq<u64>;

    closed spec fn view(&self) -> Seq<u64> {
        list_view(self.head)
    }
}

impl Stack {
    spec fn well_formed(&self) -> bool {
        self.len == self@.len()
    }

    fn len(&self) -> (r: usize)
        requires
            self.well_formed(),
        ensures
            r == self@.len(),
// END SPEC
    {
        self.len
    }

    /* SKELETON · push
      1. Detach the old list with take() (R2): afterwards self.head is None, and the local you
         took it into holds the old head.
      2. Put back a new node in front of it, `Some(Box::new(Node { .. }))`, into self.head. Its view
         unfolds one level by itself to seq![x] + the old view (R3): no proof code needed.
      3. Keep the cache in step: add 1 to self.len (R1). The `+ 1` cannot overflow: well_formed
         and `old(self)@.len() < usize::MAX` bound the field (R4).
      Checkpoints. Without step 2: "postcondition not satisfied" on `final(self).well_formed()`
      and on `final(self)@ == seq![x] + old(self)@`. Without step 3: "postcondition not satisfied"
      on `final(self).well_formed()`.
    */
// BEGIN SPEC
    fn push(&mut self, x: u64)
        requires
            old(self).well_formed(),
            old(self)@.len() < usize::MAX,
        ensures
            final(self).well_formed(),
            final(self)@ == seq![x] + old(self)@,
// END SPEC
    {
        let h = self.head.take();
        self.head = Some(Box::new(Node { val: x, next: h }));
        self.len = self.len + 1;
    }

    /* SKELETON · pop
      1. `match self.head.take()` (R2). None: the list was empty; nothing to put back, answer None.
      2. Some(node): move the node out of its Box, `let n = *node;` (R5), and put its rest back
         into self.head. The old view unfolds one level to seq![n.val] + the rest's view (R3), so
         the new view is old(self)@.drop_first() and the answer is Some(n.val).
      3. Lower self.len by 1 (R1). A node existed, so well_formed gives self.len >= 1 and the
         `- 1` cannot underflow (R4). W1 does all three on a Chain.
      Checkpoints. Without putting the rest back: "postcondition not satisfied" on
      `final(self).well_formed()` and on the `old(self)@.len() > 0 ==> …` clause. Without step 3:
      "postcondition not satisfied" on `final(self).well_formed()`.
    */
// BEGIN SPEC
    fn pop(&mut self) -> (r: Option<u64>)
        requires
            old(self).well_formed(),
        ensures
            final(self).well_formed(),
            old(self)@.len() == 0 ==> r is None && final(self)@ == old(self)@,
            old(self)@.len() > 0 ==> r == Some(old(self)@[0]) && final(self)@ == old(self)@.drop_first(),
// END SPEC
    {
        match self.head.take() {
            None => None,
            Some(node) => {
                let n = *node;
                self.head = n.next;
                self.len = self.len - 1;
                Some(n.val)
            },
        }
    }

    /* SKELETON · to_vec
      1. Start with an empty Vec and append the whole list to it with the milestone push_all below.
      2. push_all walks the list by shared reference, `match l { None => …, Some(node) => … }`, and
         calls itself on &node.next (R6). Recursive exec code needs a `decreases`: the number of
         values left, which is one smaller for node.next (R3). Its ensures for the rest, plus the
         one value appended before the call, give its ensures for l.
      Checkpoints. Without push_all's decreases: "recursive function must have a decreases
      clause". Without the append, or without the recursive call: "postcondition not satisfied"
      on push_all's `final(out)@ == old(out)@ + list_view(*l)`.
    */
// BEGIN SPEC
    fn to_vec(&self) -> (r: Vec<u64>)
        ensures
            r@ == self@,
// END SPEC
    {
        let mut out: Vec<u64> = Vec::new();
        push_all(&mut out, &self.head);
        out
    }

    /* SKELETON · reverse
      1. Detach the whole list into `cur` with take() (R2); `rev`, the reversed part, starts None.
      2. Loop `while cur.is_some()` with `decreases list_view(cur).len()` (R7).
      3. Invariant, R8's shape "done + left == whole": old(self)@ == D + list_view(cur), where D
         is built from the reversed part list_view(rev) (finding D is the point; H2 gives its
         shape, H3 the line).
         A length fact is optional: this invariant implies it.
      4. Body: take the front node off cur (unwrap is allowed by the guard, then *node: R5), set cur
         to its rest, and put the node in front of rev. Both views unfold one level by themselves
         (R3). The Seq fact behind this step is the milestone lemma_reverse_cons.
      5. After the loop list_view(cur) is empty; lemma_reverse_reverse turns the invariant into
         list_view(rev) == old(self)@.reverse(). Store rev in self.head; self.len is still right.
      Checkpoints. Without the invariant (with the length fact kept): "postcondition not
      satisfied" on `final(self)@ == old(self)@.reverse()`; with no invariant at all, also on
      `final(self).well_formed()`. Without the decreases: "loop must have a decreases
      clause". Without storing rev: "postcondition not satisfied" on `final(self).well_formed()`
      and on `final(self)@ == old(self)@.reverse()`. Deleting either lemma call still verifies:
      vstd defines Seq::reverse element by element, so the verifier proves both facts by itself.
    */
// BEGIN SPEC
    fn reverse(&mut self)
        requires
            old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self)@ == old(self)@.reverse(),
// END SPEC
    {
        let mut cur = self.head.take();
        let mut rev: Option<Box<Node>> = None;
        while cur.is_some()
            invariant
                old(self)@ == list_view(rev).reverse() + list_view(cur),
                list_view(rev).len() + list_view(cur).len() == old(self).len,
            decreases list_view(cur).len(),
        {
            let node = cur.unwrap();
            let n = *node;
            proof { lemma_reverse_cons(list_view(rev), n.val, list_view(n.next)); }
            cur = n.next;
            rev = Some(Box::new(Node { val: n.val, next: rev }));
        }
        proof { lemma_reverse_reverse(list_view(rev)); }
        self.head = rev;
    }
}

// MILESTONE (optional: change or delete)
// Append the values of list l to out (recursion on the list, by shared reference).
fn push_all(out: &mut Vec<u64>, l: &Option<Box<Node>>)
    ensures
        final(out)@ == old(out)@ + list_view(*l),
    decreases list_view(*l).len(),
{
    match l {
        None => {},
        Some(node) => {
            out.push(node.val);
            push_all(out, &node.next);
        },
    }
}

// MILESTONE (optional: change or delete)
// Moving the front of `cur` onto `rev` keeps rev.reverse() + cur unchanged.
// (Verus may prove this one by itself; the work is finding the statement and calling it.)
proof fn lemma_reverse_cons(r: Seq<u64>, x: u64, c: Seq<u64>)
    ensures
        (seq![x] + r).reverse() + c == r.reverse() + (seq![x] + c),
{
}

// MILESTONE (optional: change or delete)
proof fn lemma_reverse_reverse(s: Seq<u64>)
    ensures
        s.reverse().reverse() == s,
{
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. push and pop: detach the head with take() (R2) and keep self.len in step with the view (R1,
    R4). to_vec: the milestone push_all, a recursive walk by shared reference (R6). reverse is the
    classic loop (R7): detach the list into `cur`, keep the reversed part in `rev`, move one node at
    a time from cur to rev (R5).
H2. reverse's invariant has R8's shape "done + left == whole": old(self)@ == D + list_view(cur),
    where D is the reversed part read back in the original order: one Seq operation applied to
    list_view(rev). The loop and push_all both decrease the number of values left (R7, R6). The
    views unfold one level by themselves (R3), so push, pop and the loop body need no proof code;
    lemma_reverse_cons states the loop step and lemma_reverse_reverse the exit (at this vstd
    version the verifier also proves both facts without the calls).
H3. invariant old(self)@ == list_view(rev).reverse() + list_view(cur),
    decreases list_view(cur).len(),
    and the relink in the body: rev = Some(Box::new(Node { val: n.val, next: rev }));
*/
