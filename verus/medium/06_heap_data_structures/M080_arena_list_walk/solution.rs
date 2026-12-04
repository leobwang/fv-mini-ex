// M080 | Walk an arena-index linked list | 15-20 min | arena list, usize links, NIL sentinel, Ghost<Seq> field, ghost position counter, decreases on a ghost measure, Seq::new view, return from a loop
// GOAL
//   An arena list keeps its nodes in a Vec, the arena, and links them by arena index: a node's
//   next is the index of the node after it, or NIL (usize::MAX) after the last one. head is the
//   first node's index, NIL for the empty list. order is a ghost field (visible to specs and proof
//   code only): order@[p] is the arena index of the node at position p of the list, and |order|
//   is the list's length. The given well_formed says every order@[p] is an arena index, and that
//   following next from head visits order@[0], order@[1], ... and then NIL. Arena nodes that are
//   not on the list may hold anything. view() is the list's values in list order:
//   view()[p] == nodes[order@[p]].val. Implement to_vec (the values in list order) and find(x)
//   (Some(i) with i the arena index of a list node holding x, or None when no list node holds x).
//   Exec code cannot read order, so both walk the next links from head.
//
// GUIDE
//   Entries R1–R4 and W1–W2: one per construct, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each method below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · to_vec
  1. Three locals: the result r (Vec::new), a cursor cur: usize starting at self.head, and a
     ghost position `let ghost mut pos: int = 0;`, the list position of the node cur names.
     Exec code cannot read self.order@; pos is how the invariants talk about it.              R2
  2. `while cur != NIL`, with these invariants, by role:
       self.well_formed()             restated: a loop does not see the `requires` (M037 R3)
       pos lies in 0 ..= |order|      (pos == |order| once the walk is past the last node)
       cur and pos agree: cur is order's entry at pos while pos < |order|, and NIL once pos
         reaches |order|. As in W2 (and unlike R2's walk, which stops ON the last card), the
         guard takes one more hop, to NIL, so the invariant needs both cases (and the NIL case
         covers the empty list at the start).                                              R2, W2
       r holds the values of positions 0 .. pos: a prefix of the view                           R3
     and the measure `decreases |order| - pos`: the ghost order, not the arena, bounds the walk. R2
  3. Body: push node cur's value, hop to its next (R1), then `proof { pos = pos + 1; }`.       R1, R2
  4. After the loop: nothing. cur == NIL and the cur/pos invariant give pos == |order|, so the
     prefix is the whole view (the `ensures` compares the sequences element by element).
  Checkpoints (measured on the solution). Without the decreases line: "loop must have a
  decreases clause", before verification starts. Without the cur/pos invariant: "precondition
  not satisfied" at both reads of self.nodes[cur], "invariant not satisfied at end of loop body"
  on the prefix invariant, and "postcondition not satisfied" on `r@ == self.view()`. Without the
  restated well_formed: "precondition not satisfied" at both reads and "invariant not satisfied
  at end of loop body" on the cur/pos invariant.
*/
// BEGIN SPEC
const NIL: usize = usize::MAX;

struct Node {
    val: u64,
    next: usize,
}

struct Arena {
    nodes: Vec<Node>,
    head: usize,
    order: Ghost<Seq<usize>>,
}

impl Arena {
    spec fn well_formed(&self) -> bool {
        &&& forall|p: int| 0 <= p < self.order@.len() ==> #[trigger] self.order@[p] < self.nodes.len()
        &&& self.head == if self.order@.len() == 0 { NIL } else { self.order@[0] }
        &&& forall|p: int|
            0 <= p < self.order@.len() - 1 ==> #[trigger] self.nodes@[self.order@[p] as int].next
                == self.order@[p + 1]
        &&& self.order@.len() > 0 ==> self.nodes@[self.order@.last() as int].next == NIL
    }

    spec fn view(&self) -> Seq<u64> {
        Seq::new(self.order@.len(), |p: int| self.nodes@[self.order@[p] as int].val)
    }
}

impl Arena {
    fn to_vec(&self) -> (r: Vec<u64>)
        requires
            self.well_formed(),
        ensures
            r@ == self.view(),
// END SPEC
    {
        let mut r: Vec<u64> = Vec::new();
        let mut cur = self.head;
        let ghost mut pos: int = 0;
        while cur != NIL
            invariant
                self.well_formed(),
                0 <= pos <= self.order@.len(),
                // WHY: the guard is cur != NIL, so the walk ends one hop past the last node.
                cur == if pos < self.order@.len() { self.order@[pos] } else { NIL },
                r@ =~= self.view().subrange(0, pos),
            // WHY: nothing in the arena shrinks; the ghost order bounds the walk.
            decreases self.order@.len() - pos,
        {
            r.push(self.nodes[cur].val);
            cur = self.nodes[cur].next;
            proof { pos = pos + 1; }
        }
        r
    }

    /* SKELETON · find
      1. The same walk as to_vec: cur from self.head, the ghost pos, `while cur != NIL`, the
         same three invariants on well_formed, pos and cur, and the same decreases.          R1, R2
      2. In place of the prefix invariant: x is not among the values at positions 0 .. pos
         (no position below pos holds x).                                                     R3
      3. Body: if node cur holds x, return Some(cur). The `exists` in the `ensures` is proved
         only through its trigger, view()[p]: first assert the fact at the position you know
         (pos), then return.                                                                  R4
         Otherwise hop and advance pos, as in to_vec.                                         R1, R2
      4. After the loop: `None`. pos == |order| there, so "not among positions 0 .. pos" is "not
         in the view". Written with `!….subrange(0, pos).contains(x)`, it needs R3's step first.  R3
      Checkpoints (measured on the solution). Without the step 3 assert: "postcondition not
      satisfied" on the `r is Some ==> exists|p: int| …` clause, at `return Some(cur);`. Without
      the "not among 0 .. pos" invariant: "postcondition not satisfied" on `r is None ==>
      !self.view().contains(x)`, at the final None. With it written as
      `!self.view().subrange(0, pos).contains(x)` and no step after the loop: the same error.
    */
// BEGIN SPEC
    fn find(&self, x: u64) -> (r: Option<usize>)
        requires
            self.well_formed(),
        ensures
            r is None ==> !self.view().contains(x),
            r is Some ==> exists|p: int|
                0 <= p < self.order@.len() && self.order@[p] == r->0 && #[trigger] self.view()[p] == x,
// END SPEC
    {
        let mut cur = self.head;
        let ghost mut pos: int = 0;
        while cur != NIL
            invariant
                self.well_formed(),
                0 <= pos <= self.order@.len(),
                cur == if pos < self.order@.len() { self.order@[pos] } else { NIL },
                forall|k: int| 0 <= k < pos ==> self.view()[k] != x,
            decreases self.order@.len() - pos,
        {
            if self.nodes[cur].val == x {
                // WHY: the exists fires only at its trigger view()[p]; this names p = pos.
                assert(self.view()[pos] == x);
                return Some(cur);
            }
            cur = self.nodes[cur].next;
            proof { pos = pos + 1; }
        }
        None
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Neither method can read order, and nothing in the arena shrinks as you hop. Carry a ghost
    position pos next to the cursor (R2): it names where in order the cursor is, and
    |order| - pos is the measure. Each hop is one link fact from well_formed (R1).
H2. Invariants: well_formed (restated); 0 <= pos <= |order|; cur equals order@[pos] while
    pos < |order| and NIL when pos == |order| (an if-then-else, W2); then to_vec's r is the view's
    prefix up to pos (R3), and find's view has no x below pos. decreases |order| - pos. In find,
    before `return Some(cur)`, name the witness position (R4).
H3. invariant
        self.well_formed(),
        0 <= pos <= self.order@.len(),
        cur == if pos < self.order@.len() { self.order@[pos] } else { NIL },
        r@ =~= self.view().subrange(0, pos),                       (to_vec)
        forall|k: int| 0 <= k < pos ==> self.view()[k] != x,       (find)
    decreases self.order@.len() - pos,
    find, before the return: assert(self.view()[pos] == x);
*/
