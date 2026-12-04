// M076 | Increment every node in place | 10-15 min | &mut recursion, Option<Box<_>>, old/final, decreases on &mut, forall trigger, drop_first
// GOAL
//   A list is an Option<Box<Node>>: None is empty, Some(n) is a node holding n.val followed by the
//   list n.next. lv(l) is the sequence of its values. Add 1 to every node's value in place, through
//   the `&mut` reference l: *old(l) is the list at the start, *final(l) the list at the return. The
//   `requires` says no value is u64::MAX, so `+ 1` cannot overflow. In place means no node is
//   created or moved: the banned names below are the ways to build a node (Box::new) or to move a
//   list out from behind a `&mut` (Option::take, std::mem::{swap, replace, take}).
// BANNED: take, replace, swap, new
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · incr_all
  1. Between `// END SPEC` and the body's `{`, add `decreases *l,`: each recursive call must be
     on a smaller list. In a `decreases`, `*l` is the list at the start.                       R2
  2. `match l`. On a `&mut Option<Box<Node>>` the Some arm binds node: &mut Box<Node>, and a
     write `node.val = …` changes the list in place.                                          R1
       None arm: nothing to do (both views are empty).
       Some arm, in this order:
         a. The head's bound. The `requires` is a forall that the verifier uses only at terms
            lv(*old(l))[i], and `node.val` is not one: tie node.val to index 0 with an assert. R3
         b. Add 1 to node.val.                                                                R1
         c. The tail's bound. The recursive call's `requires` is about lv(node.next), whose
            index i is index i + 1 of the old view. Say that lv(node.next) is the old view
            without its first element.                                                        R4
         d. The recursive call on `&mut node.next`.                                           R2
  3. After the call: nothing. Its `ensures` about node.next, with the head already bumped, give
     both postconditions; the verifier connects *final(l) to *final(node.next) by itself.
  Checkpoints. Without `decreases *l,`: "recursive function must have a decreases clause",
  before verification starts. Without the step 2a assert: "possible arithmetic
  underflow/overflow" on `node.val + 1`. Without the step 2c assert: "precondition not
  satisfied" at the recursive call, on the forall in `requires`.
*/
// BEGIN SPEC
struct Node {
    val: u64,
    next: Option<Box<Node>>,
}

spec fn lv(l: Option<Box<Node>>) -> Seq<u64>
    decreases l,
{
    match l {
        None => seq![],
        Some(n) => seq![n.val] + lv(n.next),
    }
}

fn incr_all(l: &mut Option<Box<Node>>)
    requires
        forall|i: int| 0 <= i < lv(*old(l)).len() ==> lv(*old(l))[i] < u64::MAX,
    ensures
        lv(*final(l)).len() == lv(*old(l)).len(),
        forall|i: int| 0 <= i < lv(*old(l)).len() ==> lv(*final(l))[i] == lv(*old(l))[i] + 1,
// END SPEC
    decreases *l,
{
    match l {
        Some(node) => {
            // WHY: the requires' forall fires only at lv(*old(l))[i]; this names index 0.
            assert(lv(*old(l))[0] == node.val);
            node.val = node.val + 1;
            // WHY: the callee needs the bound for lv(node.next); index i there is i + 1 here.
            assert(lv(node.next) =~= lv(*old(l)).drop_first());
            incr_all(&mut node.next);
        },
        None => {},
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Recurse down the list through `&mut` (R1, R2): bump the head in place, then call incr_all
    on `&mut node.next`. The two facts the verifier cannot find alone both come from the forall
    in `requires`: one for the head (R3), one for the tail (R4).
H2. `decreases *l,` (R2). In the Some arm, before the `+ 1`, assert that node.val is index 0 of
    the old view (R3). Before the recursive call, assert that the tail's view equals the old view
    with its first element dropped (R4). W1 makes both asserts on a shared reference; here they
    are about *old(l). Nothing is needed after the call.
H3. decreases *l,
    assert(lv(*old(l))[0] == node.val);                    before node.val = node.val + 1;
    assert(lv(node.next) =~= lv(*old(l)).drop_first());    before incr_all(&mut node.next);
*/
