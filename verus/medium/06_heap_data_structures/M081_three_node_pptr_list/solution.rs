// M081 | Three-node PPtr list | 10-15 min | vstd::simple_pptr, PPtr links between nodes, following a link, take/put, into_inner, by-value Tracked permission
// GOAL
//   A node is a heap cell (a PPtr<Node>) holding a value val and next, the pointer to the node
//   after it (None for the last node). Using a cell needs its permission, a ghost PointsTo<Node>
//   passed as Tracked(..): perm.pptr() is the pointer it is for, perm.is_init() says the cell
//   holds a node, and perm.value() is that node. chain3(a, pa, pb, pc) is the list a -> b -> c:
//   pa is the permission for a, all three cells hold nodes, a's next is pb's pointer, b's next is
//   pc's pointer, and c's next is None. build3(x, y, z) allocates such a list holding x, y, z and
//   returns a with the three permissions (r.0, r.1@, r.2@, r.3@; `@` unwraps a Tracked). sum3
//   adds the three values, given only a's pointer. unlink_middle relinks a to c, frees b's cell
//   (its permission pb is handed over by value) and returns b's node, moved out of that cell;
//   old(pa) and final(pa) are a's permission at the start and at the return. Leaks are not
//   modeled: Verus lets a permission be dropped unused, so no spec can check that b's cell is
//   freed. Free it anyway, as the SKELETON says: the list no longer reaches it.
//
// GUIDE
//   Entries R1–R4 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::simple_pptr::{PPtr, PointsTo};

verus! {

/* SKELETON · build3
  1. Allocate the three nodes with PPtr::new, each holding its value and the pointer to the
     node after it. A node can only hold a pointer that already exists: choose the order.      R1
  2. Return a's pointer and the three permissions, each wrapped in Tracked, in list order.      R1
  The stub `unreached()` is a placeholder of any type: replace the whole body. Everything
  chain3 asks for then arrives by itself from PPtr::new's ensures.
  Checkpoints (measured on the solution). Allocating a first, before b exists: rustc error
  E0425 "cannot find value `b` in this scope", before verification starts. Without b's link
  (`next: None` instead of the pointer to c): "postcondition not satisfied" on
  `chain3(r.0, r.1@, r.2@, r.3@)`, with the conjunct
  `r.2.mem_contents().0.next == Some(PPtr(r.3.addr(), PhantomData))` marked ✘ in the tree.
*/
// BEGIN SPEC
struct Node {
    val: u64,
    next: Option<PPtr<Node>>,
}

spec fn chain3(a: PPtr<Node>, pa: PointsTo<Node>, pb: PointsTo<Node>, pc: PointsTo<Node>) -> bool {
    &&& pa.pptr() == a
    &&& pa.is_init()
    &&& pb.is_init()
    &&& pc.is_init()
    &&& pa.value().next == Some(pb.pptr())
    &&& pb.value().next == Some(pc.pptr())
    &&& pc.value().next is None
}

fn build3(x: u64, y: u64, z: u64) -> (r: (
    PPtr<Node>,
    Tracked<PointsTo<Node>>,
    Tracked<PointsTo<Node>>,
    Tracked<PointsTo<Node>>,
))
    ensures
        chain3(r.0, r.1@, r.2@, r.3@),
        r.1@.value().val == x,
        r.2@.value().val == y,
        r.3@.value().val == z,
// END SPEC
{
    let (c, Tracked(pc)) = PPtr::new(Node { val: z, next: None });
    let (b, Tracked(pb)) = PPtr::new(Node { val: y, next: Some(c) });
    // WHY: a is allocated last: its next must hold b's pointer, which exists only now.
    let (a, Tracked(pa)) = PPtr::new(Node { val: x, next: Some(b) });
    (a, Tracked(pa), Tracked(pb), Tracked(pc))
}

/* SKELETON · sum3
  1. Borrow a's node through pa (E095's borrow, as at the start of R2).                       R2
  2. Read b's pointer out of that node's next, and borrow b's node with it through pb. The
     link in chain3 (a's next is pb's pointer) is what makes pb usable with that pointer.        R2
  3. The same step again, from b's node to c's.                                                 R2
  4. Add the three values. The second `requires` bounds the total, so neither `+` overflows.
  Checkpoints (measured on the solution). Borrowing b's node with a instead of the pointer
  read from a's next: "precondition not satisfied" at that borrow, with `pb.addr() == a.0`
  marked ✘. Without step 3 (adding only a's and b's values): "postcondition not satisfied" on
  `r == pa.value().val + pb.value().val + pc.value().val`.
*/
// BEGIN SPEC
fn sum3(
    a: PPtr<Node>,
    Tracked(pa): Tracked<&PointsTo<Node>>,
    Tracked(pb): Tracked<&PointsTo<Node>>,
    Tracked(pc): Tracked<&PointsTo<Node>>,
) -> (r: u64)
    requires
        chain3(a, *pa, *pb, *pc),
        pa.value().val + pb.value().val + pc.value().val <= u64::MAX,
    ensures
        r == pa.value().val + pb.value().val + pc.value().val,
// END SPEC
{
    let na = a.borrow(Tracked(pa));
    // WHY: chain3 says a's next is Some(pb.pptr()), so unwrap is safe and pb fits the pointer b.
    let b = na.next.unwrap();
    let nb = b.borrow(Tracked(pb));
    let c = nb.next.unwrap();
    let nc = c.borrow(Tracked(pc));
    na.val + nb.val + nc.val
}

/* SKELETON · unlink_middle
  1. Take a's node out of its cell through pa: you get a local node you can change, and a's
     cell is empty until step 4.                                                               R3
  2. Read b's pointer from the local node's next (R2), then move b's node out of its cell with
     pb and free the cell in the same call. pb was handed over by value, so it is yours to use
     up.                                                                                        R4
  3. Set the local node's next to b's next: the pointer to c. Storing a pointer to c needs no
     permission for c; pc is there only for the `ensures`.                                     R3
  4. Put the local node back into a's cell (R3), and return b's node.
  After step 4 every `ensures` arrives by itself: the verifier ties b's next to pc's pointer
  through chain3 and the ensures of the call in step 2.
  Checkpoints (measured on the solution). Without the put in step 4: "postcondition not
  satisfied" on `final(pa).is_init()` and on `final(pa).value().val == old(pa).value().val`.
  Without step 3: "postcondition not satisfied" on `final(pa).value().next == Some(pc.pptr())`.
  Borrowing b's node in step 2 (`b.borrow(Tracked(&pb))`) instead: rustc error E0308
  "mismatched types" at the return, "expected `Node`, found `&Node`". A borrow only lends the
  node, and Node is neither Copy nor Clone (`*nb` is E0507, "cannot move out of `*nb` which is
  behind a shared reference"), so only a call that empties the cell can hand it over.
*/
// BEGIN SPEC
fn unlink_middle(
    a: PPtr<Node>,
    Tracked(pa): Tracked<&mut PointsTo<Node>>,
    Tracked(pb): Tracked<PointsTo<Node>>,
    Tracked(pc): Tracked<&PointsTo<Node>>,
) -> (r: Node)
    requires
        chain3(a, *old(pa), pb, *pc),
    ensures
        final(pa).pptr() == a,
        final(pa).is_init(),
        final(pa).value().val == old(pa).value().val,
        final(pa).value().next == Some(pc.pptr()),
        r == pb.value(),
// END SPEC
{
    let mut na = a.take(Tracked(pa));
    let b = na.next.unwrap();
    // WHY: Node is not Copy: into_inner moves b's node out (a borrow only lends it) and frees
    // the cell; free alone would need an empty cell.
    let nb = b.into_inner(Tracked(pb));
    na.next = nb.next;
    // WHY: without the put, a's cell stays empty at the return (take left it uninitialized).
    a.put(Tracked(pa), na);
    nb
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every node after a is reached through a pointer read out of the node before it, and used
    with that node's permission (R2). build3 allocates from the back (R1). unlink_middle changes
    a's node by taking it out and putting it back (R3), and uses up b's permission (R4).
H2. build3: three PPtr::new calls, c first. sum3: borrow, then unwrap the next field to get the
    following pointer; twice. unlink_middle: take a's node, unwrap its next to get b, into_inner
    on b, copy b's next into the local node, put it back, return b's node. W1 has the shape of
    the take ... put part, after following one link.
H3. build3:        let (c, Tracked(pc)) = PPtr::new(Node { val: z, next: None });   then b, then a;
                   return (a, Tracked(pa), Tracked(pb), Tracked(pc)).
    sum3:          let na = a.borrow(Tracked(pa));  let b = na.next.unwrap();  then nb, c, nc.
    unlink_middle: let mut na = a.take(Tracked(pa));  …  let nb = b.into_inner(Tracked(pb));
                   na.next = nb.next;  a.put(Tracked(pa), na);  nb
*/
