// M070 | Binary search with a comparator closure | 15-20 min | closure over &T returning Ordering, Ghost spec_fn key, match on Ordering, loop invariants restating closure facts, binary search
// GOAL
//   bsearch_by(v, f, key, target) is std's binary_search_by with a spec. key is a spec function
//   T -> int, passed as Ghost: the number each element is sorted by; v is sorted by key, and
//   target is the number sought. f is the comparator closure: f(&x) tells how key(x) compares
//   with target, as an Ordering (Less, Equal or Greater, spelled out by ord_of below). The spec
//   mentions f only through f.requires((&x,)), "f may be called on &x", and f.ensures((&x,), o),
//   "o is an answer f may give on &x". Some(i) must point at an element whose key is target;
//   None must mean no element has key target. Halve a window as in M042: a linear scan also
//   verifies, and teaches nothing. Then write find_order. An Order is one entry of an order log:
//   id is its order number and lots its quantity, in lots (fixed trading units). Ids are handed
//   out in increasing order, so the log, book, is sorted by id. find_order finds an Order by its
//   id, by one call of bsearch_by with a closure literal and the key "an Order's id" (a scan
//   written in find_order itself also verifies, and teaches nothing).
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use core::cmp::Ordering;

verus! {

/* SKELETON · bsearch_by
  The body is generic: it knows f, key and target only through the requires. The verifier never
  runs f; what f answered becomes a fact about key only through the second requires, the tie.
  1. A window [lo, hi) with lo = 0, hi = v.len(), one loop `while lo < hi` with
     decreases hi - lo, and the midpoint mid = lo + (hi - lo) / 2, all as in M042.
  2. In the body ask f about the middle element, f(&v[mid]). The call needs
     f.requires((&v[mid],)); afterwards f.ensures((&v[mid],), c) is known.                    R1
     The tie turns that into c == ord_of(key(v[mid]), target).                                R2
  3. match on the answer (an exec `==` on Ordering has no spec, E092). Equal: return Some(mid).
     Less: key(v[mid]) < target, so lo = mid + 1. Greater: hi = mid.
     Each arm knows its case.                                                                 R3
  4. Invariants. Inside the loop the `requires` are not known, so restate what the body needs:
       lo <= hi <= v.len()                          where the window lies (M042)
       f may be called on every element             the first requires, with its #[trigger]   R4
       the tie between f and key                    the second requires, with its #[trigger]  R4
       sortedness by key                            the third requires (M042)
       a left region (every key left of lo is below target) and a right region (every key
       from hi on is above target). Write these two yourself, from what the Less and the
       Greater arm learn; W1 keeps a left region of the same kind.                            W1
  5. After the loop lo == hi, so the two regions cover v: return None.
  Checkpoints. Without the restated f.requires: "Call to non-static function fails to satisfy
  `callee.requires(args)`" at f(&v[mid]). Without the restated tie: "invariant not satisfied at
  end of loop body" on the left region, and "postcondition not satisfied" on the Some arm, at
  this exit `return Some(mid)`. Without the restated sortedness: "invariant not satisfied at end
  of loop body" on both regions. Without either one of the two regions (each deleted alone):
  "postcondition not satisfied" on the None arm
  (✘ `!(old(key)(old(v).view().index(i)) == old(target))`).
*/
// BEGIN SPEC
spec fn ord_of(a: int, b: int) -> Ordering {
    if a < b {
        Ordering::Less
    } else if a == b {
        Ordering::Equal
    } else {
        Ordering::Greater
    }
}

fn bsearch_by<T, F: Fn(&T) -> Ordering>(
    v: &Vec<T>,
    f: F,
    Ghost(key): Ghost<spec_fn(T) -> int>,
    Ghost(target): Ghost<int>,
) -> (r: Option<usize>)
    requires
        forall|i: int| 0 <= i < v.len() ==> #[trigger] f.requires((&v[i],)),
        forall|x: &T, o: Ordering| #[trigger] f.ensures((x,), o) ==> o == ord_of(key(*x), target),
        forall|i: int, j: int| 0 <= i < j < v.len() ==> key(v[i]) <= key(v[j]),
    ensures
        match r {
            Some(i) => i < v.len() && key(v[i as int]) == target,
            None => forall|i: int| 0 <= i < v.len() ==> key(v[i]) != target,
        },
// END SPEC
{
    let mut lo: usize = 0;
    let mut hi: usize = v.len();
    while lo < hi
        invariant
            lo <= hi <= v.len(),
            forall|i: int| 0 <= i < v.len() ==> #[trigger] f.requires((&v[i],)),  // WHY: loops don't see the requires
            forall|x: &T, o: Ordering| #[trigger] f.ensures((x,), o) ==> o == ord_of(key(*x), target),
            forall|i: int, j: int| 0 <= i < j < v.len() ==> key(v[i]) <= key(v[j]),
            forall|i: int| 0 <= i < lo ==> key(v[i]) < target,
            forall|i: int| hi <= i < v.len() ==> key(v[i]) > target,
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        match f(&v[mid]) {
            Ordering::Equal => {
                return Some(mid);
            },
            Ordering::Less => {
                lo = mid + 1;
            },
            Ordering::Greater => {
                hi = mid;
            },
        }
    }
    None
}

/* SKELETON · find_order
  1. A closure literal |o: &Order| -> (c: Ordering) with no requires (its body cannot fail).
     Its ensures: c is ord_of of the order's id and id, both as int. Its body: compare o.id
     with id by if/else and return the matching Ordering.                                     R5
  2. Return bsearch_by(book, that closure, Ghost(the key), Ghost(id as int)). The key is the
     spec closure |o: Order| o.id as int, and the verifier applies it by itself.              R6
     bsearch_by's requires then follow from the closure's ensures (the tie) and from
     find_order's requires (sorted by id); its ensures, with the key applied, is
     find_order's.                                                                            W2
  Checkpoints. A closure without its ensures: "precondition not satisfied" at the call, pointing
  at bsearch_by's tie `forall|x: &T, o: Ordering| …`. A key of the wrong field (o.lots):
  "precondition not satisfied" at the call, labelled on the sortedness requires (the expansion
  also highlights the tie and marks it ✘), and "postcondition not satisfied" on find_order's
  ensures.
*/
// BEGIN SPEC
struct Order {
    id: u64,
    lots: u32,
}

fn find_order(book: &Vec<Order>, id: u64) -> (r: Option<usize>)
    requires
        forall|i: int, j: int| 0 <= i < j < book.len() ==> book[i].id <= book[j].id,
    ensures
        match r {
            Some(i) => i < book.len() && book[i as int].id == id,
            None => forall|i: int| 0 <= i < book.len() ==> book[i].id != id,
        },
// END SPEC
{
    let by_id = |o: &Order| -> (c: Ordering)
        ensures
            c == ord_of(o.id as int, id as int),
        {
            if o.id < id {
                Ordering::Less
            } else if o.id == id {
                Ordering::Equal
            } else {
                Ordering::Greater
            }
        };
    bsearch_by(book, by_id, Ghost(|o: Order| o.id as int), Ghost(id as int))
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. bsearch_by is M042's loop with one change: instead of comparing v[mid] with a key, ask
    f(&v[mid]) (R1) and match on its answer (R3); the tie (R2) says what each arm means.
    find_order is one call, with a closure literal (R5) and the key as a spec closure (R6).
H2. Loop isolation hides the requires (R4): restate f.requires on every element and the tie,
    each with its #[trigger], and sortedness. The two regions say what the Less arm and the
    Greater arm have ruled out (W1's left region, plus its mirror image on the right).
H3. invariant lo <= hi <= v.len(),
        forall|i: int| 0 <= i < v.len() ==> #[trigger] f.requires((&v[i],)),
        forall|x: &T, o: Ordering| #[trigger] f.ensures((x,), o) ==> o == ord_of(key(*x), target),
        forall|i: int, j: int| 0 <= i < j < v.len() ==> key(v[i]) <= key(v[j]),
        forall|i: int| 0 <= i < lo ==> key(v[i]) < target,
        forall|i: int| hi <= i < v.len() ==> key(v[i]) > target,
    find_order: bsearch_by(book, |o: &Order| -> (c: Ordering) ensures c == ord_of(o.id as int,
        id as int) { … }, Ghost(|o: Order| o.id as int), Ghost(id as int))
*/
