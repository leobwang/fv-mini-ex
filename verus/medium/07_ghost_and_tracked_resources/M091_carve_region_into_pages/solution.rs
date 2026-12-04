// M091 | Carve a raw region into pages | 15-20 min | PointsToRaw split/join, Set::range, tracked Seq, recursive proof fn with a tracked result, decreases
// GOAL
//   A PointsToRaw (vstd::raw_ptr) is a tracked permission for a set of byte addresses p.dom(),
//   all in one allocation p.provenance(); p.is_range(b, len) says p.dom() is exactly [b, b + len).
//   Nothing outside vstd can make one with a non-empty domain: permissions are only split, joined
//   and moved. A page is 4096 bytes. carve takes the permission for n pages starting at base and
//   returns a tracked Seq of n permissions, pages[i] covering [base + 4096 i, base + 4096 (i + 1)),
//   all in p's allocation. reassemble is the inverse: n such pages, all with provenance prov, back
//   into one permission for [base, base + 4096 n). Both are proof fns: no code runs. base is any
//   int: page alignment (base a multiple of 4096) is out of scope.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::raw_ptr::{PointsToRaw, Provenance};

verus! {

/* SKELETON · carve
  dom() and provenance() are uninterpreted: what you know about a PointsToRaw comes only from
  the ensures of split, empty and join (R1, R4, R5). p is owned here (passed by value), so it can
  be split; the Seq you return is owned too, built with tracked Seq operations (R2). carve calls
  itself.
  1. Just below END SPEC, before the body's `{`, add `decreases n,`.                          R3
  2. n == 0: return an empty tracked Seq.                                                      R2
  3. Otherwise split the LAST page, [last, last + 4096) with last = base + (n - 1) * 4096, off
     p. split returns (that page, the rest); the rest is the region of the first n - 1 pages.  R1
  4. Carve the rest into n - 1 pages: call carve on `(n - 1) as nat`, binding the result with
     `let tracked mut` because the next step changes it.                                  R3 → R2
  5. Push the page you split off at the end, where index n - 1 is, and return the Seq.         R2
  Checkpoints (measured on the solution). Without step 1: "recursive function must have a
  decreases clause", before verification. With `carve(rest, base, n - 1)`: E0308 "mismatched
  types" (n - 1 is an int; write `(n - 1) as nat`). Without `mut` in step 4: E0596 "cannot borrow
  `pages` as mutable". With the pair the wrong way round, `let tracked (rest, page) = ..`:
  "precondition not satisfied" at the recursive call (on `p.is_range(base, ..)`) and
  "postcondition not satisfied" on the forall with is_range. Without the push: "postcondition not
  satisfied" on `pages.len() == n` and on the forall with is_range.
*/
// BEGIN SPEC
proof fn carve(tracked p: PointsToRaw, base: int, n: nat) -> (tracked pages: Seq<PointsToRaw>)
    requires
        p.is_range(base, (n * 4096) as int),
    ensures
        pages.len() == n,
        forall|i: int| 0 <= i < n ==> (#[trigger] pages[i]).is_range(base + i * 4096, 4096),
        forall|i: int| 0 <= i < n ==> (#[trigger] pages[i]).provenance() == p.provenance(),
// END SPEC
    decreases n,
{
    if n == 0 {
        Seq::tracked_empty()
    } else {
        let last = base + (n - 1) * 4096;
        let tracked (page, rest) = p.split(Set::range(last, last + 4096));
        let tracked mut pages = carve(rest, base, (n - 1) as nat);
        pages.tracked_push(page);
        pages
    }
}

/* SKELETON · reassemble
  pages is owned here, but the frozen signature does not declare it mut: rebind it as a mutable
  tracked local first. Nothing makes a non-empty PointsToRaw from nothing, so the result must be joined
  from the pages. reassemble calls itself.
  1. Just below END SPEC, add `decreases n,`.                                                  R3
  2. n == 0: return a permission for no address, with provenance prov.                         R4
  3. Otherwise `let tracked mut pages = pages;` and pop the last page off.                      R2
  4. Reassemble the first n - 1 pages: call reassemble on the shorter Seq with `(n - 1) as nat`.
     Its ensures give the range [base, base + 4096 (n - 1)) and provenance prov.               R3
  5. Join the popped page onto that result and return it; both have provenance prov.           R5
  Checkpoints (measured on the solution). Without `let tracked mut pages = pages;`: E0596
  "cannot borrow `pages` as mutable". Its help line suggests `tracked mut pages` in the parameter
  list: that edits the frozen signature, and ./check says "spec region at line .. was modified";
  rebind instead. Without the n == 0 case: "precondition not satisfied" at tracked_pop (it
  needs a non-empty Seq). With `let tracked page = pages[n - 1];`: "expression has mode spec,
  expected mode proof" (an index is a spec copy, not the tracked value). With
  `*pages.tracked_borrow(n - 1)`: E0507 "cannot move out of a shared reference" (a borrow lends,
  it does not give). Returning the recursive result without the join: "postcondition not
  satisfied" on `p.is_range(base, ..)`.
*/
// BEGIN SPEC
proof fn reassemble(
    tracked pages: Seq<PointsToRaw>,
    base: int,
    n: nat,
    prov: Provenance,
) -> (tracked p: PointsToRaw)
    requires
        pages.len() == n,
        forall|i: int| 0 <= i < n ==> (#[trigger] pages[i]).is_range(base + i * 4096, 4096),
        forall|i: int| 0 <= i < n ==> (#[trigger] pages[i]).provenance() == prov,
    ensures
        p.is_range(base, (n * 4096) as int),
        p.provenance() == prov,
// END SPEC
    decreases n,
{
    if n == 0 {
        PointsToRaw::empty(prov)
    } else {
        // WHY: the frozen signature does not declare pages mut; rebind it as a mutable local.
        let tracked mut pages = pages;
        let tracked page = pages.tracked_pop();
        let tracked rest = reassemble(pages, base, (n - 1) as nat, prov);
        rest.join(page)
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both are recursions on n. carve splits one page off and carves the rest (R1, R3); reassemble
    pops one page and joins it onto the reassembled rest (R2, R3, R5). The empty cases are an
    empty Seq and an empty permission (R2, R4).
H2. Work at the END, so the Seq index of a page is its page number: carve splits off the last
    page and pushes it after the n - 1 pages from the recursive call; reassemble pops the last
    page. Both need `decreases n` and a recursive call on `(n - 1) as nat` (R3).
H3. carve:      let tracked (page, rest) = p.split(Set::range(last, last + 4096));
                let tracked mut pages = carve(rest, base, (n - 1) as nat);
                pages.tracked_push(page);
    reassemble: let tracked mut pages = pages;  let tracked page = pages.tracked_pop();
                reassemble(pages, base, (n - 1) as nat, prov).join(page)
*/
