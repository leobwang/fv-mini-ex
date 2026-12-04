// E092 | Generic min through Ord::cmp | 2-3 min | generics T: Ord, OrdSpec, obeys_cmp_spec, cmp_spec, match on Ordering
// GOAL
//   For any T: Ord + Copy, return the smaller of a and b as T's own order sees it. Ordering is
//   core::cmp::Ordering (Less, Equal, Greater); a.cmp_spec(&b) is the spec (mathematical) result
//   of comparing a with b, and T::obeys_cmp_spec() says T's exec a.cmp(&b) returns exactly that.
//   Return b when a.cmp_spec(&b) == Greater and a otherwise (a on a tie). The frozen client
//   checks that the contract is usable: min2(3u64, 5u64) is known to be 3.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::std_specs::cmp::OrdSpec;
use core::cmp::Ordering;

verus! {

/* SKELETON · min2
  1. Compare once with the exec call a.cmp(&b). Because the `requires` gives
     T::obeys_cmp_spec(), its result is a.cmp_spec(&b), the value the ensures talks about.   R1
  2. Match on that Ordering: the Greater arm returns b, a `_` arm returns a. Each arm knows
     which variant it got, so each return meets one side of the `||`.                        R2
  Do not compare with `a <= b`, `a < b` or `a.cmp(&b) == Ordering::Greater`, and do not call
  a.min(b): for a generic T none of them is tied to a.cmp_spec(&b) (cheatsheet, Traps).
  Checkpoints (measured on the solution). Without the Greater arm (only `_ => a`, which is the
  stub): "postcondition not satisfied", ✘ `r == old(b)`. With `if a <= b { a } else { b }`
  instead of the match: "postcondition not satisfied", ✘ `old(a).cmp_spec(old(b)) == Greater`.
*/
// BEGIN SPEC
fn min2<T: Ord + Copy>(a: T, b: T) -> (r: T)
    requires
        T::obeys_cmp_spec(),
    ensures
        (r == a && a.cmp_spec(&b) != Ordering::Greater) || (r == b && a.cmp_spec(&b) == Ordering::Greater),
// END SPEC
{
    match a.cmp(&b) {
        Ordering::Greater => b,
        _ => a,
    }
}

// BEGIN SPEC
fn client() -> (r: u64)
    ensures
        r == 3,
{
    min2(3u64, 5u64)
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The ensures is about a.cmp_spec(&b). The exec call whose result is known to equal it is
    a.cmp(&b), thanks to T::obeys_cmp_spec() in the requires (R1).
H2. Match on the Ordering that a.cmp(&b) returns (R2): one arm for Greater, one `_` arm for the
    rest. Not `<=`, not `==` on Ordering, not a.min(b).
H3. match a.cmp(&b) { Ordering::Greater => b, _ => a }
*/
