// E133 | Access inside a memory region | 1-3 min | RDMA memory region, R_Key bounds check, requires bounds a sum, overflow-safe comparison, && guards a subtraction, bool <==> ensures
// GOAL
//   Model: InfiniBand Architecture Vol 1, RC transport only; this problem is the responder's
//   bounds check alone (R_Key decoding and access flags come later in the topic). A memory
//   region (MR) is a range of host byte addresses that an application registered with its NIC:
//   base is its first address and len its length in bytes, so it covers [base, base + len).
//   An RDMA READ, WRITE or ATOMIC request names an MR by its R_Key (remote key) and asks for n
//   bytes starting at addr. Return true exactly when [addr, addr + n) lies inside the MR, as
//   integers: base <= addr and addr + n <= base + len. A zero-length access (n = 0) anywhere in
//   [base, base + len] passes. Registration guarantees the MR does not wrap past 2^64 - 1 (the
//   requires), but addr and n come off the wire and can be any u64.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · in_region
  1. Compute the MR's end address once: end = base + len. The requires says this sum fits in
     u64, so the exec `+` is safe.                                                           R1
  2. The lower bound: test base <= addr.                                                     R3
  3. The upper bound, without computing addr + n (the request picks both, so that exec `+`
     can overflow): move addr to the other side, n <= end - addr, and test addr <= end first,
     joined by &&, so the subtraction is checked only when it cannot underflow.               R2
  4. The result is the && of the three tests. It must be right in both directions of the <==>:
     every conjunct of the ensures needs its test, and no test may be stricter than it.       R3
  Checkpoints. Writing `addr + n <= base + len`: "possible arithmetic underflow/overflow" on
  addr + n. Without the `addr <= end` test: the same error, on end - addr. Without the
  `base <= addr` test, or with `addr < end` for `addr <= end`: "postcondition not satisfied"
  on the ensures.
*/
// BEGIN SPEC
fn in_region(base: u64, len: u64, addr: u64, n: u64) -> (r: bool)
    requires
        base as int + len as int <= u64::MAX,
    ensures
        r <==> (base <= addr && addr as int + n as int <= base as int + len as int),
// END SPEC
{
    let end = base + len;
    base <= addr
        && addr <= end
        && n <= end - addr
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two of the three sums in the ensures are safe to compute in exec code and one is not. Which
    one does the requires cover (R1)?
H2. Compute end = base + len (R1). Test base <= addr (R3), and replace addr + n <= end by
    n <= end - addr, guarded by addr <= end on the left of && (R2).
H3. let end = base + len;
    base <= addr && addr <= end && n <= end - addr
*/
