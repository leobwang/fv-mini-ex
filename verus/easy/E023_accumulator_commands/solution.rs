// E023 | Accumulator commands | 2-3 min | enum, struct, match in spec
// GOAL
//   Apply one command to an accumulator, matching the spec function step.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · apply
  1. Match on c, one arm per variant: Cmd::Add(k), Cmd::Sub(k), Cmd::Reset. In each arm the
     verifier knows which variant c is, so step(c, …) reduces to that arm of its match.        R1
  2. Each arm returns a new struct value, a literal Acc { val: … }.                            R2
  3. Add(k): k is a u32 and a.val a u64, so widen k with `as u64` before adding. The sum cannot
     overflow: the `requires` keeps a.val <= u32::MAX.                                         R2
  4. Sub(k): an unsigned subtraction may underflow. Compare a.val with k (widened) first, and
     give 0 when k is larger, as step does.                                                    R3
  5. Reset: the new value is 0.
  Checkpoints. Without the R3 comparison (`a.val - k as u64` alone): "possible arithmetic
  underflow/overflow" on the subtraction, ✘ `0 <= a.val - clip(u64, k)`. Without the widening
  (`a.val + k`): Rust's error[E0308] "mismatched types" (expected `u64`, found `u32`), before
  any verification. With the Sub arm folded into `_ => Acc { val: 0 }`: "postcondition not
  satisfied". With an arm left out and no `_`: error[E0004] "non-exhaustive patterns".
*/
// BEGIN SPEC
enum Cmd {
    Add(u32),
    Sub(u32),
    Reset,
}

struct Acc {
    val: u64,
}

spec fn step(c: Cmd, v: int) -> int {
    match c {
        Cmd::Add(k) => v + k,
        Cmd::Sub(k) => if v >= k { v - k } else { 0 },
        Cmd::Reset => 0,
    }
}

fn apply(a: Acc, c: Cmd) -> (r: Acc)
    requires a.val <= u32::MAX,
    ensures r.val == step(c, a.val as int),
// END SPEC
{
    match c {
        Cmd::Add(k) => Acc { val: a.val + k as u64 },
        Cmd::Sub(k) => Acc { val: if a.val >= k as u64 { a.val - k as u64 } else { 0 } },
        Cmd::Reset => Acc { val: 0 },
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. One match arm per variant (R1), each building a new Acc with a struct literal (R2).
H2. Add: widen k to u64 (R2); the requires keeps the sum in range, u32::MAX + u32::MAX < 2^64.
    Sub: compare before subtracting (R3). R3 returns early; here an if/else expression inside the
    literal gives 0 when k is larger.
H3. Cmd::Sub(k) => Acc { val: if a.val >= k as u64 { a.val - k as u64 } else { 0 } },
*/
