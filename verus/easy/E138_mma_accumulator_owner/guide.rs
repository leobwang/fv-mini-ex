/* Guide for E138 (Who owns accumulator element (r, c)).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or overflow check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/easy/E138_mma_accumulator_owner/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E138` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (the B operand of a smaller
mma shape, m16n8k8, instead of the m16n8k16 accumulator).
Assumed: Verus basics (fn, proof fn, requires/ensures, u32, spec fn, `as int`), a tuple result
(E030), and what the verifier knows about `/` and `%` by a literal (E126).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// The B operand (8 x 8, k rows by n columns) of mma.m16n8k8 with .f16 inputs, spread over the 32
// lanes of a warp, 2 registers per lane: register j (0 <= j < 2) of lane l (0 <= l < 32) holds
// element (brow(l, j), bcol(l, j)). Only the layout is used; the element values do not matter.
// MODELS: PTX ISA, "Matrix Fragments for mma.m16n8k8", B (.f16): groupID = %laneid >> 2,
//   threadID_in_group = %laneid % 4; row = threadID_in_group * 2 + (i & 0x1), col = groupID
pub open spec fn brow(l: int, j: int) -> int {
    2 * (l % 4) + j % 2
}

pub open spec fn bcol(l: int, j: int) -> int {
    l / 4
}

// ==== Part R ==================================================================================

// R1 · reading a digit back. A number built as x = 4 * q + t has the digits q (the quotient) and
// t (the remainder), and `/ 4`, `% 4` read them back: x / 4 == q and x % 4 == t. The verifier
// knows this by itself, which changes the CONTEXT, but only when it knows the digit is in range,
// 0 <= t < 4. Without that, x has another split, (q + 1, t - 4), and nothing says which is meant.
proof fn r1_digits(q: int, t: int)
    requires
        0 <= t,
        t < 4,  // ◀ R1
    ensures
        (4 * q + t) / 4 == q,
        (4 * q + t) % 4 == t,
{
    // ? assert(4 * q + t == 4 * (q + 1) + (t - 4));
}

// R2 · a tuple result `-> (p: (u32, u32))` with bounds on its parts. Each `ensures` clause about
// p.0 or p.1 is its own goal at the return `(a, b)`, read with p.0 == a and p.1 == b, so the order
// of the pair matters. A bound on a part comes from the `requires` on the input: x < 64 gives
// x / 8 < 8. Without it the bound on that part is a goal the verifier cannot prove.
fn r2_split(x: u32) -> (p: (u32, u32))
    requires
        x < 64,  // ◀ R2
    ensures
        p.0 < 8,
        p.1 < 8,
        8 * p.0 + p.1 == x,
{
    // ? return (x % 8, x / 8);
    (x / 8, x % 8)
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: who holds B element (k, n)? Read the layout backwards. bcol is the lane's group
// l / 4, so the group is n; brow is 2 * (l % 4) + j % 2, so k / 2 is l % 4 and k % 2 is j. Put the
// lane back together from its two digits, l = 4 * n + k / 2, and return (lane, register). The
// `requires` keep each digit in range (R1) and bound each part of the pair (R2).
fn w1_b_owner(k: u32, n: u32) -> (p: (u32, u32))
    requires
        k < 8,  // ◀ W1
        n < 8,
    ensures
        p.0 < 32,
        p.1 < 2,
        brow(p.0 as int, p.1 as int) == k,
        bcol(p.0 as int, p.1 as int) == n,
{
    // ? return (4 * n, k % 2);
    (4 * n + k / 2, k % 2)
}

} // verus!
