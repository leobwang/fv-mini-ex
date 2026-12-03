/* Guide for M123 (Bits to number).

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
  - From a terminal: `tools/check-file verus/medium/10_bits_bytes_encodings/M123_bits_to_number/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M123` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no pow2, no binary value).
Assumed: Verus basics (fn, requires/ensures, for and while loops with invariants, u8/u64, Vec and
v@, spec fn, proof fn).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// ones(s) = how many entries of s are true. Like the exercise's value function it peels off the
// LAST element: ones(s) is defined from ones(s.drop_last()).
pub open spec fn ones(s: Seq<bool>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { ones(s.drop_last()) + if s.last() { 1nat } else { 0nat } }
}

// pow3(n) = 3^n, defined by recursion: pow3(n) is 3 * pow3(n - 1).
pub open spec fn pow3(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 3 * pow3((n - 1) as nat) }
}

// lemma_pow3_le: pow3 never decreases. Proved by induction on b (a call to itself on b - 1).
proof fn lemma_pow3_le(a: nat, b: nat)
    requires
        a <= b,
    ensures
        pow3(a) <= pow3(b),
    decreases b,
{
    if a < b {
        lemma_pow3_le(a, (b - 1) as nat);
    }
}

// ==== Part R ==================================================================================

// R1 · inside a loop the function's `requires` are NOT known (loop isolation): the body and the
// invariant see only the invariant and the loop's own facts. A bound the body needs is restated
// in the invariant; it holds trivially at the start and nothing in the loop changes it.
fn r1_restate(n: u32) -> (c: u32)
    requires
        n <= 1000,
    ensures
        c == n * 1000,
{
    let mut c: u32 = 0;
    for i in 0..n
        invariant
            n <= 1000,  // ◀ R1
            c == i * 1000,
    {
        c = c + 1000;
    }
    c
}

// R2 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` changes the CONTEXT. To
// unfold ones(s.subrange(0, k + 1)) one element, the verifier needs "the longer prefix without
// its last element is the shorter prefix". It does not see that by itself: `=~=` makes it compare
// the two sequences element by element (extensionality), and afterwards the unfolding works.
proof fn r2_unfold(s: Seq<bool>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        ones(s.subrange(0, k + 1)) == ones(s.subrange(0, k)) + if s[k] { 1nat } else { 0nat },
{
    // ? assert(ones(s.subrange(0, k + 1)) == ones(s.subrange(0, k)) + if s[k] { 1nat } else { 0nat });
    assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));  // ◀ R2
}

// R3 · a lemma call `proof { l(x); }` inside exec code changes the CONTEXT: a `proof fn` cannot be
// called from exec code directly, but inside a `proof { ... }` block it can. Its `requires` at x
// become a goal there, and its `ensures` at x are known for the rest of the function.
fn r3_call(k: u64)
    requires
        k <= 20,
    ensures
        pow3(k as nat) <= pow3(20),
{
    // ? assert(pow3(k as nat) <= pow3(20));
    proof {
        lemma_pow3_le(k as nat, 20);  // ◀ R3
    }
    // ? proof { lemma_pow3_le(20, k as nat); }
}

// R4 · `assert(e == v) by (compute);` changes the GOAL: Verus evaluates the closed term e (no
// variables) step by step, unfolding the recursive spec fn as often as needed, and checks it equals
// v. Without it the verifier unfolds pow3(40) only one level and cannot see its value. In spec
// code a literal is an int, so it may be larger than any machine type; hex and `_` are allowed.
proof fn r4_compute()
    ensures
        pow3(40) == 0xA8B8_B452_291F_E821,
{
    // ? assert(pow3(40) == 0xA8B8_B452_291F_E821);
    assert(pow3(40) == 0xA8B8_B452_291F_E821) by (compute);  // ◀ R4
    // ? assert(0x1_0000_0000_0000_0000 == 18446744073709551616);
}

// R5 · a bound by a power in the invariant, `x < pow3(i)`, changes the GOAL LIST: the loop must
// keep it, and in exchange the next step's overflow goal has something to stand on. From
// x < pow3(i) (so x <= pow3(i) - 1) the verifier gets 3 * x + 2 < 3 * pow3(i) == pow3(i + 1) by
// unfolding pow3 one level; R3 and R4 then bound pow3(i + 1) by a number below 2^64.
// Here x = 22...2 in base 3 (i digits), which is pow3(i) - 1.
fn r5_power_bound(n: u64) -> (x: u64)
    requires
        n <= 40,
    ensures
        x < pow3(n as nat),
{
    let mut x: u64 = 0;
    for i in 0..n
        invariant
            n <= 40,
            x < pow3(i as nat),  // ◀ R5
    {
        proof {
            lemma_pow3_le(i as nat + 1, 40);
            assert(pow3(40) == 0xA8B8_B452_291F_E821) by (compute);
        }
        x = 3 * x + 2;
    }
    x
}

// R6 · `assert(s.subrange(0, s.len() as int) =~= s);` changes the CONTEXT. After a loop over all
// of s, the invariant speaks about the prefix s.subrange(0, s.len()), and the postcondition about s.
// They are the same sequence, but the verifier sees that only by extensionality. (Inside an
// `assert`, `==` on two sequences also asks for the element-by-element comparison.)
proof fn r6_whole(s: Seq<bool>, c: nat)
    requires
        c == ones(s.subrange(0, s.len() as int)),
    ensures
        c == ones(s),
{
    // ? assert(c == ones(s));
    // ? assert(s.subrange(0, s.len() as int) == s);
    assert(s.subrange(0, s.len() as int) =~= s);  // ◀ R6
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R6: count the true entries of a Vec<bool> in a u8 with a running count c.
//   invariant: the length bound restated (R1), c counts the scanned part, c <= i bounds it for
//   the `+ 1`; in the body: unfold ones one element (R2); after the loop: the scanned part is all
//   of v (R6).
fn w1_count_trues(v: &Vec<bool>) -> (c: u8)
    requires
        v.len() <= 200,
    ensures
        c == ones(v@),
{
    let mut c: u8 = 0;
    for i in 0..v.len()
        invariant
            v.len() <= 200,  // ◀ W1
            c == ones(v@.subrange(0, i as int)),  // ◀ W1
            c <= i,
    {
        assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));  // ◀ W1
        if v[i] {
            c = c + 1;
        }
    }
    assert(v@.subrange(0, v.len() as int) =~= v@);  // ◀ W1
    c
}

} // verus!
