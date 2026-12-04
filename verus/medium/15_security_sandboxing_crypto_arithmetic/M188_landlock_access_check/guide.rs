/* Guide for M188 (Landlock rule check).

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
  - From a terminal: `tools/check-file verus/medium/15_security_sandboxing_crypto_arithmetic/M188_landlock_access_check/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M188` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit problem.rs in place and restore it (tools/check-file runs
    only the problem, solution, guide and cheatsheet paths, not a scratch copy).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no rules, no prefixes, no `|`).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u8/u64/usize, Vec and v@,
structs, spec fn, proof fn), and Vec<Vec<u8>> with deep_view() as in M186.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Grant gives the user `uid` the permission bits `bits`.
pub struct Grant {
    pub uid: u32,
    pub bits: u64,
}

// common(gs, u): the bits that EVERY grant to u has, an AND fold that peels off the LAST grant.
// A grant to another user contributes all-ones, which leaves the AND unchanged.
pub open spec fn mask_of(g: Grant, u: u32) -> u64 {
    if g.uid == u { g.bits } else { 0xFFFF_FFFF_FFFF_FFFF }
}

pub open spec fn common(gs: Seq<Grant>, u: u32) -> u64
    decreases gs.len(),
{
    if gs.len() == 0 { 0xFFFF_FFFF_FFFF_FFFF } else { common(gs.drop_last(), u) & mask_of(gs.last(), u) }
}

// total(s): the sum of a byte sequence, also peeling off the last element.
pub open spec fn total(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { total(s.drop_last()) + s.last() }
}

// ==== Part R ==================================================================================

// R1 · `assert(v.deep_view()[k] == v[k]@);` changes the CONTEXT. For v: Vec<Vec<u8>>, entry k of
// the deep view and the view of the entry v[k] are equal sequences, but the verifier sees that
// only element by element, which an `==` written in an assert asks for. Exec `v[0] == u[0]`
// compares two components. When it returns true the verifier already links that to the deep
// views. When it returns false, "the deep views differ at 0" needs this fact first.
fn r1_entry(v: &Vec<Vec<u8>>, u: &Vec<Vec<u8>>) -> (b: bool)
    requires
        v.len() > 0,
        u.len() > 0,
    ensures
        b ==> v.deep_view()[0] == u.deep_view()[0],
        !b ==> v.deep_view()[0] != u.deep_view()[0],
{
    assert(v.deep_view()[0] == v[0]@);  // ◀ R1
    v[0] == u[0]
}

// R2 · loop isolation changes the CONTEXT inside a loop: a fact known just before the loop (here
// from an early `return false`) is NOT known in the body. Restate it as an invariant. It then
// keeps `v[k]` in bounds for every k < w.len().
fn r2_restate(v: &Vec<u8>, w: &Vec<u8>) -> (b: bool)
    ensures
        b ==> w.len() <= v.len(),
{
    if w.len() > v.len() {
        return false;
    }
    for k in 0..w.len()
        invariant
            w.len() <= v.len(),  // ◀ R2
    {
        let x = v[k];
        // ? assert(k < v.len());
    }
    true
}

// R3 · `ensures b == (forall|k| … ==> P(k))` changes the GOAL LIST: a `return false` must show a
// k where P fails (the counterexample: the current index, after the test), and the final
// `true` must show P everywhere. A loop that returns early at the first failure keeps the
// invariant "P holds below k"; at k = v.len() that is the forall.
fn r3_all_nonzero(v: &Vec<u8>) -> (b: bool)
    ensures
        b == (forall|k: int| 0 <= k < v.len() ==> v[k] != 0),
{
    for k in 0..v.len()
        invariant
            forall|j: int| 0 <= j < k ==> v[j] != 0,  // ◀ R3
    {
        if v[k] == 0 {
            return false;
        }
    }
    true
}

// R4 · `assert(s.take(i + 1).drop_last() =~= s.take(i));` changes the CONTEXT. A fold that peels
// off the last element (total here, common below) unfolds on s.take(i + 1) only once the
// verifier knows that this prefix without its last element is s.take(i). `=~=` makes it compare
// the two sequences element by element.
proof fn r4_take(s: Seq<u8>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        total(s.take(i + 1)) == total(s.take(i)) + s[i],
{
    assert(s.take(i + 1).drop_last() =~= s.take(i));  // ◀ R4
}

// R5 · `assert(F) by (bit_vector);` changes the CONTEXT: the default solver knows nothing about
// `& | ^ !` on machine integers, not even that ANDing all-ones or ORing 0 changes nothing. The
// bit-vector solver proves F at the fixed width (here u64), and F is known afterwards. It sees
// only F itself, so state the fact about the variable directly.
fn r5_bits(x: u64) -> (y: u64)
    ensures
        y == x & 0xFFFF_FFFF_FFFF_FFFF,
{
    // ? assert(x & 0xFFFF_FFFF_FFFF_FFFF == x);
    // ? assert(x | 0u64 == x);
    assert(x & 0xFFFF_FFFF_FFFF_FFFF == x) by (bit_vector);  // ◀ R5
    x
}

// R6 · `assert(s.take(s.len() as int) =~= s);` changes the CONTEXT. After a loop over all of s,
// the invariant talks about s.take(s.len()); the ensures talks about s. They are the same
// sequence, but a spec fn applied to them is equal only once `=~=` has said so.
proof fn r6_all(s: Seq<u8>)
    ensures
        total(s.take(s.len() as int)) == total(s),
{
    assert(s.take(s.len() as int) =~= s);  // ◀ R6
}

// R7 · `let g = &gs[i];` on a Vec of structs changes the CONTEXT: g is gs@[i], so in spec code
// g.uid and g.bits are gs@[i].uid and gs@[i].bits. Exec code reads the fields through g, and
// may pass a field by reference (`&g.name`) to another exec fn.
fn r7_field(gs: &Vec<Grant>, i: usize) -> (b: u64)
    requires
        i < gs.len(),
    ensures
        b == gs@[i as int].bits,
{
    let g = &gs[i];
    // ? assert(g.uid == gs@[i as int].uid);
    g.bits
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: the first index where two component lists of equal length differ (their
//   length if none does). The restated `requires` keeps u[k] in bounds (R2); the invariant
//   says every earlier component agrees (R3); R1's fact proves the difference at the return.
fn w1_first_diff(v: &Vec<Vec<u8>>, u: &Vec<Vec<u8>>) -> (r: usize)
    requires
        v.len() == u.len(),
    ensures
        r <= v.len(),
        forall|j: int| 0 <= j < r ==> v.deep_view()[j] == u.deep_view()[j],
        r < v.len() ==> v.deep_view()[r as int] != u.deep_view()[r as int],
{
    for k in 0..v.len()
        invariant
            v.len() == u.len(),  // ◀ W1
            forall|j: int| 0 <= j < k ==> v.deep_view()[j] == u.deep_view()[j],  // ◀ W1
    {
        assert(v.deep_view()[k as int] == v[k as int]@);  // ◀ W1
        if v[k] != u[k] {
            return k;
        }
    }
    v.len()
}

// W2 · R4 + R5 + R6 + R7: the bits every grant to u has, an AND fold with a running mask m.
//   invariant: m is the fold over the first i grants; body: unfold one grant (R4), read it
//   (R7), and in the other-user branch say that `& all-ones` keeps m (R5); after: R6.
fn w2_common(gs: &Vec<Grant>, u: u32) -> (m: u64)
    ensures
        m == common(gs@, u),
{
    let mut m: u64 = 0xFFFF_FFFF_FFFF_FFFF;
    for i in 0..gs.len()
        invariant
            m == common(gs@.take(i as int), u),  // ◀ W2
    {
        let g = &gs[i];
        assert(gs@.take(i + 1).drop_last() =~= gs@.take(i as int));  // ◀ W2
        if g.uid == u {
            m = m & g.bits;
        } else {
            assert(m & 0xFFFF_FFFF_FFFF_FFFF == m) by (bit_vector);  // ◀ W2
        }
    }
    assert(gs@.take(gs.len() as int) =~= gs@);  // ◀ W2
    m
}

} // verus!
