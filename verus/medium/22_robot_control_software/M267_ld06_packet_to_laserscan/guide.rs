/* Guide for M267 (LD06 LiDAR packet into LaserScan bins).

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
  - From a terminal: `tools/check-file verus/medium/22_robot_control_software/M267_ld06_packet_to_laserscan/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M267` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on an object that is not the exercise's (a one-item message).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u8/u16/u32, Vec and v@,
recursive spec fn, int arithmetic in spec code).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// tagged(s): the message s has at least 3 bytes and starts with the tag 7, 9.
spec fn tagged(s: Seq<u8>) -> bool {
    &&& s.len() >= 3
    &&& s[0] == 7
    &&& s[1] == 9
}

// centi(s, at): a decimal number in hundredths, stored in two bytes: whole part, then hundredths.
spec fn centi(s: Seq<u8>, at: int) -> int {
    100 * s[at] + s[at + 1]
}

// Ten shelves. Item s[j] goes to shelf s[j] % 10 and replaces what was there. shelf(s, init, k, n)
// is what shelf k holds after the first n items, when it held init before.
spec fn shelf(s: Seq<u8>, init: u8, k: int, n: int) -> u8
    decreases n,
{
    if n <= 0 {
        init
    } else if s[n - 1] % 10 == k {
        s[n - 1]
    } else {
        shelf(s, init, k, n - 1)
    }
}

// ==== Part R ==================================================================================

// R1 · an index `s[i]` into a slice adds the goal i < s.len() to the GOAL LIST. In exec `A || B`,
// B is checked knowing !A, so a length test on the left protects the reads on its right. After
// `if bad { return false; }` the CONTEXT has !bad: here, everything `tagged` asks for.
fn r1_tag(s: &[u8]) -> (ok: bool)
    ensures
        ok <==> tagged(s@),
{
    // ? if s[0] != 7 || s.len() < 3 { return false; }
    if s.len() < 3 || s[0] != 7 || s[1] != 9 {
        return false;  // ◀ R1
    }
    // ? assert(tagged(s@));
    true
}

// R2 · a helper fn for a two-byte field. Its `requires` put both bytes in bounds. Its `ensures` is
// all that a call adds to the CONTEXT: it ties the exec result to the spec function on s@. Each
// byte is widened before the `*`, which would overflow in u8.
fn r2_centi(s: &[u8], i: usize) -> (r: u16)
    requires
        i + 1 < s.len(),  // ◀ R2
    ensures r == centi(s@, i as int),  // ◀ R2
{
    // ? let bad: u8 = 100 * s[i] + s[i + 1];
    100 * (s[i] as u16) + s[i + 1] as u16
}

fn r2_call(s: &[u8]) -> (r: u16)
    requires
        s.len() == 4,
    ensures
        r == centi(s@, 2),
{
    // ? let bad = r2_centi(s, 3);
    r2_centi(s, 2)
}

// R3 · the way round a circle, always upwards. On a dial of 200 positions, going up from `from` to
// `to` takes (to - from + 200) % 200 positions, also when it passes 0. In exec code each partial
// result adds a range goal to the GOAL LIST: add 200 before subtracting, in a type that holds 399.
fn r3_way(from: u8, to: u8) -> (d: u16)
    requires
        from < 200,  // ◀ R3
        to < 200,
    ensures
        d == (to - from + 200) % 200,
{
    // ? let bad: u8 = to - from;
    // ? let bad: u8 = to + 200 - from;
    let d = (to as u16 + 200 - from as u16) % 200;
    // ? assert(from <= to ==> d == to - from);
    // ? assert(from > to ==> d == to + 200 - from);
    d
}

// R4 · the overflow goal of a product of two variables. The verifier does not multiply the bounds
// of the factors by itself. `by (nonlinear_arith)` proves the bound from its own `requires` alone,
// and afterwards the bound is in the CONTEXT.
fn r4_volume(rate: u32, minutes: u32) -> (v: u32)
    requires
        rate < 5000,
        minutes <= 60,
    ensures
        v == rate * minutes / 7,
{
    // ? assert(rate * minutes < 5000 * 61) by (nonlinear_arith);
    // ? assert(rate * minutes < 5000 * 61) by (nonlinear_arith) requires rate < 5000;
    assert(rate * minutes < 5000 * 61) by (nonlinear_arith) requires rate < 5000, minutes <= 60;  // ◀ R4
    rate * minutes / 7
}

// R5 · loop isolation: inside a loop the CONTEXT has only the invariant and the loop's range. What
// the code before the loop computed or tested is gone, even about variables that never change. An
// invariant such as `q == x / 3` brings back what the variable means.
fn r5_known(x: u32, s: &[u8]) -> (c: u32)
    ensures
        c <= 8,
{
    if s.len() < 8 {
        return 0;
    }
    let q = x / 3;
    let mut c: u32 = 0;
    for i in 0..8usize
        invariant
            s.len() >= 8,  // ◀ R5
            q == x / 3,  // ◀ R5
            c <= i,
    {
        let y = s[i];
        assert(3 * q <= x);
        if y == 0 {
            c = c + 1;
        }
    }
    c
}

// R6 · a write `v[i] = x` changes the CONTEXT: v@ is the old v@ with entry i replaced, so the
// length and every other entry are the same. A loop that writes v forgets all of v, even its
// length, except what the invariant says.
fn r6_zero_front(v: &mut Vec<u8>)
    requires
        old(v).len() == 10,
    ensures
        final(v).len() == 10,
        forall|k: int| 4 <= k < 10 ==> final(v)[k] == old(v)[k],
{
    for i in 0..4usize
        invariant
            v.len() == 10,  // ◀ R6
            forall|k: int| 4 <= k < 10 ==> v[k] == old(v)[k],  // ◀ R6
    {
        v[i] = 0;
        // ? assert(v[i as int] == 0);
        // ? assert(v[9] == old(v)[9]);
    }
}

// R7 · a loop that updates one entry per pass, against a recursive spec for EACH entry. The
// invariant is a forall over all entries: "entry k is right for the first i items". It changes the
// GOAL LIST: one pass must give the same for i + 1. For the entry written and for the others, the
// verifier unfolds the spec function by one item itself. old(v) is v before the loop.
fn r7_stock(s: &[u8], v: &mut Vec<u8>)
    requires
        old(v).len() == 10,
    ensures
        final(v).len() == 10,
        forall|k: int| 0 <= k < 10 ==> final(v)[k] == shelf(s@, old(v)[k], k, s.len() as int),
{
    for i in 0..s.len()
        invariant
            v.len() == 10,
            forall|k: int| 0 <= k < 10 ==> v[k] == shelf(s@, old(v)[k], k, i as int),  // ◀ R7
    {
        let k = (s[i] % 10) as usize;
        v[k] = s[i];  // ◀ R7
        // ? assert(v[k as int] == shelf(s@, old(v)[k as int], k as int, i + 1));
        // ? assert(forall|j: int| 0 <= j < 10 && j != k ==> v[j] == shelf(s@, old(v)[j], j, i as int));
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R6: check a message, then apply it, or leave v alone. The third byte of a tagged
// message is one item for the ten shelves. Rejecting before the first write makes "v is unchanged"
// hold at `return false` with no proof.
fn w1_apply(s: &[u8], v: &mut Vec<u8>) -> (ok: bool)
    requires
        old(v).len() == 10,
    ensures
        ok <==> tagged(s@),
        ok ==> final(v)@ == old(v)@.update((s[2] % 10) as int, s[2]),
        !ok ==> final(v)@ == old(v)@,
{
    // ? v[0] = 0;
    if s.len() < 3 || s[0] != 7 || s[1] != 9 {
        return false;  // ◀ W1
    }
    let k = (s[2] % 10) as usize;
    v[k] = s[2];  // ◀ W1
    true
}

} // verus!
