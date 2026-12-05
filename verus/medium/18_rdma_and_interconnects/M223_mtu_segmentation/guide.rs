/* Guide for M223 (Segment a WRITE into MTU packets).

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
  - From a terminal: `tools/check-file verus/medium/18_rdma_and_interconnects/M223_mtu_segmentation/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M223` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (ribbon strips, line marks and
a 16-bit odometer; nothing about the network).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, loop
isolation, u32, Vec and v@, spec fn).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A strip cut from a ribbon: where it starts and how wide it is, in mm.
struct Strip {
    start: u32,
    width: u32,
}

// The mark of a line in a paragraph of n lines: the last line is Final (also when n == 1), the
// first of several is Lead, and the others are Inner.
enum Mark {
    Lead,
    Inner,
    Final,
}

spec fn mark_at(k: int, n: int) -> Mark {
    if k == n - 1 {
        Mark::Final
    } else if k == 0 {
        Mark::Lead
    } else {
        Mark::Inner
    }
}

// A 16-bit odometer: s steps on from the reading p, it reads (p + s) mod 2^16.
spec fn odo(p: int, s: int) -> int {
    (p + s) % 0x1_0000
}

// ==== Part R ==================================================================================

// R1 · `v.push(S { f: e, .. })` of a struct literal changes the CONTEXT: afterwards v@ is the
// old v@ with that value appended, so v[old length].f == e for every field, v.len() grew by one,
// and every earlier entry (and each of its fields) is unchanged.
fn r1_push() -> (v: Vec<Strip>)
    ensures
        v.len() == 2,
        v[1].start == 30,
        v[1].width == 20,
{
    let mut v: Vec<Strip> = Vec::new();
    v.push(Strip { start: 0, width: 30 });
    v.push(Strip { start: 30, width: 20 });  // ◀ R1
    // ? assert(v[0].start + v[0].width == v[1].start);
    v
}

// R2 · `decreases e` on a `while` loop changes the GOAL LIST: each pass must make e smaller and
// keep it >= 0. A step of w shrinks the measure only if w > 0, and the `requires` that says so is
// not known inside the loop (loop isolation): restate it as an invariant.
fn r2_steps(total: u32, w: u32) -> (r: u32)
    requires
        w > 0,
    ensures
        r <= w,
{
    let mut left = total;
    while left > w
        invariant
            left <= total,
            w > 0,  // ◀ R2
        decreases left,
    {
        left = left - w;
    }
    left
}

// R3 · the negated guard after `while c` changes the CONTEXT: here total - cut <= w. The guard is
// exec code, so `total - cut` adds an underflow goal at every test; the invariant cut < total
// discharges it and also keeps the remainder total - cut at least 1.
fn r3_rest(total: u32, w: u32) -> (r: u32)
    requires
        w > 0,
        total >= 1,
    ensures
        1 <= r <= w,
{
    let mut cut: u32 = 0;
    while total - cut > w
        invariant
            w > 0,
            cut < total,  // ◀ R3
        decreases total - cut,
    {
        cut = cut + w;
    }
    // ? assert(total - cut <= w);
    total - cut
}

// R4 · the invariant "the last strip ends at the cursor" changes the CONTEXT: it carries
// contiguity. The next strip starts at pos, so the new pair (last, new) is adjacent only if the
// verifier knows where the last one ended. An invariant about every adjacent pair cannot say it.
fn r4_strips(total: u32, w: u32) -> (v: Vec<Strip>)
    requires
        w > 0,
    ensures
        forall|k: int| 0 <= k < v.len() - 1 ==> v[k + 1].start == v[k].start + v[k].width,
{
    let mut v: Vec<Strip> = Vec::new();
    let mut pos: u32 = 0;
    while total - pos >= w
        invariant
            w > 0,
            pos <= total,
            v.len() > 0 ==> v[v.len() - 1].start + v[v.len() - 1].width == pos,  // ◀ R4
            forall|k: int| 0 <= k < v.len() - 1 ==> v[k + 1].start == v[k].start + v[k].width,
        decreases total - pos,
    {
        v.push(Strip { start: pos, width: w });
        pos = pos + w;
    }
    v
}

// R5 · `assert(F) by (bit_vector)` changes the CONTEXT: the bit-vector solver proves F, about
// fixed-width values, and afterwards F is known. The ordinary solver gives `&` no arithmetic
// meaning, so `(x + 1) & 0xFFFF` is an unknown u32 without it. Inside the bit_vector assert,
// write the sum as `add(x, 1u32)` (the u32 sum): `x + 1` there is an int, which has no `&`.
fn r5_tick(x: u32) -> (r: u32)
    requires
        x < 0x1_0000,
    ensures
        r as int == odo(x as int, 1),
{
    // ? assert(((x + 1) & 0xFFFF) as int == odo(x as int, 1)) by (bit_vector);
    assert((add(x, 1u32) & 0xFFFF) as int == odo(x as int, 1)) by (bit_vector);  // ◀ R5
    (x + 1) & 0xFFFF
}

// R6 · when the ensures depends on the final length (mark_at(k, n)), a loop that has not pushed
// the last entry yet keeps the form for "not the last one": Lead at 0, Inner after. The entry
// pushed after the loop is the last one; the spec fn then gives every entry its mark.
fn r6_marks(n: usize) -> (v: Vec<Mark>)
    requires
        n >= 1,
    ensures
        v.len() == n,
        forall|k: int| 0 <= k < n ==> v[k] == mark_at(k, n as int),
{
    let mut v: Vec<Mark> = Vec::new();
    while v.len() + 1 < n
        invariant
            v.len() < n,
            forall|k: int| 0 <= k < v.len() ==> v[k] == (if k == 0 { Mark::Lead } else { Mark::Inner }),  // ◀ R6
        decreases n - v.len(),
    {
        let m = if v.len() == 0 { Mark::Lead } else { Mark::Inner };
        v.push(m);
    }
    v.push(Mark::Final);
    v
}

// ==== Part W ==================================================================================

// W1 · R5 + a counter tied to the length: stamp n labels with the odometer readings from t0 on.
// The invariant t == odo(t0, v.len()) says which reading goes on the next label; the mask step
// (R5) keeps it after the push. The modular step odo(t0, k + 1) == (odo(t0, k) + 1) % 2^16 needs
// no help: the modulus is a literal.
fn w1_stamps(t0: u32, n: usize) -> (v: Vec<u32>)
    requires
        t0 < 0x1_0000,
    ensures
        v.len() == n,
        forall|k: int| 0 <= k < n ==> v[k] == odo(t0 as int, k),
{
    let mut v: Vec<u32> = Vec::new();
    let mut t: u32 = t0;
    while v.len() < n
        invariant
            v.len() <= n,
            t == odo(t0 as int, v.len() as int),  // ◀ W1
            forall|k: int| 0 <= k < v.len() ==> v[k] == odo(t0 as int, k),
        decreases n - v.len(),
    {
        v.push(t);
        assert((add(t, 1u32) & 0xFFFF) as int == odo(t as int, 1)) by (bit_vector);  // ◀ W1
        t = (t + 1) & 0xFFFF;
    }
    v
}

// W2 · R2 + R3 + R4 + R1: cut a ribbon of length total into strips of width w and one last strip
// with the rest (1 to w mm). The loop cuts while more than w mm are left (R3), so the last strip
// is cut after the loop, at pos, and contiguity reaches it through R4's invariant.
fn w2_cut(total: u32, w: u32) -> (v: Vec<Strip>)
    requires
        w > 0,
        total >= 1,
    ensures
        v.len() > 0,
        forall|k: int| 0 <= k < v.len() - 1 ==> v[k + 1].start == v[k].start + v[k].width,
        1 <= v[v.len() - 1].width,
        v[v.len() - 1].start + v[v.len() - 1].width == total,
{
    let mut v: Vec<Strip> = Vec::new();
    let mut pos: u32 = 0;
    while total - pos > w
        invariant
            w > 0,
            pos < total,  // ◀ W2
            v.len() > 0 ==> v[v.len() - 1].start + v[v.len() - 1].width == pos,  // ◀ W2
            forall|k: int| 0 <= k < v.len() - 1 ==> v[k + 1].start == v[k].start + v[k].width,
        decreases total - pos,
    {
        v.push(Strip { start: pos, width: w });
        pos = pos + w;
    }
    v.push(Strip { start: pos, width: total - pos });
    v
}

} // verus!
