/* Guide for M157 (Read a record through the slot directory).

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
  - From a terminal: `tools/check-file verus/medium/13_storage_engines/M157_slotted_page_get/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M157` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a one-byte table, no slotted page).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u8/usize, Vec and v@,
Vec::new/push, spec fn, forall).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// be16(s, k): the two bytes s[k], s[k + 1] read BIG-endian (high byte first) as one number.
spec fn be16(s: Seq<u8>, k: int) -> int {
    256 * s[k] + s[k + 1]
}

// A table t of 64 bytes. t[0] = n is the number of entries; entry k (k < n) is the one byte
// ent(t, k) = t[1 + k], a position in t. good(t): the n entries fit after byte 0, and every entry
// points past them and inside t.
spec fn ent(t: Seq<u8>, k: int) -> int {
    t[1 + k] as int
}

spec fn good(t: Seq<u8>) -> bool {
    &&& t.len() == 64
    &&& 1 + t[0] <= 64
    &&& forall|k: int| 0 <= k < t[0] ==> 1 + t[0] <= #[trigger] ent(t, k) < 64
}

// ==== Part R ==================================================================================

// R1 · widening before arithmetic changes the GOAL: exec `+` and `*` on u8 must stay below 256,
// which two bytes added need not. `p[k] as usize` is exact (the byte's value, still < 256), and
// in usize `256 * hi + lo` cannot overflow. The result then equals the spec formula over int.
fn r1_be16(p: &Vec<u8>, k: usize) -> (r: usize)
    requires
        k + 1 < p.len(),
    ensures
        r == be16(p@, k as int),
{
    // ? let bad: u8 = p[k] + p[k + 1];
    256 * (p[k] as usize) + p[k + 1] as usize
}

// R2 · a bound from the header changes the CONTEXT with no step of yours: the verifier does
// linear arithmetic by itself, so from k < t[0] and 1 + t[0] <= 64 (in good) it gets
// 1 + k < 64 == t.len(), and the read t[1 + k] is in bounds. Drop `k < t[0]` and it is not.
fn r2_entry(t: &Vec<u8>, k: u8) -> (e: u8)
    requires
        good(t@),
        k < t[0],  // ◀ R2
    ensures
        e == ent(t@, k as int),
{
    // ? assert(1 + k < t.len());
    t[1 + k as usize]
}

// R3 · `assert(… ent(t@, k as int) …);` changes the CONTEXT: a forall in the context (here inside
// good) is used only at terms that match its trigger, `#[trigger] ent(t, k)`. Reading the byte
// t[1 + k] in exec code never writes the term ent(t@, k), so the forall stays unused. One assert
// that mentions ent(t@, k as int) instantiates it at k: that conjunct is proved, and the whole
// instance (here also ent(t@, k) < 64) is known afterwards.
fn r3_trigger(t: &Vec<u8>, k: u8) -> (b: u8)
    requires
        good(t@),
        k < t[0],
    ensures
        b == t[t[1 + k] as int],
{
    let e = t[1 + k as usize] as usize;
    // ? assert(e < 64);
    assert(1 + t[0] <= ent(t@, k as int));  // ◀ R3
    t[e]
}

// R4 · loop isolation changes the CONTEXT inside a loop: what was known before the loop (the
// requires, and facts about locals such as n == t[0]) is NOT known in the body. Restate in the
// invariant the fact the body needs, here n < t.len(); it holds trivially on entry.
fn r4_restate(t: &Vec<u8>) -> (w: Vec<u8>)
    requires
        t.len() == 64,
        t[0] < 64,
{
    let n = t[0] as usize;
    let mut w: Vec<u8> = Vec::new();
    for j in 0..n
        invariant
            n < t.len(),  // ◀ R4
    {
        w.push(t[j + 1]);
    }
    w
}

// R5 · `w@ == v@.subrange(0, j as int)` as a loop invariant changes the GOAL LIST: "w holds the
// first j bytes of v". After `w.push(v[j])`, w@ is the old w@ with v[j] appended, which equals
// v@.subrange(0, j + 1); an `==` between sequences in an invariant is proved element by element,
// so no step is needed for that. At j = n the invariant is the postcondition.
fn r5_copy_prefix(v: &Vec<u8>, n: usize) -> (w: Vec<u8>)
    requires
        n <= v.len(),
    ensures
        w@ == v@.subrange(0, n as int),
{
    let mut w: Vec<u8> = Vec::new();
    for j in 0..n
        invariant
            n <= v.len(),
            w@ == v@.subrange(0, j as int),  // ◀ R5
    {
        w.push(v[j]);
        // ? assert(w@ == v@.subrange(0, j + 1));
    }
    w
}

// ==== Part W ==================================================================================

// W1 · R3 + R4 + R5: copy the bytes of t from entry k's position to the end of t.
//   before the loop: name ent(t@, k) so good's forall gives e < 64 (R3);
//   invariants: t's length restated (R4) and "w holds t[e .. j)" (R5, starting at e, not 0).
fn w1_copy_tail(t: &Vec<u8>, k: u8) -> (w: Vec<u8>)
    requires
        good(t@),
        k < t[0],
    ensures
        w@ == t@.subrange(ent(t@, k as int), 64),
{
    let e = t[1 + k as usize] as usize;
    assert(1 + t[0] <= ent(t@, k as int));  // ◀ W1
    let mut w: Vec<u8> = Vec::new();
    for j in e..64
        invariant
            t.len() == 64,  // ◀ W1
            w@ == t@.subrange(e as int, j as int),  // ◀ W1
    {
        w.push(t[j]);
    }
    w
}

} // verus!
