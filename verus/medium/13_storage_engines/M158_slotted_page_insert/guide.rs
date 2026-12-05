/* Guide for M158 (Insert a record into a slotted page).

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
  - From a terminal: `tools/check-file verus/medium/13_storage_engines/M158_slotted_page_insert/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M158` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a 32-byte bucket of one-byte
pointers, no slotted page).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u8/u16/usize, Vec and v@,
v.set, spec fn, forall), and `&mut` parameters with old(v) / final(v) as in E116.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// be16(s, k): the two bytes s[k], s[k + 1] read BIG-endian (high byte first) as one number.
spec fn be16(s: Seq<u8>, k: int) -> int {
    256 * s[k] + s[k + 1]
}

// A bucket b of 32 bytes. b[0] = cnt is the number of pointers and b[1] = low is the lowest byte
// in use by data, which grows down from 32. Pointer k (k < cnt) is the one byte ptr(b, k) =
// b[2 + k], a position in b. fine(b): the pointers end at or below low <= 32, and every pointer
// points into the data area [low, 32).
spec fn ptr(b: Seq<u8>, k: int) -> int {
    b[2 + k] as int
}

spec fn fine(b: Seq<u8>) -> bool {
    &&& b.len() == 32
    &&& 2 + b[0] <= b[1] <= 32
    &&& forall|k: int| 0 <= k < b[0] ==> b[1] <= #[trigger] ptr(b, k) < 32
}

// ==== Part R ==================================================================================

// R1 · `(x % 256) as u8` changes the CONTEXT: x % 256 is below 256, so the cast keeps its value
// and the byte written is known. A bare `x as u8` has an unknown value whenever x might be 256 or
// more ("value may be out of range of the target type"), so nothing about the byte is known.
// Big-endian: the high byte x / 256 goes first, at k.
fn r1_put_be16(p: &mut Vec<u8>, k: usize, x: u16)
    requires
        k + 1 < old(p).len(),
    ensures
        final(p).len() == old(p).len(),
        be16(final(p)@, k as int) == x,
        forall|i: int| 0 <= i < old(p).len() && i != k && i != k + 1 ==> final(p)[i] == old(p)[i],  // ◀ R2
{
    p.set(k, (x / 256) as u8);
    p.set(k + 1, (x % 256) as u8);
    // ? p.set(k + 1, x as u8);
}

// R2 · a FRAME CLAUSE in a writer's ensures (the line marked R2 above: "every other byte is
// unchanged") changes the CONTEXT at each call: after a call the caller knows only what the
// callee's ensures say, so without it every byte of p is unknown afterwards. With it, writing a
// second field keeps the first one.
fn r2_two_fields(p: &mut Vec<u8>)
    requires
        old(p).len() == 8,
    ensures
        be16(final(p)@, 0) == 300,
        be16(final(p)@, 2) == 7,
{
    r1_put_be16(p, 0, 300);
    r1_put_be16(p, 2, 7);
}

// R3 · writing a range in place, `v.set(a + j, w[j])` in a loop, keeps the invariant "the bytes
// written so far are right": forall|k: int| 0 <= k < j ==> v[a + k] == w[k]. A set changes one
// byte, so the earlier k keep theirs. The loop also forgets the requires (loop isolation): restate
// the bound a + n <= v.len() that keeps v[a + j] in range. At j = n the forall gives the subrange
// `==` in the ensures with no further step: a `==` between sequences written in an ensures is
// proved element by element.
fn r3_fill(v: &mut Vec<u8>, a: usize, w: &Vec<u8>)
    requires
        a + w.len() <= old(v).len(),
    ensures
        final(v).len() == old(v).len(),
        final(v)@.subrange(a as int, a + w.len()) == w@,
{
    let n = w.len();
    for j in 0..n
        invariant
            n == w.len(),
            v.len() == old(v).len(),
            a + n <= v.len(),  // ◀ R3
            forall|k: int| 0 <= k < j ==> v[a + k] == w[k],  // ◀ R3
    {
        v.set(a + j, w[j]);
        // ? assert(v[a + j] == w[j as int]);
    }
}

// R4 · `old(v)` in a loop invariant changes the GOAL LIST: it names v as it was when the function
// was called, so the loop can carry a frame invariant "every byte outside the part written so
// far still has its old value". Without it, after the loop the verifier knows nothing about the
// bytes the loop did not write: a loop forgets what it changed except what its invariant says.
fn r4_fill_frame(v: &mut Vec<u8>, a: usize, w: &Vec<u8>)
    requires
        a + w.len() <= old(v).len(),
    ensures
        final(v).len() == old(v).len(),
        forall|k: int| 0 <= k < a ==> final(v)[k] == old(v)[k],
{
    let n = w.len();
    for j in 0..n
        invariant
            n == w.len(),
            v.len() == old(v).len(),
            a + n <= v.len(),
            forall|k: int| 0 <= k < v.len() && !(a <= k < a + j) ==> v[k] == old(v)[k],  // ◀ R4
    {
        v.set(a + j, w[j]);
    }
}

// R5 · `assert forall|k: int| P(k) implies Q(k) by { … }` changes the GOAL: to prove Q(k) for an
// arbitrary k with P(k) known, which is the forall inside fine(final(b)). Inside the block the
// verifier still uses old(b)'s forall only at terms that match its trigger, and the goal Q(k)
// mentions ptr(b@, k), the NEW bucket. One assert that mentions ptr(old(b)@, k) fires the old
// forall at k; then ptr(b@, k) == ptr(old(b)@, k) (byte 2 + k was not written) finishes it.
fn r5_lower(b: &mut Vec<u8>, x: u8)
    requires
        fine(old(b)@),
        2 + old(b)[0] <= x <= old(b)[1],
    ensures
        fine(final(b)@),
{
    b.set(1, x);
    // ? assert(fine(b@));
    assert forall|k: int| 0 <= k < b[0] implies b[1] <= #[trigger] ptr(b@, k) < 32 by {
        assert(old(b)[1] <= ptr(old(b)@, k));  // ◀ R5
    }
}

// ==== Part W ==================================================================================

// W1 · R5 with a case split: append pointer x to the bucket. The new forall has one more
//   index than the old: for k < cnt it comes from the old forall (fire it as in R5); for k == cnt
//   it is the new pointer x, known from the set. An `if` inside the `by` block separates them,
//   because the old forall says nothing at k == cnt.
fn w1_push_ptr(b: &mut Vec<u8>, x: u8)
    requires
        fine(old(b)@),
        2 + old(b)[0] + 1 <= old(b)[1] <= x < 32,
    ensures
        fine(final(b)@),
        final(b)[0] == old(b)[0] + 1,
        ptr(final(b)@, old(b)[0] as int) == x,
{
    let c = b[0];
    b.set(2 + c as usize, x);
    b.set(0, c + 1);
    assert forall|k: int| 0 <= k < b[0] implies b[1] <= #[trigger] ptr(b@, k) < 32 by {
        // ? assert(old(b)[1] <= ptr(old(b)@, k));
        if k < c {
            assert(old(b)[1] <= ptr(old(b)@, k));  // ◀ W1
        }
    }
}

} // verus!
