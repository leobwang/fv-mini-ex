/* Guide for M091 (Carve a raw region into pages).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or precondition fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/07_ghost_and_tracked_resources/M091_carve_region_into_pages/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M091` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no pages, no 4096, no carving
into a Seq).
Assumed: Verus basics (proof fn, requires/ensures, Seq and Set in specs, recursive fns with
decreases as in E008) and E071, M086, M087 (tracked values, `let tracked`, proof fns that move
tracked values).
*/
use vstd::prelude::*;
use vstd::raw_ptr::{PointsToRaw, Provenance};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A PointsToRaw is a tracked permission for a set of byte addresses, p.dom(), all inside one
// allocation, p.provenance(). Both are uninterpreted: only the ensures of empty, split and join
// say anything about them. `p.is_range(b, len)` (open) means p.dom() is exactly [b, b + len).
// The guide's region is a 100-byte record at address b: a 16-byte head, then an 84-byte body.
// Blank permissions (empty domain, made by `PointsToRaw::empty(prov)`, entry R4) stand in where
// R2 and R3 need many tracked values.

// ==== Part R ==================================================================================

// R1 · `rec.split(Set::range(lo, hi))` changes the CONTEXT: it consumes rec and returns a pair,
// first the permission for exactly [lo, hi), then the permission for the rest of rec.dom(), both
// with rec's provenance. Its requires, [lo, hi) ⊆ rec.dom(), is a GOAL at the call.
proof fn r1_cut_head(tracked rec: PointsToRaw, b: int) -> (tracked r: (PointsToRaw, PointsToRaw))
    requires
        rec.is_range(b, 100),
    ensures
        r.0.is_range(b, 16),
        r.1.is_range(b + 16, 84),
        r.1.provenance() == rec.provenance(),
{
    let tracked r = rec.split(Set::range(b, b + 16));
    // ? assert(r.1.dom().contains(b + 16));
    // ? assert(r.1.dom().contains(b + 15));
    r
}

proof fn r1_overreach(tracked rec: PointsToRaw, b: int)
    requires
        rec.is_range(b, 100),
{
    // ? let tracked r = rec.split(Set::range(b + 90, b + 110));
}

// R2 · a tracked Seq changes the CONTEXT like a spec Seq. `Seq::tracked_empty()` is empty;
// `s.tracked_push(x)` (on a `let tracked mut s`) moves x in at the end, so s becomes old s.push(x);
// `s.tracked_pop()` (needs s.len() > 0) moves the last entry out and leaves old s minus its last.
// What was known about the entries stays known about the moved values.
proof fn r2_push(prov: Provenance) -> (tracked s: Seq<PointsToRaw>)
    ensures
        s.len() == 2,
        s[1].provenance() == prov,
{
    let tracked mut s = Seq::tracked_empty();
    s.tracked_push(PointsToRaw::empty(prov));
    s.tracked_push(PointsToRaw::empty(prov));  // ◀ R2
    s
}

proof fn r2_pop(tracked s: Seq<PointsToRaw>, b: int) -> (tracked last: PointsToRaw)
    requires
        s.len() == 3,
        forall|i: int| 0 <= i < 3 ==> (#[trigger] s[i]).is_range(b + i * 10, 10),
    ensures
        last.is_range(b + 20, 10),
{
    let tracked mut s = s;
    let tracked last = s.tracked_pop();
    // ? assert(s.len() == 2);
    last
}

// R3 · a recursive proof fn that returns a tracked value needs `decreases n` (just below its
// ensures) and calls itself on `(n - 1) as nat`. The recursive call changes the CONTEXT like any
// lemma call: its ensures at n - 1 are known, nothing else. So the ensures must state every fact
// the next level needs: here the length, which says where the pushed blank lands.
proof fn r3_blanks(prov: Provenance, n: nat) -> (tracked s: Seq<PointsToRaw>)
    ensures
        s.len() == n,  // ◀ R3
        forall|i: int| 0 <= i < n ==> (#[trigger] s[i]).provenance() == prov,
    decreases n,
{
    if n == 0 {
        Seq::tracked_empty()
    } else {
        let tracked mut s = r3_blanks(prov, (n - 1) as nat);
        s.tracked_push(PointsToRaw::empty(prov));
        s
    }
}

// R4 · `PointsToRaw::empty(prov)` changes the CONTEXT: a permission for no address at all, with
// any provenance you name. It is the only PointsToRaw you can make from nothing, and it is
// `is_range(b, 0)` for every b, since [b, b) is empty.
proof fn r4_blank(prov: Provenance, b: int) -> (tracked e: PointsToRaw)
    ensures
        e.is_range(b, 0),
        e.provenance() == prov,
{
    let tracked e = PointsToRaw::empty(prov);
    // ? assert(e.dom().contains(b));
    e
}

// R5 · `head.join(body)` changes the CONTEXT: one permission for head.dom() + body.dom() (the
// union), with head's provenance. Its requires, head.provenance() == body.provenance(), is a
// GOAL: only pieces of the same allocation join. Nothing else gives that fact, so a caller must
// know it, here from a requires.
proof fn r5_glue(
    tracked head: PointsToRaw,
    tracked body: PointsToRaw,
    b: int,
) -> (tracked rec: PointsToRaw)
    requires
        head.is_range(b, 16),
        body.is_range(b + 16, 84),
        head.provenance() == body.provenance(),  // ◀ R5
    ensures
        rec.is_range(b, 100),
{
    let tracked rec = head.join(body);
    // ? assert(rec.dom().contains(b + 50));
    rec
}

// ==== Part W ==================================================================================

// W1 · R3 + R1: drop the first k bytes of a region, one byte per level of recursion. Each level
// cuts one byte off the front (R1) and passes the rest down with the start moved by one; the
// byte is dropped (Verus allows that). The cut needs a byte to be there, so k <= len.
proof fn w1_skip(tracked p: PointsToRaw, b: int, len: nat, k: nat) -> (tracked rest: PointsToRaw)
    requires
        p.is_range(b, len as int),
        k <= len,  // ◀ W1
    ensures
        rest.is_range(b + k, len - k),
    decreases k,
{
    if k == 0 {
        p
    } else {
        let tracked (byte, q) = p.split(Set::range(b, b + 1));
        w1_skip(q, b + 1, (len - 1) as nat, (k - 1) as nat)
    }
}

// W2 · R1 + R5: move the boundary between head and body 16 bytes to the right. Cut the first 16
// bytes off body (R1) and join them onto head (R5). The join needs the two provenances equal.
proof fn w2_grow_head(
    tracked head: PointsToRaw,
    tracked body: PointsToRaw,
    b: int,
) -> (tracked r: (PointsToRaw, PointsToRaw))
    requires
        head.is_range(b, 16),
        body.is_range(b + 16, 84),
        head.provenance() == body.provenance(),  // ◀ W2
    ensures
        r.0.is_range(b, 32),
        r.1.is_range(b + 32, 68),
{
    let tracked (front, rest) = body.split(Set::range(b + 16, b + 32));
    let tracked head2 = head.join(front);
    (head2, rest)
}

} // verus!
