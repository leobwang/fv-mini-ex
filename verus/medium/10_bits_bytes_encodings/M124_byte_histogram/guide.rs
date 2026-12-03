/* Guide for M124 (Byte histogram).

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
  - From a terminal: `tools/check-file verus/medium/10_bits_bytes_encodings/M124_byte_histogram/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M124` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no counts, no histogram).
Assumed: Verus basics (fn, requires/ensures, while and for loops with invariants, u8/u64/usize,
Vec and v@, Vec::new/push, spec fn, proof fn).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// seen(s, x) = does the byte x occur in s? Like the exercise's spec fn it peels off the LAST
// element: seen(s) is defined from seen(s.drop_last()).
pub open spec fn seen(s: Seq<u8>, x: u8) -> bool
    decreases s.len(),
{
    if s.len() == 0 { false } else { seen(s.drop_last(), x) || s.last() == x }
}

// ==== Part R ==================================================================================

// R1 · `vec![x; n]` changes the CONTEXT: afterwards the Vec has length n and every entry is x,
// that is h.len() == n and h[k] == x for every 0 <= k < n.
fn r1_filled(n: usize) -> (h: Vec<u32>)
    ensures
        h.len() == n,
        forall|k: int| 0 <= k < n ==> h[k] == 7,
{
    let mut h: Vec<u32> = Vec::new();
    h = vec![7u32; n];  // ◀ R1
    // ? assert(h@ =~= Seq::new(n as nat, |k: int| 7u32));
    h
}

// R2 · a byte used as an index, with `h.len() == 256` in the invariant, changes the GOAL LIST:
// the invariant becomes a goal at loop entry and after each pass, and a fact inside the body.
// `v[i] as usize` is below 256, and the verifier knows that by itself (a u8 is at most 255).
// Indexing a Vec of 256 entries with it then needs h.len() == 256 to be KNOWN there. A loop that
// changes h forgets everything about h, its length included, so the length goes into the invariant.
fn r2_mark(v: &Vec<u8>) -> (h: Vec<bool>)
    ensures
        h.len() == 256,
{
    let mut h: Vec<bool> = vec![false; 256];
    for i in 0..v.len()
        invariant
            h.len() == 256,  // ◀ R2
    {
        let b = v[i] as usize;
        // ? assert(b < 256);
        h.set(b, true);
    }
    h
}

// R3 · read, then write: `let c = h[b]; h.set(b, c + 1);` changes the CONTEXT: afterwards h@ is
// the old h@ with position b replaced by c + 1, and every other position is unchanged. Reading
// first gives the old value a name; `set` requires b < h.len(), and `c + 1` is an exec `+` with
// its own overflow goal.
fn r3_bump(h: &mut Vec<u64>, b: usize)
    requires
        b < old(h).len(),
        old(h)[b as int] < 1000,
    ensures
        final(h).len() == old(h).len(),
        final(h)[b as int] == old(h)[b as int] + 1,
        forall|k: int| 0 <= k < old(h).len() && k != b ==> final(h)[k] == old(h)[k],
{
    let c = h[b];
    h.set(b, c + 1);  // ◀ R3
    // ? assert(h@ == old(h)@.update(b as int, (c + 1) as u64));
}

// R4 · a per-bucket invariant `forall|b: int| 0 <= b < n ==> P(h[b], b)` changes the GOAL LIST:
// it talks about every bucket at once. A pass changes one bucket only: for that bucket the pass
// must re-establish P, and every other bucket keeps P because `set` left it unchanged (R3).
// Here P is a BOUND, t[b] <= i: a bucket grows by at most 1 per pass, so it is at most the number
// of passes so far, and `c + 1` is safe.
// The table here is t, and its buckets are the 16 values of a byte's high nibble, w[i] / 16.
fn r4_bound(w: &Vec<u8>) -> (t: Vec<u64>)
    ensures
        t.len() == 16,
        forall|b: int| 0 <= b < 16 ==> t[b] <= w.len(),
{
    let mut t: Vec<u64> = vec![0u64; 16];
    for i in 0..w.len()
        invariant
            t.len() == 16,
            forall|b: int| 0 <= b < 16 ==> t[b] <= i,  // ◀ R4
    {
        let b = (w[i] / 16) as usize;
        let c = t[b];
        // ? assert(c < w.len());
        t.set(b, c + 1);
    }
    t
}

// R5 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` changes the CONTEXT. To
// unfold seen(s.subrange(0, k + 1), x) one element, the verifier needs "the longer prefix without
// its last element is the shorter prefix". It does not see that by itself: `=~=` makes it compare
// the two sequences element by element (extensionality), and afterwards the unfolding works.
proof fn r5_unfold(s: Seq<u8>, k: int, x: u8)
    requires
        0 <= k < s.len(),
    ensures
        seen(s.subrange(0, k + 1), x) == (seen(s.subrange(0, k), x) || s[k] == x),
{
    assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));  // ◀ R5
}

// R6 · `assert(s.subrange(0, s.len() as int) =~= s);` changes the CONTEXT: the prefix of full
// length IS s. After a loop the invariant speaks of v@.subrange(0, v.len()), and the postcondition
// of v@; this step connects the two.
proof fn r6_whole(s: Seq<u8>, x: u8)
    requires
        seen(s.subrange(0, s.len() as int), x),
    ensures
        seen(s, x),
{
    assert(s.subrange(0, s.len() as int) =~= s);  // ◀ R6
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4 + R5 + R6: mark which bytes occur in v, in a table of 256 booleans.
//   start: 256 falses (R1); invariant: the length (R2) and, for every bucket b at once (R4),
//   h[b] says whether b occurs in the scanned part; body: unfold seen one element (R5), then set
//   the bucket of v[i] (R2, R3); after the loop: the scanned part is all of v (R6).
fn w1_mark_seen(v: &Vec<u8>) -> (h: Vec<bool>)
    ensures
        h.len() == 256,
        forall|b: int| 0 <= b < 256 ==> h[b] == seen(v@, b as u8),
{
    let mut h: Vec<bool> = vec![false; 256];
    for i in 0..v.len()
        invariant
            h.len() == 256,
            forall|b: int| 0 <= b < 256 ==> h[b] == seen(v@.subrange(0, i as int), b as u8),  // ◀ W1
    {
        assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));  // ◀ W1
        let b = v[i] as usize;
        h.set(b, true);
    }
    // ? assert(h[0] == seen(v@, 0u8));
    assert(v@.subrange(0, v.len() as int) =~= v@);  // ◀ W1
    h
}

} // verus!
