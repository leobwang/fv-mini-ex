/* Guide for M033 (Count occurrences).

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
  - From a terminal: `tools/check-file verus/medium/03_vec_and_slice_algorithms/M033_count_occurrences/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M033` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a sum of bytes, not a count).
Assumed: Verus basics (fn, requires/ensures, for and while loops with invariants, usize/u64, Vec
and v@, spec fn, proof fn).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// total(s) = the sum of the bytes in s. Like most recursive spec fns on sequences it peels off the
// LAST element: total(s) is defined from total(s.drop_last()) and s.last().
pub open spec fn total(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { total(s.drop_last()) + s.last() }
}

// ==== Part R ==================================================================================

// R1 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` changes the CONTEXT. The
// verifier unfolds total(s.subrange(0, k + 1)) one level by itself, but into
// total(s.subrange(0, k + 1).drop_last()), and it does not see that this sequence IS the shorter
// prefix s.subrange(0, k). `=~=` makes it compare the two element by element (extensionality);
// afterwards they are known equal, so total of one is total of the other. (A plain `assert(a == b)`
// on two sequences also tries extensionality; what never happens by itself is the equality inside
// the spec call total(…), with no assert to ask for it.)
proof fn r1_unfold(s: Seq<u8>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        total(s.subrange(0, k + 1)) == total(s.subrange(0, k)) + s[k],
{
    // ? assert(s.subrange(0, k + 1).last() == s[k]);
    // ? assert(total(s.subrange(0, k + 1)) == total(s.subrange(0, k + 1).drop_last()) + s[k]);
    // ? assert(total(s.subrange(0, k + 1)) == total(s.subrange(0, k)) + s[k]);
    // ? assert(s.subrange(0, k + 1).drop_last() == s.subrange(0, k));
    assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));  // ◀ R1
}

// R2 · `assert(s.subrange(0, s.len() as int) =~= s);` changes the CONTEXT: the prefix of full length
// is the whole sequence. A loop over a prefix ends with a fact about s.subrange(0, s.len()), while
// the postcondition speaks of s; the verifier does not identify the two without this step.
proof fn r2_whole(s: Seq<u8>, n: int)
    requires
        total(s.subrange(0, s.len() as int)) == n,
    ensures
        total(s) == n,
{
    // ? assert(s.subrange(0, s.len() as int).len() == s.len());
    // ? assert(total(s) == n);
    assert(s.subrange(0, s.len() as int) =~= s);  // ◀ R2
}

// R3 · a counter that grows by at most 1 per pass needs the BOUND `c <= i` in the invariant. The
// exec `c + 1` adds an overflow goal; nothing else bounds c (the loop forgets everything not in the
// invariant), and from c <= i < v.len() the verifier gets c + 1 <= v.len(), which fits a usize.
fn r3_count_true(v: &Vec<bool>) -> (c: usize)
    ensures
        c <= v.len(),
{
    let mut c: usize = 0;
    for i in 0..v.len()
        invariant
            c <= i,  // ◀ R3
    {
        // ? assert(c < v.len());
        if v[i] {
            c = c + 1;
        }
    }
    c
}

// ==== Part W ==================================================================================

// W1 · R3 + R1 + R2: the sum of a Vec<u8> with a running total t: u64.
//   invariant: a bound for the `+` (R3's idea, here t <= i * 255, with v.len() <= 1000 restated
//   because the loop does not see `requires`), and t is the total of the scanned prefix;
//   in the body: unfold total one element (R1); after the loop: the scanned prefix is all of v (R2).
fn w1_total(v: &Vec<u8>) -> (t: u64)
    requires
        v.len() <= 1000,
    ensures
        t == total(v@),
{
    let mut t: u64 = 0;
    for i in 0..v.len()
        invariant
            v.len() <= 1000,
            t <= i * 255,  // ◀ W1
            t == total(v@.subrange(0, i as int)),  // ◀ W1
    {
        assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));  // ◀ W1
        t = t + v[i] as u64;
    }
    // ? assert(t == total(v@));
    assert(v@.subrange(0, v.len() as int) =~= v@);  // ◀ W1
    t
}

} // verus!
