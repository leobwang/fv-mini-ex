/* Guide for M170 (TCP options are well formed).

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
  - From a terminal: `tools/check-file verus/medium/14_packet_processing_and_networking/M170_tcp_options_walk/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M170` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (length-prefixed records: no
option kinds, no separate length byte, no early end).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, u8/usize,
slices and b@, spec fn, proof fn, Seq::subrange).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// nz(s) = every byte of s is nonzero. It looks at the FIRST byte and recurses on the SUFFIX
// s.subrange(1, s.len()): the rest of the sequence after that byte.
pub open spec fn nz(s: Seq<u8>) -> bool
    decreases s.len(),
{
    if s.len() == 0 { true } else { s[0] != 0 && nz(s.subrange(1, s.len() as int)) }
}

// recs(s) = s is a run of length-prefixed records: a length byte l, then l data bytes, then the
// next record, ending exactly at the end of s. It recurses on the suffix after the first record,
// s.subrange(s[0] + 1, s.len()): how far it skips depends on the data (used in Part W).
pub open spec fn recs(s: Seq<u8>) -> bool
    decreases s.len(),
{
    if s.len() == 0 { true } else { s[0] + 1 <= s.len() && recs(s.subrange(s[0] + 1, s.len() as int)) }
}

// ==== Part R ==================================================================================

// R1 · a recursive spec fn on a suffix, applied to a suffix, changes the CONTEXT only through
// `=~=`. Unfolding nz(s.subrange(i, n)) one level produces nz(s.subrange(i, n).subrange(1, n - i)),
// a suffix of a suffix. That this is the suffix s.subrange(i + 1, n) is true, but the verifier
// does not see it inside a function argument: `=~=` makes it compare the two element by element,
// and afterwards the two nz terms are the same.
proof fn r1_suffix_step(s: Seq<u8>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        nz(s.subrange(i, s.len() as int)) == (s[i] != 0 && nz(s.subrange(i + 1, s.len() as int))),
{
    // ? assert(s.subrange(i, s.len() as int)[0] == s[i]);
    assert(s.subrange(i, s.len() as int).subrange(1, s.len() - i) =~= s.subrange(i + 1, s.len() as int));  // ◀ R1
}

// R2 · a loop that checks a recursive predicate left to right keeps the invariant
// `p(v@) == p(v@.subrange(i, n))`: the answer for the whole buffer is the answer for the part not
// yet read. It changes the GOAL LIST: at i == 0 the suffix must be known to be v@ itself, which
// again needs `=~=` (otherwise "invariant not satisfied before loop"); at an early `return false`
// one unfolding of p on the suffix decides the answer; after the loop the suffix is empty.
fn r2_all_nonzero(v: &[u8]) -> (r: bool)
    ensures
        r == nz(v@),
{
    let n = v.len();
    let mut i: usize = 0;
    assert(v@.subrange(0, n as int) =~= v@);  // ◀ R2
    while i < n
        invariant
            n == v.len(),
            i <= n,
            nz(v@) == nz(v@.subrange(i as int, n as int)),  // ◀ R2
        decreases n - i,
    {
        if v[i] == 0 {
            // ? assert(!nz(v@.subrange(i as int, n as int)));
            return false;
        }
        assert(v@.subrange(i as int, n as int).subrange(1, n - i) =~= v@.subrange(i + 1, n as int));  // R1's step
        i = i + 1;
    }
    // ? assert(nz(v@.subrange(i as int, n as int)));
    true
}

// R3 · a cursor that jumps by a length read from the data, i = i + l, changes the GOAL LIST.
// `decreases n - i` needs l >= 1 on every pass that goes round again, so a zero length must leave
// the loop. `i <= n` needs l <= n - i. Write that test as `l > n - i` (i <= n is known, so the
// subtraction is safe): `i + l > n` overflows when i is close to usize::MAX.
fn r3_jumps(v: &[u8]) -> (j: usize)
    ensures
        j <= v.len(),
{
    let n = v.len();
    let mut i: usize = 0;
    while i < n
        invariant
            n == v.len(),
            i <= n,
        decreases n - i,
    {
        let l = v[i] as usize;
        if l == 0 { return i; }  // ◀ R3
        // ? if i + l > n { return i; }
        if l > n - i { return i; }  // ◀ R3
        i = i + l;
    }
    i
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: check recs over all of v. The record at i is l = v[i] + 1 bytes long (at
// least 1, so the measure shrinks without a zero test).
//   before the loop: the suffix at 0 is v@ (R2);
//   invariants: n == v.len() restated, i <= n, and recs(v@) == recs(suffix at i) (R2);
//   in the body: reject a record that runs past the end, with the overflow-safe test (R3);
//   connect the suffix of the suffix to the suffix at i + l (R1), then jump.
fn w1_records(v: &[u8]) -> (r: bool)
    ensures
        r == recs(v@),
{
    let n = v.len();
    let mut i: usize = 0;
    assert(v@.subrange(0, n as int) =~= v@);  // ◀ W1
    while i < n
        invariant
            n == v.len(),
            i <= n,  // ◀ W1
            recs(v@) == recs(v@.subrange(i as int, n as int)),  // ◀ W1
        decreases n - i,
    {
        let l = v[i] as usize + 1;
        // ? if v[i] == 7 { return false; }
        if l > n - i {
            return false;
        }
        assert(v@.subrange(i as int, n as int).subrange(l as int, n - i) =~= v@.subrange(i + l, n as int));  // ◀ W1
        i = i + l;
    }
    true
}

} // verus!
