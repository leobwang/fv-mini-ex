/* Guide for H132 (Stream compaction scatter is race-free).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition, a call's precondition or an invariant fails, the ✔/✘ tree under the
    error (--expand-errors) shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/19_gpu_kernels/H132_stream_compaction_scatter/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H132` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (spaces stripped from a byte
string and copied onto a tape, not kept elements scattered by a scan).
Assumed: Verus basics, M037 (a spec fn that peels off the last element, prefix =~=), M230 (a
struct with closed accessors changed only by one method, a ghost write counter split in two)
and H127 (#[verifier::loop_isolation(false)], proof blocks in a loop body).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A string of bytes s: Seq<u8>; the byte 32 is a space.
// nsp(s): how many spaces s has. Like most recursive spec fns on sequences it peels off the
// LAST byte.
pub open spec fn nsp(s: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { nsp(s.drop_last()) + if s.last() == 32 { 1nat } else { 0nat } }
}

// strip(s): s without its spaces, the other bytes in their order (vstd's Seq::filter).
pub open spec fn strip(s: Seq<u8>) -> Seq<u8> {
    s.filter(|b: u8| b != 32)
}

// A tape of cells that change only through one method, put. cells() (the bytes) and marks()
// (a ghost counter: how many times each cell was written) are closed: outside `mod tape` all
// that is known about them comes from put's `ensures`. ok() is open.
pub mod tape {
    use vstd::prelude::*;

    pub struct Tape {
        cells: Vec<u8>,
        marks: Ghost<Seq<nat>>,
    }

    impl Tape {
        pub closed spec fn cells(&self) -> Seq<u8> {
            self.cells@
        }

        pub closed spec fn marks(&self) -> Seq<nat> {
            self.marks@
        }

        pub open spec fn ok(&self) -> bool {
            self.cells().len() == self.marks().len()
        }

        pub fn put(&mut self, i: usize, v: u8)
            requires
                old(self).ok(),
                i < old(self).cells().len(),
            ensures
                final(self).ok(),
                final(self).cells() == old(self).cells().update(i as int, v),
                final(self).marks() == old(self).marks().update(i as int, old(self).marks()[i as int] + 1),
        {
            self.cells.set(i, v);
            self.marks = Ghost(self.marks@.update(i as int, self.marks@[i as int] + 1));
        }
    }
}

use tape::Tape;

// ==== Part R ==================================================================================

// R1 · `reveal(Seq::filter);` changes the CONTEXT: filter is opaque, so its body is unknown until
// this line. From here to the end of the block, s.filter(p) unfolds one level: the filter of
// s.drop_last(), with s.last() pushed when p(s.last()). Without it only vstd's default facts
// about filter are known: filter(p).len() <= s.len(), every entry of the filter satisfies p,
// and every element of s that satisfies p is contained in it.
proof fn r1_reveal(s: Seq<u8>)
    requires
        s.len() > 0,
    ensures
        strip(s) == if s.last() != 32 { strip(s.drop_last()).push(s.last()) } else { strip(s.drop_last()) },
{
    // ? assert(strip(s).len() <= s.len());
    reveal(Seq::filter);  // ◀ R1
}

// R2 · `assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i));` changes the CONTEXT (M037
// R6). A spec fn that peels off the last element unfolds on the prefix s[0..i+1) to a fact about
// that prefix's drop_last(); `=~=` (element by element) tells the solver that this is s[0..i).
proof fn r2_prefix(s: Seq<u8>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        nsp(s.subrange(0, i + 1)) == nsp(s.subrange(0, i)) + if s[i] == 32 { 1nat } else { 0nat },
{
    assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i));  // ◀ R2
}

// R3 · a recursive call on `s.drop_last()` in a proof fn with `decreases s.len()` changes the
// CONTEXT: it is the induction hypothesis, the lemma's ensures for the shorter sequence. The
// decreases clause makes Verus check that s.drop_last() is shorter (the call sits under
// s.len() > 0). The spec fn unfolds one level by itself; the call supplies the rest.
proof fn r3_induct(s: Seq<u8>)
    ensures
        nsp(s) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        // ? assert(nsp(s.drop_last()) <= s.drop_last().len());
        r3_induct(s.drop_last());  // ◀ R3
    }
}

// R4 · an induction on the distance between two prefix ends, `decreases j - i`, changes the
// CONTEXT the same way: the recursive call at the end j - 1 is the hypothesis for the shorter
// distance, and a one-element lemma (R2) at j - 1 moves it to the end j. The spec fn does not
// unfold on s[0..j) by itself, since s[0..j) is not written as something's drop_last().
proof fn r4_gap(s: Seq<u8>, i: int, j: int)
    requires
        0 <= i <= j <= s.len(),
    ensures
        nsp(s.subrange(0, j)) <= nsp(s.subrange(0, i)) + (j - i),
    decreases j - i,
{
    if i < j {
        r4_gap(s, i, j - 1);  // ◀ R4
        r2_prefix(s, j - 1);  // ◀ R4
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: strip of the prefix s[0..i+1), from strip of s[0..i). Both steps are needed: the
// reveal unfolds filter on s[0..i+1), and the =~= makes its drop_last() the shorter prefix.
proof fn w1_strip_step(s: Seq<u8>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        strip(s.subrange(0, i + 1)) == if s[i] != 32 { strip(s.subrange(0, i)).push(s[i]) } else { strip(s.subrange(0, i)) },
{
    reveal(Seq::filter);  // ◀ W1
    assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i));  // ◀ W1
}

// W2 · R1 + R3: every byte is either kept by strip or counted by nsp. An induction on s.drop_last()
// in which the filter must unfold, so the reveal comes first.
proof fn w2_split(s: Seq<u8>)
    ensures
        strip(s).len() + nsp(s) == s.len(),
    decreases s.len(),
{
    reveal(Seq::filter);  // ◀ W2
    if s.len() > 0 {
        w2_split(s.drop_last());  // ◀ W2
    }
}

// W3 · W1 + M230's split: copy the non-space bytes of src onto a tape, in order, with a cursor j.
// The tape is as long as src. After i bytes the cells written so far are exactly 0 .. j-1, where
// j is the length of strip(src[0..i)), and they hold strip(src[0..i)): the write counter splits
// at j, not at i. A proof block calls W1 at i, which says what strip of the next prefix is. After
// the loop the prefix src[0..n) must be seen to be src@. Why put's index j is inside the tape:
// j is the length of a filter of src[0..i), which vstd's default facts bound by i < n.
#[verifier::loop_isolation(false)]
fn w3_strip_copy(src: &Vec<u8>, t: &mut Tape)
    requires
        old(t).ok(),
        old(t).cells().len() == src.len(),
        forall|k: int| 0 <= k < src.len() ==> old(t).marks()[k] == 0,
    ensures
        forall|k: int| 0 <= k < strip(src@).len() ==> final(t).cells()[k] == strip(src@)[k],
        forall|k: int| 0 <= k < src.len() ==> final(t).marks()[k] == if k < strip(src@).len() { 1nat } else { 0nat },
{
    let n = src.len();
    let mut i: usize = 0;
    let mut j: usize = 0;
    while i < n
        invariant
            i <= n,
            j == strip(src@.subrange(0, i as int)).len(),  // ◀ W3
            t.ok(),
            t.cells().len() == n,
            forall|k: int| 0 <= k < n ==> t.marks()[k] == if k < j { 1nat } else { 0nat },  // ◀ W3
            forall|k: int| 0 <= k < j ==> t.cells()[k] == strip(src@.subrange(0, i as int))[k],  // ◀ W3
        decreases n - i,
    {
        proof {
            w1_strip_step(src@, i as int);  // ◀ W3
        }
        // ? assert(j <= i);
        if src[i] != 32 {
            t.put(j, src[i]);
            j = j + 1;
        }
        i = i + 1;
    }
    assert(src@.subrange(0, n as int) =~= src@);  // ◀ W3
}

} // verus!
