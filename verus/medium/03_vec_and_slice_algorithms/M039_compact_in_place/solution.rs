// M039 | Remove a value in place | 10-15 min | &mut slice, s[i] = y, two pointers, unread-suffix frame, Seq-valued spec fn
// GOAL
//   Remove every x from the slice s in place: move the other elements to the front, in their
//   order, and return their number w. Here old(s) is s at entry and final(s) is s at exit;
//   remove_all(t, x) is the sequence t with every x left out. So final(s)[0..w) must be
//   remove_all(old(s), x); the cells from w on may hold anything (a stable `retain` that does
//   not truncate). A slice cannot grow, so the work happens inside s.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · compact
  1. Read the contract: remove_all peels off the LAST element of t, keeping it unless it is x.
     The ensures speak about final(s) and old(s); in the body `s` is the current value. A write
     s[i] = y keeps the slice's length (R1), and the cells from w on are free.
  2. A write index w: usize from 0, and one loop `for r in 0..s.len()` over the read index r.
     Each pass reads s[r]; when it is not x, it writes it at s[w] (R1) and moves w on.
  3. Invariants. The loop changes s, so it forgets s's length (R2). Writes trail the reads (R3),
     so the entries not read yet still hold their entry values (R4). The creative one says what
     the written part is:
       s.len() == old(s).len()                    the length                               R2
       w <= r                                     the write index trails the read index    R3
       the unread suffix:  forall|k: int| r <= k < s.len() ==> s[k] == old(s)[k]           R4
       the written prefix s@.subrange(0, w as int) is remove_all of the read prefix of
         old(s) (the third postcondition, with old(s)@ cut to the first r elements)       W2
  4. In the body, before the read: unfold remove_all on the read prefix one element (R5).
  5. After the loop the read prefix is all of old(s): make old(s)@.subrange(0, old(s).len()
     as int) into old(s)@ (R6).
  Checkpoints. Without the R5 step: "invariant not satisfied at end of loop body" on the
  written-prefix invariant. Without the R6 step: "postcondition not satisfied" on the third
  ensures. Without `w <= r`: "precondition not met: index in bounds for this access" on
  `s[w] = y`, "invariant not satisfied at end of loop body" on the unread suffix, and the
  second ensures fails. Without the unread suffix: "invariant not satisfied at end of loop
  body" on the written prefix. Without `s.len() == old(s).len()`: "index in bounds" on `s[r]`,
  and the first two ensures fail.
*/
// BEGIN SPEC
spec fn remove_all(t: Seq<u64>, x: u64) -> Seq<u64>
    decreases t.len(),
{
    if t.len() == 0 {
        Seq::empty()
    } else if t.last() == x {
        remove_all(t.drop_last(), x)
    } else {
        remove_all(t.drop_last(), x).push(t.last())
    }
}

fn compact(s: &mut [u64], x: u64) -> (w: usize)
    ensures
        final(s).len() == old(s).len(),
        w <= final(s).len(),
        final(s)@.subrange(0, w as int) == remove_all(old(s)@, x),
// END SPEC
{
    let mut w: usize = 0;
    for r in 0..s.len()
        invariant
            s.len() == old(s).len(),
            w <= r,
            s@.subrange(0, w as int) == remove_all(old(s)@.subrange(0, r as int), x),
            forall|k: int| r <= k < s.len() ==> s[k] == old(s)[k],
    {
        // WHY: remove_all peels off the last element; this lets it unfold on the longer prefix.
        assert(old(s)@.subrange(0, r + 1).drop_last() =~= old(s)@.subrange(0, r as int));
        let y = s[r];
        if y != x {
            s[w] = y;
            w = w + 1;
        }
    }
    assert(old(s)@.subrange(0, old(s).len() as int) =~= old(s)@);
    w
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two indices: the loop's r reads every entry once, and w is where the next kept entry goes
    (R3). A kept entry is copied down with `s[w] = y` (R1); an x is skipped.
H2. Invariant: the lengths (R2); w <= r (R3); the unread suffix [r, s.len()) unchanged (R4);
    and the written prefix s[0..w) equals remove_all of the read prefix old(s)[0..r). In the body
    unfold remove_all on old(s)@.subrange(0, r + 1) (R5); after the loop the read prefix is all
    of old(s) (R6).
H3. invariant s.len() == old(s).len(), w <= r,
        s@.subrange(0, w as int) == remove_all(old(s)@.subrange(0, r as int), x),
        forall|k: int| r <= k < s.len() ==> s[k] == old(s)[k],
    body: assert(old(s)@.subrange(0, r + 1).drop_last() =~= old(s)@.subrange(0, r as int));
    after the loop: assert(old(s)@.subrange(0, old(s).len() as int) =~= old(s)@);
*/
