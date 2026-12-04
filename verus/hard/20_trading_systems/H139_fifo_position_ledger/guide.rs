/* Guide for H139 (FIFO position ledger: the books balance).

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
  - From a terminal: `tools/check-file verus/hard/20_trading_systems/H139_fifo_position_ledger/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H139` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a playlist of track lengths,
never lots, prices or cash).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, u32/u64,
Vec and v@, spec fn, proof fn), and from M037 the drop_last unfolding step.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A playlist: v[i] is the length of track i in seconds, first track first.
// total(s) = s[0] + ... + s[s.len() - 1]. Like the sums in the exercise it peels off the LAST
// element: total(s) is defined from total(s.drop_last()).
spec fn total(s: Seq<u32>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { total(s.drop_last()) + s.last() }
}

// scaled(s, m) = s[0] * m + ... : every length times m (also peeling the last element).
spec fn scaled(s: Seq<u32>, m: int) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { scaled(s.drop_last(), m) + s.last() * m }
}

// skip(s, k) = s without its first k tracks. It peels off the FIRST element.
spec fn skip(s: Seq<u32>, k: int) -> Seq<u32>
    decreases s.len(),
{
    if s.len() == 0 || k <= 0 { s } else { skip(s.subrange(1, s.len() as int), k - 1) }
}

// ==== Part R ==================================================================================

// R1 · `assert(x * y <= K) by (nonlinear_arith);` changes the CONTEXT, so an exec product's
// OVERFLOW goal can be proved. The verifier does not multiply bounds by itself: from x, y < 2^32
// it does not conclude x * y < 2^64, even in i128, whose range is far larger.
fn r1_area(w: u32, h: u32) -> (a: i128)
    ensures
        a == w * h,
{
    // ? assert(w * h <= 0xFFFF_FFFE_0000_0001);
    assert(w * h <= 0xFFFF_FFFE_0000_0001) by (nonlinear_arith);  // ◀ R1
    (w as i128) * (h as i128)
}

// R2 · an induction lemma that peels the FRONT of a last-element sum changes the CONTEXT where it
// is called: total(s) == s[0] + total(rest), with rest = s.subrange(1, len). The definition only
// says how total(s) relates to total(s.drop_last()), so the lemma recurses on s.drop_last() and
// then says that "drop the first, then the last" is "drop the last, then the first" (=~=). For
// one element, the two =~= in the else branch say that both short sides are empty.
proof fn r2_total_front(s: Seq<u32>)
    requires
        s.len() > 0,
    ensures
        total(s) == s[0] + total(s.subrange(1, s.len() as int)),
    decreases s.len(),
{
    if s.len() > 1 {
        r2_total_front(s.drop_last());  // ◀ R2
        assert(s.drop_last().subrange(1, s.len() - 1) =~= s.subrange(1, s.len() as int).drop_last());  // ◀ R2
    } else {
        assert(s.drop_last() =~= Seq::<u32>::empty());  // ◀ R2
        assert(s.subrange(1, 1) =~= Seq::<u32>::empty());  // ◀ R2
    }
}

// R3 · a recursive sum has NO bound by itself, not even 0 <= total(s). A bound lemma proved by
// induction changes the CONTEXT where it is called. Write the bound as a variable times ONE
// literal (s.len() * 0xFFFF_FFFF), so its step is linear: a bound written as a variable times a
// product of two literals, s.len() * (0xFFFF_FFFF * 0xFFFF_FFFF), is a nonlinear term, and the
// same induction no longer proves it. Write 0xFFFF_FFFE_0000_0001 instead.
proof fn r3_total_bound(s: Seq<u32>)
    ensures
        0 <= total(s) <= s.len() * 0xFFFF_FFFF,
    decreases s.len(),
{
    if s.len() > 0 {
        r3_total_bound(s.drop_last());  // ◀ R3
    }
}

fn r3_room(v: &Vec<u32>, t: i64) -> (r: i64)
    requires
        v.len() <= 1000,
        t == total(v@),
    ensures
        r == 1000 * 0xFFFF_FFFF - total(v@),
{
    // ? assert(total(v@) >= 0);
    proof { r3_total_bound(v@); }  // ◀ R3
    1000 * 0xFFFF_FFFF - t
}

// R4 · `let ghost s0 = v@;` before a loop, with the invariant `f(v@, left) == f(s0, k)`, changes
// the GOAL LIST: "what is still to do, applied to what is left, gives the same final answer". It
// holds on entry (v@ == s0, left == k), one pass keeps it because f unfolds one step, and at
// left == 0 it is the postcondition. `v.remove(0)` makes v@ equal to old v@.subrange(1, len),
// which is how skip unfolds, so the pass needs no step.
fn r4_skip(v: &mut Vec<u32>, k: usize)
    requires
        k <= old(v).len(),
    ensures
        final(v)@ == skip(old(v)@, k as int),
{
    let ghost s0 = v@;
    let mut left = k;
    while left > 0
        invariant
            left <= v.len(),
            skip(v@, left as int) == skip(s0, k as int),  // ◀ R4
        decreases left,
    {
        v.remove(0);
        left = left - 1;
    }
    // ? assert(v@ == s0);
}

// R5 · `v.set(0, x)` changes the CONTEXT: v@ is the old v@ with entry 0 replaced
// (old.update(0, x)). The rest of v is unchanged entry by entry, but a spec fn applied to the
// rest, total(v@.subrange(1, n)), is a different term until `=~=` shows that the two tails are
// the same sequence.
fn r5_set_front(v: &mut Vec<u32>, x: u32)
    requires
        old(v).len() > 0,
    ensures
        final(v)[0] == x,
        total(final(v)@.subrange(1, final(v).len() as int)) == total(old(v)@.subrange(1, old(v).len() as int)),
{
    let ghost before = v@;
    v.set(0, x);
    // ? assert(total(v@.subrange(1, v.len() as int)) == total(before.subrange(1, before.len() as int)));
    assert(v@.subrange(1, v.len() as int) =~= before.subrange(1, before.len() as int));  // ◀ R5
}

// R6 · a nonlinear identity in the step of an induction changes the CONTEXT. After the recursive
// call the verifier knows scaled(rest, m) == total(rest) * m, but it does not multiply out
// (total(rest) + x) * m by itself: a product of two variables needs `by (nonlinear_arith)`.
proof fn r6_scaled(s: Seq<u32>, m: int)
    ensures
        scaled(s, m) == total(s) * m,
    decreases s.len(),
{
    if s.len() > 0 {
        r6_scaled(s.drop_last(), m);  // ◀ R6
        assert((total(s.drop_last()) + s.last()) * m == total(s.drop_last()) * m + s.last() * m) by (nonlinear_arith);  // ◀ R6
    }
}

// ==== Part W ==================================================================================

// W1 · R2 + R4: play the first k tracks and remove them, keeping a ghost count `played` of the
// seconds played. Invariants: R4's "what is left" invariant, and the conservation of time:
// seconds still queued plus seconds played is the starting total. To keep the second one, each
// pass calls R2's lemma on the current playlist before removing the front.
fn w1_play(v: &mut Vec<u32>, k: usize) -> (played: Ghost<int>)
    requires
        k <= old(v).len(),
    ensures
        final(v)@ == skip(old(v)@, k as int),
        total(final(v)@) + played@ == total(old(v)@),
{
    let ghost s0 = v@;
    let ghost mut p: int = 0;
    let mut left = k;
    while left > 0
        invariant
            left <= v.len(),
            skip(v@, left as int) == skip(s0, k as int),
            total(v@) + p == total(s0),  // ◀ W1
        decreases left,
    {
        proof { r2_total_front(v@); }  // ◀ W1
        proof { p = p + v@[0]; }
        v.remove(0);
        left = left - 1;
    }
    Ghost(p)
}

} // verus!
