/* Guide for M178 (Conntrack admits replies only after a handshake).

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
  - From a terminal: `tools/check-file verus/medium/14_packet_processing_and_networking/M178_conntrack_handshake_safety/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M178` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a switch over a trace of
integers: no connection states, no TCP events).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, recursive spec fns with decreases,
Seq and its operations s[k], s.len(), s.last(), s.drop_last(), exists and forall in spec code).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// lvl(s): a counter run over a trace of bools. Each `true` raises it by one, up to 2; each
// `false` leaves it. Like most folds over a trace it peels off the LAST event.
pub open spec fn lvl(s: Seq<bool>) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else if s.last() && lvl(s.drop_last()) < 2 {
        lvl(s.drop_last()) + 1
    } else {
        lvl(s.drop_last())
    }
}

// all_pos(s, lo, hi): every entry of s at positions lo .. hi-1 is positive.
pub open spec fn all_pos(s: Seq<int>, lo: int, hi: int) -> bool {
    forall|j: int| lo <= j < hi ==> #[trigger] s[j] > 0
}

// armed(s): a switch run over a trace of integers. An event 1 arms it, an event <= 0 disarms it,
// and any other event leaves it as it was.
pub open spec fn armed(s: Seq<int>) -> bool
    decreases s.len(),
{
    if s.len() == 0 {
        false
    } else if s.last() <= 0 {
        false
    } else if s.last() == 1 {
        true
    } else {
        armed(s.drop_last())
    }
}

// ==== Part R ==================================================================================

// R1 · a recursive call on s.drop_last(), under `decreases s.len()`, changes the CONTEXT: it is
// the induction hypothesis for the trace without its last event. The fold unfolds one level by
// itself (lvl(s) from lvl(s.drop_last())), but nothing is known about lvl(s.drop_last()) until the
// call adds the lemma's ensures for it.
proof fn r1_lvl_range(s: Seq<bool>)
    ensures
        0 <= lvl(s) <= 2,
    decreases s.len(),
{
    if s.len() > 0 {
        // ? assert(lvl(s) == lvl(s.drop_last()) || lvl(s) == lvl(s.drop_last()) + 1);
        r1_lvl_range(s.drop_last());  // ◀ R1
    }
}

// R2 · a STRONGER statement changes the GOAL LIST: one more clause to prove, and in exchange the
// recursive call hands back that clause for the shorter trace. "lvl(s) >= 2 ==> two trues" alone
// is not inductive: lvl reaches 2 from 1 on a `true`, and the induction hypothesis says nothing
// about level 1. The extra clause about level 1 is exactly the missing fact. (The positions found
// in s.drop_last() serve for s by themselves: s.drop_last()[i] unfolds to s[i].)
proof fn r2_strengthen(s: Seq<bool>)
    ensures
        lvl(s) >= 1 ==> exists|i: int| 0 <= i < s.len() && s[i],  // ◀ R2
        lvl(s) >= 2 ==> exists|i: int, j: int| 0 <= i < j < s.len() && s[i] && s[j],
    decreases s.len(),
{
    if s.len() > 0 {
        r2_strengthen(s.drop_last());
    }
}

// R3 · `assert(forall|j: int| 0 <= j < s.len() - 1 ==> #[trigger] s[j] == s.drop_last()[j]);`
// changes the CONTEXT. A forall fact about s.drop_last() fires only on terms s.drop_last()[j],
// while a goal about s produces terms s[j]. The verifier knows each entry of s.drop_last() once it
// sees that term, but it never builds the term from s[j]. This forall, triggered on s[j], does:
// at every s[j] the goal produces, it adds s.drop_last()[j], and the old fact fires.
proof fn r3_bridge(s: Seq<int>, lo: int)
    requires
        0 <= lo < s.len(),
        all_pos(s.drop_last(), lo, s.len() - 1),
        s.last() > 0,
    ensures
        all_pos(s, lo, s.len() as int),
{
    // ? assert(lo < s.len() - 1 ==> s.drop_last()[lo] == s[lo]);
    // ? assert(all_pos(s, lo, s.len() - 1));
    assert(forall|j: int| 0 <= j < s.len() - 1 ==> #[trigger] s[j] == s.drop_last()[j]);  // ◀ R3
}

// ==== Part W ==================================================================================

// W1 · R1 + R3, then the result at a prefix s.take(k): when the switch is armed after a trace,
// some event 1 armed it and every event since was positive. The induction hypothesis carries the
// position a by itself; the all_pos part needs R3's forall. At s.take(k) the same forall, over
// positions below k, carries all_pos from s.take(k) to s.
proof fn w1_armed_inv(s: Seq<int>)
    ensures
        armed(s) ==> exists|a: int| 0 <= a < s.len() && s[a] == 1 && all_pos(s, a, s.len() as int),
    decreases s.len(),
{
    if s.len() > 0 {
        w1_armed_inv(s.drop_last());  // ◀ W1
        assert(forall|j: int| 0 <= j < s.len() - 1 ==> #[trigger] s[j] == s.drop_last()[j]);  // ◀ W1
    }
}

proof fn w1_armed_at(s: Seq<int>, k: int)
    requires
        0 <= k <= s.len(),
        armed(s.take(k)),
    ensures
        exists|a: int| 0 <= a < k && s[a] == 1 && all_pos(s, a, k),
{
    // ? assert(s.take(k).len() == k);
    w1_armed_inv(s.take(k));  // ◀ W1
    assert(forall|j: int| 0 <= j < k ==> #[trigger] s[j] == s.take(k)[j]);  // ◀ W1
}

} // verus!
