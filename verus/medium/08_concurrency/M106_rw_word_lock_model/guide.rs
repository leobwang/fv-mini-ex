/* Guide for M106 (Reader-writer lock on one atomic word).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet).
  - When a postcondition fails, the ✔/✘ tree under the error (--expand-errors) shows which part the
    verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/08_concurrency/M106_rw_word_lock_model/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M106` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no lock, no counting).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, recursive spec fns, assert, forall, Seq
with s[i], s.len(), s.last()).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// total(v) = v[0] + v[1] + ... It peels off the LAST element: total(v) is defined from
// total(v.drop_last()), where v.drop_last() is v without its last element.
spec fn total(v: Seq<nat>) -> nat
    decreases v.len(),
{
    if v.len() == 0 { 0 } else { total(v.drop_last()) + v.last() }
}

// A pool of memory pages: `free` pages are unused, and worker k holds held[k] pages.
pub struct Pool {
    pub free: int,
    pub held: Seq<nat>,
}

// Worker k takes two pages.
spec fn grab(p: Pool, q: Pool, k: int) -> bool {
    &&& p.free >= 2
    &&& q.free == p.free - 2
    &&& q.held == p.held.update(k, p.held[k] + 2)
}

// Worker k gives back every page it holds.
spec fn give_back(p: Pool, q: Pool, k: int) -> bool {
    &&& q.free == p.free + p.held[k]
    &&& q.held == p.held.update(k, 0)
}

// One action of worker k turns the pool p into the pool q.
spec fn acts(p: Pool, q: Pool, k: int) -> bool {
    &&& 0 <= k < p.held.len()
    &&& (grab(p, q, k) || give_back(p, q, k))
}

// The pool's invariant: no page is lost or invented.
spec fn balanced(p: Pool, cap: int) -> bool {
    &&& p.free >= 0
    &&& p.free + total(p.held) == cap
}

// ==== Part R ==================================================================================

// R1 · a proof fn that calls itself (induction) changes the CONTEXT: the call is a lemma call, so
// its `ensures` is known for the shorter sequence. `decreases` adds the goal that the argument
// really is smaller. The verifier never does an induction by itself.
proof fn r1_induction(v: Seq<nat>)
    requires
        forall|k: int| 0 <= k < v.len() ==> v[k] == 3,
    ensures
        total(v) == 3 * v.len(),
    decreases v.len(),
{
    if v.len() > 0 {
        // ? assert(forall|k: int| 0 <= k < v.drop_last().len() ==> v.drop_last()[k] == 3);
        // ? assert(total(v.drop_last()) == 3 * (v.len() - 1));
        r1_induction(v.drop_last());  // ◀ R1
    }
}

// R2 · `assert(a =~= b);` changes the CONTEXT: it compares two sequences element by element, and
// afterwards a == b is known. Here: an update of the last element disappears in drop_last.
proof fn r2_update_last(v: Seq<nat>, y: nat)
    requires
        v.len() > 0,
    ensures
        total(v.update(v.len() - 1, y)) == total(v) - v.last() + y,
{
    // ? assert(v.update(v.len() - 1, y).last() == y);
    assert(v.update(v.len() - 1, y).drop_last() =~= v.drop_last());  // ◀ R2
}

// R3 · the same construct for an update further left: drop_last and update can change places, so
// the shorter sequence is again an update, of v.drop_last().
proof fn r3_update_earlier(v: Seq<nat>, k: int, y: nat)
    requires
        0 <= k < v.len() - 1,
    ensures
        total(v.update(k, y)) == total(v.drop_last().update(k, y)) + v.last(),
{
    // ? assert(v.update(k, y).last() == v.last());
    assert(v.update(k, y).drop_last() =~= v.drop_last().update(k, y));  // ◀ R3
}

// R4 · a step relation in `requires` changes the CONTEXT: the verifier knows that one of the actions
// happened, not which one. A fact that every action gives is known without a case split.
proof fn r4_some_action(p: Pool, q: Pool, k: int)
    requires
        acts(p, q, k),
{
    // ? assert(q.held == p.held.update(k, q.held[k]));
    // ? assert(q.held == p.held.update(k, 0));
    // ? assert(grab(p, q, k) ==> q.held[k] == p.held[k] + 2);
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: what one update does to the total. If k is the last index, unfolding is
// enough (R2). Otherwise the update sits in the shorter sequence (R3), and the call for that
// sequence gives its total (R1).
proof fn w1_total_update(v: Seq<nat>, k: int, y: nat)
    requires
        0 <= k < v.len(),
    ensures
        total(v.update(k, y)) == total(v) - v[k] + y,
    decreases v.len(),
{
    if k == v.len() - 1 {
        assert(v.update(k, y).drop_last() =~= v.drop_last());  // ◀ W1
    } else {
        assert(v.update(k, y).drop_last() =~= v.drop_last().update(k, y));  // ◀ W1
        w1_total_update(v.drop_last(), k, y);  // ◀ W1
    }
}

// W2 · R4 + W1: every action keeps the invariant. One lemma call serves both actions, because its
// new value is read from the next state: q.held[k].
proof fn w2_acts_keeps_balanced(p: Pool, q: Pool, k: int, cap: int)
    requires
        balanced(p, cap),
        acts(p, q, k),
    ensures
        balanced(q, cap),
{
    // ? assert(total(q.held) == total(p.held) - p.held[k] + q.held[k]);
    // ? w1_total_update(p.held, k, 0); assert(balanced(q, cap));
    w1_total_update(p.held, k, q.held[k]);  // ◀ W2
}

// W3 · W1 twice: from a bound on the total to a bound on one entry. total(..) is a nat, so it is
// >= 0 also after entries are set to 0: whatever the updates removed was part of the total.
proof fn w3_two_entries(v: Seq<nat>, i: int, j: int)
    requires
        0 <= i < v.len(),
        0 <= j < v.len(),
        i != j,
        total(v) <= 5,
        v[i] == 3,
    ensures
        v[j] <= 2,
{
    w1_total_update(v, i, 0);  // ◀ W3
    // ? assert(total(v) >= 3);
    // ? assert(v.update(i, 0)[j] == v[j]);
    // ? assert(v[j] <= 2);
    w1_total_update(v.update(i, 0), j, 0);  // ◀ W3
}

} // verus!
