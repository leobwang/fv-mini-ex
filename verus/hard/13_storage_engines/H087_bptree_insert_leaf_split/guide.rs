/* Guide for H087 (B+-tree insert with leaf split (height 2, fan-out 3)).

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
  - From a terminal: `tools/check-file verus/hard/13_storage_engines/H087_bptree_insert_leaf_split/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H087` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (sensor logs kept at several
sites, no tree).
Assumed: Verus basics and M161 (fn, requires/ensures, while loops with invariants and decreases,
tuples, Vec and v@, nested Vecs, spec fn, proof fn, forall/exists, assert forall, &mut with
old/final).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A log is a sequence of (sensor id, reading) pairs, oldest first. readings(s) is the latest
// reading of each sensor: a later pair for the same sensor overrides an earlier one. Like the
// exercise's maps it peels off the LAST pair.
spec fn readings(s: Seq<(u32, u32)>) -> Map<u32, u32>
    decreases s.len(),
{
    if s.len() == 0 {
        Map::empty()
    } else {
        readings(s.drop_last()).insert(s.last().0, s.last().1)
    }
}

// Several sites keep one log each. merged(sites) combines their readings, a later site
// overriding an earlier one.
spec fn merged(sites: Seq<Vec<(u32, u32)>>) -> Map<u32, u32>
    decreases sites.len(),
{
    if sites.len() == 0 {
        Map::empty()
    } else {
        merged(sites.drop_last()).union_prefer_right(readings(sites.last()@))
    }
}

struct Station {
    logs: Vec<Vec<(u32, u32)>>,
}

// rising(s): the values of s strictly increase.
spec fn rising(s: Seq<u32>) -> bool {
    forall|a: int, b: int| 0 <= a < b < s.len() ==> s[a] < s[b]
}

// ==== Part R ==================================================================================

// R1 · a recursive call `r1_ids_below(s.drop_last(), n, x);` inside the proof fn changes the
// CONTEXT: it is the induction hypothesis. The call's ensures, for the shorter log, become known;
// with readings unfolded one level (automatic: readings(s) appears in the goal) the goal for s
// follows. `decreases s.len()` makes Verus check that the call is on a shorter sequence.
proof fn r1_ids_below(s: Seq<(u32, u32)>, n: u32, x: u32)
    requires
        forall|j: int| 0 <= j < s.len() ==> s[j].0 < n,
    ensures
        readings(s).contains_key(x) ==> x < n,
    decreases s.len(),
{
    if s.len() > 0 {
        // ? assert(readings(s.drop_last()).contains_key(x) ==> x < n);
        r1_ids_below(s.drop_last(), n, x);  // ◀ R1
    }
}

// R2 · `assert(s2.drop_last() =~= s.drop_last().update(p, e));` changes the CONTEXT. readings(s2)
// unfolds to readings(s2.drop_last()) plus the last pair, but the recursive call speaks about
// s.drop_last().update(p, e). The two are the same sequence, and the verifier sees that only
// when `=~=` makes it compare them element by element. When p is the last index, the update
// falls off: s2.drop_last() is s.drop_last() itself.
proof fn r2_same_sensors(s: Seq<(u32, u32)>, p: int, w: u32)
    requires
        0 <= p < s.len(),
    ensures
        readings(s.update(p, (s[p].0, w))).dom() == readings(s).dom(),
    decreases s.len(),
{
    let s2 = s.update(p, (s[p].0, w));
    if p == s.len() - 1 {
        assert(s2.drop_last() =~= s.drop_last());  // ◀ R2
    } else {
        assert(s2.drop_last() =~= s.drop_last().update(p, (s[p].0, w)));  // ◀ R2
        r2_same_sensors(s.drop_last(), p, w);
    }
}

// R3 · a fact `!n.contains_key(x)` changes the GOAL: with it, m.insert(x, w) followed by the
// union with n is the same map as the union followed by insert(x, w). The equality of two
// maps written in an ensures is proved key by key; at the key x the two sides agree only when
// n has no value for x (otherwise n's value wins on the left and w on the right).
proof fn r3_commute(m: Map<u32, u32>, n: Map<u32, u32>, x: u32, w: u32)
    requires
        !n.contains_key(x),  // ◀ R3
    ensures
        m.insert(x, w).union_prefer_right(n) == m.union_prefer_right(n).insert(x, w),
{
    // ? assert(m.insert(x, w).union_prefer_right(n)[x] == w);
}

// R4 · `st.logs[i].insert(0, (x, w));` (also `.set(p, e)`, `.split_off(n)`, `.push(e)`) changes
// the CONTEXT: it mutates the inner Vec in place. Afterwards logs[i]@ is the old one with the
// change, every other inner Vec is unchanged, and logs.len() is unchanged.
fn r4_log_first(st: &mut Station, i: usize, x: u32, w: u32)
    requires
        i < old(st).logs.len(),
    ensures
        final(st).logs.len() == old(st).logs.len(),
        final(st).logs[i as int]@ == old(st).logs[i as int]@.insert(0, (x, w)),
        forall|j: int| 0 <= j < old(st).logs.len() && j != i ==> final(st).logs[j] == old(st).logs[j],
{
    st.logs[i].insert(0, (x, w));  // ◀ R4
    // ? assert(st.logs[i as int][0] == (x, w));
}

// R5 · `let back = v.split_off(3);` changes the CONTEXT: v keeps its first 3 entries,
// v@ == old v@.subrange(0, 3), and back holds the rest, back@ == old v@.subrange(3, len).
fn r5_keep_front(v: &mut Vec<u32>)
    requires
        old(v).len() == 5,
    ensures
        final(v)@ == old(v)@.subrange(0, 3),
{
    let ghost v0 = v@;
    let back = v.split_off(3);  // ◀ R5
    // ? assert(back@ == v0.subrange(3, 5));
}

// R6 · `let ghost v0 = v@;` (a snapshot) and a `Ghost(orig): Ghost<Seq<u32>>` parameter change the
// CONTEXT of a helper: the helper's requires and ensures can name a state that the caller had
// earlier. Ghost values are spec values: the helper's code never reads them. The caller takes
// the snapshot before it changes v and passes Ghost(v0).
fn r6_undo(v: &mut Vec<u32>, Ghost(orig): Ghost<Seq<u32>>)
    requires
        old(v)@ == orig.push(9),  // ◀ R6
    ensures
        final(v)@ == orig,
{
    v.pop();
}

fn r6_round_trip(v: &mut Vec<u32>)
    ensures
        final(v)@ == old(v)@,
{
    let ghost v0 = v@;
    v.push(9);
    // ? r6_undo(v, Ghost(v@));
    r6_undo(v, Ghost(v0));
}

// R7 · `assert(s[0] < s[2]);` changes the CONTEXT: it applies rising at the pair (0, 2). rising's
// forall fires only on terms s[a] and s[b] that are already in the proof. Here s[0] is not: lo's
// bound is a forall too, so nothing mentions s[0] until the assert does.
proof fn r7_strict(s: Seq<u32>, lo: u32)
    requires
        rising(s),
        s.len() == 4,
        forall|j: int| 0 <= j < 4 ==> lo <= #[trigger] s[j],
    ensures
        lo < s[2],
{
    assert(s[0] < s[2]);  // ◀ R7
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 on the outer sequence: replacing one site's log by a log with the same readings
//   keeps merged. Induction on sites (R1). Base case i == last: the update falls off with
//   drop_last; step: line up drop_last with the recursive call (R2).
proof fn w1_same_readings(sites: Seq<Vec<(u32, u32)>>, i: int, w: Vec<(u32, u32)>)
    requires
        0 <= i < sites.len(),
        readings(w@) == readings(sites[i]@),
    ensures
        merged(sites.update(i, w)) == merged(sites),
    decreases sites.len(),
{
    let s2 = sites.update(i, w);
    if i == sites.len() - 1 {
        assert(s2.drop_last() =~= sites.drop_last());  // ◀ W1
    } else {
        assert(s2.drop_last() =~= sites.drop_last().update(i, w));  // ◀ W1
        w1_same_readings(sites.drop_last(), i, w);  // ◀ W1
    }
}

// W2 · R4 + R5 + R6: cut site i's 4-pair log into two sites of 2 pairs each, the back half
//   inserted right after it. A snapshot (R6) names the log before the cut; split_off cuts it in
//   place (R4, R5); Vec::insert puts the back half at i + 1.
fn w2_cut_site(st: &mut Station, i: usize)
    requires
        i < old(st).logs.len(),
        old(st).logs[i as int].len() == 4,
    ensures
        final(st).logs.len() == old(st).logs.len() + 1,
        final(st).logs[i as int]@ + final(st).logs[i + 1]@ == old(st).logs[i as int]@,
{
    let ghost before = st.logs[i as int]@;
    let back = st.logs[i].split_off(2);
    st.logs.insert(i + 1, back);  // ◀ W2
    // ? assert(st.logs[i as int]@ + st.logs[i + 1]@ == before);
}

} // verus!
