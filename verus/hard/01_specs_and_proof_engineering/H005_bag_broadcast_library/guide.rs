/* Guide for H005 (A broadcast lemma library behind a closed count).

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
  - From a terminal: `tools/check-file verus/hard/01_specs_and_proof_engineering/H005_bag_broadcast_library/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H005` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no count, no clients).
Assumed: Verus basics (spec fn with decreases, proof fn, Seq with push, drop_last, subrange),
E031 (`broadcast use` of a vstd group), E068 (your own broadcast lemma in your own group), E078
(a broadcast lemma's statement and #[trigger], fired in a chain) and M002 (a closed spec fn behind
a module, used through exported lemmas).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Module tot exports total(s), the sum of the elements of s, as a CLOSED spec fn: outside tot its
// body is invisible. Like count in the exercise it peels off the LAST element. neg(s) negates every
// element (an open spec fn, so its body is visible everywhere). The module's exported group
// group_tot lists three broadcast lemmas; r3_total_last is exported but not in the group.
mod tot {
    use vstd::prelude::*;

    pub closed spec fn total(s: Seq<int>) -> int
        decreases s.len(),
    {
        if s.len() == 0 { 0 } else { total(s.drop_last()) + s.last() }
    }

    pub open spec fn neg(s: Seq<int>) -> Seq<int> {
        s.map_values(|v: int| -v)
    }

    pub broadcast proof fn lemma_total_empty()
        ensures
            #[trigger] total(Seq::<int>::empty()) == 0,
    {
    }

    pub broadcast proof fn lemma_total_push(s: Seq<int>, y: int)
        ensures
            #[trigger] total(s.push(y)) == total(s) + y,
    {
        assert(s.push(y).drop_last() =~= s);
    }

    // R3's lemma: it carries a `requires`.
    pub broadcast proof fn r3_total_last(s: Seq<int>)
        requires
            s.len() > 0,
        ensures
            #[trigger] total(s.drop_last()) == total(s) - s.last(),
    {
    }

    // R2 · a broadcast proof fn proved by induction changes nothing in how it is used: it calls
    // ITSELF, directly, on a shorter argument (the induction hypothesis), with `decreases` written
    // after its ensures. Its step is the usual one for a last-element spec fn: an =~= assert that
    // moves drop_last inside neg, so that total(neg(s)) unfolds onto total(neg(s.drop_last())).
    pub broadcast proof fn r2_total_neg(s: Seq<int>)
        ensures
            #[trigger] total(neg(s)) == -total(s),
        decreases s.len(),
    {
        if s.len() > 0 {
            // ? r2_total_neg(s);
            assert(neg(s).drop_last() =~= neg(s.drop_last()));  // ◀ R2
            r2_total_neg(s.drop_last());  // ◀ R2
        }
    }

    pub broadcast group group_tot {
        lemma_total_empty,
        lemma_total_push,
        r2_total_neg,
    }
}

use tot::{total, neg, group_tot};

// ==== Part R ==================================================================================

// R1 · a `pub closed spec fn` with a `pub broadcast group` of lemmas about it changes the CONTEXT
// outside the module: there total is a bare name, and the group, imported with the use line above
// and switched on by `broadcast use group_tot;`, is the only source of facts (the full path
// `broadcast use tot::group_tot;` works too). From that line on, every term
// that matches one of the group's triggers gets that lemma's fact. The goal below mentions
// total(E.push(4).push(5)) with E the empty sequence: push fires twice, then empty fires on
// total(E). `reveal` cannot open a closed body (the second probe does not compile).
proof fn r1_outside()
    ensures
        total(Seq::<int>::empty().push(4).push(5)) == 9,
{
    // ? assert(total(Seq::<int>::empty()) == 0);
    // ? reveal(total);
    broadcast use group_tot;  // ◀ R1
}

// R2 (the lemma is r2_total_neg in module tot, above). Used from outside, it chains with the
// group's push lemma: neg(s.push(3)) is not a push term, but r2_total_neg turns
// total(neg(s.push(3))) into -total(s.push(3)), which is.
proof fn r2_use(s: Seq<int>)
    ensures
        total(neg(s.push(3))) == -total(s) - 3,
{
    broadcast use group_tot;
}

// R3 · a `requires` on a broadcast lemma changes WHEN it adds its fact: the fact is
// `requires ==> ensures` at the matched term, so the lemma helps only where its requires is
// provable there. When it is not, nothing reports it: the lemma silently adds nothing useful, and
// the error appears later, on the goal that needed the fact.
proof fn r3_filter(t: Seq<int>)
    requires
        t.len() >= 1,  // ◀ R3
    ensures
        total(t.drop_last()) + t.last() == total(t),
{
    broadcast use tot::r3_total_last;
}

// R4 · `assert(s =~= T);` changes the CONTEXT so that a trigger can match: a trigger matches a
// term up to the equalities the verifier knows. The goal mentions total(s), which is no push term;
// after the assert, s equals a push of a push, so total(s) matches the push lemma's trigger, and so
// does the shorter term the first firing produces.
proof fn r4_reshape(s: Seq<int>)
    requires
        s.len() >= 2,
    ensures
        total(s) == total(s.subrange(0, s.len() - 2)) + s[s.len() - 2] + s.last(),
{
    broadcast use group_tot;
    // ? assert(total(s) == total(s.subrange(0, s.len() - 2)) + s[s.len() - 2] + s.last());
    assert(s =~= s.subrange(0, s.len() - 2).push(s[s.len() - 2]).push(s.last()));  // ◀ R4
}

// ==== Part W ==================================================================================

// W1 · R1 + R4 + induction outside the module: total(s) >= 0 when every element is >= 0. Outside
// tot, total(s) unfolds only through the group, so each case first reshapes s (R4): into the empty
// sequence (the empty lemma fires), or into s.drop_last() pushed with s.last() (the push lemma
// fires). The recursive call on s.drop_last() is the induction hypothesis.
proof fn w1_nonneg(s: Seq<int>)
    requires
        forall|i: int| 0 <= i < s.len() ==> s[i] >= 0,
    ensures
        total(s) >= 0,
    decreases s.len(),
{
    broadcast use group_tot;  // ◀ W1
    if s.len() == 0 {
        assert(s =~= Seq::<int>::empty());  // ◀ W1
    } else {
        assert(s =~= s.drop_last().push(s.last()));  // ◀ W1
        w1_nonneg(s.drop_last());  // ◀ W1
    }
}

} // verus!
