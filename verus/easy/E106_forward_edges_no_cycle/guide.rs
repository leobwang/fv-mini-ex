/* Guide for E106 (Forward edges never return).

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
  - From a terminal: `tools/check-file verus/easy/E106_forward_edges_no_cycle/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E106` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no graph, no edges, no walks).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, if, assert, Seq with s[i], s.len(),
s.last()), and a proof fn that calls itself on a smaller argument as an induction (E010, E094).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// d is a list of allowed jump lengths. hop(d, a, b): the jump from a to b has a length listed in d.
pub open spec fn hop(d: Seq<int>, a: int, b: int) -> bool {
    d.contains(b - a)
}

// positive(d): every allowed jump length is > 0, so every hop goes up.
pub open spec fn positive(d: Seq<int>) -> bool {
    forall|k: int| 0 <= k < d.len() ==> #[trigger] d[k] > 0
}

// hops(d, s): each entry of s is one hop from the entry before it. The trigger is the whole
// term hop(d, s[i], s[i + 1]) (R3).
pub open spec fn hops(d: Seq<int>, s: Seq<int>) -> bool {
    forall|i: int| 0 <= i < s.len() - 1 ==> #[trigger] hop(d, s[i], s[i + 1])
}

// ==== Part R ==================================================================================

// R1 · `decreases s.len()` with a call on `s.drop_last()` changes the GOAL LIST: the call adds the
// goal that s.drop_last() is shorter than s (true when s.len() >= 1), and the lemma's own
// requires at s.drop_last(). Here that requires is s.drop_last().len() >= 1, so the call must
// sit in a branch where s.len() > 1.
proof fn r1_shorten(s: Seq<int>)
    requires
        s.len() >= 1,
    decreases s.len(),  // ◀ R1
{
    if s.len() > 1 {
        r1_shorten(s.drop_last());
    }
    // ? r1_shorten(s.drop_last());
}

// R2 · the call `r2_rises(d, s.drop_last());` changes the CONTEXT: its ensures at s.drop_last()
// is the induction hypothesis. vstd knows how s.drop_last() relates to s (same entries, one
// fewer), so the hypothesis s.drop_last()[0] < s.drop_last().last() is a fact about s[0] and
// s[s.len() - 2]. The call's requires hops(d, s.drop_last()) is proved without help.
proof fn r2_rises(d: Seq<int>, s: Seq<int>)
    requires
        positive(d),
        hops(d, s),
        s.len() >= 2,
    ensures
        s[0] < s.last(),
    decreases s.len(),
{
    if s.len() > 2 {
        // ? assert(hops(d, s.drop_last()));
        // ? assert(s.drop_last()[0] < s.drop_last().last());
        r2_rises(d, s.drop_last());  // ◀ R2
        // ? assert(s.drop_last().last() == s[s.len() - 2]);
        // ? assert(s[0] < s[s.len() - 2]);
    }
    let i: int = s.len() - 2;
    assert(hop(d, s[i], s[i + 1]));
}

// R3 · a forall whose trigger is a spec fn call, `#[trigger] hop(d, s[i], s[i + 1])`, changes
// the CONTEXT only where a term of exactly that shape appears: hop(d, s[x], s[x + 1]). Name the
// index (let i: int = …) and mention the term in an assert. Then hop unfolds to "d contains
// s[i + 1] - s[i]": a list position k holding that length, and positive(d) at d[k] makes it > 0.
// s.last() and s[s.len() - 1] are the same entry as s[i + 1], but not the same term.
proof fn r3_last_hop(d: Seq<int>, s: Seq<int>)
    requires
        positive(d),
        hops(d, s),
        s.len() >= 2,
    ensures
        s[s.len() - 2] < s.last(),
{
    let i: int = s.len() - 2;
    // ? assert(s[i] < s[i + 1]);
    // ? assert(hop(d, s[s.len() - 2], s.last()));
    // ? assert(hop(d, s[s.len() - 2], s[s.len() - 1]));
    assert(hop(d, s[i], s[i + 1]));  // ◀ R3
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: each hop goes up by at least 1, so after s.len() - 1 hops s has climbed at
// least s.len() - 1. Base case s.len() == 1: s[0] + 0 <= s[0]. Step case: the call on
// s.drop_last() (guarded, R1) is the hypothesis for all but the last hop (R2); the last hop is
// named by its trigger term (R3).
proof fn w1_climbs(d: Seq<int>, s: Seq<int>)
    requires
        positive(d),
        hops(d, s),
        s.len() >= 1,
    ensures
        s[0] + (s.len() - 1) <= s.last(),
    decreases s.len(),
{
    if s.len() > 1 {
        w1_climbs(d, s.drop_last());  // ◀ W1
        let i: int = s.len() - 2;
        assert(hop(d, s[i], s[i + 1]));  // ◀ W1
    }
}

} // verus!
