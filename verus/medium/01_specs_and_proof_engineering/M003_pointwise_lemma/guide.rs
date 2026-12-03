/* Guide for M003 (Pointwise lemma over a Seq).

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
  - From a terminal: `tools/check-file verus/medium/01_specs_and_proof_engineering/M003_pointwise_lemma/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M003` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no pow2, no sorted).
Assumed: Verus basics (spec fn with decreases, proof fn, requires/ensures, assert, Seq and s[i]).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// tri(n) = 0 + 1 + ... + n, the n-th triangular number.
pub open spec fn tri(n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else { n + tri((n - 1) as nat) }
}

// tri is monotone. This needs induction (a recursive call), so the verifier cannot find it by
// itself: every use below calls this lemma.
pub proof fn lemma_tri_le(x: nat, y: nat)
    requires
        x <= y,
    ensures
        tri(x) <= tri(y),
    decreases y,
{
    if x < y {
        lemma_tri_le(x, (y - 1) as nat);
    }
}

// ==== Part R ==================================================================================

// R1 · a lemma call `lemma_tri_le(a, b);` changes the CONTEXT for ONE pair of arguments: its
// `requires` at (a, b) become a goal here, and afterwards its `ensures` at (a, b) are known.
// Nothing is known for other arguments. Called with the arguments swapped, its requires fails.
proof fn r1_one_call(s: Seq<nat>)
    requires
        s.len() >= 2,
        s[0] <= s[1],
    ensures
        tri(s[0]) <= tri(s[1]),
{
    // ? lemma_tri_le(s[1], s[0]);
    lemma_tri_le(s[0], s[1]);  // ◀ R1
}

// R2 · `assert forall|k: int| R(k) implies Q(k) by { … }` changes the CONTEXT: inside the block k
// is one fixed but arbitrary value and R(k) is known; the block must prove Q(k). After the block
// `forall|k: int| R(k) ==> Q(k)` is known. Use it when the per-element fact needs a lemma call:
// it is the direct way to call a lemma "for every k" (the alternative is a broadcast wrapper
// lemma, E068). Write `implies`, not `==>`: with `==>`
// R(k) is NOT known inside the block (Verus only warns), so a lemma call whose requires needs it
// fails.
proof fn r2_assert_forall(s: Seq<nat>, m: nat)
    requires
        forall|k: int| 0 <= k < s.len() ==> s[k] <= m,
    ensures
        forall|k: int| 0 <= k < s.len() ==> tri(s[k]) <= tri(m),
{
    // ? assert forall|k: int| 0 <= k < s.len() ==> tri(s[k]) <= tri(m) by { lemma_tri_le(s[k], m); }
    assert forall|k: int| 0 <= k < s.len() implies tri(s[k]) <= tri(m) by {
        // ? assert(s[k] <= m);
        lemma_tri_le(s[k], m);  // ◀ R2
    }
    // ? assert(forall|k: int| 0 <= k < s.len() ==> tri(s[k]) <= tri(m));
}

// ==== Part W ==================================================================================

// W1 · R2 + R1 with two bound variables: every element of s is at most every element of t, so
// the same holds after tri. Inside the block i and j are fixed and both ranges are known, so the
// requires gives s[i] <= t[j]: exactly what the lemma call at (s[i], t[j]) needs.
proof fn w1_all_pairs(s: Seq<nat>, t: Seq<nat>)
    requires
        forall|i: int, j: int| 0 <= i < s.len() && 0 <= j < t.len() ==> s[i] <= t[j],
    ensures
        forall|i: int, j: int| 0 <= i < s.len() && 0 <= j < t.len() ==> tri(s[i]) <= tri(t[j]),
{
    assert forall|i: int, j: int| 0 <= i < s.len() && 0 <= j < t.len() implies tri(s[i]) <= tri(t[j]) by {
        // ? assert(s[i] <= t[j]);
        lemma_tri_le(s[i], t[j]);  // ◀ W1
    }
}

} // verus!
