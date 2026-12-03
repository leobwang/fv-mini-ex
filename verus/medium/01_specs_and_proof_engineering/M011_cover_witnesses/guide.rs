/* Guide for M011 (Cover relations: witnesses for ∀∃).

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
  - From a terminal: `tools/check-file verus/medium/01_specs_and_proof_engineering/M011_cover_witnesses/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M011` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no has_ge, no covers).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, assert, Seq and s[i]), a forall with
a #[trigger] (E027), and one choose (E028).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// occurs(v, s): the value v appears in s, at some index. An exists wrapped in a named predicate.
pub open spec fn occurs(v: int, s: Seq<int>) -> bool {
    exists|k: int| 0 <= k < s.len() && #[trigger] s[k] == v
}

// within(p, q): every entry of p occurs in q. A forall whose trigger is the wrapped exists.
pub open spec fn within(p: Seq<int>, q: Seq<int>) -> bool {
    forall|n: int| 0 <= n < p.len() ==> #[trigger] occurs(p[n], q)
}

// ==== Part R ==================================================================================

// R1 · `assert(occurs(p[i], q));` changes the CONTEXT: a forall that is known (here within(p, q),
// from requires) is used only at the terms that match its trigger. Writing the trigger term
// occurs(p[i], q) instantiates the forall at i, and then its instance, the exists inside occurs,
// is known. Mentioning p[i] or q alone does not fire it. The second probe is the case where no
// fire is needed: from occurs(v, p), the hidden witness k has p[k] == v, so the goal's term
// occurs(v, q) already matches the trigger occurs(p[k], q), up to that equality.
proof fn r1_fire(p: Seq<int>, q: Seq<int>, i: int)
    requires
        within(p, q),
        0 <= i < p.len(),
    ensures
        exists|k: int| 0 <= k < q.len() && q[k] == p[i],
{
    // ? assert(exists|k: int| 0 <= k < q.len() && q[k] == p[i]);
    // ? assert(forall|v: int| #[trigger] occurs(v, p) ==> occurs(v, q));
    assert(occurs(p[i], q));  // ◀ R1
}

// R2 · `assert(t[m] == v);` at a witness index m changes the CONTEXT so that a GOAL `exists|k|
// … t[k] …` closes: the verifier proves an exists only by matching its trigger (t[k]) against a
// term it has. When you can compute the witness, write the term at it. Here the witness for
// t[i] inside s + t is s.len() + i, and Verus knows the entries of a concatenation.
proof fn r2_witness(s: Seq<int>, t: Seq<int>, i: int)
    requires
        0 <= i < t.len(),
    ensures
        occurs(t[i], s + t),
{
    // ? assert(occurs(t[i], s + t));
    assert((s + t)[s.len() + i] == t[i]);  // ◀ R2
}

// R3 · `let j = choose|j: int| P(j);` changes the CONTEXT: when `exists|j| P(j)` is known, P(j)
// becomes known for the chosen j. It is the way to NAME a witness you did not compute, so that
// you can write a term at it (R2). If the exists is not known, choose still returns some int,
// but promises nothing about it. The step is the line that USES j; the probes show what choose
// itself gives: its property (first), a plain int in its place (second), an unknown exists (third).
proof fn r3_choose(v: int, s: Seq<int>, y: int)
    requires
        occurs(v, s),
    ensures
        occurs(v, s.push(y)),
{
    let j = choose|j: int| 0 <= j < s.len() && #[trigger] s[j] == v;
    // ? assert(0 <= j < s.len() && s[j] == v);
    // ? let j: int = 0;
    // ? let j2 = choose|j2: int| 0 <= j2 < s.len() && #[trigger] s[j2] == v + 1; assert(s[j2] == v + 1);
    assert(s.push(y)[j] == v);  // ◀ R3
}

// R4 · `assert forall|i: int| R(i) implies Q(i) by { … }` changes the GOAL: the block proves Q(i)
// for an arbitrary i, knowing R(i); afterwards `forall i. R(i) ==> Q(i)` is known, which is how
// an ensures of the form within(…) is proved. If the block falls short, the error is "assertion
// failed" on Q(i), the clause after `implies`. The first probe asks for the forall before the
// assert forall: it is not known yet.
proof fn r4_forall(s: Seq<int>, t: Seq<int>)
    ensures
        within(t, s + t),
{
    // ? assert(within(t, s + t));
    assert forall|i: int| 0 <= i < t.len() implies #[trigger] occurs(t[i], s + t) by {
        // ? assert(0 <= i < t.len());
        assert((s + t)[s.len() + i] == t[i]);  // ◀ R4
    }
}

// ==== Part W ==================================================================================

// W1 · R4 + R1 + R3 + R2: a forall-exists conclusion from a forall-exists hypothesis.
//   For each i: fire the hypothesis at p[i] (R1), choose its witness j (R3), and write the
//   conclusion's trigger term at j (R2); the assert forall packs the instances (R4).
proof fn w1_push(p: Seq<int>, q: Seq<int>, y: int)
    requires
        within(p, q),
    ensures
        within(p, q.push(y)),
{
    assert forall|i: int| 0 <= i < p.len() implies #[trigger] occurs(p[i], q.push(y)) by {
        assert(occurs(p[i], q));  // ◀ W1
        let j = choose|j: int| 0 <= j < q.len() && #[trigger] q[j] == p[i];
        assert(q.push(y)[j] == p[i]);  // ◀ W1
    }
}

// W2 · R4 + R2 with a case split: a forall over the indices of a concatenation. Split on which
//   part index i falls in; in each case write the conclusion's trigger term at the computed
//   witness index (R2). Verus knows (p + q)[i] in each case by itself.
proof fn w2_swap(p: Seq<int>, q: Seq<int>)
    ensures
        within(p + q, q + p),
{
    assert forall|i: int| 0 <= i < (p + q).len() implies #[trigger] occurs((p + q)[i], q + p) by {
        if i < p.len() {
            // ? assert((p + q)[i] == p[i]);
            assert((q + p)[q.len() + i] == p[i]);  // ◀ W2
        } else {
            assert((q + p)[i - p.len()] == q[i - p.len()]);  // ◀ W2
        }
    }
}

} // verus!
