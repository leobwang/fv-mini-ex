/* Guide for M001 (Opaque sortedness).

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
  - From a terminal: `tools/check-file verus/medium/01_specs_and_proof_engineering/M001_opaque_sorted/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M001` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no sortedness).
Assumed: Verus basics (fn, requires/ensures, spec fn, proof fn, assert, Vec and v@, &mut
parameters and old(v), while loops with invariant and decreases).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// all_below(s, b): every element of s is below b. It is OPAQUE: outside a reveal the verifier
// knows only the name all_below, not this body. Like sorted in the exercise, it is a given
// definition in a BEGIN/END SPEC region: the exercise bans forall and exists in YOUR code, and
// nothing below them uses either. The opaque predicate carries the quantifier for you.
// BEGIN SPEC
#[verifier::opaque]
pub open spec fn all_below(s: Seq<i64>, b: int) -> bool {
    forall|i: int| 0 <= i < s.len() ==> s[i] < b
}
// END SPEC

// ==== Part R ==================================================================================

// R1 · `#[verifier::opaque]` and `reveal(f);` change the CONTEXT. An opaque spec fn is a name
// without a body: from all_below(s, b) the verifier learns nothing about s[k]. `reveal(f);` in
// proof code makes the body known from that line on, along every path through it: it still holds
// after an inner `{ }` or `proof { }` closes (R2), but a reveal inside one branch of an `if` does
// not hold after the `if` (with one in every branch it does). Only `assert(..) by { reveal(f); }`
// confines it to one assertion (R5).
proof fn r1_reveal(s: Seq<i64>, b: int, k: int)
    requires
        all_below(s, b),
        0 <= k < s.len(),
    ensures
        s[k] < b,
{
    // ? assert(s[k] < b);
    reveal(all_below);  // ◀ R1
}

// R2 · `proof { reveal(f); }` changes the CONTEXT inside exec code: the same reveal, written as
// ghost code in a proof block (Verus also accepts a bare `reveal(f);` there). It acts from its
// line on, so it goes ABOVE the first line that needs the body (here the overflow check of `+ 1`
// needs v[last] < 100).
fn r2_reveal_exec(v: &Vec<i64>) -> (n: i64)
    requires
        v.len() > 0,
        all_below(v@, 100),
    ensures
        n <= 100,
{
    // ? let early = v[0] + 1;
    proof { reveal(all_below); }  // ◀ R2
    v[v.len() - 1] + 1
}

// R3 · `reveal(f);` also changes the GOAL: a goal all_below(s, c) is opaque too, and only after
// the reveal does the verifier see it as the forall it stands for (and check it from the
// revealed all_below(s, b) and b <= c). An opaque fact with the SAME arguments as a known one
// needs no reveal: the verifier matches the name and arguments.
proof fn r3_reveal_goal(s: Seq<i64>, b: int, c: int)
    requires
        all_below(s, b),
        b <= c,
    ensures
        all_below(s, c),
{
    // ? assert(all_below(s, b));
    // ? assert(all_below(s, c));
    reveal(all_below);  // ◀ R3
    // ? assert(s.len() > 0 ==> s[0] < c);
}

// R4 · `v.push(x)` on a `&mut Vec` parameter changes the CONTEXT: afterwards v@ is the old v@ with
// x appended. In the body `old(v)` is v at the start; in `ensures`, `final(v)` is v at the exit.
fn r4_push_mut(v: &mut Vec<i64>)
    ensures
        final(v)@ == old(v)@.push(1).push(2),
{
    v.push(1);
    // ? assert(v@ == old(v)@.push(1));
    v.push(2);  // ◀ R4
}

// R5 · `assert(F) by { reveal(f); }` changes the GOAL F only: the body is known inside the block,
// and hidden again after it. Use it to keep a large definition out of the rest of the proof.
proof fn r5_scoped(s: Seq<i64>, b: int)
    requires
        all_below(s, b),
        s.len() >= 2,
    ensures
        s[0] < b,
{
    assert(s[0] < b) by { reveal(all_below); }  // ◀ R5
    // ? assert(s[1] < b);
}

// R6 · A loop body sees only the loop's invariants (and its condition): this changes the CONTEXT
// inside the loop. A reveal above the loop does not reach into the body, and neither does a
// `requires` the invariant leaves out. An opaque invariant is carried by name from pass to pass
// with no reveal; revealing it is needed only where its body is used. (With
// #[verifier::loop_isolation(false)] on the fn, both the reveal and the `requires` do reach in.)
fn r6_loop_context(v: &Vec<i64>) -> (n: usize)
    requires
        all_below(v@, 100),
    ensures
        n == v.len(),
{
    proof { reveal(all_below); }  // reaches up to the loop, not into its body
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v.len(),
            all_below(v@, 100),  // ◀ R6
        decreases v.len() - i,
    {
        // ? assert(all_below(v@, 100));
        // ? assert(v[i as int] < 100);
        assert(v[i as int] < 100) by { reveal(all_below); }  // ◀ R6
        let _next = v[i] + 1;
        i = i + 1;
    }
    i
}

// R7 · Naming a term changes the CONTEXT: a revealed forall is used only at terms that already
// occur in the proof. Here the fact about s[i - 1] sits in a forall over s.subrange(0, i), and
// nothing mentions that subrange's element at i - 1 until an assert names it.
proof fn r7_name_the_term(s: Seq<i64>, b: int, i: int)
    requires
        0 < i < s.len(),
        all_below(s.subrange(0, i), b),
        s[i] <= s[i - 1],
    ensures
        s[i] < b,
{
    reveal(all_below);
    // ? assert(s[i - 1] < b);
    assert(s.subrange(0, i)[i - 1] == s[i - 1]);  // ◀ R7
}

// R8 · `assert(a =~= b);` changes the CONTEXT: it proves two sequences equal (same length, equal
// at every index). Then an opaque fact about a is the same fact about b, matched by name (R3),
// with no reveal.
proof fn r8_same_sequence(s: Seq<i64>, b: int)
    requires
        all_below(s.subrange(0, s.len() as int), b),
    ensures
        all_below(s, b),
{
    // ? assert(s.subrange(0, s.len() as int) == s);
    assert(s.subrange(0, s.len() as int) =~= s);  // ◀ R8
}

// ==== Part W ==================================================================================

// W1 · R4 + R2 + R3: change a &mut Vec, then re-establish an opaque predicate about it. After the
// change the goal all_below(final(v)@, 10) has new arguments, so it is not matched by name (R3):
// reveal, and the verifier checks the forall on the new sequence.
fn w1_set_first(v: &mut Vec<i64>)
    requires
        v.len() > 0,
        all_below(v@, 10),
    ensures
        final(v)@ == old(v)@.update(0, 3),
        all_below(final(v)@, 10),
{
    v.set(0, 3);  // ◀ W1
    // ? assert(all_below(v@, 10));
    proof { reveal(all_below); }  // ◀ W1
}

// W2 · R6 + R5 + R3: a loop that keeps an opaque invariant about a Vec it grows. The invariant is
// an opaque goal on entry and again after each push (new arguments, R3). A reveal above the loop
// proves it on entry but does not reach into the body (R6), so the body has its own scoped
// reveal (R5). Between the two the invariant is carried by name.
fn w2_clamp_all(v: &Vec<i64>) -> (w: Vec<i64>)
    ensures
        w.len() == v.len(),
        all_below(w@, 10),
{
    let mut w: Vec<i64> = Vec::new();
    let mut i: usize = 0;
    proof { reveal(all_below); }  // ◀ W2
    while i < v.len()
        invariant
            i <= v.len(),
            w.len() == i,
            all_below(w@, 10),  // ◀ W2
        decreases v.len() - i,
    {
        let x = if v[i] < 9 { v[i] } else { 9 };
        w.push(x);
        // ? assert(all_below(w@, 10));
        assert(all_below(w@, 10)) by { reveal(all_below); }  // ◀ W2
        i = i + 1;
    }
    w
}

} // verus!
