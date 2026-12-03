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
parameters and old(v)).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// all_below(s, b): every element of s is below b. It is OPAQUE: outside a reveal the verifier
// knows only the name all_below, not this body.
#[verifier::opaque]
pub open spec fn all_below(s: Seq<i64>, b: int) -> bool {
    forall|i: int| 0 <= i < s.len() ==> s[i] < b
}

// ==== Part R ==================================================================================

// R1 · `#[verifier::opaque]` and `reveal(f);` change the CONTEXT. An opaque spec fn is a name
// without a body: from all_below(s, b) the verifier learns nothing about s[k]. `reveal(f);` in
// proof code makes the body known from that line on, along every path through it: it still holds
// after an inner `{ }` or `proof { }` closes (R2), but a reveal inside one branch of an `if` does
// not hold after the `if`. Only `assert(..) by { reveal(f); }` confines it to one assertion (R5).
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
// the reveal does the verifier see it as the forall it stands for. An opaque fact with the SAME
// arguments as a known one needs no reveal: the verifier matches the name and arguments.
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
    // ? assert(forall|i: int| 0 <= i < s.len() ==> s[i] < c);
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

} // verus!
