/* Guide for E119 (Detect a torn page by sector stamps).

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
  - From a terminal: `tools/check-file verus/easy/E119_torn_page_stamp_check/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E119` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (a value copied
to 3 servers, not a page of sectors).
Assumed: Verus basics (fn, requires/ensures, let, bool, u32, Vec and v@, Seq, spec fn).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A value is copied to 3 servers. An update from the copies a to the copies b reaches some
// servers and not others: sel[i] says whether server i got it, and spread(a, b, sel) is what
// the 3 servers hold afterwards. settled(s, a, b) says the servers hold all of a or all of b.
spec fn spread(a: Seq<u32>, b: Seq<u32>, sel: Seq<bool>) -> Seq<u32> {
    Seq::new(3, |i: int| if sel[i] { b[i] } else { a[i] })
}

spec fn settled(s: Seq<u32>, a: Seq<u32>, b: Seq<u32>) -> bool {
    s == a || s == b
}

// ==== Part R ==================================================================================

// R1 · a `Ghost(s): Ghost<T>` parameter changes the CONTEXT: s is a spec value, usable in
// requires, ensures and proof code but not in exec code (reading it there is the compile error
// "cannot access spec-mode place in executable context"). A `requires` links it to exec data:
// without `v@ == s`, s is an arbitrary sequence and v[0] says nothing about s[0].
fn r1_first(v: &Vec<u32>, Ghost(s): Ghost<Seq<u32>>) -> (x: u32)
    requires
        v.len() == 3,
        v@ == s,  // ◀ R1
    ensures
        x == s[0],
{
    // ? assert(v[0] == s[0]);
    v[0]
}

// R2 · `ensures r == (forall|i: int| 0 <= i < 3 ==> …)` on a bool result adds a GOAL that the
// verifier proves instance by instance: over a fixed small range it checks i = 0, 1, 2 against
// what the exec tests established. So every instance needs a test: drop one and r can be true
// while the forall is false. Comparing neighbours works as well, since equality chains.
fn r2_all_equal(v: &Vec<u32>) -> (r: bool)
    requires
        v.len() == 3,
    ensures
        r == (forall|i: int| 0 <= i < 3 ==> #[trigger] v[i] == v[0]),
{
    // ? return v[0] == v[1] && v[1] == v[2];
    v[0] == v[1] &&  // ◀ R2
    v[0] == v[2]
}

// R3 · `assert(s =~= t);` changes the CONTEXT: Verus compares the two sequences element by
// element (extensionality), and afterwards s == t is known. It does that by itself only when the
// == is written directly in an assert or an ensures. Inside `<==>` (and inside a spec fn's body)
// it does not, so `ensures r <==> v@ == w@` needs the step even though every element was compared.
fn r3_same(v: &Vec<u32>, w: &Vec<u32>) -> (r: bool)
    requires
        v.len() == 3,
        w.len() == 3,
    ensures
        r <==> v@ == w@,
{
    let r = v[0] == w[0] && v[1] == w[1] && v[2] == w[2];
    // ? assert(r ==> v@ == w@);
    assert(r ==> v@ =~= w@);  // ◀ R3
    r
}

// R4 · `proof { if c { … } else { … } }` in an exec fn changes the CONTEXT of each branch: the
// then branch knows c, the else branch knows !c. When c is ghost (here sel, a Ghost parameter),
// the `if` must sit in a `proof { }` block. Each branch then asserts the fact its case gives.
// Here the update is all-or-nothing (the 3 sel entries are equal), so sel[0] decides the rest.
fn r4_settled(Ghost(a): Ghost<Seq<u32>>, Ghost(b): Ghost<Seq<u32>>, Ghost(sel): Ghost<Seq<bool>>)
    requires
        a.len() == 3,
        b.len() == 3,
        sel[0] == sel[1],
        sel[1] == sel[2],
    ensures
        settled(spread(a, b, sel), a, b),
{
    proof {
        if sel[0] {
            // ? assert(sel[2]);
            assert(spread(a, b, sel) =~= b);  // ◀ R4
        } else {
            assert(spread(a, b, sel) =~= a);  // ◀ R4
        }
    }
}

} // verus!
