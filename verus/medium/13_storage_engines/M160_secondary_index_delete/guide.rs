/* Guide for M160 (Keep a secondary index consistent on delete).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or assertion fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/13_storage_engines/M160_secondary_index_delete/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M160` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a list of ids, no heap, no pairs
of key and rid).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, Vec and v@,
&mut parameters with old/final, spec fn, forall/exists).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// inc(s): the ids in s strictly increase, so no id appears twice.
spec fn inc(s: Seq<u16>) -> bool {
    forall|a: int, b: int| 0 <= a < b < s.len() ==> #[trigger] s[a] < #[trigger] s[b]
}

// ==== Part R ==================================================================================

// R1 · `assert(s.contains(a));` changes the CONTEXT. A forall whose trigger is `s.contains(x)`
// (here: "s holds exactly the multiples of 5") is used only where a term s.contains(..) appears.
// The goal below is the exists that `contains` stands for, written out, so it mentions no such
// term. Asserting s.contains(a) fires the forall at a (the right side, a % 5 == 0, is known), and
// afterwards the exists, a position holding a, is known.
proof fn r1_fire(s: Seq<u16>, a: u16)
    requires
        forall|x: u16| #[trigger] s.contains(x) <==> x % 5 == 0,
        a % 5 == 0,
    ensures
        exists|i: int| 0 <= i < s.len() && s[i] == a,
{
    // ? assert(exists|i: int| 0 <= i < s.len() && s[i] == a);
    assert(s.contains(a));  // ◀ R1
}

// R2 · a search loop `while j < v.len() && v[j] != a` changes the GOAL LIST. Its invariant says
// "a is at no position before j". When the loop stops, either j == v.len() or v[j] == a. A known
// `v@.contains(a)` (some position holds a) rules out the first: that position is not before j,
// so j < v.len(). The `&&` evaluates v[j] only when j < v.len(), so the read is in bounds.
fn r2_search(v: &Vec<u16>, a: u16) -> (j: usize)
    requires
        v@.contains(a),
    ensures
        j < v.len(),
        v[j as int] == a,
{
    let mut j: usize = 0;
    while j < v.len() && v[j] != a
        invariant
            forall|t: int| 0 <= t < j ==> v[t] != a,  // ◀ R2
        decreases v.len() - j,
    {
        j = j + 1;
    }
    // ? assert(j < v.len());
    j
}

// R3 · `v.remove(j)` changes the CONTEXT. It requires j < v.len(), and afterwards
// v@ == old v@.remove(j): one entry shorter, entries before j unchanged, and entry t (t >= j) is
// the old entry t + 1. Both of those per-entry facts are known with no step. (Entry 0 alone is
// not known to be unchanged: j may be 0.)
fn r3_remove(v: &mut Vec<u16>, j: usize)
    requires
        j < old(v).len(),
    ensures
        final(v).len() == old(v).len() - 1,
        forall|t: int| j <= t < final(v).len() ==> final(v)[t] == old(v)[t + 1],
{
    v.remove(j);  // ◀ R3
    // ? assert(forall|t: int| 0 <= t < j ==> final(v)[t] == old(v)[t]);
    // ? assert(v[0] == old(v)[0]);
}

// R4 · a strict order as a requires changes the CONTEXT: two different positions hold different
// values. So after removing position j, the value that was there is gone from the list: every
// remaining entry sat at another position. Nothing to write; drop the order and it is not known.
// The order itself survives the remove with no step either (the probe).
fn r4_unique(v: &mut Vec<u16>, j: usize)
    requires
        inc(old(v)@),  // ◀ R4
        j < old(v).len(),
    ensures
        !final(v)@.contains(old(v)[j as int]),
{
    v.remove(j);
    // ? assert(inc(v@));
}

// R5 · `let i = choose|i: int| …;` changes the CONTEXT: from a known contains (an exists), it
// names a position i that holds x. After a remove at j, x sits at i (i < j) or at i - 1 (i > j).
// Asserting the entry there supplies the witness for the new contains. Branching on the ghost i
// happens in proof code: `proof { … }` here, an `assert forall … by { … }` block in W1.
fn r5_witness(v: &mut Vec<u16>, j: usize, x: u16)
    requires
        j < old(v).len(),
        old(v)@.contains(x),
        x != old(v)[j as int],
    ensures
        final(v)@.contains(x),
{
    v.remove(j);
    proof {
        let i = choose|i: int| 0 <= i < old(v).len() && old(v)[i] == x;
        if i < j {
            assert(v@[i] == x);  // ◀ R5
        } else {
            assert(v@[i - 1] == x);  // ◀ R5
        }
    }
}

// R6 · `assert forall|c: u8, n: u8| A(c, n) implies B(c, n) by { … }` changes the CONTEXT: it
// proves B for an arbitrary pair (c, n) with A known, then the forall is known. Inside the block
// the pair is in scope, so a step can name it: here asserting old(v)@.contains((c, n)) fires the
// requires' forall (trigger: contains of a pair) at (c, n). The verifier finds the old position
// of the pair by itself. For a `<==>`, prove each direction in its own `if` (W1).
fn r6_each_pair(v: &mut Vec<(u8, u8)>, j: usize)
    requires
        j < old(v).len(),
        forall|c: u8, n: u8| #[trigger] old(v)@.contains((c, n)) <==> c < n,
    ensures
        forall|c: u8, n: u8| #[trigger] final(v)@.contains((c, n)) ==> c < n,
{
    v.remove(j);
    assert forall|c: u8, n: u8| #[trigger] v@.contains((c, n)) implies c < n by {
        assert(old(v)@.contains((c, n)));  // ◀ R6
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4 + R5 + R6: v lists exactly the multiples of 5, strictly increasing; take
// the id a out. Find a's position (R1 gives the exists, R2 the search), remove it (R3), then
// prove the new membership rule, one direction per `if`: forward by firing the old forall (R6;
// R4 rules out a itself), backward by the same assert, which is R1's step again (it gives the
// exists that `choose` needs, so it is tagged R1), then choosing the old position and shifting
// it (R5).
fn w1_take(v: &mut Vec<u16>, a: u16)
    requires
        inc(old(v)@),
        forall|x: u16| #[trigger] old(v)@.contains(x) <==> x % 5 == 0,
        a % 5 == 0,
    ensures
        inc(final(v)@),
        forall|x: u16| #[trigger] final(v)@.contains(x) <==> (x % 5 == 0 && x != a),
{
    assert(v@.contains(a));  // ◀ W1
    let mut j: usize = 0;
    while j < v.len() && v[j] != a
        invariant
            forall|t: int| 0 <= t < j ==> v[t] != a,  // ◀ W1
        decreases v.len() - j,
    {
        j = j + 1;
    }
    v.remove(j);
    assert forall|x: u16| #[trigger] v@.contains(x) <==> (x % 5 == 0 && x != a) by {
        if v@.contains(x) {
            assert(old(v)@.contains(x));  // ◀ W1
        }
        if x % 5 == 0 && x != a {
            assert(old(v)@.contains(x));  // ◀ R1
            let i = choose|i: int| 0 <= i < old(v).len() && old(v)[i] == x;
            if i < j {
                assert(v@[i] == x);  // ◀ W1
            } else {
                assert(v@[i - 1] == x);  // ◀ W1
            }
        }
    }
}

} // verus!
