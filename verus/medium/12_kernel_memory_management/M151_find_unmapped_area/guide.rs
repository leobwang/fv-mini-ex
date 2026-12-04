/* Guide for M151 (Find an unmapped area).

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
  - From a terminal: `tools/check-file verus/medium/12_kernel_memory_management/M151_find_unmapped_area/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M151` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (bins with a fill level, a
rising sequence; no VMAs, no gaps).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u32/u64, Vec and v@,
spec fn, proof fn, recursive proof fns with decreases), and loop isolation (M037 R3).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// gap(s, k) is the step from s[k] to the next element. rises(s) says no step goes down, so s is
// sorted, but the fact is stated about NEIGHBOURS only, and it fires only where a term
// gap(s, k) appears (its trigger).
pub open spec fn gap(s: Seq<u64>, k: int) -> int {
    s[k + 1] - s[k]
}

pub open spec fn rises(s: Seq<u64>) -> bool {
    forall|k: int| 0 <= k < s.len() - 1 ==> #[trigger] gap(s, k) >= 0
}

// ==== Part R ==================================================================================

// R1 · an exec comparison such as `used + n <= cap` adds an OVERFLOW goal to the GOAL LIST: the
// sum is computed in u64 before it is compared. When n can be any u64, test the room instead:
// once used <= cap is known, cap - used cannot underflow, and n <= cap - used says the same.
fn r1_room(used: u64, cap: u64, n: u64) -> (ok: bool)
    ensures
        ok == (used + n <= cap),
{
    // ? let bad: bool = used + n <= cap;
    if used > cap { return false; }  // ◀ R1
    n <= cap - used
}

// R2 · "nothing good below the cursor", `forall|j: int| 0 <= j < i ==> !good(j)`, changes the GOAL
// LIST of a search for the FIRST good position. A `return` inside the loop must prove the
// `ensures` from the invariant and the branch condition, and the invariant is what makes the
// answer the lowest. After the loop it says nothing at all was good.
fn r2_first_at_least(v: &Vec<u32>, t: u32) -> (r: Option<usize>)
    ensures
        match r {
            Some(i) => i < v.len() && v[i as int] >= t && forall|j: int| 0 <= j < i ==> v[j] < t,
            None => forall|j: int| 0 <= j < v.len() ==> v[j] < t,
        },
{
    for i in 0..v.len()
        invariant
            forall|j: int| 0 <= j < i ==> v[j] < t,  // ◀ R2
    {
        if v[i] >= t {
            // ? assert(v[i as int] >= t && forall|j: int| 0 <= j < i ==> v[j] < t);
            return Some(i);
        }
    }
    None
}

// R3 · a cursor that only moves up, `if x > m { m = x; }`, keeps the invariant "everything scanned
// so far is at most m", `forall|j: int| 0 <= j < k ==> v[j] <= m`. The `if` is what keeps it:
// m = v[k] unconditionally would lose the earlier, larger elements.
fn r3_reach(v: &Vec<u64>) -> (m: u64)
    ensures
        forall|j: int| 0 <= j < v.len() ==> v[j] <= m,
{
    let mut m: u64 = 0;
    for k in 0..v.len()
        invariant
            forall|j: int| 0 <= j < k ==> v[j] <= m,  // ◀ R3
    {
        if v[k] > m {
            m = v[k];
        }
        // ? m = v[k];
    }
    m
}

// R4 · a proof fn that calls itself on (i, j - 1), with `decreases j - i`, proves a fact about
// two positions far apart from a fact about NEIGHBOURS (induction on the distance). The call
// adds its `ensures` at (i, j - 1) to the CONTEXT; the last step, from j - 1 to j, is one
// neighbour fact.
proof fn r4_chain(s: Seq<u64>, i: int, j: int)
    requires
        rises(s),
        0 <= i <= j < s.len(),
    ensures
        s[i] <= s[j],
    decreases j - i,
{
    if i < j {
        r4_chain(s, i, j - 1);  // ◀ R4
        assert(gap(s, j - 1) >= 0);
    }
}

// R5 · a `forall` in the CONTEXT is used only where its trigger term appears. rises fires on
// gap(s, k); the goal s[2] <= s[3] does not mention gap(s, 2), so nothing fires until a line
// does. Mentioning the term (here in an assert) adds the instance at k = 2.
proof fn r5_mention(s: Seq<u64>)
    requires
        rises(s),
        s.len() == 5,
    ensures
        s[2] <= s[3],
{
    // ? assert(s[2] <= s[3]);
    assert(gap(s, 2) >= 0);  // ◀ R5
    // ? assert(s[2] <= s[4]);
}

// R6 · `assert forall|j: int| P(j) implies Q(j) by { lemma(.., j); }` turns a lemma about ONE j
// into a forall fact in the CONTEXT: inside the block j is arbitrary with P(j) known, and the
// lemma call proves Q(j).
proof fn r6_suffix(s: Seq<u64>, i: int)
    requires
        rises(s),
        0 <= i < s.len(),
    ensures
        forall|j: int| i <= j < s.len() ==> s[i] <= #[trigger] s[j],
{
    assert forall|j: int| i <= j < s.len() implies s[i] <= #[trigger] s[j] by {
        r4_chain(s, i, j);  // ◀ R6
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: first fit over bins. used[i] is the fill of bin i, cap its size; return the first
// bin with room for n more, testing the room without forming used[i] + n.
fn w1_first_fit(used: &Vec<u64>, cap: u64, n: u64) -> (r: Option<usize>)
    ensures
        match r {
            Some(i) => i < used.len() && used[i as int] + n <= cap
                && forall|j: int| 0 <= j < i ==> used[j] + n > cap,
            None => forall|j: int| 0 <= j < used.len() ==> used[j] + n > cap,
        },
{
    for i in 0..used.len()
        invariant
            forall|j: int| 0 <= j < i ==> used[j] + n > cap,  // ◀ W1
    {
        // ? if used[i] + n <= cap { return Some(i); }
        if used[i] <= cap && n <= cap - used[i] {
            return Some(i);
        }
    }
    None
}

// W2 · R2 + R4 + R6, with a restated `requires`: the split point of a rising Vec. Below p every
// element is < t (R2's invariant); at the return, every element from i on is >= t, which needs
// the chain lemma for every later j (R6 over R4). rises(v@) is restated, since inside the loop
// the `requires` are not known.
fn w2_split(v: &Vec<u64>, t: u64) -> (p: usize)
    requires
        rises(v@),
    ensures
        p <= v.len(),
        forall|j: int| 0 <= j < p ==> v[j] < t,
        forall|j: int| p <= j < v.len() ==> v[j] >= t,
{
    for i in 0..v.len()
        invariant
            rises(v@),  // ◀ W2
            forall|j: int| 0 <= j < i ==> v[j] < t,
    {
        if v[i] >= t {
            assert forall|j: int| i <= j < v.len() implies #[trigger] v[j] >= t by {
                r4_chain(v@, i as int, j);  // ◀ W2
            }
            return i;
        }
    }
    v.len()
}

} // verus!
