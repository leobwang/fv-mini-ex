/* Guide for H017 (Insertion sort).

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
  - From a terminal: `tools/check-file verus/hard/03_vec_and_slice_algorithms/H017_insertion_sort/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H017` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no insertion, no swap lemma).
Assumed: Verus basics (fn, requires/ensures, while and for loops with invariants, u64, Vec and v@,
spec fn, proof fn, `&mut` parameters with old(v) and final(v)).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// asc(s): every pair of positions a <= b of s is in order. Two bound variables, a and b.
pub open spec fn asc(s: Seq<u64>) -> bool {
    forall|a: int, b: int| 0 <= a <= b < s.len() ==> s[a] <= s[b]
}

// ==== Part R ==================================================================================

// R1 · `broadcast use vstd::seq_lib::group_to_multiset_ensures;` changes the CONTEXT: vstd's facts
// about s.to_multiset() (the multiset of s's elements: each value with how often it occurs) become
// known in this scope: for push, remove, insert, update (to_multiset_update:
// s.update(i, x).to_multiset() == s.to_multiset().insert(x).remove(s[i])), len and contains.
// Without it the verifier knows nothing about to_multiset.
proof fn r1_update_count(s: Seq<u64>, i: int, x: u64)
    requires
        0 <= i < s.len(),
        s[i] != x,
    ensures
        s.update(i, x).to_multiset().count(x) == s.to_multiset().count(x) + 1,
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;  // ◀ R1
    // ? assert(s.update(i, x).to_multiset() == s.to_multiset().insert(x).remove(s[i]));
    // ? assert(s.update(i, x).to_multiset().count(s[i]) + 1 == s.to_multiset().count(s[i]));
}

// R2 · `v.set(i, x);` changes the CONTEXT: afterwards v@ is the old v@ with position i replaced,
// v@ == (v@ before).update(i as int, x), and v.len() is unchanged. Exchanging two entries takes
// two sets and a temporary for each old value (`slice::swap` is not supported).
fn r2_swap_ends(v: &mut Vec<u64>)
    requires
        old(v).len() >= 2,
    ensures
        final(v).len() == old(v).len(),
        final(v)[0] == old(v)[old(v).len() - 1],
        final(v)[old(v).len() - 1] == old(v)[0],
{
    let last = v.len() - 1;
    let x = v[0];
    let y = v[last];
    v.set(0, y);  // ◀ R2
    // ? assert(v@ == old(v)@.update(0, y));
    v.set(last, x);
    // ? assert(v@ == old(v)@.update(0, y).update(last as int, x));
}

// R3 · `proof { lemma(v@, …); }` inside exec code changes the CONTEXT: the lemma's ensures, about
// v@ as it is NOW, become known (its requires become a goal). Call it BEFORE the set, while v@ is
// still the sequence the lemma talks about; after the set its requires may be false.
fn r3_replace(v: &mut Vec<u64>, i: usize, x: u64)
    requires
        i < old(v).len(),
        old(v)[i as int] != x,
    ensures
        final(v)@.to_multiset().count(x) == old(v)@.to_multiset().count(x) + 1,
{
    proof { r1_update_count(v@, i as int, x); }  // ◀ R3
    v.set(i, x);
    // ? proof { r1_update_count(v@, i as int, x); }
}

// R4 · `while j > 0 && v[j - 1] == v[j]` changes the GOAL LIST like any loop, and its guard is
// itself code with goals: v[j - 1] and v[j] need j - 1 and j in bounds. `&&` short-circuits, so
// v[j - 1] is evaluated only when j > 0; j < v.len() must come from the invariant (the function's
// requires are not known inside the loop). `decreases j` proves that the loop ends.
fn r4_walk_left(v: &Vec<u64>, i: usize) -> (j: usize)
    requires
        i < v.len(),
    ensures
        j <= i,
        j == 0 || v[j - 1] != v[j as int],
{
    let mut j = i;
    // ? let bad = v[j - 1];
    while j > 0 && v[j - 1] == v[j]
        invariant
            j <= i < v.len(),  // ◀ R4
        decreases j,  // ◀ R4
    {
        j -= 1;
    }
    j
}

// R5 · an invariant with TWO bound variables, `forall|a: int, b: int| 0 <= a <= b < i ==> …`,
// changes the GOAL LIST: it must be kept for every pair, and the verifier instantiates it at the
// pairs it needs. Here, from v[a] <= v[i - 1] (the invariant at a, i - 1) and v[i - 1] <= v[i]
// (the check), it gets v[a] <= v[i] for the new pairs: transitivity, without help.
fn r5_check(v: &Vec<u64>) -> (ok: bool)
    ensures
        ok == asc(v@),
{
    for i in 0..v.len()
        invariant
            forall|a: int, b: int| 0 <= a <= b < i ==> v[a] <= v[b],  // ◀ R5
    {
        if i > 0 && v[i - 1] > v[i] {
            return false;
        }
        // ? assert(forall|a: int| 0 <= a < i ==> v[a] <= v[i as int]);
    }
    true
}

// R6 · `old(v)` inside a loop invariant means v at the START of the function, so an invariant
// `forall|k: int| i <= k < n ==> v[k] == old(v)[k]` changes the GOAL LIST: it carries "this part
// is untouched" through every pass to the postcondition. Without it the loop forgets old(v)'s
// entries.
fn r6_zero_prefix(v: &mut Vec<u64>, m: usize)
    requires
        m <= old(v).len(),
    ensures
        final(v).len() == old(v).len(),
        forall|k: int| m <= k < final(v).len() ==> final(v)[k] == old(v)[k],
{
    let n = v.len();
    for i in 0..m
        invariant
            v.len() == n,
            m <= n,
            forall|k: int| i <= k < n ==> v[k] == old(v)[k],  // ◀ R6
    {
        v.set(i, 0);
    }
}

// R7 · calling a fn that takes `&mut v` changes the CONTEXT: afterwards the caller knows ONLY the
// callee's ensures, with old(v) read as v before the call and final(v) as v after. Anything the
// caller's invariants need, even "the length did not change", must be in those ensures.
fn r7_zero_at(v: &mut Vec<u64>, i: usize)
    requires
        i < old(v).len(),
    ensures
        final(v).len() == old(v).len(),  // ◀ R7
        final(v)[i as int] == 0,
        forall|k: int| 0 <= k < final(v).len() && k != i ==> final(v)[k] == old(v)[k],  // ◀ R7
{
    v.set(i, 0);
}

fn r7_clear(v: &mut Vec<u64>)
    ensures
        final(v).len() == old(v).len(),
        forall|k: int| 0 <= k < final(v).len() ==> final(v)[k] == 0,
{
    let n = v.len();
    for i in 0..n
        invariant
            v.len() == n,
            forall|k: int| 0 <= k < i ==> v[k] == 0,
    {
        r7_zero_at(v, i);
    }
}

// ==== Part W ==================================================================================

// W1 · R2 + R4: one bubble pass. Walk j from 0 to the end and exchange v[j] and v[j + 1] when
// they are out of order, so the largest element ends at the last position.
//   invariants: the length and the bound j < n (R4); v[j] is the largest of v[0..=j].
//   body: two values into temporaries, then two sets (R2).
fn w1_max_to_end(v: &mut Vec<u64>)
    requires
        old(v).len() >= 1,
    ensures
        final(v).len() == old(v).len(),
        forall|k: int| 0 <= k < final(v).len() ==> final(v)[k] <= final(v)@.last(),
{
    let n = v.len();
    let mut j: usize = 0;
    while j + 1 < n
        invariant
            v.len() == n,
            j < n,  // ◀ W1
            forall|k: int| 0 <= k <= j ==> v[k] <= v[j as int],  // ◀ W1
        decreases n - j,
    {
        if v[j] > v[j + 1] {
            let x = v[j];
            let y = v[j + 1];
            v.set(j, y);
            v.set(j + 1, x);  // ◀ W1
        }
        j += 1;
    }
}

// W2 · R1 + R3 + R6: replace every 0 in v by 1 and count the replacements in c. The multiset
// count of 1 goes up by one per replacement: the invariant relates v@'s multiset to old(v)@'s,
// and each set is preceded by the R1 lemma on the current view (R3).
fn w2_zeros_to_ones(v: &mut Vec<u64>) -> (c: usize)
    ensures
        final(v).len() == old(v).len(),
        final(v)@.to_multiset().count(1) == old(v)@.to_multiset().count(1) + c,
{
    let n = v.len();
    let mut c: usize = 0;
    for i in 0..n
        invariant
            v.len() == n,
            c <= i,
            v@.to_multiset().count(1) == old(v)@.to_multiset().count(1) + c,  // ◀ W2
    {
        if v[i] == 0 {
            proof { r1_update_count(v@, i as int, 1); }  // ◀ W2
            v.set(i, 1);
            c += 1;
        }
    }
    c
}

} // verus!
