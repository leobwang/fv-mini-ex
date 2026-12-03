/* Guide for M047 (Minimum to front).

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
  - From a terminal: `tools/check-file verus/medium/03_vec_and_slice_algorithms/M047_minimum_to_front/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M047` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no minimum, no swap with v[0]).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, i64/u8/usize, Vec and v@,
`&mut` parameters with old(v)/final(v), spec fn, proof fn).
*/
use vstd::prelude::*;

verus! {

// ==== Part R ==================================================================================

// R1 · `v.set(i, x)` changes the CONTEXT: afterwards v@ is the old v@ with position i replaced by
// x, that is v@.update(i, x); the length and every other position are unchanged. Exchanging two
// entries takes two temporaries and two sets (Vec::swap is not supported by Verus). After both
// sets the verifier knows v@ as two updates of old(v)@.
fn r1_swap(v: &mut Vec<i64>, i: usize, j: usize)
    requires
        i < old(v).len(),
        j < old(v).len(),
    ensures
        final(v)[i as int] == old(v)[j as int],
        final(v)[j as int] == old(v)[i as int],
{
    let a = v[i];
    let b = v[j];
    v.set(i, b);
    v.set(j, a);  // ◀ R1
    // ? assert(v@ == old(v)@.update(i as int, b).update(j as int, a));
    // ? v.swap(i, j);
}

// R2 · `broadcast use vstd::seq_lib::group_to_multiset_ensures;` changes the CONTEXT: the library's
// facts about `s.to_multiset()` (the multiset, or bag, of the elements of s: each value with how
// often it occurs) become known in the enclosing block. Among them: overwriting one position takes
// one copy of the old value out and puts one copy of the new value in. Two sequences with equal
// multisets are permutations of each other. Without the group nothing is known about to_multiset.
proof fn r2_update(s: Seq<i64>, i: int, a: i64)
    requires
        0 <= i < s.len(),
    ensures
        s.update(i, a).to_multiset() == s.to_multiset().insert(a).remove(s[i]),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;  // ◀ R2
    // ? assert(s.update(i, s[i]).to_multiset() == s.to_multiset());
}

// R3 · an index variable p that a loop may reassign needs `p < v.len()` in the invariant. After the
// loop (and inside it, for the next pass) the verifier knows only the invariant about p, so without
// it every `v[p]` is a PRECONDITION goal it cannot prove. `p = i` keeps it, since i < v.len() in the
// body.
fn r3_track(v: &Vec<i64>) -> (x: i64)
    requires
        v.len() > 0,
{
    let mut p: usize = 0;
    for i in 0..v.len()
        invariant
            p < v.len(),  // ◀ R3
    {
        if v[i] > 0 {
            p = i;
        }
    }
    v[p]
}

// R4 · a "best so far" invariant, `forall|j: int| 0 <= j < i ==> v[j] <= best`, changes the GOAL
// LIST: best beats every element already scanned. Start best at v[0] and the loop at 1, so it holds
// on entry; a pass that compares v[i] with best and keeps the better one extends it to j == i. At
// i == v.len() it covers the whole Vec.
fn r4_max(v: &Vec<i64>) -> (mx: i64)
    requires
        v.len() > 0,
    ensures
        forall|k: int| 0 <= k < v.len() ==> v[k] <= mx,
{
    let mut mx = v[0];
    for i in 1..v.len()
        invariant
            forall|j: int| 0 <= j < i ==> v[j] <= mx,  // ◀ R4
    {
        // ? assert(v[i as int] <= mx);
        if v[i] > mx {
            mx = v[i];
        }
    }
    mx
}

// ==== Part W ==================================================================================

// W1 · R3 + R4: the index of the LAST largest element of a Vec<u8>. The best so far is an index m,
// not a value: the invariant keeps m in range (R3) and says v[m] beats every scanned element (R4).
fn w1_last_max(v: &Vec<u8>) -> (m: usize)
    requires
        v.len() > 0,
    ensures
        m < v.len(),
        forall|k: int| 0 <= k < v.len() ==> v[k] <= v[m as int],
{
    let mut m: usize = 0;
    for i in 1..v.len()
        invariant
            m < v.len(),  // ◀ W1
            forall|j: int| 0 <= j < i ==> v[j] <= v[m as int],  // ◀ W1
    {
        if v[i] >= v[m] {
            m = i;
        }
    }
    m
}

// W2 · R1 + R2: rotate the first three entries left (v[0], v[1], v[2] become v[1], v[2], v[0]),
// then append x. The sets give v@ as updates of old(v)@ (R1) and push adds x at the end; with the
// multiset facts enabled (R2) the verifier sees that the multiset only gained one copy of x.
fn w2_rotate_push(v: &mut Vec<i64>, x: i64)
    requires
        old(v).len() >= 3,
    ensures
        final(v)@.to_multiset() == old(v)@.to_multiset().insert(x),
        final(v)[2] == old(v)[0],
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;  // ◀ W2
    let a = v[0];
    let b = v[1];
    let c = v[2];
    v.set(0, b);
    v.set(1, c);
    v.set(2, a);  // ◀ W2
    v.push(x);
}

} // verus!
