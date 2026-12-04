/* Guide for M248 (Fill against one price level, time priority).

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
  - From a terminal: `tools/check-file verus/medium/20_trading_systems/M248_fifo_level_fill/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M248` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (parcels loaded onto a truck
of capacity cap; no orders, no shares).
Assumed: Verus basics (fn, requires/ensures, while and for loops with invariants, u8/u64/usize,
Vec and v@, Seq, spec fn, proof fn), and M037's entries: push, loop isolation of `requires`,
widening, unfolding a last-element spec fn with `drop_last() =~=`.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// weight(s) = s[0] + ... + s[s.len() - 1], the total weight of a row of parcels. Like most
// recursive spec fns on sequences it peels off the LAST element: weight(s) is defined from
// weight(s.drop_last()).
spec fn weight(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { weight(s.drop_last()) + s.last() }
}

// ==== Part R ==================================================================================

// R1 · `while i < n && P(v[i])` changes the GOAL LIST and the CONTEXT. The right side of `&&` is
// evaluated knowing the left side is true, so `v[i]` is in bounds there. After the loop the
// verifier knows the invariant and the negated condition, `!(i < n && P(v[i]))`: either the scan
// reached the end, or it stopped at an entry that fails P. A `while` needs `decreases`.
fn r1_scan(v: &Vec<u8>, t: u8) -> (i: usize)
    ensures
        i <= v.len(),
        i < v.len() ==> v[i as int] > t,
        forall|k: int| 0 <= k < i ==> v[k] <= t,
{
    let mut i: usize = 0;
    while i < v.len() && v[i] <= t
        invariant
            i <= v.len(),
            forall|k: int| 0 <= k < i ==> v[k] <= t,  // ◀ R1
        decreases v.len() - i,
    {
        i = i + 1;
    }
    // ? assert(i == v.len() || v[i as int] > t);
    // ? let bad = v[i] <= t && i < v.len();
    i
}

// R2 · `invariant w@ == v@.subrange(0, i as int)` changes the GOAL LIST: a Vec built by pushing
// v[0], v[1], … is described as a whole, as the prefix of v. After `w.push(v[i])` the verifier
// proves w@ == v@.subrange(0, i + 1) by itself (sequence equality in an invariant is compared
// element by element), so the loop body needs no step.
fn r2_prefix(v: &Vec<u8>, m: usize) -> (w: Vec<u8>)
    requires
        m <= v.len(),
    ensures
        w@ == v@.subrange(0, m as int),
{
    let mut w: Vec<u8> = Vec::new();
    for i in 0..m
        invariant
            m <= v.len(),
            w@ == v@.subrange(0, i as int),  // ◀ R2
    {
        w.push(v[i]);
    }
    w
}

// R3 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` changes the CONTEXT (as in
// M037). weight peels off the last element, so unfolding weight(s.subrange(0, k + 1)) one step
// needs "the longer prefix without its last element is the shorter prefix". And at the end of a
// scan, `s.subrange(0, s.len() as int) =~= s` turns a fact about the full prefix into one about s.
proof fn r3_unfold(s: Seq<u8>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        weight(s.subrange(0, k + 1)) == weight(s.subrange(0, k)) + s[k],
{
    assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));  // ◀ R3
}

// R4 · exec `-` adds an UNDERFLOW goal, and a narrowing cast `as u8` has a known value only when
// the value fits. Inside `if (x as u64) <= left` the subtraction `left - x` is safe, and in the
// else branch left < x <= 255, so `left as u8` is exactly left.
fn r4_take(left: u64, x: u8) -> (r: (u64, u8))
    ensures
        x <= left ==> r.0 == left - x && r.1 == x,
        x > left ==> r.0 == 0 && r.1 == left,
{
    // ? let bad: u64 = left - x as u64;
    if (x as u64) <= left {
        (left - x as u64, x)
    } else {
        // ? assert(left as u8 == left);
        (0, left as u8)
    }
}

// R5 · a lemma `weight(s.push(x)) == weight(s) + x` changes the CONTEXT where it is called. A Vec
// grows by push, so w@ after the push is (w@ before).push(x), and weight peels off exactly that
// last element. Prove the lemma once with R3's `=~=`, then call it at every push, with the Vec's
// view BEFORE the push: `proof { lemma_weight_push(w@, x); } w.push(x);`. The call also works on
// an empty w: the caller then unfolds weight of the empty sequence once, within the verifier's
// default of one unfolding.
proof fn lemma_weight_push(s: Seq<u8>, x: u8)
    ensures
        weight(s.push(x)) == weight(s) + x,
{
    assert(s.push(x).drop_last() =~= s);  // ◀ R5
}

fn r5_two(a: u8, b: u8) -> (w: Vec<u8>)
    ensures
        weight(w@) == a + b,
{
    let mut w: Vec<u8> = Vec::new();
    proof { lemma_weight_push(w@, a); }  // ◀ R5
    w.push(a);
    proof { lemma_weight_push(w@, b); }  // ◀ R5
    w.push(b);
    w
}

// R6 · `let ghost head = w@;` and `invariant w@ == head + v@.subrange(k as int, j as int)` change
// the GOAL LIST: a loop that appends to a Vec that already has entries. The ghost variable names
// the entries from before the loop, so the invariant can say "what was there, then the copied
// part". Like R2, the verifier keeps it after a push without help.
fn r6_append(w0: Vec<u8>, v: &Vec<u8>, k: usize) -> (w: Vec<u8>)
    requires
        k <= v.len(),
    ensures
        w@ == w0@ + v@.subrange(k as int, v.len() as int),
{
    let mut w = w0;
    let ghost head = w@;
    for j in k..v.len()
        invariant
            w@ == head + v@.subrange(k as int, j as int),  // ◀ R6
    {
        w.push(v[j]);
    }
    w
}

// R7 · loop isolation hides facts proved BEFORE the loop too, not only the `requires`. Here
// `x > 5 ==> d == 1` holds after the `let`, and the loop never changes d, but inside the loop the
// verifier sees only the invariant: restate the fact there. (After the loop it is known again.)
fn r7_restate(n: u32, x: u64) -> (c: u64)
    ensures
        c <= n,
        x > 5 ==> c == n,
{
    let d: u64 = if x > 5 { 1 } else { 0 };
    let mut c: u64 = 0;
    for i in 0..n
        invariant
            d <= 1,
            c <= i,
            x > 5 ==> c == i,
            x > 5 ==> d == 1,  // ◀ R7
    {
        c = c + d;
    }
    c
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4: load parcels onto a truck in order, while the next one still fits in
// the capacity left. The loop condition reads v[i] behind `i < v.len() &&` (R1); the loaded Vec is
// the prefix scanned so far (R2); the capacity left plus the weight of that prefix is cap,
// unfolded one parcel per pass (R3); the loop condition makes `left - v[i]` safe (R4).
fn w1_load(v: &Vec<u8>, cap: u64) -> (w: Vec<u8>)
    ensures
        w@ == v@.subrange(0, w.len() as int),
        weight(w@) <= cap,
        w.len() < v.len() ==> weight(w@) + v[w.len() as int] > cap,
{
    let mut w: Vec<u8> = Vec::new();
    let mut left: u64 = cap;
    let mut i: usize = 0;
    while i < v.len() && (v[i] as u64) <= left
        invariant
            i <= v.len(),  // ◀ W1
            w@ == v@.subrange(0, i as int),  // ◀ W1
            weight(v@.subrange(0, i as int)) + left == cap,  // ◀ W1
        decreases v.len() - i,
    {
        assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));  // ◀ W1
        w.push(v[i]);
        left = left - v[i] as u64;
        i = i + 1;
    }
    w
}

// W2 · R2 + R3 + R5: split v at k into a front part (R2's prefix) and a back part, and show that
// the two weights add up to the whole. The back part is built by push with a running total
// "front + back so far == weight of the prefix scanned so far", kept by R3 on the prefix and R5
// at the push; after the loop the scanned prefix is all of v (R3).
fn w2_split(v: &Vec<u8>, k: usize) -> (r: (Vec<u8>, Vec<u8>))
    requires
        k <= v.len(),
    ensures
        weight(r.0@) + weight(r.1@) == weight(v@),
{
    let front = r2_prefix(v, k);
    let mut back: Vec<u8> = Vec::new();
    for j in k..v.len()
        invariant
            weight(front@) + weight(back@) == weight(v@.subrange(0, j as int)),  // ◀ W2
    {
        assert(v@.subrange(0, j + 1).drop_last() =~= v@.subrange(0, j as int));  // ◀ W2
        proof { lemma_weight_push(back@, v[j as int]); }  // ◀ W2
        back.push(v[j]);
    }
    assert(v@.subrange(0, v.len() as int) =~= v@);  // ◀ W2
    (front, back)
}

} // verus!
