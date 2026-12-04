/* Guide for M129 (Run-length encoding).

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
  - From a terminal: `tools/check-file verus/medium/10_bits_bytes_encodings/M129_run_length_encoding/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M129` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (the unary code below, not
run-length pairs).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u8/usize, Vec and v@,
Vec::new/push, spec fn, proof fn, =~= on sequences).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// unary(s) = the unary code of a sequence of counts: each count c becomes c bytes 1, then one
// byte 0 that ends it. unary([2, 0, 1]) == [1, 1, 0, 0, 1, 0]. Like the exercise's spec fn it
// peels off the LAST element: unary(s) is defined from unary(s.drop_last()).
pub open spec fn unary(s: Seq<u8>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        unary(s.drop_last()) + Seq::new(s.last() as nat, |_k: int| 1u8).push(0u8)
    }
}

// ==== Part R ==================================================================================

// R1 · a Vec of pairs, `w.push((a, b))`, changes the CONTEXT like any push: w@ is the old w@
// with the pair appended. In spec code `w[k].0` and `w[k].1` read the two halves of entry k.
fn r1_pairs() -> (w: Vec<(u8, u8)>)
    ensures
        w.len() == 2,
        w[1].0 == 4,
        w[1].1 == 9,
{
    let mut w: Vec<(u8, u8)> = Vec::new();
    w.push((3, 7));
    w.push((4, 9));  // ◀ R1
    // ? assert(w[0].1 == 7);
    w
}

// R2 · `Seq::new(n, |_k: int| x)` is n copies of x: its CONTEXT has length n and every entry x.
// An `==` between sequences written in an assert, ensures or invariant is compared element by
// element, so "one copy more" is known with no step. All three probes verify.
proof fn r2_repeat(n: nat, x: u8) {
    let s = Seq::new(n, |_k: int| x);
    // ? assert(s.len() == n);
    // ? assert(forall|k: int| 0 <= k < n ==> s[k] == x);
    // ? assert(Seq::new(n + 1, |_k: int| x) == s.push(x));
}

// R3 · `assert(s.push(c).drop_last() =~= s);` changes the CONTEXT. To unfold unary(s.push(c))
// one element, the verifier needs "s.push(c) without its last element is s". It does not see
// that by itself; `=~=` makes it compare element by element, and then the unfolding works.
proof fn r3_unfold(s: Seq<u8>, c: u8)
    ensures
        unary(s.push(c)) == unary(s) + Seq::new(c as nat, |_k: int| 1u8).push(0u8),
{
    assert(s.push(c).drop_last() =~= s);  // ◀ R3
}

// R4 · an early return on the empty case changes the CONTEXT of the code after it: there
// v.len() > 0 is known, so v[0] can be read and `for i in 1..v.len()` starts at a valid i.
fn r4_max(v: &Vec<u8>) -> (m: u8)
    ensures
        forall|k: int| 0 <= k < v.len() ==> v[k] <= m,
{
    if v.len() == 0 { return 0; }  // ◀ R4
    let mut m: u8 = v[0];
    for i in 1..v.len()
        invariant
            forall|k: int| 0 <= k < i ==> v[k] <= m,
    {
        if v[i] > m {
            m = v[i];
        }
    }
    m
}

// R5 · a cap in the branch condition, `&& c < 255`, changes the CONTEXT of the branch: there
// c < 255 is known, so the overflow goal of `c + 1` on u8 is proved. (The condition is split
// over two lines only so that the cap can be toggled.)
fn r5_capped(v: &Vec<u8>) -> (c: u8)
    ensures
        c <= v.len(),
{
    let mut c: u8 = 0;
    for i in 0..v.len()
        invariant
            c <= i,
    {
        if v[i] == 0
            && c < 255  // ◀ R5
        {
            c = c + 1;
        }
    }
    c
}

// R6 · a boundary invariant changes the GOAL LIST: it links the entry pushed last to a pending
// value that is pushed later, `w.len() > 0 ==> w[w.len() - 1] != cur`. Without it the loop
// forgets how the old last entry and the next pushed one compare.
fn r6_alternate(n: usize) -> (w: Vec<u8>)
    ensures
        w.len() == n,
        forall|k: int| 0 <= k < w.len() - 1 ==> #[trigger] w[k] != w[k + 1],
{
    let mut w: Vec<u8> = Vec::new();
    let mut cur: u8 = 0;
    for i in 0..n
        invariant
            w.len() == i,
            forall|k: int| 0 <= k < w.len() - 1 ==> #[trigger] w[k] != w[k + 1],
            w.len() > 0 ==> w[w.len() - 1] != cur,  // ◀ R6
    {
        w.push(cur);
        cur = if cur == 0 { 1 } else { 0 };
    }
    w
}

// ==== Part W ==================================================================================

// W1 · R1 + R3 on an exec Vec: push one count onto w and unfold unary on the longer sequence.
//   The assert names w@ BEFORE the push (afterwards w@ is already the longer sequence).
//   In the ensures, old(w) is w at the start of the call and final(w) is w when it returns.
fn w1_push_count(w: &mut Vec<u8>, c: u8)
    ensures
        unary(final(w)@) == unary(old(w)@) + Seq::new(c as nat, |_k: int| 1u8).push(0u8),
{
    assert(w@.push(c).drop_last() =~= w@);  // ◀ W1
    w.push(c);
}

// W2 · R2 + W1 in a loop: decode a unary code. The count in progress, c, is not yet in w.
//   invariant: the closed counts, then c pending bytes 1, spell the scanned part (R2);
//   at the top of the body: the scanned part grows by v[i], `subrange(0, i + 1) =~=
//   subrange(0, i).push(v[i])`, stated once for both branches;
//   in the body: a 1 extends c, a 0 closes it (W1's unfold, then push) and starts c at 0;
//   after the loop: nothing; at i = v.len() the scanned part is v@ (the probe verifies).
fn w2_unary_decode(v: &Vec<u8>) -> (r: (Vec<u8>, u8))
    requires
        v.len() < 256,
        forall|k: int| 0 <= k < v.len() ==> v[k] <= 1,
    ensures
        unary(r.0@) + Seq::new(r.1 as nat, |_k: int| 1u8) == v@,
{
    let mut w: Vec<u8> = Vec::new();
    let mut c: u8 = 0;
    for i in 0..v.len()
        invariant
            v.len() < 256,
            forall|k: int| 0 <= k < v.len() ==> v[k] <= 1,
            c <= i,
            unary(w@) + Seq::new(c as nat, |_k: int| 1u8) == v@.subrange(0, i as int),  // ◀ W2
    {
        assert(v@.subrange(0, i + 1) =~= v@.subrange(0, i as int).push(v[i as int]));  // ◀ W2
        if v[i] == 1 {
            c = c + 1;
        } else {
            assert(w@.push(c).drop_last() =~= w@);  // ◀ W2
            w.push(c);
            c = 0;
        }
    }
    // ? assert(unary(w@) + Seq::new(c as nat, |_k: int| 1u8) == v@);
    (w, c)
}

} // verus!
