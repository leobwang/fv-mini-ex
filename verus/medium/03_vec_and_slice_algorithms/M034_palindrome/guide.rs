/* Guide for M034 (Palindrome check).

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
  - From a terminal: `tools/check-file verus/medium/03_vec_and_slice_algorithms/M034_palindrome/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M034` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no palindrome test, no bool
result over one Vec's two halves).
Assumed: Verus basics (fn, requires/ensures, while and for loops with invariants, usize/u8/u32,
Vec and v@, Seq, spec fn, proof fn, assert forall).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// twice(k) = k + k: a spec fn that R4 puts next to a Seq index inside a forall.
pub open spec fn twice(k: int) -> int {
    k + k
}

// ==== Part R ==================================================================================

// R1 · `decreases e` on a `while` loop that counts UP changes the GOAL LIST: every pass must make e
// smaller and keep it >= 0. For `while i < m { …; i += 1; }` the measure is `m - i`: the guard
// gives m - i > 0, and i += 1 makes it smaller. Verus rejects a `while` loop without one.
fn r1_count_up(n: u32) -> (c: u32)
    ensures
        c == n / 3,
{
    let m = n / 3;
    let mut i: u32 = 0;
    let mut c: u32 = 0;
    while i < m
        invariant
            m == n / 3,
            i <= m,
            c == i,
        decreases m - i,  // ◀ R1
    {
        // ? assert(m - i > 0);
        i += 1;
        c += 1;
    }
    c
}

// R2 · the mirror index `v.len() - 1 - i` is exec arithmetic on usize, so it adds two UNDERFLOW
// obligations to the GOAL LIST (v.len() - 1 needs v.len() >= 1, then - i needs i <= v.len() - 1).
// `i < v.len()` in the context discharges both, and then the read v[…] is in bounds too. In spec
// code (the ensures) the same expression is on int and needs nothing.
fn r2_mirror(v: &Vec<u8>, i: usize) -> (x: u8)
    requires
        i < v.len(),  // ◀ R2
    ensures
        x == v[v.len() - 1 - i],
{
    // ? let bad: usize = v.len() - 2 - i;
    v[v.len() - 1 - i]
}

// R3 · `let n = v.len();` before a loop, then `invariant n == v.len()`. Loop isolation changes the
// CONTEXT inside the loop: facts from before it, even about a variable the loop never changes,
// are forgotten. Without the invariant, `i < n` (the guard) says nothing about v.len(), so v[i]
// may be out of bounds.
fn r3_cached_len(v: &Vec<u8>) -> (c: usize)
    ensures
        c <= v.len(),
{
    let n = v.len();
    // ? assert(n == v.len());
    let mut i: usize = 0;
    let mut c: usize = 0;
    while i < n
        invariant
            n == v.len(),  // ◀ R3
            i <= n,
            c <= i,
        decreases n - i,
    {
        if v[i] > 9 {
            c += 1;
        }
        i += 1;
    }
    c
}

// R4 · `#[trigger]` marks the term that makes the verifier use a forall, and so changes what the
// CONTEXT yields: with `#[trigger] s[k]`, `forall|k| … ==> s[k] == twice(k)` is applied at every j
// for which some s[j] occurs. Without it Verus picks a trigger itself, here twice(k), and a goal
// about s[j] alone never brings in twice(j). A forall that reads the SAME sequence at k and at a
// mirror index (s[k] and s[n - 1 - k], n = s.len()) gets no trigger from Verus at all (the probe
// below): it stops with "Could not automatically infer triggers", and you write `#[trigger] s[k]`.
// On its own line, `#[trigger]` is a toggleable step.
proof fn r4_trigger(s: Seq<int>, j: int)
    requires
        0 <= j < s.len(),
        forall|k: int| 0 <= k < s.len() ==>
            #[trigger]  // ◀ R4
            s[k] == twice(k),
        // ? forall|k: int| 0 <= k < s.len() ==> s[k] + s[s.len() - 1 - k] == 10,
    ensures
        s[j] == j + j,
{
    // ? assert(s[j] == twice(j));
}

// R5 · mentioning the MIRROR TERM changes the CONTEXT (n = a.len()): a forall triggered on a[k]
// fires at the mirror index only when a[n - 1 - j] occurs somewhere. `b[j]` does not match the
// trigger a[k]. Verus does not choose b[n - 1 - k] by itself (arithmetic inside), and a manual
// #[trigger] on it matches only terms of that shape, not b[j]. Asserting a fact that mentions
// a[n - 1 - j] makes both foralls fire there; n - 1 - (n - 1 - j) == j is plain arithmetic.
proof fn r5_mirror_term(a: Seq<u8>, b: Seq<u8>, j: int)
    requires
        a.len() == b.len(),
        0 <= j < b.len(),
        forall|k: int| 0 <= k < a.len() ==> #[trigger] a[k] == b[a.len() - 1 - k],
        forall|k: int| 0 <= k < a.len() ==> #[trigger] a[k] < 10,
    ensures
        b[j] < 10,
{
    // ? assert(b[j] < 10);
    assert(a[a.len() - 1 - j] == b[j]);  // ◀ R5
}

// R6 · `return false;` inside a loop, for a postcondition `ok <==> forall|k| … ==> P(v[k])`, changes
// the GOAL LIST: on that path only the `false` side is checked, i.e. NOT forall, which the verifier
// proves from the one index it just read (v[i] fires the forall). The loop's invariant need not be
// kept on that path. The `true` side, at the end, comes from the invariant.
fn r6_early_false(v: &Vec<u8>) -> (ok: bool)
    ensures
        ok <==> forall|k: int| 0 <= k < v.len() ==> v[k] < 10,
{
    for i in 0..v.len()
        invariant
            forall|k: int| 0 <= k < i ==> v[k] < 10,
    {
        if v[i] >= 10 {
            // ? assert(!(forall|k: int| 0 <= k < v.len() ==> v[k] < 10));
            return false;  // ◀ R6
        }
    }
    true
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: build the reversed copy w of v (w[k] == v[n - 1 - k]) with a while loop.
//   decreases n - i (R1); the read v[n - 1 - i] needs i < n (R2) and n == v.len() (R3);
//   invariant: w has i entries, and each is the mirror entry of v.
fn w1_reversed(v: &Vec<u8>) -> (w: Vec<u8>)
    ensures
        w.len() == v.len(),
        forall|k: int| 0 <= k < v.len() ==> #[trigger] w[k] == v[v.len() - 1 - k],
{
    let n = v.len();
    let mut w: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            n == v.len(),  // ◀ W1
            i <= n,
            w.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] w[k] == v[n - 1 - k],  // ◀ W1
        decreases n - i,
    {
        w.push(v[n - 1 - i]);
        i += 1;
    }
    w
}

// W2 · R5 + assert forall: if b is the reverse of a and every entry of a is below 10, so is every
//   entry of b. For an arbitrary j, the block mentions the mirror term a[n - 1 - j] (R5).
proof fn w2_reverse_small(a: Seq<u8>, b: Seq<u8>)
    requires
        a.len() == b.len(),
        forall|k: int| 0 <= k < a.len() ==> #[trigger] a[k] == b[a.len() - 1 - k],
        forall|k: int| 0 <= k < a.len() ==> #[trigger] a[k] < 10,
    ensures
        forall|j: int| 0 <= j < b.len() ==> #[trigger] b[j] < 10,
{
    assert forall|j: int| 0 <= j < b.len() implies #[trigger] b[j] < 10 by {
        assert(a[a.len() - 1 - j] == b[j]);  // ◀ W2
    }
}

} // verus!
