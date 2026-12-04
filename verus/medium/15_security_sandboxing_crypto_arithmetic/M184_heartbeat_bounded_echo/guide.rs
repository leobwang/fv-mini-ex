/* Guide for M184 (Heartbeat echo that trusts no length field).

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
  - From a terminal: `tools/check-file verus/medium/15_security_sandboxing_crypto_arithmetic/M184_heartbeat_bounded_echo/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M184` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit problem.rs in place and restore it (tools/check-file runs
    only the problem, solution, guide and cheatsheet paths, not a scratch copy).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a one-byte length, no padding).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u8/usize, slices and s@,
Vec and push, Option, spec fn).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A guide frame f is tag(1 byte, 7) | L (1 byte) | body (L bytes) | anything after. L is the
// sender's claim, so it may exceed what f really holds. frame_ok(f) says the claimed body fits.
pub open spec fn frame_ok(f: Seq<u8>) -> bool {
    f.len() >= 2 && f[0] == 7 && 2 + f[1] <= f.len()
}

// ==== Part R ==================================================================================

// R1 · `ensures r is Some <==> P` changes the GOAL LIST: every `return None` must prove !P (a
// reason the input is bad), and every `Some(..)` must prove P. A bound that is too loose returns
// Some for a bad input; one that is too strict returns None for a good one. Both fail.
fn r1_boundary(f: &[u8]) -> (r: Option<u8>)
    ensures
        r is Some <==> frame_ok(f@),
        r is Some ==> r->Some_0 == f@[1],
{
    if f.len() < 2 || f[0] != 7 {
        return None;
    }
    // ? if f[1] as usize + 3 > f.len() { return None; }
    if f[1] as usize > f.len() - 2 { return None; }  // ◀ R1
    Some(f[1])
}

// R2 · testing the length FIRST changes the CONTEXT for what follows: after
// `if f.len() < 4 { return None; }` the verifier knows f.len() >= 4, so f[0] is in bounds and
// f.len() - 4 cannot underflow. In `A || B`, B is checked knowing !A, so the order matters.
fn r2_guard(f: &[u8]) -> (r: Option<usize>)
    ensures
        r is Some <==> (f.len() >= 4 && f@[0] == 7),
        r is Some ==> r->Some_0 == f.len() - 4,
{
    // ? if f[0] != 7 || f.len() < 4 { return None; }
    // ? let early = f.len() - 4;
    if f.len() < 4 { return None; }  // ◀ R2
    if f[0] != 7 { return None; }
    Some(f.len() - 4)
}

// R3 · decoding a two-byte big-endian field as (hi as usize) * 256 + (lo as usize) keeps the
// CONTEXT exact: widened, the value equals hi * 256 + lo, at most 0xFFFF, so a later
// `x + 30` on usize cannot overflow. The C idiom (hi << 8) | lo has no arithmetic meaning for
// the default solver.
fn r3_be16(hi: u8, lo: u8) -> (x: usize)
    ensures
        x == hi * 256 + lo,
{
    // ? assert(hi * 256 + lo <= 0xFFFF);
    // ? assert((((hi as u16) << 8u16) | (lo as u16)) == hi * 256 + lo);
    (hi as usize) * 256 + (lo as usize)
}

// R4 · a copy loop keeps `v@ == p + s@.subrange(a, a + i)` as its invariant: what was pushed
// before the loop (p), then the copied part. After `v.push(s[a + i])` the verifier proves the
// invariant at i + 1 by itself: `==` between sequences is checked element by element.
fn r4_copy(s: &[u8], a: usize, n: usize) -> (v: Vec<u8>)
    requires
        a + n <= s.len(),
    ensures
        v@ == seq![9u8] + s@.subrange(a as int, a + n),
{
    let mut v: Vec<u8> = Vec::new();
    v.push(9);
    for i in 0..n
        invariant
            a + n <= s.len(),
            v@ == seq![9u8] + s@.subrange(a as int, a + i),  // ◀ R4
    {
        v.push(s[a + i]);
        // ? assert(v.len() == 1 + i + 1);
    }
    v
}

// R5 · loop isolation changes the CONTEXT inside a loop: the requires and the facts from before
// the loop are not known there. The bound a + n <= s.len(), which keeps s[a + i] in range, is
// restated in the invariant.
fn r5_restate(s: &[u8], a: usize, n: usize) -> (z: usize)
    requires
        a + n <= s.len(),
    ensures
        z <= n,
{
    let mut z: usize = 0;
    for i in 0..n
        invariant
            a + n <= s.len(),  // ◀ R5
            z <= i,
    {
        if s[a + i] == 0 {
            z = z + 1;
        }
    }
    z
}

// R6 · `Seq::new(j as nat, |i: int| 0u8)` is the sequence of j zeros. A loop that pushes zeros
// after earlier content keeps `w@ == earlier + Seq::new(j as nat, …)`: inside the loop only the
// invariant describes w, so the earlier content is restated in full.
fn r6_zeros(k: usize) -> (w: Vec<u8>)
    ensures
        w@ == seq![5u8] + Seq::new(k as nat, |i: int| 0u8),
{
    let mut w: Vec<u8> = Vec::new();
    w.push(5);
    for j in 0..k
        invariant
            w@ == seq![5u8] + Seq::new(j as nat, |i: int| 0u8),  // ◀ R6
    {
        w.push(0);
    }
    // ? assert(w.len() == k + 1);
    w
}

// ==== Part W ==================================================================================

// W1 · R2 + R1 + R5 + R4: the body of a guide frame, copied, exactly when frame_ok holds.
fn w1_body(f: &[u8]) -> (body: Option<Vec<u8>>)
    ensures
        body is Some <==> frame_ok(f@),
        body is Some ==> body->Some_0@ == f@.subrange(2, 2 + f@[1]),
{
    if f.len() < 2 || f[0] != 7 {
        return None;
    }
    let n = f[1] as usize;
    if n > f.len() - 2 { return None; }  // ◀ W1
    let mut v: Vec<u8> = Vec::new();
    for i in 0..n
        invariant
            n + 2 <= f.len(),  // ◀ W1
            v@ == f@.subrange(2, 2 + i),  // ◀ W1
    {
        v.push(f[2 + i]);
    }
    Some(v)
}

// W2 · R4 + R6: s followed by k zeros. The second loop's invariant restates the first part.
fn w2_zero_extend(s: &[u8], k: usize) -> (w: Vec<u8>)
    ensures
        w@ == s@ + Seq::new(k as nat, |i: int| 0u8),
{
    let mut w: Vec<u8> = Vec::new();
    for i in 0..s.len()
        invariant
            w@ == s@.subrange(0, i as int),  // ◀ W2
    {
        w.push(s[i]);
    }
    for j in 0..k
        invariant
            w@ == s@ + Seq::new(j as nat, |i: int| 0u8),  // ◀ W2
    {
        w.push(0);
    }
    w
}

} // verus!
