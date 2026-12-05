/* Guide for M217 (One-sided WRITE stays in its region).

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
  - From a terminal: `tools/check-file verus/medium/18_rdma_and_interconnects/M217_rdma_write_region/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M217` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no MR, no RDMA status).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, loop isolation, u32/u64,
Vec and v@, &mut parameters with old/final, spec fn).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Verdict is the guide's two-way answer (the exercise has its own enum). `v is Accept` is true
// exactly when v is the Accept variant.
enum Verdict {
    Accept,
    Reject,
}

// ==== Part R ==================================================================================

// R1 · an overflow-safe range test changes the GOAL LIST. Exec `off + k <= cap` adds the goal
// "off + k fits in u64", which nothing guarantees. Test `k > cap` first and leave on it; after
// that `cap - k` cannot underflow, and `off <= cap - k` says the same as `off + k <= cap`.
fn r1_fits(cap: u64, off: u64, k: u64) -> (b: bool)
    ensures
        b <==> off + k <= cap,
{
    // ? let bad: bool = off + k <= cap;
    if k > cap { return false; }  // ◀ R1
    off <= cap - k
}

// R2 · `ensures r is Accept <==> P` on an enum result changes the GOAL LIST: every return proves
// both directions. A return of Accept needs P, and a return of Reject needs !P. So neither
// "always Reject" nor "always Accept" passes; an early `return Verdict::Reject;` under !P does.
fn r2_gate(x: u8, lim: u8) -> (v: Verdict)
    ensures
        v is Accept <==> x <= lim,
{
    // ? return Verdict::Reject;
    if x > lim { return Verdict::Reject; }  // ◀ R2
    Verdict::Accept
}

// R3 · `x as usize` from a u64 changes the CONTEXT only when x is known to fit. In a library
// crate usize may have 32 bits, so the cast narrows: its value equals x only where x < some
// usize (here v.len()) is known. Before that, it is an unknown usize.
fn r3_cast(v: &Vec<u8>, x: u64) -> (r: u8)
    ensures
        x < v.len() ==> r == v[x as int],
{
    // ? assert(x as usize == x);
    if x >= v.len() as u64 { return 0; }  // ◀ R3
    let i = x as usize;
    v[i]
}

// R4 · `v.set(i, x)` on a `&mut Vec` changes the CONTEXT: afterwards v@ is the previous v@ with
// entry i replaced by x, with the same length, and every other entry unchanged. It adds the goal
// i < v.len().
fn r4_set(v: &mut Vec<u8>)
    requires
        old(v).len() == 3,
    ensures
        final(v)@ == seq![old(v)[0], 7u8, old(v)[2]],
{
    v.set(1, 7);  // ◀ R4
    // ? assert(v.len() == 3);
    // ? v.set(3, 0);
}

// R5 · a loop that changes a `&mut` Vec forgets everything about it, even its length, unless the
// invariant says it. `v.len() == old(v).len()` keeps the length (`old(v)` is v at the start of
// the function), so each `v.set(i, ..)` is in bounds.
fn r5_len(v: &mut Vec<u8>)
    ensures
        final(v).len() == old(v).len(),
{
    for i in 0..v.len()
        invariant
            v.len() == old(v).len(),  // ◀ R5
    {
        v.set(i, 0);
    }
}

// R6 · a FRAME invariant says what the loop has not touched yet keeps its old value:
// `forall|k: int| i <= k < v.len() ==> v[k] == old(v)[k]`. Each `set` changes one entry and leaves
// the others (R4), so the frame shrinks by one entry per pass and still holds.
fn r6_frame(v: &mut Vec<u8>, m: usize)
    requires
        m <= old(v).len(),
    ensures
        final(v).len() == old(v).len(),
        forall|k: int| m <= k < old(v).len() ==> final(v)[k] == old(v)[k],
{
    for i in 0..m
        invariant
            m <= v.len(),
            v.len() == old(v).len(),
            forall|k: int| i <= k < v.len() ==> v[k] == old(v)[k],  // ◀ R6
    {
        v.set(i, 1);
    }
}

// R7 · a copy at an OFFSET keeps "every entry written so far is right" with a shifted index,
// `forall|k: int| 0 <= k < i ==> v[off + k] == s[k]`, plus the bound that makes `off + i` a
// valid index, restated because the `requires` are not known inside the loop.
fn r7_offset(v: &mut Vec<u8>, off: usize, s: &Vec<u8>)
    requires
        off + s.len() <= old(v).len(),
    ensures
        forall|k: int| 0 <= k < s.len() ==> final(v)[off + k] == s[k],
{
    for i in 0..s.len()
        invariant
            off + s.len() <= v.len(),  // ◀ R7
            forall|k: int| 0 <= k < i ==> v[off + k] == s[k],  // ◀ R7
    {
        v.set(off + i, s[i]);
        // ? assert(v[off + i] == s[i as int]);
    }
}

// ==== Part W ==================================================================================

// W1 · R5 + R6 + R7: fill the entries [lo, hi) of v with the byte b and keep the rest. The frame
// covers both sides of the written range: k < lo, and k >= i (the loop runs over lo..hi, so i is
// already an index into v, not an offset from lo). The postcondition is an equation between
// sequences: the verifier compares them entry by entry by itself, so the pointwise invariants
// are enough.
fn w1_fill(v: &mut Vec<u8>, lo: usize, hi: usize, b: u8)
    requires
        lo <= hi <= old(v).len(),
    ensures
        final(v)@ == old(v)@.subrange(0, lo as int) + Seq::new((hi - lo) as nat, |j: int| b)
            + old(v)@.subrange(hi as int, old(v).len() as int),
{
    for i in lo..hi
        invariant
            hi <= v.len(),
            v.len() == old(v).len(),  // ◀ W1
            forall|k: int| 0 <= k < lo || i <= k < v.len() ==> v[k] == old(v)[k],  // ◀ W1
            forall|k: int| lo <= k < i ==> v[k] == b,  // ◀ W1
    {
        v.set(i, b);
    }
}

// W2 · R1 + R2: admit a request for the slots [off, off + k) of a table with cap slots, holding
// the ticket tag, when the table expects ticket want. The answer is Accept exactly when the
// ticket matches and the slots fit; the range test is written without overflow.
fn w2_admit(cap: u64, want: u32, tag: u32, off: u64, k: u64) -> (v: Verdict)
    ensures
        v is Accept <==> (tag == want && off + k <= cap),
{
    if tag != want { return Verdict::Reject; }  // ◀ W2
    if k > cap || off > cap - k {
        return Verdict::Reject;
    }
    Verdict::Accept
}

} // verus!
