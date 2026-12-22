/* Guide for M100 (Fork two half-sums).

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
  - From a terminal: `tools/check-file verus/medium/08_concurrency/M100_fork_join_two_halves/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M100` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (bytes and zeros, no sums).
Assumed: Verus basics (fn, requires/ensures, u32/u64, Vec and v@, Seq and subrange, spec fn,
proof fn, proof { } blocks) and E074 (Join a spawned thread).
*/
use vstd::prelude::*;
use vstd::thread::{spawn, JoinHandle};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// zeros(s) = how many bytes of s are 0. Like most recursive spec fns on sequences it peels off the
// LAST element: zeros(s) is defined from zeros(s.drop_last()).
spec fn zeros(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { zeros(s.drop_last()) + if s.last() == 0 { 1int } else { 0int } }
}

// Cutting s at m cuts the count in two. It is proved here, and R4 and W2 use it.
proof fn lemma_zeros_cut(s: Seq<u8>, m: int)
    requires
        0 <= m <= s.len(),
    ensures
        zeros(s) == zeros(s.subrange(0, m)) + zeros(s.subrange(m, s.len() as int)),
    decreases s.len(),
{
    if m == s.len() {
        assert(s =~= s.subrange(0, m));
    } else {
        let p = s.drop_last();
        lemma_zeros_cut(p, m);
        assert(p.subrange(0, m) =~= s.subrange(0, m));
        assert(p.subrange(m, p.len() as int) =~= s.subrange(m, s.len() as int).drop_last());
    }
}

// ==== Part R ==================================================================================

// R1 · `let tail = head.split_off(at);` cuts a Vec in two with one call, no loop. It adds the
// GOAL at <= head.len(). Then the CONTEXT has head@ == old head@.subrange(0, at), and tail@ is the
// rest. split_off changes head, so head must be `mut`: rebind a parameter first, `let mut head = v;`.
// In proofs v@ still means the whole Vec as it was passed in, even after v has moved into head.
fn r1_cut(v: Vec<u8>) -> (r: (Vec<u8>, Vec<u8>))
    requires
        v.len() >= 3,  // ◀ R1
    ensures
        r.0@ == v@.subrange(0, 3),
        r.1@ == v@.subrange(3, v.len() as int),
{
    // ? let bad = v.split_off(3);
    let mut head = v;
    let tail = head.split_off(3);
    // ? assert(head@ + tail@ == v@);
    // ? assert(head@ == v@);
    // ? assert(tail.len() > 0);
    (head, tail)
}

// R2 · a `move` closure that uses `v` takes the whole Vec into the thread: no other thread can touch
// it, so there is no lock and no data race. Its `ensures` may talk about v@, and it changes the
// CONTEXT of whoever holds the handle: h.predicate(x) implies those clauses about x, and nothing
// else. What the function knew about v (its requires) is known inside the closure.
fn r2_first(v: Vec<u8>) -> (h: JoinHandle<u8>)
    requires
        v.len() > 0,
    ensures
        forall|x: u8| #[trigger] h.predicate(x) ==> x == v@[0],
{
    let h = spawn(
        move || -> (x: u8)
            ensures x == v@[0],  // ◀ R2
        {
            // ? assert(v.len() > 0);
            v[0]
        },
    );
    // ? let n = v.len();
    // ? assert(v@.len() > 0);
    h
}

// R3 · a bound on a recursive spec fn needs INDUCTION. The verifier unfolds zeros(s) one level, to
// zeros(s.drop_last()) plus 0 or 1, and knows nothing about zeros(s.drop_last()). Calling the lemma
// on s.drop_last() adds its ensures for that shorter sequence to the CONTEXT. The call has the GOAL
// that `decreases` gets smaller, so it needs s.len() > 0.
proof fn r3_zeros_bound(s: Seq<u8>)
    ensures
        0 <= zeros(s) <= s.len(),
    decreases s.len(),
{
    // ? r3_zeros_bound(s.drop_last());
    if s.len() > 0 {
        r3_zeros_bound(s.drop_last());  // ◀ R3
    }
}

// R4 · a `Ghost(s): Ghost<Seq<u8>>` parameter brings a sequence that only proofs may read. Here the
// running code has two counts, and the ghost s says what they count. A lemma call in a proof block
// changes the CONTEXT: lemma_zeros_cut(s, 4) relates the counts of the two parts to zeros(s).
fn r4_any_zero(a: u32, b: u32, Ghost(s): Ghost<Seq<u8>>) -> (r: bool)
    requires
        s.len() >= 4,
        a == zeros(s.subrange(0, 4)),
        b == zeros(s.subrange(4, s.len() as int)),
    ensures
        r == (zeros(s) != 0),
{
    // ? let n = s.len();
    // ? lemma_zeros_cut(s, 4);
    proof { lemma_zeros_cut(s, 4); }  // ◀ R4
    // ? assert(a + b == zeros(s));
    !(a == 0 && b == 0)
}

// R5 · `a + b` in exec code has the overflow GOAL a + b < 2^32. Knowing a == zeros(s) exactly does
// not help: the verifier has no upper bound on zeros(s) until a lemma supplies one. After the calls,
// a <= s.len() and b <= t.len(), and the lengths are bounded by the requires.
fn r5_add(a: u32, b: u32, Ghost(s): Ghost<Seq<u8>>, Ghost(t): Ghost<Seq<u8>>) -> (r: u32)
    requires
        s.len() <= 1000,
        t.len() <= 1000,
        a == zeros(s),
        b == zeros(t),
    ensures
        r == zeros(s) + zeros(t),
{
    // ? assert(a <= s.len());
    proof { r3_zeros_bound(s); r3_zeros_bound(t); }  // ◀ R5
    // ? assert(a + b <= 2000);
    a + b
}

// ==== Part W ==================================================================================

// W1 · R1 + R2, twice: a packet is a 4-byte header followed by a payload. One thread takes the
// header and returns its first byte, the other takes the payload and returns its length. Each handle
// in the returned pair carries its own promise, stated about the whole packet v.
fn w1_packet(v: Vec<u8>) -> (r: (JoinHandle<u8>, JoinHandle<usize>))
    requires
        v.len() >= 4,
    ensures
        forall|x: u8| #[trigger] r.0.predicate(x) ==> x == v@[0],
        forall|n: usize| #[trigger] r.1.predicate(n) ==> n == v@.len() - 4,
{
    let mut header = v;
    let payload = header.split_off(4);
    let first = spawn(
        move || -> (x: u8)
            ensures x == header@[0],  // ◀ W1
        { header[0] },
    );
    let size = spawn(
        move || -> (n: usize)
            ensures n == payload@.len(),  // ◀ W1
        { payload.len() },
    );
    // ? assert(payload@.len() == v@.len() - 4);
    (first, size)
}

// W2 · R3 + R4 + R5: how many bytes are NOT zero, from the length n and the counts a and b of the
// two parts of s. The cut lemma makes a + b the count of all of s, and the bound says that this is at
// most n, so neither subtraction goes below 0.
fn w2_nonzero(n: u32, a: u32, b: u32, Ghost(s): Ghost<Seq<u8>>) -> (r: u32)
    requires
        s.len() >= 4,
        n == s.len(),
        a == zeros(s.subrange(0, 4)),
        b == zeros(s.subrange(4, s.len() as int)),
    ensures
        r == s.len() - zeros(s),
{
    proof {
        lemma_zeros_cut(s, 4);  // ◀ W2
        r3_zeros_bound(s);  // ◀ W2
    }
    n - a - b
}

} // verus!
