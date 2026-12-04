/* Guide for H140 (readv/writev iovec import and gather).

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
  - From a terminal: `tools/check-file verus/hard/21_kernel_services/H140_readv_iovec_gather/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H140` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a packing list of boxes stands
in for the iovec, a box for a byte, its item for the byte's address; no user memory).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, loop isolation, u32/u64,
Vec and v@, push, spec fn, proof fn, Option), and M037's unfolding of a last-element spec fn.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A packing list s: entry (qty, item) means qty boxes, each holding item. boxes(s) is the number
// of boxes, and labels(s) is the item in every box, entry after entry. Both peel off the LAST
// entry, like most recursive spec fns on sequences. SHELF_CAP is how many boxes fit on a shelf.
pub const SHELF_CAP: u32 = 50_000;

pub open spec fn boxes(s: Seq<(u32, u32)>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { boxes(s.drop_last()) + s.last().0 }
}

pub open spec fn run(e: (u32, u32)) -> Seq<u32> {
    Seq::new(e.0 as nat, |k: int| e.1)
}

pub open spec fn labels(s: Seq<(u32, u32)>) -> Seq<u32>
    decreases s.len(),
{
    if s.len() == 0 { Seq::empty() } else { labels(s.drop_last()) + run(s.last()) }
}

// ==== Part R ==================================================================================

// R1 · `assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i));` changes the CONTEXT.
// boxes and labels peel off the LAST entry, so unfolding them on the prefix of i + 1 entries needs
// "that prefix without its last entry is the prefix of i entries". The verifier does not see that
// by itself; `=~=` makes it compare the two sequences element by element (extensionality). One
// such assert unfolds every spec fn of that shape at once.
proof fn r1_unfold(s: Seq<(u32, u32)>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        boxes(s.subrange(0, i + 1)) == boxes(s.subrange(0, i)) + s[i].0,
        labels(s.subrange(0, i + 1)) == labels(s.subrange(0, i)) + run(s[i]),
{
    // ? assert(boxes(s.subrange(0, i + 1)) == boxes(s.subrange(0, i)) + s[i].0);
    assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i));  // ◀ R1
}

// R2 · a recursive call in a proof fn changes the CONTEXT: it is the induction hypothesis.
// With `decreases s.len()`, calling the lemma on s.drop_last() gives its ensures for the shorter
// sequence, and the verifier unfolds boxes(s) one level by itself to finish. Verus never does
// induction on its own: without the call it knows nothing about boxes(s.drop_last()).
proof fn r2_nonneg(s: Seq<(u32, u32)>)
    ensures
        boxes(s) >= 0,
    decreases s.len(),
{
    if s.len() > 0 {
        r2_nonneg(s.drop_last());  // ◀ R2
    }
}

// R3 · induction UPWARD on a prefix length changes the GOAL LIST: `decreases s.len() - m` and a
// recursive call at m + 1 walk the prefix length up to s.len(). Each step needs the one-entry
// unfold (R1, called as a lemma), and the base case m == s.len() needs s.subrange(0, m) =~= s:
// the whole sequence as a prefix of itself is not known without it. The same three steps also
// prove the is_prefix_of clause: no transitivity step for is_prefix_of is needed.
proof fn r3_prefix(s: Seq<(u32, u32)>, m: int)
    requires
        0 <= m <= s.len(),
    ensures
        boxes(s.subrange(0, m)) <= boxes(s),
        labels(s.subrange(0, m)).is_prefix_of(labels(s)),
    decreases s.len() - m,
{
    if m < s.len() {
        r3_prefix(s, m + 1);  // ◀ R3
        r1_unfold(s, m);  // ◀ R3
    } else {
        assert(s.subrange(0, m) =~= s);  // ◀ R3
    }
}

// R4 · `+` on sequences and `Seq::new(n, f)` change nothing you must prove: their facts are
// automatic. (a + b)[a.len() + j] == b[j], (a + b).len() == a.len() + b.len(), and
// Seq::new(n, f)[j] == f(j) for 0 <= j < n. So an index into a concatenation is found by
// subtracting the first part's length. The probes show what the verifier already knows.
// p.is_prefix_of(q) (vstd) carries an index one way only: from a term p[k] to q[k]. A goal about
// q[k] alone does not bring p[k] in, so state the fact about p[k] first (r4_prefix_index).
proof fn r4_concat(a: Seq<u32>, e: (u32, u32), j: int)
    requires
        0 <= j < e.0,
    ensures
        (a + run(e))[a.len() + j] == e.1,
{
    // ? assert((a + run(e)).len() == a.len() + e.0);
    // ? assert(a.is_prefix_of(a + run(e)));
}

proof fn r4_prefix_index(a: Seq<u32>, e: (u32, u32), q: Seq<u32>, j: int)
    requires
        0 <= j < e.0,
        (a + run(e)).is_prefix_of(q),
    ensures
        q[a.len() + j] == e.1,
{
    // ? assert(q[a.len() + j] == e.1);
    assert((a + run(e))[a.len() + j] == e.1);  // ◀ R4
}

// R5 · a running sum of untrusted values against a cap changes the GOAL LIST: `t + v[i]` must not
// overflow, and no bound on v[i] exists. Compare without adding: `if v[i] > CAP - t { … }`, with
// the invariant t <= CAP so that `CAP - t` cannot underflow. After the test, t + v[i] <= CAP.
fn r5_cap(v: &Vec<u32>) -> (t: u32)
    ensures
        t <= SHELF_CAP,
{
    let mut t: u32 = 0;
    for i in 0..v.len()
        invariant
            t <= SHELF_CAP,  // ◀ R5
    {
        // ? if t + v[i] > SHELF_CAP { return t; }
        if v[i] > SHELF_CAP - t {
            return t;
        }
        t = t + v[i];
    }
    t
}

// R6 · a flag invariant `bad == exists|j: int| 0 <= j < i && P(j)` changes the GOAL LIST: the loop
// records a failure without returning, so a later check (one with higher precedence) still runs.
// At the end, i == v.len() turns the invariant into the ensures. #[trigger] names the term that
// lets the verifier use the `exists`.
fn r6_flag(v: &Vec<(u32, u32)>) -> (bad: bool)
    ensures
        bad == exists|j: int| 0 <= j < v.len() && #[trigger] v[j].0 == 0,
{
    let mut bad = false;
    for i in 0..v.len()
        invariant
            bad == exists|j: int| 0 <= j < i && #[trigger] v[j].0 == 0,  // ◀ R6
    {
        if v[i].0 == 0 {
            bad = true;
        }
    }
    bad
}

// R7 · `proof { lemma(args); }` in exec code changes the CONTEXT: the lemma's ensures, for those
// args, are known after the call (its requires become goals there). A loop that grows a total
// one entry at a time calls the one-entry unfold (R1) each pass; after the loop, one =~= says the
// prefix of all v.len() entries is v@.
fn r7_lemma_call(v: &Vec<(u32, u32)>) -> (t: u64)
    requires
        v.len() <= 1000,
    ensures
        t == boxes(v@),
{
    let mut t: u64 = 0;
    for i in 0..v.len()
        invariant
            v.len() <= 1000,
            t == boxes(v@.subrange(0, i as int)),
            t <= i * 0xFFFF_FFFF,
    {
        proof { r1_unfold(v@, i as int); }  // ◀ R7
        t = t + v[i].0 as u64;
    }
    assert(v@.subrange(0, v.len() as int) =~= v@);  // ◀ R7
    t
}

// R8 · an inner loop changes the CONTEXT like any loop: inside it only ITS invariants are known.
// The outer loop's invariants, the outer `i < n` and the function's `requires` are all forgotten,
// so the inner loop restates each one it needs.
fn r8_nested(n: u32) -> (c: u32)
    requires
        n <= 1000,
    ensures
        c == 10 * n,
{
    let mut c: u32 = 0;
    for i in 0..n
        invariant
            n <= 1000,
            c == 10 * i,
    {
        for j in 0..10u32
            invariant
                n <= 1000,  // ◀ R8
                i < n,  // ◀ R8
                c == 10 * i + j,
        {
            c = c + 1;
        }
    }
    c
}

// ==== Part W ==================================================================================

// W1 · R1 + R7 + R8: expand the packing list into one label per box, with nested loops. The outer
// loop's invariant says w is the labels of the first i entries. The inner loop restates what it
// needs (R8) and says w is those labels plus the first j labels of entry i. After the inner loop
// the R1 lemma, called there (R7), says that is the labels of the first i + 1 entries.
fn w1_expand(s: &Vec<(u32, u32)>) -> (w: Vec<u32>)
    ensures
        w@ == labels(s@),
{
    let mut w: Vec<u32> = Vec::new();
    for i in 0..s.len()
        invariant
            w@ == labels(s@.subrange(0, i as int)),
    {
        let (qty, item) = s[i];
        for j in 0..qty
            invariant
                (qty, item) == s@[i as int],  // ◀ W1
                w@ == labels(s@.subrange(0, i as int)) + run(s@[i as int]).subrange(0, j as int),  // ◀ W1
        {
            w.push(item);
        }
        proof { r1_unfold(s@, i as int); }  // ◀ W1
    }
    assert(s@.subrange(0, s.len() as int) =~= s@);  // ◀ W1
    w
}

} // verus!
