/* Guide for H154 (Spatial hash by counting sort: every particle in exactly one bucket).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet).
  - When a postcondition or overflow check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/23_simulation_engine_kernels/H154_counting_sort_buckets/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H154` runs every experiment and
    prints what it says.
  - To try a checkpoint of the exercise's SKELETON, copy problem.rs to a scratch file, edit the
    copy, and run `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (lottery tickets, no grid).
Assumed: Verus basics (fn, requires/ensures, loops with invariants, u32/usize, Vec and v@, spec fn,
proof fn), Vec::new/push, for loops with loop isolation and s =~= t, equality of sequences element by
element (M037), vec![x; n] and v.set(i, x) (M124), old(p)/final(p) of a `&mut` parameter (E024), ghost
parameters Ghost(a): Ghost<int> (E040; only R7 uses them).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A ticket is a u32; it wins when it is a multiple of 7. wins(s) is the list of winning tickets of
// s, in their order in s; blanks(s) is the number of losing ones. Both peel off the LAST ticket.
pub open spec fn wins(s: Seq<u32>) -> Seq<u32>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else if s.last() % 7 == 0 {
        wins(s.drop_last()).push(s.last())
    } else {
        wins(s.drop_last())
    }
}

pub open spec fn blanks(s: Seq<u32>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { blanks(s.drop_last()) + if s.last() % 7 == 0 { 0nat } else { 1nat } }
}

// stair(k) = 1 + 2 + ... + k: the height of a staircase after k steps, step k being k high.
pub open spec fn stair(k: int) -> int
    decreases k,
{
    if k <= 0 { 0 } else { stair(k - 1) + k }
}

// ==== Part R ==================================================================================

// R1 · `assert(s.take(k + 1).drop_last() =~= s.take(k));` changes the CONTEXT. s.take(k) is the
// prefix of length k (short for s.subrange(0, k)). wins peels off the last ticket, so unfolding
// wins(s.take(k + 1)) needs "the longer prefix without its last ticket is the shorter prefix".
proof fn r1_next(s: Seq<u32>, k: int)
    requires
        0 <= k < s.len(),
        s[k] % 7 == 0,
    ensures
        wins(s.take(k + 1)) == wins(s.take(k)).push(s[k]),
{
    assert(s.take(k + 1).drop_last() =~= s.take(k));  // ◀ R1
}

// R2 · a recursive call changes the CONTEXT: it supplies the lemma for the shorter list. wins and
// blanks peel off the same ticket, so one step of each unfolds by itself and the two sides move
// together. Without the call nothing is known about wins(s.drop_last()).
proof fn r2_two_counts(s: Seq<u32>)
    ensures
        wins(s).len() + blanks(s) == s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        r2_two_counts(s.drop_last());  // ◀ R2
    }
}

// R3 · a fact about "a prefix of length i, against the whole list": recursion on the whole list
// until i is its length. Two `=~=` asserts change the CONTEXT. At the end, the prefix is the list
// itself; before that, the prefix is also a prefix of the list without its last ticket.
proof fn r3_prefix(s: Seq<u32>, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        wins(s.take(i)).len() <= wins(s).len(),
    decreases s.len(),
{
    if i == s.len() {
        assert(s.take(i) =~= s);  // ◀ R3
    } else {
        assert(s.take(i) =~= s.drop_last().take(i));  // ◀ R3
        r3_prefix(s.drop_last(), i);  // ◀ R3
    }
}

// R4 · what a list built by `push` holds. Three facts change the CONTEXT:
//   the broadcast lemma: s.push(x).contains(y) <==> s.contains(y) || y == x;
//   the recursive call: the claims for the shorter list;
//   the unfolding written as an equation: wins(s) is the shorter result, with or without a push.
//     Only then does the claim about the entries of the shorter result reach wins(s)[k].
// (The last assert writes s itself as a push, because this claim starts from s.contains(x).)
proof fn r4_all_found(s: Seq<u32>)
    ensures
        forall|k: int| 0 <= k < wins(s).len() ==> #[trigger] wins(s)[k] % 7 == 0,
        forall|x: u32| s.contains(x) && x % 7 == 0 ==> #[trigger] wins(s).contains(x),
    decreases s.len(),
{
    broadcast use vstd::seq_lib::lemma_seq_contains_after_push;  // ◀ R4

    if s.len() > 0 {
        r4_all_found(s.drop_last());  // ◀ R4
        assert(wins(s) == wins(s.drop_last()) || wins(s) == wins(s.drop_last()).push(s.last()));  // ◀ R4
        assert(s =~= s.drop_last().push(s.last()));  // ◀ R4
    }
}

// R5 · `v.clone()` on a Vec of integers changes the CONTEXT: the copy has the same view as v, and
// the two are independent. Changing the copy leaves v alone.
fn r5_clone(v: &Vec<u32>, i: usize) -> (r: (Vec<u32>, Vec<u32>))
    requires
        i < v.len(),
    ensures
        r.0@ == v@,
        r.1@ == v@.update(i as int, 0),
{
    let a = v.clone();
    let mut b = v.clone();
    // ? assert(a@ == v@ && b@ == v@);
    b.set(i, 0);  // ◀ R5
    // ? assert(b@ == v@);
    (a, b)
}

// R6 · s.subrange(a, b) is the block of s from a up to, not including, b. Its length b - a and
// its entries s[a + k] are known only when 0 <= a <= b <= s.len() is known. Each bound that is
// missing from the CONTEXT takes both facts away.
proof fn r6_block(s: Seq<u32>, a: int, b: int, k: int)
    requires
        0 <= a <= b,
        b <= s.len(),  // ◀ R6
        0 <= k < b - a,
    ensures
        s.subrange(a, b).len() == b - a,
        s.subrange(a, b)[k] == s[a + k],
{
}

// R7 · `row.set(at, x)` and blocks: a block [a, b) that ends at or before `at` keeps its contents
// (so does one that starts after `at`). The bound `b <= at` in the CONTEXT is what the verifier
// needs; it then compares the two blocks entry by entry without help. The probe is the other
// case: the block that ends exactly at `at` grows by a push.
fn r7_write(row: &mut Vec<u32>, at: usize, x: u32, Ghost(a): Ghost<int>, Ghost(b): Ghost<int>)
    requires
        at < old(row).len(),
        0 <= a <= b,
        b <= at,  // ◀ R7
    ensures
        final(row)@.subrange(a, b) == old(row)@.subrange(a, b),
{
    row.set(at, x);
    // ? assert(row@.subrange(a, at + 1) == old(row)@.subrange(a, at as int).push(x));
}

// R8 · the `#[trigger]` of a `forall` in a `for` loop's invariant: choose a term WITHOUT the loop
// variable i (here w[k]). Try it: move `#[trigger]` to wins(v@.take(i as int))[k]. The invariant is
// as true as before, but now it fails at the end of the body and at the loop's exit.
fn r8_copy(v: &Vec<u32>) -> (w: Vec<u32>)
    ensures
        w@ == wins(v@),
{
    let mut w: Vec<u32> = Vec::new();
    for i in 0..v.len()
        invariant
            w.len() == wins(v@.take(i as int)).len(),
            forall|k: int| 0 <= k < w.len() ==> #[trigger] w[k] == wins(v@.take(i as int))[k],  // ◀ R8
    {
        assert(v@.take(i + 1).drop_last() =~= v@.take(i as int));
        if v[i] % 7 == 0 {
            w.push(v[i]);
        }
    }
    assert(v@.take(v.len() as int) =~= v@);
    w
}

// (given for R9: a longer staircase is at least as high)
proof fn stair_mono(a: int, b: int)
    requires
        a <= b,
    ensures
        stair(a) <= stair(b),
    decreases b,
{
    if a < b && b > 0 {
        stair_mono(a, b - 1);
    }
}

// R9 · `assert forall|d| R(d) implies Q(d) by { lemma(…, d); }` changes the CONTEXT: a lemma about
// one d becomes a fact about all of them. In the block d is arbitrary and R(d) is known. Here
// stair(d) + d is inside step d + 1, which ends at stair(d + 1) <= stair(c).
proof fn r9_below(c: int, at: int)
    requires
        stair(c) <= at,
    ensures
        forall|d: int| 0 <= d < c ==> #[trigger] stair(d) + d < at,
{
    assert forall|d: int| 0 <= d < c implies #[trigger] stair(d) + d < at by {
        // ? assert(stair(d + 1) == stair(d) + d + 1);
        // ? assert(stair(d + 1) <= stair(c));
        stair_mono(d + 1, c);  // ◀ R9
    }
}

// R10 · a `proof fn` with a result returns a WITNESS. r10_flip walks down from d until the value
// changes; `ensures` says what is known about the returned k, and nothing else is.
proof fn r10_flip(b: Seq<bool>, d: int) -> (k: int)
    requires
        0 <= d < b.len(),
        !b[0],
        b[d],
    ensures
        0 <= k < d,
        !b[k] && b[k + 1],
    decreases d,
{
    if b[d - 1] {
        r10_flip(b, d - 1)
    } else {
        d - 1
    }
}

proof fn r10_use(b: Seq<bool>)
    requires
        b.len() > 0,
        !b[0],
        b.last(),
    ensures
        exists|k: int| 0 <= k < b.len() - 1 && !#[trigger] b[k] && b[k + 1],
{
    let k = r10_flip(b, b.len() - 1);  // ◀ R10
    // ? assert(k == b.len() - 2);
}

// R11 · `contains` through a block: from s.subrange(a, b) == t and t.contains(x) follows
// s.contains(x). But "t contains every x < 10" is a forall with the trigger t.contains(x), and
// the goal mentions only s.contains(x): naming the term changes the CONTEXT.
proof fn r11_inside(s: Seq<u32>, a: int, b: int, t: Seq<u32>)
    requires
        0 <= a <= b <= s.len(),
        s.subrange(a, b) == t,
        forall|x: u32| x < 10 ==> #[trigger] t.contains(x),
    ensures
        forall|x: u32| x < 10 ==> #[trigger] s.contains(x),
{
    assert forall|x: u32| x < 10 implies #[trigger] s.contains(x) by {
        assert(t.contains(x));  // ◀ R11
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R7: copy the winners of v into w, from position lo on. `at` is the next free
// position. Invariants: at is lo plus the number of winners so far, and the block [lo, at) holds
// them. r2_two_counts bounds that number by i, so w.set(at, …) stays inside w.
fn w1_one_lane(v: &Vec<u32>, w: &mut Vec<u32>, lo: usize)
    requires
        lo + v.len() <= old(w).len(),
    ensures
        final(w).len() == old(w).len(),
        final(w)@.subrange(lo as int, lo + wins(v@).len()) == wins(v@),
{
    let mut at = lo;
    for i in 0..v.len()
        invariant
            lo + v.len() <= w.len(),
            w.len() == old(w).len(),
            at == lo + wins(v@.take(i as int)).len(),  // ◀ W1
            w@.subrange(lo as int, at as int) == wins(v@.take(i as int)),  // ◀ W1
    {
        proof {
            assert(v@.take(i + 1).drop_last() =~= v@.take(i as int));  // ◀ W1
            r2_two_counts(v@.take(i as int));  // ◀ W1
        }
        if v[i] % 7 == 0 {
            w.set(at, v[i]);
            at = at + 1;
            // ? assert(w@.subrange(lo as int, at as int) == wins(v@.take(i + 1)));
        }
    }
    assert(v@.take(v.len() as int) =~= v@);  // ◀ W1
}

// W2 · R6 + R9: two blocks side by side, t (even entries) and u (odd entries), neither with a
// repeat. For two positions j1 != j2, say which entry of which block each one is. In the same
// block the entries differ by no_duplicates, in different blocks by parity.
proof fn w2_two_blocks(s: Seq<u32>, m: int, t: Seq<u32>, u: Seq<u32>)
    requires
        0 <= m <= s.len(),
        s.subrange(0, m) == t,
        s.subrange(m, s.len() as int) == u,
        t.no_duplicates(),
        u.no_duplicates(),
        forall|k: int| 0 <= k < t.len() ==> #[trigger] t[k] % 2 == 0,
        forall|k: int| 0 <= k < u.len() ==> #[trigger] u[k] % 2 == 1,
    ensures
        s.no_duplicates(),
{
    assert forall|j1: int, j2: int| 0 <= j1 < s.len() && 0 <= j2 < s.len() && j1 != j2
        implies s[j1] != s[j2] by {
        assert(if j1 < m { s[j1] == t[j1] } else { s[j1] == u[j1 - m] });  // ◀ W2
        assert(if j2 < m { s[j2] == t[j2] } else { s[j2] == u[j2 - m] });  // ◀ W2
    }
}

} // verus!
