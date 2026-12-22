/* Guide for H161 (Heapsort on a slice).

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
  - From a terminal: `tools/check-file verus/hard/03_vec_and_slice_algorithms/H161_heapsort/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H161` runs every experiment and prints what it says
    (it needs solution.rs in this folder). `tools/check-file <copy>` verifies a copy of
    problem.rs or solution.rs that you made for a SKELETON checkpoint.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a line of readings instead of a
tree, and a loop that lowers entries instead of moving the largest one).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, u64, usize,
spec fn, proof fn, `proof { }` blocks), slices with s@ and `s[i] = x`, `old(s)`/`final(s)` for a
`&mut` parameter, `forall` with `#[trigger]`, and the multiset of a sequence, s.to_multiset().
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A slice of sensor readings (u64).
// calm_except(s, k): every reading except the one at k is <= 100. It is opaque: its body is known
// only where a proof says reveal(calm_except).
#[verifier::opaque]
spec fn calm_except(s: Seq<u64>, k: int) -> bool {
    forall|i: int| 0 <= i < s.len() && i != k ==> s[i] <= 100
}

// capped(s, end, b): each of the first `end` readings is <= b.
spec fn capped(s: Seq<u64>, end: int, b: u64) -> bool {
    forall|i: int| 0 <= i < end ==> s[i] <= b
}

// Exchange s[i] and s[j].
fn exchange(s: &mut [u64], i: usize, j: usize)
    requires
        i < s.len(),
        j < s.len(),
    ensures
        final(s)@ == old(s)@.update(i as int, old(s)@[j as int]).update(j as int, old(s)@[i as int]),
{
    let t = s[i];
    s[i] = s[j];
    s[j] = t;
}

// ==== Part R ==================================================================================

// R1 · `reveal(f);` for an opaque spec fn f changes the CONTEXT: from this line to the end of the
// block, f's body is known. Before it, f(s, k) is only a name: the verifier can pass it on, but
// it cannot take a fact about an entry of s out of it.
proof fn r1_reveal(s: Seq<u64>, k: int)
    requires
        calm_except(s, k),
        s[k] <= 100,
    ensures
        capped(s, s.len() as int, 100),
{
    // ? assert(forall|i: int| 0 <= i < s.len() && i != k ==> s[i] <= 100);
    reveal(calm_except);  // ◀ R1
}

// R2 · `assert(f(..)) by { reveal(f); }` changes the CONTEXT by one fact, f(..). The reveal stays
// inside the braces, so the rest of the body still sees f as a name. That is how an opaque
// predicate gets established at the start of a proof that otherwise only passes it on.
proof fn r2_local_reveal(s: Seq<u64>)
    requires
        s.len() == 2,
        s[1] <= 100,
        calm_except(s, 1),
    ensures
        calm_except(s, 0),
{
    assert(calm_except(s, 0)) by { reveal(calm_except); }  // ◀ R2
    // ? assert(s[0] <= 100);
}

// R3 · a step lemma says what one write does to an opaque predicate. Its ensures speaks about
// s.update(..), the contents AFTER the write, and its requires about the contents before. The call
// goes in a proof block BEFORE the write, on s@ as it is then. It changes the CONTEXT: when the
// exchange makes s@ equal to that updated sequence, the predicate is known for the new s@.
proof fn r3_step(s: Seq<u64>, k: int, c: int)
    requires
        0 <= k < s.len(),
        0 <= c < s.len(),
        calm_except(s, k),
    ensures
        calm_except(s.update(k, s[c]).update(c, s[k]), c),
{
    reveal(calm_except);
}

fn r3_move(s: &mut [u64], k: usize, c: usize)
    requires
        k < s.len(),
        c < s.len(),
        calm_except(s@, k as int),
    ensures
        calm_except(final(s)@, c as int),
{
    proof { r3_step(s@, k as int, c as int); }  // ◀ R3
    exchange(s, k, c);
    // ? proof { r3_step(s@, k as int, c as int); }
}

// R4 · `loop invariant J ensures E decreases d { … break; … }` changes the GOAL LIST: there is no
// guard. J must hold before the loop and after each pass, J and E at every `break`, and after the
// loop J and E are known. Without E, the code after the loop knows only J: the reason for
// stopping is lost.
fn r4_first_loud(s: &[u64]) -> (r: usize)
    ensures
        r <= s.len(),
        capped(s@, r as int, 100),
        r < s.len() ==> s[r as int] > 100,
{
    let mut r: usize = 0;
    loop
        invariant
            r <= s.len(),
            capped(s@, r as int, 100),
        ensures
            r == s.len() || s[r as int] > 100,  // ◀ R4
        decreases s.len() - r,  // ◀ R4
    {
        if r == s.len() { break; }
        if s[r] > 100 { break; }
        r = r + 1;
    }
    // ? assert(r == s.len());
    r
}

// R5 · an `ensures` with its own quantifier, `forall|b: u64| capped(old, b) ==> capped(new, b)`, says
// "every bound survives", for bounds the caller picks later. It changes the caller's CONTEXT,
// but only for a b whose trigger term appears: `capped(old(s)@, ..)` with s as it is BEFORE the
// call. The caller writes that term in an assert before the call.
fn r5_halve(s: &mut [u64], i: usize)
    requires
        i < s.len(),
    ensures
        old(s).len() == final(s).len(),
        forall|b: u64| #![trigger capped(old(s)@, old(s).len() as int, b)]
            capped(old(s)@, old(s).len() as int, b) ==> capped(final(s)@, old(s).len() as int, b),
{
    s[i] = s[i] / 2;
}

fn r5_caller(s: &mut [u64])
    requires
        s.len() > 0,
        forall|i: int| 0 <= i < s.len() ==> s[i] <= 100,
    ensures
        forall|i: int| 0 <= i < final(s).len() ==> final(s)[i] <= 100,
{
    assert(capped(s@, s.len() as int, 100));  // ◀ R5
    r5_halve(s, 0);
    // ? assert(capped(s@, s.len() as int, 100));
}

// R6 · a frame clause, `forall|j: int| end <= j < final(s).len() ==> final(s)[j] == old(s)[j]`, changes
// the caller's CONTEXT: the cells from `end` on are the same after the call. A caller knows
// nothing about a `&mut` slice after a call except what the ensures say, so a fn that works on a
// prefix must say that it leaves the rest alone.
fn r6_lower(s: &mut [u64], end: usize, b: u64)
    requires
        end <= s.len(),
    ensures
        old(s).len() == final(s).len(),
        forall|k: int| 0 <= k < end ==> final(s)[k] <= b && final(s)[k] <= old(s)[k],
        forall|j: int| end <= j < final(s).len() ==> final(s)[j] == old(s)[j],  // ◀ R6
{
    for r in 0..end
        invariant
            s.len() == old(s).len(),
            end <= s.len(),
            forall|k: int| 0 <= k < r ==> s[k] <= b && s[k] <= old(s)[k],
            forall|k: int| r <= k < s.len() ==> s[k] == old(s)[k],
    {
        if s[r] > b {
            s[r] = b;
        }
    }
}

fn r6_caller(s: &mut [u64])
    requires
        s.len() == 5,
    ensures
        final(s)[4] == old(s)[4],
{
    r6_lower(s, 3, 7);
}

// R7 · a recursive lemma walks an index down to 0. links(s) says each reading is >= the one at half
// its index. For i > 0 the recursive call gives s[0] <= s[half(i)], and links gives the last link.
// To use the lemma at every index, call it inside `assert forall|i| R(i) implies Q(i) by { … }`,
// where i is arbitrary and R(i) is known. Both calls change the CONTEXT.
spec fn half(i: int) -> int {
    i / 2
}

spec fn links(s: Seq<u64>) -> bool {
    forall|i: int| 0 < i < s.len() ==> #[trigger] s[half(i)] <= #[trigger] s[i]
}

proof fn r7_walk(s: Seq<u64>, i: int)
    requires
        links(s),
        0 <= i < s.len(),
    ensures
        s[0] <= s[i],
    decreases i,
{
    if i > 0 {
        // ? assert(s[half(i)] <= s[i]);
        r7_walk(s, half(i));  // ◀ R7
    }
}

proof fn r7_everywhere(s: Seq<u64>, a: u64)
    requires
        links(s),
        s.len() > 0,
        a == s[0],
    ensures
        forall|i: int| 0 <= i < s.len() ==> a <= s[i],
{
    assert forall|i: int| 0 <= i < s.len() implies a <= s[i] by {
        r7_walk(s, i);  // ◀ R7
    }
}

// R8 · a countdown loop, `while i > 0` with `i = i - 1` as the first line of the body, changes the
// GOAL LIST like any loop. Its claim covers the indexes from i up. It starts at the first i for
// which the claim says nothing, and each pass adds index i. At i == 0 it covers everything.
// The loop below clears each cell k that has a partner cell 2k. No k >= n - n / 2 has one.
fn r8_countdown(s: &mut [u64])
    ensures
        forall|k: int| 0 <= k && 2 * k < final(s).len() ==> final(s)[k] == 0,
{
    let n = s.len();
    let mut i = n - n / 2;
    while i > 0
        invariant
            s.len() == n,
            i <= n - n / 2,  // ◀ R8
            forall|k: int| i <= k && 2 * k < n ==> s[k] == 0,  // ◀ R8
        decreases i,
    {
        i = i - 1;
        s[i] = 0;
    }
}

// R9 · a cross invariant relates the part a loop still works on to the part it has finished. Below,
// each cell gets the minimum of itself and everything to its right, from the back. "The finished
// part is in order" is not enough to put one more cell in front of it: the loop must also know
// that the value it carries, m, is <= every finished cell. Both change the GOAL LIST.
fn r9_suffix_minima(s: &mut [u64])
    ensures
        forall|i: int, j: int| 0 <= i < j < final(s).len() ==> final(s)[i] <= final(s)[j],
{
    let mut end = s.len();
    let mut m = u64::MAX;
    while end > 0
        invariant
            end <= s.len(),
            forall|i: int, j: int| end <= i < j < s.len() ==> s[i] <= s[j],  // ◀ R9
            forall|j: int| end <= j < s.len() ==> m <= s[j],  // ◀ R9
        decreases end,
    {
        end = end - 1;
        if s[end] < m {
            m = s[end];
        }
        s[end] = m;
    }
}

// ==== Part W ==================================================================================

// A line of readings that should fall from left to right.
// falls_from(s, lo, end): in the first `end` readings, each neighbour pair from lo on is in order.
spec fn falls_from(s: Seq<u64>, lo: int, end: int) -> bool {
    forall|i: int| lo < i < end ==> s[i - 1] >= #[trigger] s[i]
}

// The pair (k, k + 1) may be out of order. All others are in order, and the readings on both sides
// of k are in order with each other.
#[verifier::opaque]
spec fn falls_except(s: Seq<u64>, k: int, end: int) -> bool {
    &&& forall|i: int| 0 < i < end && i - 1 != k ==> s[i - 1] >= #[trigger] s[i]
    &&& 0 < k && k + 1 < end ==> s[k - 1] >= s[k + 1]
}

proof fn w1_step(s: Seq<u64>, k: int, end: int)
    requires
        0 <= k,
        k + 1 < end <= s.len(),
        falls_except(s, k, end),
        s[k] < s[k + 1],
    ensures
        falls_except(s.update(k, s[k + 1]).update(k + 1, s[k]), k + 1, end),
{
    reveal(falls_except);
}

proof fn w1_done(s: Seq<u64>, k: int, end: int)
    requires
        falls_except(s, k, end),
        k + 1 < end ==> s[k] >= s[k + 1],
    ensures
        falls_from(s, 0, end),
{
    reveal(falls_except);
}

// W1 · R1 + R2 + R3 + R4, with R5's and R6's clauses: the first reading may be too small for its
//   place. Move it right, one exchange at a time, until the first `hi` readings fall.
//   before the loop: the opaque invariant at k = 0 (R2);
//   at each break: the exception is gone (w1_done); before each exchange: the step lemma (R3);
//   the frame and the bounds are carried by the invariant, in the same words as the ensures.
fn w1_sink(s: &mut [u64], hi: usize)
    requires
        0 < hi <= s.len(),
        falls_from(s@, 1, hi as int),
    ensures
        falls_from(final(s)@, 0, hi as int),
        forall|j: int| hi <= j < final(s).len() ==> final(s)[j] == old(s)[j],
        forall|b: u64| #![trigger capped(old(s)@, hi as int, b)]
            capped(old(s)@, hi as int, b) ==> capped(final(s)@, hi as int, b),
{
    let mut k: usize = 0;
    assert(falls_except(s@, 0, hi as int)) by { reveal(falls_except); }  // ◀ W1
    loop
        invariant
            k < hi <= s.len(),
            falls_except(s@, k as int, hi as int),
            forall|j: int| hi <= j < s.len() ==> s[j] == old(s)[j],  // ◀ W1
            forall|b: u64| #![trigger capped(old(s)@, hi as int, b)] capped(old(s)@, hi as int, b) ==> capped(s@, hi as int, b),  // ◀ W1
        ensures
            falls_from(s@, 0, hi as int),
        decreases hi - k,
    {
        if k + 1 == hi || s[k] >= s[k + 1] {
            proof { w1_done(s@, k as int, hi as int); }
            break;
        }
        proof { w1_step(s@, k as int, hi as int); }  // ◀ W1
        exchange(s, k, k + 1);
        k = k + 1;
    }
}

// W2 · R6 + R9: a countdown over `end` that calls a helper on the prefix [0, end). Each pass lowers
//   the prefix to its right neighbour (r6_lower), then counts that neighbour as finished.
//   invariants: the finished part is in order, and every unfinished cell is <= every finished one.
//   The helper's frame keeps the first, its bounds keep the second.
fn w2_stairs(s: &mut [u64])
    ensures
        forall|i: int, j: int| 0 <= i < j < final(s).len() ==> final(s)[i] <= final(s)[j],
{
    let mut end = s.len();
    while end > 1
        invariant
            end <= s.len(),  // ◀ W2
            forall|i: int, j: int| end <= i < j < s.len() ==> s[i] <= s[j],  // ◀ W2
            forall|i: int, j: int| 0 <= i < end <= j < s.len() ==> s[i] <= s[j],  // ◀ W2
        decreases end,
    {
        let b = s[end - 1];
        r6_lower(s, end - 1, b);  // ◀ W2
        end = end - 1;
    }
}

} // verus!
