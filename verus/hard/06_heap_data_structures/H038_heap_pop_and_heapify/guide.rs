/* Guide for H038 (Binary heap: pop-min and heapify).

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
  - From a terminal: `tools/check-file verus/hard/06_heap_data_structures/H038_heap_pop_and_heapify/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H038` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, copy your problem.rs (or solution.rs), edit the copy and run
    `tools/check-file <copy>` (it prints the whole output; plain `./check` prints the last 25
    lines and only the message and location of each earlier error).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no heap, no parent index, no
swaps).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, u32/u64,
Vec and v@, v.set, spec fn, proof fn with decreases), old(v)/final(v) on a `&mut` parameter,
Seq::to_multiset and `broadcast use` (E031), the exchange helper and the except-at-k invariant of
M079.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A tray of eggs: w: Vec<u32>, where w[i] is the weight in grams of the egg in slot i.
// capped_from(s, lo): every egg from slot lo on weighs at most 60 g (slots below lo: no claim).
spec fn capped_from(s: Seq<u32>, lo: int) -> bool {
    forall|j: int| lo <= j < s.len() ==> #[trigger] s[j] <= 60
}

// steps_up(s): every egg is at least as heavy as the egg in the slot before it.
spec fn steps_up(s: Seq<u32>) -> bool {
    forall|j: int| 0 < j < s.len() ==> s[j - 1] <= #[trigger] s[j]
}

// Following the slots back one at a time: in a tray that steps up, slot 0 is the lightest.
proof fn lemma_first_lightest(s: Seq<u32>, j: int)
    requires
        steps_up(s),
        0 <= j < s.len(),
    ensures
        s[0] <= s[j],
    decreases j,
{
    if j > 0 {
        lemma_first_lightest(s, j - 1);
    }
}

// ==== Part R ==================================================================================

// R1 · picking the lighter of two slots when the second may be missing changes the CONTEXT of the
// branch: inside `if b < w.len() && w[b] < w[a] { … }` both tests are known, and the read w[b] is
// allowed because `&&` checks b < w.len() first. After the `if`, c is a, or b when b is lighter.
fn r1_lighter(w: &Vec<u32>, a: usize, b: usize) -> (c: usize)
    requires
        a < w.len(),
    ensures
        c == a || c == b,
        c < w.len(),
        w[c as int] <= w[a as int],
        b < w.len() ==> w[c as int] <= w[b as int],
{
    let mut c = a;
    if b < w.len() && w[b] < w[a] {
        c = b;  // ◀ R1
    }
    // ? let bad = w[b] < w[a] && b < w.len();
    c
}

// R2 · `loop` with `invariant J`, `ensures E` and several `break`s changes the GOAL LIST: J must
// hold at the start of every pass, and E at every `break`, proved from J and the tests that led
// to that break. After the loop the verifier knows J and E, and nothing about the tests. Here an
// egg rolls right, one slot at a time, while it is heavier than its right neighbour.
fn r2_roll(w: &Vec<u32>, k0: usize) -> (k: usize)
    requires
        k0 < w.len(),
    ensures
        k < w.len(),
        k + 1 < w.len() ==> w[k as int] <= w[k + 1],
{
    let n = w.len();
    let mut k = k0;
    loop
        invariant
            n == w.len(),
            k < n,
        ensures
            k + 1 < n ==> w[k as int] <= w[k + 1],  // ◀ R2
        decreases n - k,
    {
        if k + 1 >= n {
            break;
        }
        // ? assert(k + 1 < n);
        if w[k] <= w[k + 1] {
            break;
        }
        k = k + 1;
    }
    k
}

// R3 · an index computed as `3 * k + 1` adds an OVERFLOW goal, and inside a loop the `requires`
// are not known (loop isolation). Restating the size bound `n < usize::MAX / 3` in the invariant
// makes `3 * k + 1 < 3 * n` fit. Here: hop from slot 0 to slot 3k + 1 while that slot exists.
fn r3_hops(w: &Vec<u32>) -> (k: usize)
    requires
        0 < w.len() < usize::MAX / 3,
    ensures
        k < w.len() <= 3 * k + 1,
{
    let n = w.len();
    let mut k: usize = 0;
    while 3 * k + 1 < n
        invariant
            n == w.len(),
            n < usize::MAX / 3,  // ◀ R3
            k < n,
        decreases n - k,
    {
        k = 3 * k + 1;
    }
    k
}

// R4 · an outer loop that walks i DOWN from n to 0 with `invariant capped_from(w@, i as int)`
// changes the GOAL LIST: at i == n the claim is about no slot at all, so it holds by itself; each
// pass lowers i and calls a helper whose `requires` is the claim from i + 1 and whose `ensures` is
// the claim from i; at i == 0 the claim covers the whole tray.
fn cap_one(w: &mut Vec<u32>, i: usize)
    requires
        i < old(w).len(),
        capped_from(old(w)@, i + 1),
    ensures
        final(w).len() == old(w).len(),
        capped_from(final(w)@, i as int),
{
    if w[i] > 60 {
        w.set(i, 60);
    }
}

fn r4_cap_all(w: &mut Vec<u32>)
    ensures
        final(w).len() == old(w).len(),
        capped_from(final(w)@, 0),
{
    let n = w.len();
    let mut i = n;
    // ? assert(capped_from(w@, n as int));
    while i > 0
        invariant
            w.len() == n,
            i <= n,
            capped_from(w@, i as int),  // ◀ R4
        decreases i,
    {
        i = i - 1;
        cap_one(w, i);
    }
}

// R5 · `broadcast use vstd::seq_lib::group_to_multiset_ensures;` puts vstd's to_multiset facts in
// the CONTEXT, and `let ghost w0 = w@;` names the tray before a `pop`. `w.pop()` gives
// w@ == w0.drop_last() and the value w0.last(), a sequence fact. The multiset fact about a push
// applies only once `assert(w0 =~= w@.push(x));` states w0 as a push. Then the old multiset is the
// new one with x inserted: x was in it, and removing x from it gives the new one.
fn r5_take_last(w: &mut Vec<u32>) -> (x: u32)
    requires
        old(w).len() > 0,
    ensures
        old(w)@.to_multiset().contains(x),
        final(w)@.to_multiset() == old(w)@.to_multiset().remove(x),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;  // ◀ R5
    let ghost w0 = w@;
    let x = w.pop().unwrap();
    // ? assert(w@ == w0.drop_last());
    assert(w0 =~= w@.push(x));  // ◀ R5
    x
}

// R6 · `assert forall|j: int| R(j) implies Q(j) by { lemma(j); }` changes the CONTEXT: inside the
// block j is arbitrary and R(j) is known, the lemma call gives Q(j), and afterwards the whole
// `forall` is known. It turns a lemma about one index into a fact about all of them.
// The `#[trigger]` on s[j] is required: s[0] has no bound variable, and s[j] alone is not
// chosen when the body also reads s at a fixed index, so without it Verus stops before verifying
// with "Could not automatically infer triggers for this quantifier" (second probe).
proof fn r6_first_is_lightest(s: Seq<u32>)
    requires
        steps_up(s),
    ensures
        forall|j: int| 0 <= j < s.len() ==> s[0] <= #[trigger] s[j],
{
    // ? assert(forall|j: int| 0 <= j < s.len() ==> s[0] <= #[trigger] s[j]);
    // ? assert forall|j: int| 0 <= j < s.len() implies s[0] <= s[j] by { lemma_first_lightest(s, j); }
    assert forall|j: int| 0 <= j < s.len() implies s[0] <= #[trigger] s[j] by {
        lemma_first_lightest(s, j);  // ◀ R6
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: an egg rolls right, each time to the lighter of the next two slots (k + 1, k + 2,
// the second may be missing), while that egg is lighter than the one at k. It stops at the end of
// the tray or when neither next egg is lighter. The loop `ensures` says what each break leaves.
fn w1_roll_to_lighter(w: &Vec<u32>, k0: usize) -> (k: usize)
    requires
        k0 < w.len() < usize::MAX - 2,
    ensures
        k < w.len(),
        k + 1 < w.len() ==> w[k as int] <= w[k + 1],
        k + 2 < w.len() ==> w[k as int] <= w[k + 2],
{
    let n = w.len();
    let mut k = k0;
    loop
        invariant
            n == w.len(),
            n < usize::MAX - 2,
            k < n,
        ensures
            k + 1 < n ==> w[k as int] <= w[k + 1],  // ◀ W1
            k + 2 < n ==> w[k as int] <= w[k + 2],  // ◀ W1
        decreases n - k,
    {
        if k + 1 >= n {
            break;
        }
        let c = r1_lighter(w, k + 1, k + 2);
        if w[k] <= w[c] {
            break;
        }
        k = c;
    }
    k
}

} // verus!
