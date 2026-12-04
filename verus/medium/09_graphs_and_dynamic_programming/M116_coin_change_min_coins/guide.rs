/* Guide for M116 (Minimum number of coins).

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
  - From a terminal: `tools/check-file verus/medium/09_graphs_and_dynamic_programming/M116_coin_change_min_coins/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M116` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no coins, no amounts).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u32/u64/usize, Vec and v@,
Vec::new and push, spec fn, recursive spec fns, Option and `o is Some` / `o->0`), loop isolation
and "every entry pushed so far is right" (M037).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// val(r) reads a u32 cell r as an Option<nat>: the sentinel u32::MAX stands for None ("no
// value"), every other r for Some(r).
pub open spec fn val(r: u32) -> Option<nat> {
    if r < u32::MAX { Some(r as nat) } else { None }
}

// least_even(s, j) = the smallest even element among s[0], …, s[j-1], or None if there is none.
// It recurses on the index j (not on drop_last), so it unfolds one level by itself.
pub open spec fn least_even(s: Seq<u32>, j: int) -> Option<nat>
    decreases j,
{
    if j <= 0 {
        None
    } else if s[j - 1] % 2 != 0 {
        least_even(s, j - 1)
    } else if least_even(s, j - 1) is Some && least_even(s, j - 1)->0 <= s[j - 1] {
        least_even(s, j - 1)
    } else {
        Some(s[j - 1] as nat)
    }
}

// since(s, j) = how many elements of s[0..j) come after the last 0 in it (0 when s[j-1] == 0),
// or None when s[0..j) has no 0.
pub open spec fn since(s: Seq<u32>, j: int) -> Option<nat>
    decreases j,
{
    if j <= 0 {
        None
    } else if s[j - 1] == 0 {
        Some(0)
    } else {
        match since(s, j - 1) {
            Some(t) => Some(t + 1),
            None => None,
        }
    }
}

// ==== Part R ==================================================================================

// R1 · a sentinel cell changes the GOAL LIST: the invariant `val(best) == least_even(v@, i)` says
// what a u32 stands for, an Option<nat> with u32::MAX as None. Starting best at the sentinel
// makes it hold at i = 0 (least_even of nothing is None), and the exec comparison `v[i] < best`
// is the spec's "smaller of the two, None loses": the sentinel is larger than every real value.
fn r1_least_even(v: &Vec<u32>) -> (best: u32)
    ensures
        val(best) == least_even(v@, v.len() as int),
{
    let mut best: u32 = u32::MAX;
    // ? assert(val(best) is None);
    for i in 0..v.len()
        invariant
            val(best) == least_even(v@, i as int),  // ◀ R1
    {
        if v[i] % 2 == 0 && v[i] < best {
            best = v[i];
        }
    }
    best
}

// R2 · `if r == u32::MAX { … }` before `r + 1` changes the CONTEXT: past the test, r < u32::MAX
// is known, so `r + 1` cannot overflow. Adding 1 to the sentinel would overflow, and it would
// mean "no value plus one", which is still no value.
fn r2_guard(r: u32) -> (s: u32)
    ensures
        r == u32::MAX ==> s == r,
        r < u32::MAX ==> s == r + 1,
{
    // ? let bad: u32 = r + 1;
    if r == u32::MAX {
        return r;  // ◀ R2
    }
    r + 1
}

// R3 · a bound on the cell, `r == u32::MAX || r <= n` with a small n, changes the CONTEXT: a real
// value is far below the sentinel, so `r + 1` is a real value again (val(r + 1) is Some). Without
// it, r == u32::MAX - 1 is possible, and r + 1 lands on the sentinel: a value plus one reads as
// "no value".
fn r3_bound(r: u32, n: u32) -> (s: u32)
    requires
        n <= 1000,
        r == u32::MAX || r <= n,  // ◀ R3
    ensures
        val(r) is Some ==> val(s) == Some((r + 1) as nat),
{
    if r == u32::MAX {
        r
    } else {
        r + 1
    }
}

// R4 · a loop inside a loop sees only its OWN invariant (loop isolation, again): the outer loop's
// invariant about the table w is not known in the inner body. It changes the CONTEXT of the inner
// loop: restate there what its body reads, here w.len() == i and the entries. w[i] is one more
// than the largest earlier entry (0 for i = 0), so w[x] == x.
fn r4_nested(n: usize) -> (w: Vec<u64>)
    ensures
        w.len() == n,
        forall|x: int| 0 <= x < n ==> #[trigger] w[x] == x,
{
    let mut w: Vec<u64> = Vec::new();
    for i in 0..n
        invariant
            w.len() == i,
            forall|x: int| 0 <= x < i ==> #[trigger] w[x] == x,
    {
        let mut m: u64 = 0;
        for k in 0..i
            invariant
                w.len() == i,  // ◀ R4
                forall|x: int| 0 <= x < i ==> #[trigger] w[x] == x,  // ◀ R4
                m == k,
        {
            if w[k] + 1 > m {
                m = w[k] + 1;
            }
        }
        w.push(m);
    }
    w
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: d counts the elements since the last 0, or is the sentinel before any 0.
//   invariants: the cap on v.len(), restated; d stands for since(v@, i) (R1); d is the sentinel
//   or at most i (R3), so d + 1 is never the sentinel. Body: test the sentinel before d + 1 (R2).
fn w1_since_zero(v: &Vec<u32>) -> (d: u32)
    requires
        v.len() <= 1000,
    ensures
        val(d) == since(v@, v.len() as int),
{
    let mut d: u32 = u32::MAX;
    for i in 0..v.len()
        invariant
            v.len() <= 1000,  // ◀ W1
            val(d) == since(v@, i as int),  // ◀ W1
            d == u32::MAX || d <= i,  // ◀ W1
    {
        // ? assert(v[i as int] == 0 ==> since(v@, i + 1) == Some(0nat));
        if v[i] == 0 {
            d = 0;
        } else if d != u32::MAX {
            d = d + 1;
        }
    }
    d
}

} // verus!
