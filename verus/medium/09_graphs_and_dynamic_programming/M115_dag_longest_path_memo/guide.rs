/* Guide for M115 (Longest path in a DAG, memoized).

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
  - From a terminal: `tools/check-file verus/medium/09_graphs_and_dynamic_programming/M115_dag_longest_path_memo/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M115` runs every experiment and prints what it says.
    check-file takes only the problem, solution, guide and cheatsheet paths: to try a checkpoint,
    edit problem.rs in place and restore it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no graph, no lp, no memo_ok).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u32/u64/usize, Vec and v@,
spec fn, proof fn, recursive spec fns), loop isolation (restate `requires` in the invariant), and
the deep_view bridge assert of E104.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// pile(n) and part(n, k) call each other. part(n, k) adds up pile(j) + 1 over j < k (for
// 0 < k <= n), and pile(n) is part(n, n). The measure (n, k) is lexicographic: part(n, k) calls
// part(n, k - 1) (n kept, k smaller) and pile(k - 1) (first part k - 1 < n, so the second part
// may be anything).
pub open spec fn pile(n: int) -> nat
    decreases n, if n > 0 { n + 1 } else { 0 },
{
    if n > 0 { part(n, n) } else { 0 }
}

pub open spec fn part(n: int, k: int) -> nat
    decreases n, k,
{
    if k <= 0 || k > n { 0 } else { part(n, k - 1) + pile(k - 1) + 1 }
}

// A jump table t: from slot i you may jump to any slot t[i][k]. ahead(s) says every jump goes
// forward, to a later slot that exists.
pub open spec fn ahead(s: Seq<Seq<usize>>) -> (ok: bool) {
    forall|i: int, k: int| 0 <= i < s.len() && 0 <= k < s[i].len() ==> i < #[trigger] s[i][k] < s.len()
}

// steps(s, i): how many jumps it takes from slot i, always taking the FIRST jump, until a slot
// with none.
pub open spec fn steps(s: Seq<Seq<usize>>, i: int) -> nat
    decreases s.len() - i,
{
    if 0 <= i < s.len() && s[i].len() > 0 && i < s[i][0] < s.len() { steps(s, s[i][0] as int) + 1 } else { 0 }
}

// A cache of steps: one entry per slot, and every filled entry is right.
pub open spec fn steps_ok(s: Seq<Seq<usize>>, c: Seq<Option<u64>>) -> bool {
    &&& c.len() == s.len()
    &&& forall|x: int| 0 <= x < c.len() && #[trigger] c[x] is Some ==> c[x]->0 == steps(s, x)
}

// A cache of doubles: every filled entry c[x] is 2 * x.
pub open spec fn twice_ok(c: Seq<Option<u64>>) -> bool {
    forall|x: int| 0 <= x < c.len() && #[trigger] c[x] is Some ==> c[x]->0 == 2 * x
}

// mx(s, k): the largest s[j] + 1 over j < k, or 0 for k == 0. It recurses on the index k.
pub open spec fn mx(s: Seq<u32>, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        let rest = mx(s, k - 1);
        if s[k - 1] + 1 > rest { (s[k - 1] + 1) as nat } else { rest }
    }
}

// A bound on steps, proved for the guide (R5 and W1 call it): from slot i at most s.len() - i - 1
// jumps are possible, since every jump moves forward.
proof fn steps_bound(s: Seq<Seq<usize>>, i: int)
    requires
        ahead(s),
        0 <= i < s.len(),
    ensures
        steps(s, i) < s.len() - i,
    decreases s.len() - i,
{
    if s[i].len() > 0 {
        steps_bound(s, s[i][0] as int);
    }
}

// ==== Part R ==================================================================================

// R1 · `decreases a, b` (lexicographic) on a recursive proof fn changes the GOAL LIST: every
// recursive call must lower (a, b) in order, either a smaller (b may then be anything) or a kept
// and b smaller. Each call's ensures is an induction hypothesis. A lemma about part needs one call
// per recursive call in part's body: part(n, k - 1) keeps n and lowers k, while pile(k - 1),
// which is part(k - 1, k - 1), lowers the first part. The two calls are not enough on their own:
// the second one's ensures is about part(k - 1, k - 1), but unfolding part(n, k) produced
// pile(k - 1), which stays folded. The third line is the next entry's step (R2): it links them.
proof fn r1_part_ge(n: int, k: int)
    requires
        0 <= k <= n,
    ensures
        part(n, k) + 5 >= 4 * k,
    decreases n, k,
{
    if k > 0 {
        r1_part_ge(n, k - 1);  // ◀ R1
        r1_part_ge(k - 1, k - 1);  // ◀ R1
        assert(pile(k - 1) == part(k - 1, k - 1));  // ◀ R2
        // ? r1_part_ge(n, k);
    }
}

// R2 · mentioning a call changes the CONTEXT. A recursive spec fn unfolds one level where a line
// of the function mentions it (here part(n, n), in the ensures). The calls that unfolding
// produces, such as pile(n - 1), stay folded: nothing links pile(n - 1) to part(n - 1, n - 1).
// An assert that mentions pile(n - 1) unfolds it.
proof fn r2_mention(n: int)
    requires
        n >= 1,
        part(n - 1, n - 1) >= 7,
    ensures
        part(n, n) >= 8,
{
    // ? assert(part(n, n) >= pile(n - 1) + 1);
    assert(pile(n - 1) == part(n - 1, n - 1));  // ◀ R2
}

// R3 · `decreases e` on a recursive exec fn changes the GOAL LIST: every recursive call must
// make e smaller (and keep it >= 0). Without the clause Verus rejects the fn before verifying.
// Here e = t.len() - i, and the call on j is smaller only if i < j: ahead says so, but only for
// the deep_view term t.deep_view()[i][0], so the bridge assert (E104) is part of the step.
// r3_land follows the first jump of every slot and returns the slot where that ends.
fn r3_land(t: &Vec<Vec<usize>>, i: usize) -> (r: usize)
    requires
        ahead(t.deep_view()),
        i < t.len(),
    ensures
        i <= r < t.len(),
    decreases t.len() - i,  // ◀ R3
{
    if t[i].len() == 0 {
        i
    } else {
        let j = t[i][0];
        assert(t.deep_view()[i as int][0] == j);  // ◀ R3
        r3_land(t, j)
    }
}

// R4 · a call f(m) with m: &mut changes the CONTEXT: f's requires about old(m) are goals at the
// call, and afterwards the caller knows about m only what f's ensures say about final(m). In a
// loop that passes m to f, the invariant carries the fact the call needs, and the call's ensures
// gives it back for the next pass.
fn r4_fill_one(m: &mut Vec<Option<u64>>, i: usize)
    requires
        i < old(m).len() <= 1000,
        twice_ok(old(m)@),
    ensures
        final(m).len() == old(m).len(),
        twice_ok(final(m)@),
{
    m.set(i, Some(2 * (i as u64)));
}

fn r4_fill_all(m: &mut Vec<Option<u64>>)
    requires
        old(m).len() <= 1000,
        twice_ok(old(m)@),
    ensures
        twice_ok(final(m)@),
{
    let n = m.len();
    for i in 0..n
        invariant
            m.len() == n,
            n <= 1000,
            twice_ok(m@),  // ◀ R4
    {
        r4_fill_one(m, i);
    }
}

// R5 · `proof { l(x); }` inside an exec fn changes the CONTEXT: the lemma's ensures at x are known
// for the rest of the function. A value known only as a spec fn (c == steps(…)) has no bound, so
// `c + 1` may overflow; a bound lemma called in a proof block supplies one.
fn r5_one_more(t: &Vec<Vec<usize>>, i: usize, c: u64) -> (r: u64)
    requires
        ahead(t.deep_view()),
        i < t.len(),
        c == steps(t.deep_view(), i as int),
    ensures
        r == c + 1,
{
    proof { steps_bound(t.deep_view(), i as int); }  // ◀ R5
    c + 1
}

// R6 · a cache c: Vec<Option<u64>> with a forall over the filled entries (trigger c[x]).
// `if let Some(x) = c[i]` changes the CONTEXT: in the branch, c[i] is Some(x), so the forall fires
// at i and x is the cached value. `c.set(i, Some(r))` changes the CONTEXT too: c[i] is Some(r),
// the other entries and the length are unchanged, so the forall still holds when r is right.
fn r6_lookup_or_store(c: &mut Vec<Option<u64>>, i: usize) -> (r: u64)
    requires
        i < old(c).len(),
        i < 1000,
        twice_ok(old(c)@),
    ensures
        r == 2 * i,
        final(c).len() == old(c).len(),
        final(c)[i as int] == Some(r),
        twice_ok(final(c)@),
{
    if let Some(x) = c[i] {
        // ? assert(x == 2 * i);
        return x;
    }
    let r = 2 * (i as u64);
    c.set(i, Some(r));  // ◀ R6
    r
}

// ==== Part W ==================================================================================

// W1 · R3 + R4 + R5 + R6: steps, computed top-down with a cache passed down the recursion.
//   a cache hit returns the stored value (R6); otherwise the bridge assert (R3) makes the
//   recursive call smaller and gives its requires; the call keeps the cache right (R4); the bound
//   lemma (R5) makes the + 1 safe; the result is stored (R6).
fn w1_steps(t: &Vec<Vec<usize>>, i: usize, c: &mut Vec<Option<u64>>) -> (r: u64)
    requires
        ahead(t.deep_view()),
        i < t.len(),
        steps_ok(t.deep_view(), old(c)@),
    ensures
        r == steps(t.deep_view(), i as int),
        final(c)[i as int] == Some(r),
        steps_ok(t.deep_view(), final(c)@),
    decreases t.len() - i,
{
    if let Some(x) = c[i] {
        return x;
    }
    let mut r: u64 = 0;
    if t[i].len() > 0 {
        let j = t[i][0];
        assert(t.deep_view()[i as int][0] == j);  // ◀ W1
        let d = w1_steps(t, j, c);
        proof { steps_bound(t.deep_view(), j as int); }  // ◀ W1
        r = d + 1;
    }
    c.set(i, Some(r));  // ◀ W1
    r
}

// W2 · a running maximum over a loop, matching a spec fn that recurses on the index (mx(s, k)
// calls mx(s, k - 1)): the invariant b == mx(v@, i) needs no unfolding step, because the
// invariant at i + 1 mentions mx(v@, i + 1), which unfolds to mx(v@, i) by itself.
fn w2_max_plus_one(v: &Vec<u32>) -> (b: u64)
    ensures
        b == mx(v@, v.len() as int),
{
    let mut b: u64 = 0;
    for i in 0..v.len()
        invariant
            b == mx(v@, i as int),  // ◀ W2
    {
        let d = v[i] as u64 + 1;
        if d > b {
            b = d;
        }
    }
    b
}

} // verus!
