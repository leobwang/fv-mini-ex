/* Guide for M114 (Count paths in a DAG, bottom-up).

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
  - From a terminal: `tools/check-file verus/medium/09_graphs_and_dynamic_programming/M114_dag_path_count_mod/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M114` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit problem.rs in place and restore it afterwards:
    tools/check-file accepts only the problem, solution, guide and cheatsheet paths, not copies.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no graph, no path counts).
Assumed: Verus basics (fn, requires/ensures, for and while loops with invariants, u32/u64/usize,
Vec and v@, spec fn, recursive spec fns with decreases), loop isolation, and a Vec<Vec<usize>>
with its deep view t.deep_view() (M109).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// suf(s, i) = s[i] + s[i + 1] + ... + s[s.len() - 1], reduced mod 1_000_000_007 after every
// addition. It peels off the FIRST element of the suffix, so it recurses on a larger i.
pub open spec fn suf(s: Seq<u32>, i: int) -> int
    decreases s.len() - i,
{
    if 0 <= i < s.len() {
        (suf(s, i + 1) + s[i]) % 1_000_000_007
    } else {
        0
    }
}

// below(t, b) = every entry of every row of the table t is below b. Its trigger is t[x][k].
pub open spec fn below(t: Seq<Seq<usize>>, b: int) -> bool {
    forall|x: int, k: int| 0 <= x < t.len() && 0 <= k < t[x].len() ==> #[trigger] t[x][k] < b
}

// rowtot(t, w, x, k) = w[t[x][0]] + ... + w[t[x][k - 1]]: the first k entries of row x of t, used
// as indices into w, reduced mod 1_000_000_007 after every addition.
pub open spec fn rowtot(t: Seq<Seq<usize>>, w: Seq<u64>, x: int, k: int) -> int
    decreases k,
{
    if 0 <= x < t.len() && 0 < k <= t[x].len() {
        (rowtot(t, w, x, k - 1) + w[t[x][k - 1] as int]) % 1_000_000_007
    } else {
        0
    }
}

// ==== Part R ==================================================================================

// R1 · `vec![x; n]` and `w.set(i, x)` change the CONTEXT: vec![0; n] has length n and every entry 0;
// after `set`, w@ is the old w@ with entry i replaced by x (it needs i < w.len()). The length and
// every other entry are unchanged, and the verifier knows that by itself.
fn r1_set(n: usize) -> (w: Vec<u64>)
    requires
        n > 2,
    ensures
        w.len() == n,
        w[0] == 0,
        w[2] == 7,
{
    let mut w: Vec<u64> = vec![0; n];
    w.set(2, 7);  // ◀ R1
    // ? assert(w[1] == 0);
    w
}

// R2 · a countdown loop `while i > 0 … decreases i` whose body handles u = i - 1 and ends with
// `i = u;` changes the GOAL LIST. Its invariant says the SUFFIX is done,
// `forall|x: int| i <= x < n ==> #[trigger] w[x] == F(x)`, which is empty at i = n and covers
// everything at i = 0 (the loop ends knowing !(i > 0)). `i <= n` keeps u = i - 1 an index.
fn r2_countdown(n: usize) -> (w: Vec<u64>)
    ensures
        w.len() == n,
        forall|x: int| 0 <= x < n ==> #[trigger] w[x] == x,
{
    let mut w: Vec<u64> = vec![0; n];
    let mut i: usize = n;
    while i > 0
        invariant
            i <= n,  // ◀ R2
            w.len() == n,
            forall|x: int| i <= x < n ==> #[trigger] w[x] == x,  // ◀ R2
        decreases i,
    {
        let u = i - 1;
        w.set(u, u as u64);
        i = u;
    }
    // ? assert(i == 0);
    w
}

// R3 · loop isolation applies to an INNER loop as well: its body knows only the inner invariant
// and its own range, and none of the facts the outer loop's body knew (the outer guard, the outer
// invariant). Here the inner body reads t[x][k], so it needs x < t.len(), restated. After the
// inner loop, facts about variables it does not change (z <= x) are known again.
fn r3_nested(t: &Vec<Vec<u32>>) -> (z: usize)
    ensures
        z <= t.len(),
{
    let mut z: usize = 0;
    for x in 0..t.len()
        invariant
            z <= x,
    {
        let mut found = false;
        for k in 0..t[x].len()
            invariant
                x < t.len(),  // ◀ R3
        {
            // ? assert(z <= x);
            if t[x][k] == 0 {
                found = true;
            }
        }
        if found {
            z = z + 1;
        }
    }
    z
}

// R4 · `assert(t.deep_view()[x as int][k as int] == v);` after `let v = t[x][k];` changes the
// CONTEXT. The exec read gives the plain-view fact t@[x]@[k] == v, which matches no trigger of a
// fact about t.deep_view(). The bridge assert writes the deep-view term t.deep_view()[x][k], the
// trigger of below(t.deep_view(), …), so the verifier learns v < w.len() and the read w[v] is safe.
fn r4_bridge(t: &Vec<Vec<usize>>, w: &Vec<u64>, x: usize, k: usize) -> (r: u64)
    requires
        below(t.deep_view(), w.len() as int),
        x < t.len(),
        k < t[x as int].len(),
    ensures
        r == w[t[x as int][k as int] as int],
{
    let v = t[x][k];
    // ? assert(t[x as int][k as int] == v);
    assert(t.deep_view()[x as int][k as int] == v);  // ◀ R4
    w[v]
}

// R5 · reducing after EVERY addition, `acc = (acc + w[i]) % 1_000_000_007;`, keeps a u64 total
// small: with acc < P and w[i] < P the sum is below 2P, far from 2^64. The bound acc < P is a goal
// of its own (an invariant here); exec `% 1_000_000_007` by a literal gives the new acc < P.
fn r5_mod(w: &Vec<u64>) -> (acc: u64)
    requires
        forall|j: int| 0 <= j < w.len() ==> #[trigger] w[j] < 1_000_000_007,
    ensures
        acc < 1_000_000_007,
{
    let mut acc: u64 = 0;
    for i in 0..w.len()
        invariant
            forall|j: int| 0 <= j < w.len() ==> #[trigger] w[j] < 1_000_000_007,
            acc < 1_000_000_007,  // ◀ R5
    {
        // ? assert(acc + w[i as int] < 2 * 1_000_000_007);
        acc = (acc + w[i]) % 1_000_000_007;
    }
    acc
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R5: the table of suffix sums w[x] == suf(s, x), filled from the end. w has one
//   extra entry w[s.len()] == 0 (from vec!), so every w[u + 1] the body reads is already final.
//   The bound w[u + 1] < P is not an invariant: it comes from w[u + 1] == suf(s@, u + 1), whose
//   body ends in `% 1_000_000_007`.
fn w1_suffix(s: &Vec<u32>) -> (w: Vec<u64>)
    requires
        s.len() <= 1_000_000,
    ensures
        w.len() == s.len() + 1,
        forall|x: int| 0 <= x <= s.len() ==> #[trigger] w[x] == suf(s@, x),
{
    let mut w: Vec<u64> = vec![0; s.len() + 1];
    let mut i: usize = s.len();
    while i > 0
        invariant
            i <= s.len(),
            w.len() == s.len() + 1,
            forall|x: int| i <= x <= s.len() ==> #[trigger] w[x] == suf(s@, x),  // ◀ W1
        decreases i,
    {
        let u = i - 1;
        // ? assert(w[u + 1] < 1_000_000_007);
        w.set(u, (w[u + 1] + s[u] as u64) % 1_000_000_007);
        i = u;
    }
    w
}

// W2 · R3 + R4 + R5: fold row x of the table t into acc == rowtot(t, w, x, k).
//   invariants: the three `requires` restated (R3) and the running total; body: read v, bridge it
//   (R4), add w[v] and reduce (R5). acc < P needs no invariant: it comes from rowtot's `% P`.
fn w2_row(t: &Vec<Vec<usize>>, w: &Vec<u64>, x: usize) -> (acc: u64)
    requires
        below(t.deep_view(), w.len() as int),
        forall|j: int| 0 <= j < w.len() ==> #[trigger] w[j] < 1_000_000_007,
        x < t.len(),
    ensures
        acc == rowtot(t.deep_view(), w@, x as int, t[x as int].len() as int),
{
    let mut acc: u64 = 0;
    for k in 0..t[x].len()
        invariant
            below(t.deep_view(), w.len() as int),  // ◀ W2
            forall|j: int| 0 <= j < w.len() ==> #[trigger] w[j] < 1_000_000_007,  // ◀ W2
            x < t.len(),  // ◀ W2
            acc == rowtot(t.deep_view(), w@, x as int, k as int),  // ◀ W2
    {
        let v = t[x][k];
        assert(t.deep_view()[x as int][k as int] == v);  // ◀ W2
        // ? assert(acc < 1_000_000_007);
        acc = (acc + w[v]) % 1_000_000_007;
    }
    acc
}

} // verus!
