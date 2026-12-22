/* Guide for H149 (RRT tree: every returned path is collision-free).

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
  - From a terminal: `tools/check-file verus/hard/22_robot_control_software/H149_rrt_tree_safe_paths/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H149` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no points, no boxes, no paths).
Assumed: Verus basics (fn, requires/ensures, loops with invariants, Vec and v@, push, spec fn,
proof fn, structs with methods, `old(self)`/`final(self)`).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// n people pay m each, total in all.
spec fn shared_bill(n: int, m: int, total: int) -> bool {
    n > 0 && total == n * m
}

// n parcels, each weighing between lo and hi, weigh sum together.
spec fn load(n: int, lo: int, hi: int, sum: int) -> bool {
    n > 0 && n * lo <= sum <= n * hi
}

spec fn quota(base: u32) -> int {
    base + 10
}

spec fn square(a: int) -> int {
    a * a
}

// An organisation chart. Employee 0 is the head; everyone else has a boss hired earlier, of the
// same or a higher pay grade.
struct Org {
    grade: Vec<u32>,
    boss: Vec<usize>,
}

impl Org {
    spec fn sound(&self) -> bool {
        &&& self.grade.len() >= 1
        &&& self.boss.len() == self.grade.len()
        &&& forall|e: int|
            0 < e < self.boss.len() ==> #[trigger] self.boss[e] < e && self.grade[e] <= self.grade[self.boss[e] as int]
    }
}

// ==== Part R ==================================================================================

// R1 · `assert(F) by (nonlinear_arith) requires P, Q;` changes the GOAL LIST: P and Q are proved
// from the context, then F is proved from P and Q ALONE, by a solver mode that multiplies
// inequalities. The ordinary mode treats a product of two variables as an unknown value.
proof fn r1_product(s: int, p: int, q: int)
    requires
        0 <= s,
        p <= q,
    ensures
        s * p <= s * q,
{
    // ? assert(s * p <= s * q) by (nonlinear_arith);
    assert(s * p <= s * q) by (nonlinear_arith) requires 0 <= s, p <= q;  // ◀ R1
}

// R2 · the same tool cancels a common POSITIVE factor. It changes the CONTEXT from facts scaled by n
// to a fact without n.
proof fn r2_cancel(n: int, p: int, q: int, c: int)
    requires
        n > 0,
        n * p <= c,
        c <= n * q,
    ensures
        p <= q,
{
    // ? assert(p <= q) by (nonlinear_arith) requires n >= 0, n * p <= c, c <= n * q;
    assert(p <= q) by (nonlinear_arith) requires n > 0, n * p <= c, c <= n * q;  // ◀ R2
}

// R3 · `assert forall|x| H(x) implies C(x) by { … }` changes the GOAL: inside the block x is fixed,
// H(x) is known, and the goal is C(x). Afterwards the whole forall is known. The `#[trigger]` in the
// statement says which term makes the verifier use it later: here, any mention of shared_bill(…).
proof fn r3_forall(cap: int)
    ensures
        forall|n: int, m: int, total: int| #[trigger] shared_bill(n, m, total) && m <= cap ==> total <= n * cap,
{
    assert forall|n: int, m: int, total: int| #[trigger] shared_bill(n, m, total) && m <= cap implies total <= n * cap by {
        // ? assert(total == n * m);
        assert(n * m <= n * cap) by (nonlinear_arith) requires n > 0, m <= cap;  // ◀ R3
    }
}

// R4 · a loop that decides a `forall` returns false at the first counterexample. "No counterexample
// so far" is its invariant, and it changes the CONTEXT after the loop. A local computed BEFORE the
// loop is unchanged inside it, but what it means is forgotten: restate that too.
fn r4_decide(v: &Vec<u32>, base: u32) -> (r: bool)
    requires
        base <= 1000,
    ensures
        r <==> forall|k: int| 0 <= k < v.len() ==> #[trigger] v[k] <= quota(base),
{
    let q = base + 10;
    for i in 0..v.len()
        invariant
            q == quota(base),  // ◀ R4
            forall|k: int| 0 <= k < i ==> #[trigger] v[k] <= q,  // ◀ R4
    {
        if v[i] > q {
            // ? assert(!(forall|k: int| 0 <= k < v.len() ==> #[trigger] v[k] <= quota(base)));
            return false;
        }
    }
    true
}

// R5 · a data-structure invariant `sound()`, required and ensured by every method, changes both
// sides: its conjuncts are CONTEXT at the start and GOALS at every return. A method that grows one
// Vec must grow the other one too, and what it stores must satisfy the per-entry conjunct.
fn r5_hire(o: &mut Org, g: u32, b: usize) -> (hired: bool)
    requires
        old(o).sound(),  // ◀ R5
    ensures
        final(o).sound(),
        hired <==> b < old(o).grade.len() && g <= old(o).grade[b as int],
{
    if b >= o.grade.len() || g > o.grade[b] {
        return false;
    }
    o.grade.push(g);
    // ? assert(o.sound());
    o.boss.push(b);  // ◀ R5
    true
}

// R6 · a walk along stored indices. `cur = o.boss[cur]` needs three things: cur is in range, the
// new cur is in range, and the walk ends. All three come from sound() at e = cur, so the invariant
// carries sound() itself; `decreases cur` works because a boss has a smaller index.
fn r6_walk(o: &Org, i: usize)
    requires
        o.sound(),
        i < o.grade.len(),
    ensures
        o.grade[i as int] <= o.grade[0],
{
    let mut cur = i;
    while cur != 0
        invariant
            o.sound(),  // ◀ R6
            cur < o.grade.len(),  // ◀ R6
            o.grade[i as int] <= o.grade[cur as int],  // ◀ R6
        decreases cur,
    {
        cur = o.boss[cur];
        // ? assert(o.grade[i as int] <= o.grade[cur as int]);
    }
}

// R7 · a Vec whose NEIGHBOURS are related. push creates one new pair: (old last entry, new entry).
// So the invariant needs, beside the forall over pairs, what the last entry is.
fn r7_neighbours(n: u32) -> (w: Vec<u32>)
    ensures
        w.len() >= 1,
        w[0] == n,
        w@.last() == 0,
        forall|k: int| 0 < k < w.len() ==> #[trigger] w[k] == w[k - 1] / 2,
{
    let mut w: Vec<u32> = Vec::new();
    let mut c = n;
    w.push(c);
    while c != 0
        invariant
            w.len() >= 1,
            w[0] == n,
            w@.last() == c,  // ◀ R7
            forall|k: int| 0 < k < w.len() ==> #[trigger] w[k] == w[k - 1] / 2,  // ◀ R7
        decreases c,
    {
        c = c / 2;
        w.push(c);
    }
    w
}

// R8 · entries that run backwards: entry k is given by a formula in n - 1 - k. Once every entry is
// known, a fact about neighbours follows by itself: the verifier applies the forall at k and k + 1.
fn r8_backwards(n: u32) -> (w: Vec<u32>)
    ensures
        w.len() == n,
        forall|k: int| 0 <= k < n - 1 ==> #[trigger] w[k] == w[k + 1] + 1,
{
    let mut w: Vec<u32> = Vec::new();
    for i in 0..n
        invariant
            w.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] w[k] == n - 1 - k,  // ◀ R8
    {
        // ? let bad: u32 = n - (i + 1) - 1;
        w.push(n - 1 - i);
    }
    w
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: no load of parcels, each at most hi < limit, weighs n * limit or more.
//   Proof by contradiction inside the forall: assume it does, cancel n (R2), and get limit <= hi.
proof fn w1_contradiction(lo: int, hi: int, limit: int)
    requires
        hi < limit,
    ensures
        forall|n: int, sum: int| #[trigger] load(n, lo, hi, sum) ==> !(n * limit <= sum),
{
    assert forall|n: int, sum: int| #[trigger] load(n, lo, hi, sum) implies !(n * limit <= sum) by {
        if n * limit <= sum {
            // ? assert(sum <= n * hi);
            assert(limit <= hi) by (nonlinear_arith) requires n > 0, n * limit <= sum, sum <= n * hi;  // ◀ W1
        }
    }
}

proof fn lemma_square(a: int, b: int)
    requires
        0 <= a <= b,
    ensures
        square(a) <= square(b),
{
    assert(a * a <= b * b) by (nonlinear_arith) requires 0 <= a <= b;
}

// W2 · R3 + R7 in exec code: a lemma speaks about one pair; an assert forall that calls it speaks
// about every pair of neighbours in a Vec.
fn w2_every_pair(n: u32) -> (w: Vec<u32>)
    ensures
        forall|k: int| 0 < k < w.len() ==> square(#[trigger] w[k] as int) <= square(w[k - 1] as int),
{
    let w = r7_neighbours(n);
    // ? assert(forall|k: int| 0 < k < w.len() ==> square(#[trigger] w[k] as int) <= square(w[k - 1] as int));
    assert forall|k: int| 0 < k < w.len() implies square(#[trigger] w[k] as int) <= square(w[k - 1] as int) by {
        lemma_square(w[k] as int, w[k - 1] as int);  // ◀ W2
    }
    w
}

} // verus!
