/* Guide for H112 (MoE dispatch and combine).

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
  - From a terminal: `tools/check-file verus/hard/16_ml_llm_systems/H112_moe_dispatch_combine/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H112` runs every experiment and
    prints what it says.
  - To try a SKELETON checkpoint, edit problem.rs in place and restore it, or copy it outside the
    problem folder (for example to /tmp/h112.rs), edit the copy and run tools/check-file on it.
Part R: one entry per construct the exercise needs, on the guide's own objects (in R7 a row of
item weights and light(row, cap) stand in for M202's prefix of e and count).
Part W: entries combined, on objects that are not the exercise's (a warehouse of ns shelves with
w bins each stands in for the experts and their capacity buffers; an item's shelf and bin are
given and distinct, where the exercise computes them; a pricing rule per shelf stands in for an
expert network).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u32/usize, Vec and v@,
Vec::new/push/set, vec![x; n], spec fn, proof fn, lemma calls), M202 (the rank spec, the counter
loop and its induction; R7 is the one step of them that is not a Verus basic), and M191's
`assert(F) by (nonlinear_arith) requires A;`.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A warehouse has ns shelves of w bins each, kept in one flat Vec, shelf-major: bin b of shelf s
// is entry s * w + b, so shelf s owns the entries s * w .. s * w + w.
//
// A pricing rule per shelf, known only through a contract: price(s, v) is the price that
// shelf s puts on an item of value v. Nothing else is known about it.
pub trait Pricer {
    spec fn price(&self, s: u32, v: i32) -> i32;

    fn quote(&self, s: u32, v: i32) -> (r: i32)
        ensures
            r == self.price(s, v),
    ;
}

// sq(i) = i * i, a spec fn whose order facts need a nonlinear lemma (R3).
pub open spec fn sq(i: int) -> int {
    i * i
}

// light(row, cap): how many items of the row weigh at most cap, by recursion on the last item
// (R7).
pub open spec fn light(row: Seq<u32>, cap: u32) -> nat
    decreases row.len(),
{
    if row.len() == 0 {
        0
    } else {
        light(row.drop_last(), cap) + if row.last() <= cap { 1nat } else { 0nat }
    }
}

// ==== Part R ==================================================================================

// R1 · a nonlinear assert that bounds an exec product BY A LITERAL changes the GOAL LIST: it
// discharges the overflow goal of `ns as usize * w as usize` and of `s * w + b`, and the index
// goal `s * w + b < bins.len()`. The verifier never multiplies bounds by itself. The chain
// `s * w + b < ns * w <= LIT` gives both the index bound (the middle term is the length) and the
// overflow bound (the literal). Exec u32 variables may appear in the assert beside int terms.
fn r1_bins(ns: u32, w: u32, s: u32, b: u32) -> (r: i32)
    requires
        ns <= 256,
        w <= 4096,
        s < ns,
        b < w,
    ensures
        r == 7,
{
    assert(ns * w <= 0x10_0000) by (nonlinear_arith) requires ns <= 256, w <= 4096;  // ◀ R1
    let bins: Vec<i32> = vec![7i32; ns as usize * w as usize];
    assert(s * w + b < ns * w <= 0x10_0000) by (nonlinear_arith) requires s < ns, b < w, ns <= 256, w <= 4096;  // ◀ R1
    bins[s as usize * w as usize + b as usize]
}

// R1 (continued) · a bound by ANOTHER PRODUCT leaves the overflow open: s * w + b < ns * w is
// true and verifies, but nothing says ns * w fits in a usize.
fn r1_weak_bound(ns: u32, w: u32, s: u32, b: u32)
    requires
        ns <= 256,
        w <= 4096,
        s < ns,
        b < w,
{
    assert(s * w + b < ns * w) by (nonlinear_arith) requires s < ns, b < w;
    // ? let k: usize = s as usize * w as usize + b as usize;
}

// R2 · different shelves give different entries: s1 != s2 with 0 <= b1, b2 < w gives
// s1 * w + b1 != s2 * w + b2. That is nonlinear (the shelves' ranges [s * w, s * w + w) are
// disjoint), so it needs a nonlinear assert. The fact s1 != s2 holds only in its branch, and the
// assert sees only its own `requires`: put the branch fact there. Same shelf, different bins is
// linear (the s * w terms cancel) and needs nothing.
proof fn r2_apart(s1: int, b1: int, s2: int, b2: int, w: int)
    requires
        0 <= b1 < w,
        0 <= b2 < w,
        s1 != s2 || b1 != b2,
    ensures
        s1 * w + b1 != s2 * w + b2,
{
    if s1 != s2 {
        // ? assert(s1 * w + b1 != s2 * w + b2) by (nonlinear_arith) requires 0 <= b1 < w, 0 <= b2 < w;
        assert(s1 * w + b1 != s2 * w + b2) by (nonlinear_arith) requires s1 != s2, 0 <= b1 < w, 0 <= b2 < w;  // ◀ R2
    }
}

proof fn lemma_sq_lt(i: int, j: int)
    requires
        0 <= i < j,
    ensures
        sq(i) < sq(j),
{
    assert(i * i < j * j) by (nonlinear_arith) requires 0 <= i < j;
}

// R3 · `assert forall|i| P(i) implies Q(i) by { lemma(i, ..); }` changes the CONTEXT: inside the
// block i is arbitrary with P(i) known, and the lemma call adds its ensures AT THAT i. Afterwards
// `forall|i| P(i) ==> Q(i)` is known. This is how a lemma about one pair (i, n) becomes a fact
// about every i at once, as a loop invariant needs.
proof fn r3_all_below(n: int)
    requires
        n >= 0,
    ensures
        forall|i: int| 0 <= i < n ==> sq(i) < sq(n),
{
    assert forall|i: int| 0 <= i < n implies sq(i) < sq(n) by {
        lemma_sq_lt(i, n);  // ◀ R3
    }
}

// R4 · a call `p.quote(s, v)` on a generic `P: Pricer` changes the CONTEXT: afterwards the result
// is p.price(s, v), and nothing more. price has no body here, so no fact about its value (that it
// returns v, or is positive) can be proved. The exec `(k / w as usize) as u32` is the spec
// `(k as int / w as int) as u32`: the same division and the same cast.
fn r4_quote<P: Pricer>(p: &P, k: usize, w: u32, v: i32) -> (r: i32)
    requires
        w >= 1,
    ensures
        r == p.price((k as int / w as int) as u32, v),
{
    let mut r: i32 = v;
    r = p.quote((k / w as usize) as u32, v);  // ◀ R4
    // ? assert(r == v);
    r
}

// R5 · `(s * w + b) / w == s` for 0 <= b < w: the shelf of an entry is its index divided by w.
// Division by a variable is nonlinear: the verifier knows only 0 <= x % w < w and x / w <= x by
// itself (for x >= 0), so the fact needs a nonlinear assert.
proof fn r5_shelf_of(s: int, b: int, w: int)
    requires
        0 <= b < w,
    ensures
        (s * w + b) / w == s,
{
    // ? assert((s * w + b) / w == s);
    assert((s * w + b) / w == s) by (nonlinear_arith) requires 0 <= b < w;  // ◀ R5
}

fn r6_doubles(n: usize) -> (v: Vec<u64>)
    requires
        n <= 1000,
    ensures
        v.len() == n,
        forall|k: int| 0 <= k < n ==> v[k] == 2 * k,
{
    let mut v: Vec<u64> = Vec::new();
    for i in 0..n
        invariant
            n <= 1000,
            v.len() == i,
            forall|k: int| 0 <= k < i ==> v[k] == 2 * k,
    {
        v.push(2 * i as u64);
    }
    v
}

// R6 · loop isolation also forgets an earlier CALL's ensures: after `let v = r6_doubles(n);` the
// verifier knows v.len() == n and every v[k], but inside the next loop it knows only the
// invariant. Restate every fact the body uses, even about v, which the loop never changes.
fn r6_after_call(n: usize) -> (w: Vec<u64>)
    requires
        n <= 1000,
    ensures
        w.len() == n,
        forall|k: int| 0 <= k < n ==> w[k] == 2 * k + 1,
{
    let v = r6_doubles(n);
    // ? assert(v.len() == n);
    let mut w: Vec<u64> = Vec::new();
    for i in 0..n
        invariant
            n <= 1000,
            v.len() == n,  // ◀ R6
            forall|k: int| 0 <= k < n ==> v[k] == 2 * k,  // ◀ R6
            w.len() == i,
            forall|k: int| 0 <= k < i ==> w[k] == 2 * k + 1,
    {
        w.push(v[i] + 1);
    }
    w
}

// R7 · unfolding a recursive spec fn on a PREFIX changes the GOAL: light(s.subrange(0, k), x)
// unfolds to light(s.subrange(0, k).drop_last(), x) plus the last item's term, but the verifier
// does not know by itself that s.subrange(0, k).drop_last() is the sequence s.subrange(0, k - 1).
// The `=~=` assert proves it entry by entry and makes the two terms equal. The last item,
// s.subrange(0, k).last() == s[k - 1], is known with no step (the probe).
proof fn r7_unfold(s: Seq<u32>, k: int, x: u32)
    requires
        0 < k <= s.len(),
    ensures
        light(s.subrange(0, k), x) == light(s.subrange(0, k - 1), x) + if s[k - 1] <= x { 1nat } else { 0nat },
{
    // ? assert(s.subrange(0, k).last() == s[k - 1]);
    assert(s.subrange(0, k).drop_last() =~= s.subrange(0, k - 1));  // ◀ R7
}

// R7 (continued) · the same step as a forall over x, triggered on light(s.subrange(0, j + 1), x).
// It verifies, but called at j = k - 1 it does not fire on light(s.subrange(0, k), x): the
// trigger term is s.subrange(0, k - 1 + 1), and E-matching does not do that arithmetic. State the
// step at k, as r7_unfold does, with x a parameter.
proof fn r7_step_all(s: Seq<u32>, j: int)
    requires
        0 <= j < s.len(),
    ensures
        forall|x: u32| #[trigger] light(s.subrange(0, j + 1), x) == light(s.subrange(0, j), x) + if s[j] <= x { 1nat } else { 0nat },
{
    assert(s.subrange(0, j + 1).drop_last() =~= s.subrange(0, j));
}

proof fn r7_call_below(s: Seq<u32>, k: int, x: u32)
    requires
        0 < k <= s.len(),
    ensures
        light(s.subrange(0, k), x) >= light(s.subrange(0, k - 1), x),
{
    r7_step_all(s, k - 1);
    // ? assert(light(s.subrange(0, k), x) == light(s.subrange(0, k - 1), x) + if s[k - 1] <= x { 1nat } else { 0nat });
    r7_unfold(s, k, x);  // ◀ R7
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: stock the warehouse. Item i goes to bin bn[i] of shelf sh[i], and no two
// items share a (shelf, bin) pair. Before the loop, R1 for the size; in the body, R1 for the
// entry, then m.set. The invariant "every item so far is in its bin" survives the set because
// every earlier item's entry differs from this one's: an assert forall (R3) with R2's lemma per
// earlier item.
fn w1_stock(id: &Vec<i32>, sh: &Vec<u32>, bn: &Vec<u32>, ns: u32, w: u32) -> (m: Vec<i32>)
    requires
        sh.len() == id.len(),
        bn.len() == id.len(),
        ns <= 256,
        1 <= w <= 4096,
        forall|i: int| 0 <= i < id.len() ==> sh[i] < ns && bn[i] < w,
        forall|i: int, j: int| 0 <= i < j < id.len() ==> sh[i] != sh[j] || bn[i] != bn[j],
    ensures
        m.len() == ns * w,
        forall|i: int| 0 <= i < id.len() ==> m[sh[i] * w + bn[i]] == id[i],
{
    assert(ns * w <= 0x10_0000) by (nonlinear_arith) requires ns <= 256, w <= 4096;
    let mut m: Vec<i32> = vec![0i32; ns as usize * w as usize];
    for t in 0..id.len()
        invariant
            sh.len() == id.len(),
            bn.len() == id.len(),
            ns <= 256,
            1 <= w <= 4096,
            forall|i: int| 0 <= i < id.len() ==> sh[i] < ns && bn[i] < w,
            forall|i: int, j: int| 0 <= i < j < id.len() ==> sh[i] != sh[j] || bn[i] != bn[j],
            m.len() == ns * w,
            forall|i: int| 0 <= i < t ==> m[sh[i] * w + bn[i]] == id[i],  // ◀ W1
    {
        let s = sh[t];
        let b = bn[t];
        assert(s * w + b < ns * w <= 0x10_0000) by (nonlinear_arith) requires s < ns, b < w, ns <= 256, w <= 4096;
        m.set(s as usize * w as usize + b as usize, id[t]);
        assert forall|i: int| 0 <= i < t + 1 implies m[sh[i] * w + bn[i]] == id[i] by {
            if i < t {
                r2_apart(sh[i] as int, bn[i] as int, s as int, b as int, w as int);  // ◀ W1
            }
        }
    }
    m
}

// W2 · R1 + R4 + R5: look up a priced item. out holds, for every entry k, the price that k's
// shelf k / w puts on v[k] (a pass of R4's call over every entry). The entry of bin b on shelf s
// is in range (R1), and its shelf is s (R5), so out there is price(s, v[s * w + b]).
fn w2_lookup<P: Pricer>(p: &P, v: &Vec<i32>, out: &Vec<i32>, ns: u32, w: u32, s: u32, b: u32) -> (r: i32)
    requires
        ns <= 256,
        1 <= w <= 4096,
        s < ns,
        b < w,
        v.len() == ns * w,
        out.len() == v.len(),
        forall|k: int| 0 <= k < v.len() ==> out[k] == p.price((k / w as int) as u32, v[k]),
    ensures
        r == p.price(s, v[s * w + b]),
{
    assert(s * w + b < ns * w <= 0x10_0000) by (nonlinear_arith) requires s < ns, b < w, ns <= 256, w <= 4096;  // ◀ W2
    // ? assert(out[s * w + b] == p.price(s, v[s * w + b]));
    assert((s * w + b) / (w as int) == s) by (nonlinear_arith) requires b < w, w >= 1;  // ◀ W2
    out[s as usize * w as usize + b as usize]
}

} // verus!
