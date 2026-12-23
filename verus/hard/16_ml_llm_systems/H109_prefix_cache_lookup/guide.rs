/* Guide for H109 (Prefix cache: never trust the hash).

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
  - From a terminal: `tools/check-file verus/hard/16_ml_llm_systems/H109_prefix_cache_lookup/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H109` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, copy your problem.rs (or solution.rs), edit the copy and run
    `tools/check-file <copy>` (it verifies any .rs file with the learner settings).
  - `./check verus H109` prints the last 25 lines of Verus's output and only the message and
    location of each earlier error. `./check -v verus H109` prints all of it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a folder tree: each folder has a
label and a parent folder, as a cached block has its tokens and its parent block; a map from a
number to a folder id stands in for the hash index; in W3 a booking map from seat codes to
tickets stands in for index, the codes for the prompt's keys and the tickets for the hits).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, u32/u64, Vec and v@,
spec fn, proof fn, structs with `&mut self` methods, old/final), a recursive spec fn with
`decreases`, and `Option` with `match`.
*/
use vstd::prelude::*;
use vstd::hash_map::HashMapWithView;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A folder tree in two Seqs: folder d has the label lab[d] and the parent folder up[d], or
// TOP for a top-level folder. path(up, lab, d) lists the labels from the top folder down to d. It
// follows a parent only when the parent is a smaller id, so the recursion ends.
const TOP: u32 = 0xFFFF_FFFF;

spec fn path(up: Seq<u32>, lab: Seq<u32>, d: nat) -> Seq<u32>
    decreases d,
{
    if up[d as int] < d {
        path(up, lab, up[d as int] as nat).push(lab[d as int])
    } else {
        seq![lab[d as int]]
    }
}

// A tree is sound when every folder has a label, ids fit below 2^31, and each parent is TOP or a
// smaller id.
spec fn tree_ok(up: Seq<u32>, lab: Seq<u32>) -> bool {
    &&& lab.len() == up.len()
    &&& up.len() < 0x8000_0000
    &&& forall|d: int| 0 <= d < up.len() ==> up[d] == TOP || up[d] < d
}

// labelled(lab, x): some folder has the label x.
spec fn labelled(lab: Seq<u32>, x: u32) -> bool {
    exists|d: int| 0 <= d < lab.len() && #[trigger] lab[d] == x
}

struct Tree {
    up: Vec<u32>,
    lab: Vec<u32>,
}

// ==== Part R ==================================================================================

// R1 · `match m.get(&k)` on a HashMapWithView changes the CONTEXT: in `Some(v)`, m@.contains_key(k)
// and *v == m@[k] are known; in `None`, !m@.contains_key(k). Nothing else is known about *v: a
// map with no invariant may hold any number. A fact the caller needs about the value is tested
// in exec code before the value is used.
fn r1_find(m: &HashMapWithView<u64, u32>, k: u64, n: u32) -> (r: Option<u32>)
    ensures
        r matches Some(d) ==> m@.contains_key(k) && m@[k] == d && d < n,
{
    match m.get(&k) {
        None => None,
        Some(dp) => {
            let d = *dp;
            // ? assert(m@.contains_key(k) && m@[k] == d);
            // ? assert(d < n);
            if d >= n { return None; }  // ◀ R1
            Some(d)
        },
    }
}

// R2 · `A && B` in exec code changes the CONTEXT of B: B is evaluated, and its index goals are
// checked, knowing A. So the bounds test goes first, and a read after it is safe.
fn r2_parent_is(up: &Vec<u32>, d: u32, p: u32) -> (r: bool)
    ensures
        r == (d < up.len() && up[d as int] == p),
{
    // ? let bad = up[d as usize] == p && (d as usize) < up.len();
    (d as usize) < up.len() && up[d as usize] == p
}

// R3 · a recursive spec fn unfolds ONE level by itself wherever a call appears. With the parent
// p < d known, path(up, lab, d) becomes path(up, lab, p).push(lab[d]) with no step. Anything that
// needs every level of the chain needs an induction (R5).
proof fn r3_unfold(up: Seq<u32>, lab: Seq<u32>, d: nat, p: nat)
    requires
        d < up.len(),
        up[d as int] == p,
        p < d,
    ensures
        path(up, lab, d) == path(up, lab, p).push(lab[d as int]),
{
    // ? assert(path(up, lab, d).len() == path(up, lab, p).len() + 1);
    // ? assert(path(up, lab, d).len() <= d + 1);
}

// R4 · `return e;` inside a while loop: the ensures is a GOAL at that return, proved from the
// invariant and the branch condition only. A loop that stops at the first failure has two kinds
// of exit, and each must prove the "why it stopped" clause its own way: the early return from the
// branch condition, the normal exit from the negated loop guard.
fn r4_first_big(v: &Vec<u32>, lim: u32) -> (r: usize)
    ensures
        r <= v.len(),
        forall|k: int| 0 <= k < r ==> v[k] < lim,
        r == v.len() || v[r as int] >= lim,
{
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v.len(),
            forall|k: int| 0 <= k < i ==> v[k] < lim,  // ◀ R4
        decreases v.len() - i,
    {
        if v[i] >= lim {
            // ? assert(v[i as int] >= lim);
            return i;
        }
        i = i + 1;
    }
    i
}

// R5 · induction along a parent chain: a proof fn with `decreases d` that calls itself at the
// parent. The call changes the CONTEXT: its ensures at the parent (the induction hypothesis) is
// known, and one unfolding (R3) carries it to d. The call is legal because the parent is a
// smaller id, which is what `decreases d` checks.
proof fn r5_depth(up: Seq<u32>, lab: Seq<u32>, d: nat)
    requires
        d < up.len(),
    ensures
        path(up, lab, d).len() <= d + 1,
    decreases d,
{
    if up[d as int] < d {
        r5_depth(up, lab, up[d as int] as nat);  // ◀ R5
    }
}

// R6 · `s1.is_prefix_of(s2)` (vstd) means s1.len() <= s2.len() and s1 =~= s2.subrange(0, s1.len()).
// As a fact in the CONTEXT it gives every entry and every subrange of s1 back from s2, with no
// step, but nothing about s2 beyond s1.len(). As a GOAL it is proved without help after a push.
proof fn r6_prefix(s1: Seq<u32>, s2: Seq<u32>, a: int, b: int)
    requires
        s1.is_prefix_of(s2),
        0 <= a < b <= s1.len(),
{
    // ? assert(s2[a] == s1[a]);
    // ? assert(s2.subrange(a, b) == s1.subrange(a, b));
    // ? assert(s1.is_prefix_of(s2.push(7)));
    // ? assert(s2.subrange(b, b + 1) == s1.subrange(b, b + 1));
}

// R7 · a call `t.add(..)` with `&mut self` changes the CONTEXT: afterwards the caller knows about
// the struct only what add's ensures say about final(self). A ghost snapshot `let ghost u0 = t.up@;`
// before the call names the old state for later proof code.
impl Tree {
    fn add(&mut self, p: u32, x: u32) -> (d: u32)
        requires
            old(self).up.len() < 0x8000_0000,
        ensures
            d == old(self).up.len(),
            final(self).up@ == old(self).up@.push(p),  // ◀ R7
            final(self).lab@ == old(self).lab@.push(x),
    {
        let d = self.up.len() as u32;
        self.up.push(p);
        self.lab.push(x);
        d
    }
}

fn r7_caller(t: &mut Tree)
    requires
        old(t).up.len() < 1000,
    ensures
        old(t).up@.is_prefix_of(final(t).up@),
{
    let ghost u0 = t.up@;
    let _d = t.add(TOP, 7);
    // ? assert(t.up@ == u0.push(TOP));
    // ? assert(t.lab@.len() == old(t).lab@.len() + 1);
    // ? assert(t.up@ == u0);
}

// R8 · `assert forall|x| R(x) implies Q(x) by { lemma(x); }` changes the CONTEXT: a lemma about one
// x becomes a fact about every x. Inside the `by { }` x is arbitrary and R(x) is known.
proof fn r8_all_depths(up: Seq<u32>, lab: Seq<u32>)
    ensures
        forall|d: nat| d < up.len() ==> #[trigger] path(up, lab, d).len() <= d + 1,
{
    assert forall|d: nat| d < up.len() implies #[trigger] path(up, lab, d).len() <= d + 1 by {
        r5_depth(up, lab, d);  // ◀ R8
    }
}

// R9 · a GOAL `exists|d| P(d)`, here inside the named spec fn `labelled`, is proved only when a term
// matching its trigger (lab[d]) at a good witness is already in the context. The verifier does
// not search. Asserting the fact at the witness supplies the term.
proof fn r9_witness(lab: Seq<u32>, w: Seq<int>, xs: Seq<u32>)
    requires
        w.len() == xs.len(),
        forall|k: int| 0 <= k < w.len() ==> 0 <= #[trigger] w[k] < lab.len() && lab[w[k]] == xs[k],
    ensures
        forall|k: int| 0 <= k < xs.len() ==> #[trigger] labelled(lab, xs[k]),
{
    assert forall|k: int| 0 <= k < xs.len() implies #[trigger] labelled(lab, xs[k]) by {
        assert(lab[w[k]] == xs[k]);  // ◀ R9
    }
}

// R10 · `m.insert(k, v)` on a HashMapWithView changes the CONTEXT: afterwards m@ is
// old(m)@.insert(k, v). So m@[k] == v, every old key is still there, and the entry at another key
// k2 keeps its value, but only where k2 != k is known: the verifier does not assume two keys
// differ.
fn r10_put(m: &mut HashMapWithView<u64, u32>, k: u64, v: u32, k2: u64)
    requires
        old(m)@.contains_key(k2),
        k2 != k,  // ◀ R10
    ensures
        final(m)@.contains_key(k2) && final(m)@[k2] == old(m)@[k2],
{
    m.insert(k, v);
    // ? assert(m@ == old(m)@.insert(k, v));
    // ? assert(m@.contains_key(k) && m@[k] == v);
    // ? assert(m@.contains_key(k2));
    // ? assert(m@[k2] == v);
}

// R11 · a `#[verifier::opaque]` spec fn is a name with no body: the verifier knows about it only
// what the ensures of a lemma say (the lemma's own body may reveal it). A call of that lemma
// changes the CONTEXT. Here odo(n) is the distance after n laps of a 3 km track.
#[verifier::opaque]
spec fn odo(n: int) -> int
    decreases n,
{
    if n <= 0 { 0 } else { odo(n - 1) + 3 }
}

proof fn lemma_odo_start()
    ensures
        odo(0) == 0,
{
    reveal_with_fuel(odo, 1);
}

proof fn r11_start(d: int)
    requires
        d == odo(0),
    ensures
        d == 0,
{
    lemma_odo_start();  // ◀ R11
    // ? assert(odo(1) == 3);
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: accept a folder id from an untrusted map only after checking it.
// Folder d stands for "p's child labelled x" only when d is a folder (bounds test first, R2), its
// parent is p, and its label is x. Then path(d) unfolds one level (R3) to path(p) plus x.
fn w1_check(up: &Vec<u32>, lab: &Vec<u32>, m: &HashMapWithView<u64, u32>, k: u64, p: u32, x: u32) -> (r: Option<u32>)
    requires
        tree_ok(up@, lab@),
        p < up.len(),
    ensures
        r matches Some(d) ==> d < up.len() && path(up@, lab@, d as nat) == path(up@, lab@, p as nat).push(x),
{
    match m.get(&k) {
        None => None,
        Some(dp) => {
            let d = *dp;
            if (d as usize) < up.len()
                && up[d as usize] == p  // ◀ W1
                && lab[d as usize] == x  // ◀ W1
            {
                Some(d)
            } else {
                None
            }
        },
    }
}

// W2 · R5 + R6: appending folders changes no old folder's path. Induction on d (R5); the old
// entries come back from the longer Seqs (R6). The lengths must be tied: a folder's label
// must lie inside the old labels too.
proof fn w2_frame(u1: Seq<u32>, l1: Seq<u32>, u2: Seq<u32>, l2: Seq<u32>, d: nat)
    requires
        u1.is_prefix_of(u2),
        l1.is_prefix_of(l2),
        l1.len() == u1.len(),  // ◀ W2
        d < u1.len(),
    ensures
        path(u2, l2, d) == path(u1, l1, d),
    decreases d,
{
    if u1[d as int] < d {
        w2_frame(u1, l1, u2, l2, u1[d as int] as nat);  // ◀ W2
    }
}

// W3 · R10 in a loop: book seat codes[k] for ticket tix[k], one per pass. "Every code so far maps
// to its ticket" survives a pass only when the codes are all different (a repeated code
// overwrites an earlier booking), so the invariant is an implication: codes_distinct ==> forall.
spec fn codes_distinct(codes: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i < j < codes.len() ==> #[trigger] codes[i] != #[trigger] codes[j]
}

fn w3_book(m: &mut HashMapWithView<u64, u32>, codes: &Vec<u64>, tix: &Vec<u32>)
    requires
        codes.len() == tix.len(),
    ensures
        codes_distinct(codes@) ==> forall|k: int| 0 <= k < codes.len()
            ==> final(m)@.contains_key(#[trigger] codes[k]) && final(m)@[codes[k]] == tix[k],
{
    let mut i: usize = 0;
    while i < codes.len()
        invariant
            i <= codes.len() == tix.len(),
            codes_distinct(codes@) ==> forall|k: int| 0 <= k < i ==> m@.contains_key(#[trigger] codes[k]) && m@[codes[k]] == tix[k],  // ◀ W3
            // ? forall|k: int| 0 <= k < i ==> m@.contains_key(#[trigger] codes[k]) && m@[codes[k]] == tix[k],
        decreases codes.len() - i,
    {
        m.insert(codes[i], tix[i]);
        i = i + 1;
    }
}

} // verus!
