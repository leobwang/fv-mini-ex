/* Guide for H153 (Sweep and prune: exact pairs, with a probe bound from the x-overlaps).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or an assertion fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/23_simulation_engine_kernels/H153_sweep_and_prune/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H153` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a shelf of jars, one loop, no
boxes).
Assumed: Verus basics (fn, requires/ensures, for and while loops with invariants and decreases, Vec
and v@, spec fn, proof fn, proof blocks, forall with #[trigger], old(v)/final(v) for a `&mut`
parameter).
*/
use vstd::prelude::*;
use vstd::iset_lib::lemma_len_subset;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Shelf is a row of jars. sh@ is the sequence of their weights, and sh.lifts() counts how often a
// jar was lifted. sh.heavier(i, w) lifts jar i once and says whether it weighs more than w.
pub mod pantry {
    use vstd::prelude::*;

    pub struct Shelf {
        jars: Vec<u32>,
        lifted: Ghost<nat>,
    }

    impl Shelf {
        pub closed spec fn view(&self) -> Seq<u32> {
            self.jars@
        }

        pub closed spec fn lifts(&self) -> nat {
            self.lifted@
        }

        pub fn size(&self) -> (m: usize)
            ensures
                m == self@.len(),
        {
            self.jars.len()
        }

        pub fn heavier(&mut self, i: usize, w: u32) -> (r: bool)
            requires
                i < old(self)@.len(),
            ensures
                final(self)@ == old(self)@,
                final(self).lifts() == old(self).lifts() + 1,
                r == (old(self)@[i as int] > w),
        {
            proof {
                self.lifted@ = self.lifted@ + 1;
            }
            self.jars[i] > w
        }
    }
}

use pantry::Shelf;

// weights that never go down from left to right
pub open spec fn rising(s: Seq<u32>) -> bool {
    forall|a: int, b: int| 0 <= a < b < s.len() ==> s[a] <= s[b]
}

// the numbers 0, 1, ..., n - 1
pub open spec fn below(n: nat) -> ISet<int> {
    ISet::new(|x: int| 0 <= x < n)
}

// ==== Part R ==================================================================================

// R1 · a struct with private fields behind a `mod`, changed by `&mut self` methods. Outside the
// module sh@ and sh.lifts() are only names, and a call changes the CONTEXT to exactly what its
// `ensures` say: here "same weights, one more lift". A loop that calls such a method modifies sh, so
// inside and after the loop only the invariant describes sh: what it holds, its length, its count.
fn r1_lift_all(sh: &mut Shelf)
    ensures
        final(sh)@ == old(sh)@,
        final(sh).lifts() == old(sh).lifts() + old(sh)@.len(),
{
    let m = sh.size();
    for i in 0..m
        invariant
            sh@ == old(sh)@,  // ◀ R1
            m == sh@.len(),  // ◀ R1
            sh.lifts() == old(sh).lifts() + i,  // ◀ R1
    {
        // ? let raw = sh.jars[i];
        let h = sh.heavier(i, 500);
        // ? assert(h == (old(sh)@[i as int] > 500));
    }
}

// R2 · a `while` loop with a `break` has two exits, and that changes the GOAL LIST:
//   invariant                 holds before every pass, at the break, and after the loop;
//   invariant_except_break    holds before every pass, but need not hold at the break;
//   ensures                   is a goal at BOTH exits (at the break, and when the guard is false),
//                             and is what the code after the loop knows.
// Here c counts comparisons. Before a pass it equals j. The pass that breaks has made one
// comparison more, so after the loop only c <= j + 1 is left.
fn r2_first_above(v: &Vec<u32>, w: u32) -> (r: (usize, usize))
    requires
        v.len() < 1000,
    ensures
        r.0 < v.len() ==> v[r.0 as int] > w,
        r.1 <= r.0 + 1,
{
    let mut j: usize = 0;
    let mut c: usize = 0;
    while j < v.len()
        invariant_except_break
            c == j,
        invariant
            v.len() < 1000,
            j <= v.len(),
            // ? c == j,
        ensures
            j < v.len() ==> v[j as int] > w,  // ◀ R2
            c <= j + 1,  // ◀ R2
        decreases v.len() - j,
    {
        c = c + 1;
        if v[j] > w {
            break;
        }
        j = j + 1;
    }
    // ? assert(c == j);
    (j, c)
}

// R3 · a sortedness fact (a `forall` over two indices) in the CONTEXT turns "stop at the first" into
// "nothing after it either". If s never goes down and s[j] is above w, then every later entry is
// above w. The verifier finds the instance (j, k) by itself, because both s[j] and s[k] appear.
proof fn r3_nothing_later(s: Seq<u32>, j: int, w: u32)
    requires
        rising(s),  // ◀ R3
        0 <= j < s.len(),
        s[j] > w,
    ensures
        forall|k: int| j <= k < s.len() ==> #[trigger] s[k] > w,
{
    // ? assert(forall|k: int| 0 <= k < j ==> #[trigger] s[k] <= w);
}

// R4 · a ghost set as a LEDGER. `let ghost mut seen: ISet<int> = ISet::empty();` is a proof-only
// variable, and only `proof { … }` can change it. After `seen.insert(x)` the size grows by one, but
// only when seen is finite and x is not in it yet. Both facts belong in the invariant. "Not in it
// yet" comes from a clause that says which elements can be in the set so far.
fn r4_ledger(n: u32) {
    let ghost mut seen: ISet<int> = ISet::empty();
    for i in 0..n
        invariant
            seen.finite(),  // ◀ R4
            forall|x: int| #[trigger] seen.contains(x) ==> x < i,  // ◀ R4
            seen.len() == i,
    {
        proof { seen = seen.insert(i as int); }  // ◀ R4
        // ? assert(seen.len() == i + 1);
        // ? assert(seen.insert(i as int).len() == i + 2);
    }
    assert(seen.len() == n);
}

// R5 · `S.finite()` as a GOAL. An ISet given by a condition, ISet::new(|x: int| …), may be infinite,
// so finiteness is never known by itself. Prove it by induction: the empty set is finite, and a
// finite set with one more element is finite. Both are library facts about `empty()` and
// `insert(..)`, so each case first needs `=~=` (same elements) to turn S into that form.
proof fn r5_below_finite(n: nat)
    ensures
        below(n).finite(),
    decreases n,
{
    // ? assert(below(n).finite());
    if n == 0 {
        assert(below(n) =~= ISet::empty());  // ◀ R5
    } else {
        r5_below_finite((n - 1) as nat);  // ◀ R5
        assert(below(n) =~= below((n - 1) as nat).insert(n - 1));  // ◀ R5
    }
}

// R6 · the union of two finite sets is finite, also a library fact, about `a.union(b)`. A set that is
// described in another way is first shown to be such a union, again with `=~=`.
proof fn r6_union_finite(a: ISet<int>, b: ISet<int>)
    requires
        a.finite(),
        b.finite(),
    ensures
        ISet::new(|x: int| a.contains(x) || b.contains(x)).finite(),
{
    assert(ISet::new(|x: int| a.contains(x) || b.contains(x)) =~= a.union(b));  // ◀ R6
}

// R7 · `lemma_len_subset(a, b);` changes the CONTEXT: from "b is finite and every element of a is in
// b" it gives a.len() <= b.len(), and also a.finite(). Its requires become GOALS at the call. The
// verifier does not compare the sizes of a subset and its superset by itself.
proof fn r7_smaller(a: ISet<int>, n: nat)
    requires
        forall|x: int| #[trigger] a.contains(x) ==> 0 <= x < n,
    ensures
        a.len() <= below(n).len(),
{
    // ? assert(a.finite());
    r5_below_finite(n);  // ◀ R7
    lemma_len_subset(a, below(n));  // ◀ R7
    // ? assert(a.finite() && below(n).finite());
}

// R8 · a loop inside a loop changes the GOAL LIST: the inner loop needs its own invariant, and it
// must fit the outer one at both ends. At the inner start it must follow from the outer invariant
// at i; at the inner end it must give the outer invariant at i + 1. Neither body sees anything
// about c except its own invariant. Here c counts ticks, 8 per row.
fn r8_nested(n: u32) -> (c: u64)
    ensures
        c == 8 * n,
{
    let mut c: u64 = 0;
    for i in 0..n
        invariant
            c == 8 * i,  // ◀ R8
    {
        for j in 0..8u32
            invariant
                c == 8 * i + j,  // ◀ R8
        {
            c = c + 1;
        }
    }
    c
}

// R9 · `forall|p| w@.contains(p) <==> P(p)` with `w@.no_duplicates()` as GOALS after a push: w holds
// exactly the pairs with P, each once. The library group says what `contains` means after a push,
//     s.push(x).contains(y)  <==>  y == x || s.contains(y),
// and `assert(!w@.contains(x));` BEFORE the push says that the new entry differs from every old one.
fn r9_push_exact(w: &mut Vec<(u8, u8)>, m: u8)
    requires
        forall|p: (u8, u8)| #[trigger] old(w)@.contains(p) <==> p.0 < m && p.1 == 5,
        old(w)@.no_duplicates(),
    ensures
        forall|p: (u8, u8)| #[trigger] final(w)@.contains(p) <==> p.0 <= m && p.1 == 5,
        final(w)@.no_duplicates(),
{
    broadcast use vstd::seq_lib::group_seq_properties;  // ◀ R9
    assert(!w@.contains((m, 5)));  // ◀ R9
    w.push((m, 5));  // ◀ R9
}

// ==== Part W ==================================================================================

// the positions of the jars that weigh more than w
pub open spec fn heavies(s: Seq<u32>, w: u32) -> ISet<int> {
    ISet::new(|k: int| 0 <= k < s.len() && s[k] > w)
}

// W1 · R1 + R4 + R5 + R7: a cost bound by CHARGING. Every jar is lifted once, and a heavy jar once
// more (to dust under it). So the lifts are at most m plus the number of heavy jars. The proof never
// computes that number. It keeps a ledger `dusted` of the jars that were lifted a second time:
//   invariant: lifts so far <= i + dusted.len()   (each extra lift is charged to its own jar),
//   and every jar in the ledger is heavy          (so at the end the ledger is a subset of heavies).
fn w1_dust(sh: &mut Shelf)
    ensures
        final(sh).lifts() <= old(sh).lifts() + old(sh)@.len() + heavies(old(sh)@, 500).len(),
{
    let m = sh.size();
    let ghost mut dusted: ISet<int> = ISet::empty();
    for i in 0..m
        invariant
            sh@ == old(sh)@,
            m == sh@.len(),
            dusted.finite(),
            forall|k: int| #[trigger] dusted.contains(k) ==> k < i && heavies(sh@, 500).contains(k),  // ◀ W1
            sh.lifts() <= old(sh).lifts() + i + dusted.len(),  // ◀ W1
    {
        if sh.heavier(i, 500) {
            let again = sh.heavier(i, 0);
            proof { dusted = dusted.insert(i as int); }  // ◀ W1
        }
    }
    proof {
        // ? assert(dusted.len() <= heavies(sh@, 500).len());
        r5_below_finite(m as nat);
        lemma_len_subset(heavies(sh@, 500), below(m as nat));  // ◀ W1
        lemma_len_subset(dusted, heavies(sh@, 500));  // ◀ W1
    }
}

// W2 · R2 + R3 + R9: the exact list of the light entries of a rising Vec, with an early stop. The
// invariant says "exact among the entries before j". After the loop, the loop's `ensures` says why it
// stopped, and `rising` says that no entry from j on is light. No assert is needed there.
fn w2_light(v: &Vec<u32>, w: u32) -> (out: Vec<usize>)
    requires
        rising(v@),
    ensures
        forall|k: usize| #[trigger] out@.contains(k) <==> k < v.len() && v[k as int] <= w,
        out@.no_duplicates(),
{
    let mut out: Vec<usize> = Vec::new();
    let mut j: usize = 0;
    while j < v.len()
        invariant
            j <= v.len(),
            forall|k: usize| #[trigger] out@.contains(k) <==> k < j && v[k as int] <= w,  // ◀ W2
            out@.no_duplicates(),
        ensures
            j < v.len() ==> v[j as int] > w,  // ◀ W2
        decreases v.len() - j,
    {
        if v[j] > w {
            break;
        }
        broadcast use vstd::seq_lib::group_seq_properties;
        assert(!out@.contains(j));
        out.push(j);
        j = j + 1;
    }
    // ? assert(j == v.len());
    out
}

} // verus!
