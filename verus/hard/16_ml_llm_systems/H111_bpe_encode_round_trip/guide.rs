/* Guide for H111 (BPE encode round trip).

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
  - From a terminal: `tools/check-file verus/hard/16_ml_llm_systems/H111_bpe_encode_round_trip/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H111` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit a copy of solution.rs (delete the step) and run
    `tools/check-file <copy>` on it, or edit problem.rs in place and restore it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a shelf row of item codes and a
recode plan: swap_code stands in for one pass, recoded for the encoder after k rules; no ids, no
rules, no decoding). Part R's printed shelf labels (a Vec<Vec<u8>>) stand in for the vocab.
Assumed: Verus basics (fn, proof fn, requires/ensures, for and while loops with invariants,
decreases, u8/u32, Vec and v@, push, spec fn, Seq, subrange, =~=), and the one-merge-pass
exercise (M196): a front-peeling spec fn, map_values + flatten, induction by a recursive call.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A shelf row is a Seq<u32> of item codes, read from the FRONT. swap_code(s, x, y): every item
// coded x gets the code y.
pub open spec fn swap_code(s: Seq<u32>, x: u32, y: u32) -> Seq<u32>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        seq![if s[0] == x { y } else { s[0] }] + swap_code(s.subrange(1, s.len() as int), x, y)
    }
}

// A recode plan is a Seq<u32>: step r gives every item coded plan[r] the new code 1000 + r.
// recoded(plan, s, k) is the row after steps 0 .. k-1, in order. It recurses on the COUNT k.
pub open spec fn recoded(plan: Seq<u32>, s: Seq<u32>, k: nat) -> Seq<u32>
    decreases k,
{
    if k == 0 {
        s
    } else {
        swap_code(recoded(plan, s, (k - 1) as nat), plan[k - 1], (1000 + k - 1) as u32)
    }
}

// The exec version of one swap_code step (verified; R4 only calls it).
fn swap_pass(v: &Vec<u32>, x: u32, y: u32) -> (w: Vec<u32>)
    ensures
        w@ == swap_code(v@, x, y),
{
    let n = v.len();
    let mut w: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    assert(v@.subrange(0, n as int) =~= v@);
    while i < n
        invariant
            i <= n,
            n == v.len(),
            w@ + swap_code(v@.subrange(i as int, n as int), x, y) == swap_code(v@, x, y),
        decreases n - i,
    {
        assert(v@.subrange(i as int, n as int).subrange(1, n - i) =~= v@.subrange(i + 1, n as int));
        if v[i] == x {
            w.push(y);
        } else {
            w.push(v[i]);
        }
        i = i + 1;
    }
    w
}

// A plan is sensible when step r recodes a code that exists by then: one below 1000 (on the
// shelf from the start) or one an earlier step made (1000 .. 999 + r).
pub open spec fn ok_plan(plan: Seq<u32>) -> bool {
    forall|r: int| 0 <= r < plan.len() ==> plan[r] < 1000 + r
}

// wide(row): a label byte x stands for the long item code 100 + x (a u64).
pub open spec fn wide(row: Seq<u8>) -> Seq<u64> {
    row.map_values(|x: u8| (100 + x) as u64)
}

// twice(s): every code of s listed two times (each x becomes the inner Seq [x, x]; flatten
// concatenates them in order).
pub open spec fn twice(s: Seq<u64>) -> Seq<u64> {
    s.map_values(|x: u64| seq![x, x]).flatten()
}

// twice of a front entry followed by the rest (proved as in M196's R4).
proof fn twice_cons(x: u64, t: Seq<u64>)
    ensures
        twice(seq![x] + t) == seq![x, x] + twice(t),
{
    assert((seq![x] + t).map_values(|y: u64| seq![y, y]).drop_first() =~= t.map_values(|y: u64| seq![y, y]));
}

// ==== Part R ==================================================================================

// R1 · `v.deep_view()` on a Vec<Vec<u8>> is the Seq<Seq<u8>> of the inner Vecs' contents. Its
// entry k is the inner Vec's own deep_view(), a Seq built entry by entry, so pushing t changes the
// CONTEXT only after two `=~=` asserts: t.deep_view() is its contents (inner), and the new
// deep_view() is the old one with those contents pushed (outer).
fn r1_push_label(labels: Vec<Vec<u8>>, x: u8) -> (out: Vec<Vec<u8>>)
    requires
        forall|k: int| 0 <= k < labels.len() ==> labels.deep_view()[k].len() == 2,
    ensures
        forall|k: int| 0 <= k < out.len() ==> out.deep_view()[k].len() == 2,
        out.deep_view()[out.len() - 1] == seq![x, x],
{
    let mut out = labels;
    let ghost before = out.deep_view();
    let mut t: Vec<u8> = Vec::new();
    t.push(x);
    t.push(x);
    assert(t.deep_view() =~= seq![x, x]);  // ◀ R1
    out.push(t);
    assert(out.deep_view() =~= before.push(seq![x, x]));  // ◀ R1
    out
}

// R2 · `let mut t = v[i].clone(); t.extend_from_slice(v[j].as_slice());` changes the CONTEXT:
// clone gives t@ == v[i]@, and extend_from_slice appends, so t@ == v[i]@ + v[j]@. Neither
// borrows v mutably, so both read the same Vec.
fn r2_join(labels: &Vec<Vec<u8>>, i: usize, j: usize) -> (t: Vec<u8>)
    requires
        i < labels.len(),
        j < labels.len(),
    ensures
        t@ == labels[i as int]@ + labels[j as int]@,
{
    let mut t = labels[i].clone();
    t.extend_from_slice(labels[j].as_slice());  // ◀ R2
    // ? assert(labels.deep_view()[i as int] == labels[i as int]@);
    t
}

// R3 · a loop over a Seq that keeps a predicate of its PREFIX, `invariant p(s.subrange(0, r))`,
// changes the GOAL LIST like any invariant, and needs one more step after the loop: the
// invariant at r == n speaks about s.subrange(0, n), and only `=~=` makes that s itself.
fn r3_check(plan: &Vec<u32>) -> (ok: bool)
    requires
        plan.len() <= 1000,
    ensures
        ok == ok_plan(plan@),
{
    for r in 0..plan.len()
        invariant
            plan.len() <= 1000,
            ok_plan(plan@.subrange(0, r as int)),
    {
        if plan[r] >= 1000 + r as u32 {
            return false;
        }
    }
    // ? assert(ok_plan(plan@));
    assert(plan@.subrange(0, plan.len() as int) =~= plan@);  // ◀ R3
    true
}

// R4 · a spec fn that recurses on a COUNT k (recoded) is computed by a loop over r whose
// invariant is `w@ == recoded(.., r)`: at the end of a pass the verifier unfolds recoded at
// r + 1 one level by itself, and that is exactly the step the body took. The cast (1000 + r) as
// u32 needs the bound on plan.len() restated (loop isolation), or `1000 + r` may overflow usize.
fn r4_recode(plan: &Vec<u32>, v: &Vec<u32>) -> (w: Vec<u32>)
    requires
        plan.len() <= 1000,
    ensures
        w@ == recoded(plan@, v@, plan.len() as nat),
{
    let mut w = v.clone();
    for r in 0..plan.len()
        invariant
            plan.len() <= 1000,  // ◀ R4
            w@ == recoded(plan@, v@, r as nat),  // ◀ R4
    {
        w = swap_pass(&w, plan[r], (1000 + r) as u32);
    }
    w
}

// R5 · `assert(s.map_values(f) =~= seq![f(s[0])] + rest.map_values(f));` changes the CONTEXT. A
// lemma like twice_cons speaks about seq![x] + t; a mapped Seq gets that shape only through `=~=`
// (rest = s.subrange(1, s.len())). The equality sits inside twice(..), a function argument, so
// the automatic element-by-element `==` of an ensures does not reach it.
proof fn r5_peel(s: Seq<u8>)
    requires
        s.len() >= 1,
    ensures
        twice(wide(s)) == seq![(100 + s[0]) as u64, (100 + s[0]) as u64] + twice(wide(s.subrange(1, s.len() as int))),
{
    let rest = s.subrange(1, s.len() as int);
    assert(wide(s) =~= seq![(100 + s[0]) as u64] + wide(rest));  // ◀ R5
    twice_cons((100 + s[0]) as u64, wide(rest));  // ◀ R5
}

// R6 · `assert(f(s) == seq![e] + f(rest));` (the unfolded shape, named) changes the CONTEXT. A
// forall about every entry of f(s) needs the entries of the concatenation, and the verifier's
// one-level unfolding of f(s) is an if-then-else it does not index into. Naming the branch's
// shape lets entry i of f(s) become entry i - 1 of f(rest), where the recursive call's forall
// (the induction hypothesis) applies.
proof fn r6_keeps_nonzero(s: Seq<u32>, x: u32, y: u32)
    requires
        y != 0,
        forall|i: int| 0 <= i < s.len() ==> s[i] != 0,
    ensures
        forall|i: int| 0 <= i < swap_code(s, x, y).len() ==> swap_code(s, x, y)[i] != 0,
    decreases s.len(),
{
    if s.len() >= 1 {
        let rest = s.subrange(1, s.len() as int);
        r6_keeps_nonzero(rest, x, y);  // ◀ R6
        assert(swap_code(s, x, y) == seq![if s[0] == x { y } else { s[0] }] + swap_code(rest, x, y));  // ◀ R6
    }
}

// ==== Part W ==================================================================================

// W1 · R4's count + R6's lemma: induction on the number of steps k. The statement holds after
// EVERY count k <= plan.len() (stated for a general k, so the recursive call at k - 1 is the
// induction hypothesis); one call of R6's lemma does the step from k - 1 to k, and a second
// lemma instantiates the general one at k = plan.len().
proof fn w1_nonzero(plan: Seq<u32>, s: Seq<u32>, k: nat)
    requires
        k <= plan.len() <= 1000,
        forall|i: int| 0 <= i < s.len() ==> s[i] != 0,
    ensures
        forall|i: int| 0 <= i < recoded(plan, s, k).len() ==> recoded(plan, s, k)[i] != 0,
    decreases k,
{
    if k > 0 {
        w1_nonzero(plan, s, (k - 1) as nat);  // ◀ W1
        r6_keeps_nonzero(recoded(plan, s, (k - 1) as nat), plan[k - 1], (1000 + k - 1) as u32);  // ◀ W1
    }
}

proof fn w1_all(plan: Seq<u32>, s: Seq<u32>)
    requires
        plan.len() <= 1000,
        forall|i: int| 0 <= i < s.len() ==> s[i] != 0,
    ensures
        forall|i: int| 0 <= i < recoded(plan, s, plan.len()).len() ==> recoded(plan, s, plan.len())[i] != 0,
{
    w1_nonzero(plan, s, plan.len());  // ◀ W1
}

} // verus!
