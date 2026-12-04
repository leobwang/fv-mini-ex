/* Guide for M196 (One BPE merge pass).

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
  - From a terminal: `tools/check-file verus/medium/16_ml_llm_systems/M196_bpe_merge_pass/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M196` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, copy problem.rs to a file of your own (say try.rs, in this
    folder), edit the copy and run `tools/check-file <path of the copy>`: it verifies any other
    .rs file with the learner settings (./check --scratch). Delete the copy afterwards.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a shelf row of item codes:
fill restocks it, twice lists each item twice; no ids, no pairs, no byte strings).
Assumed: Verus basics (fn, proof fn, requires/ensures, while loops with invariants and decreases,
u32, Vec and v@, push, spec fn, if/else).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A shelf row is a Seq<u32> of item codes; code 0 is an empty slot. fill(s) restocks the row:
// every empty slot gets item 9. Like the exercise's spec fn it peels entries off the FRONT:
// fill(s) is defined from fill(s.subrange(1, s.len())).
pub open spec fn fill(s: Seq<u32>) -> Seq<u32>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        seq![if s[0] == 0 { 9u32 } else { s[0] }] + fill(s.subrange(1, s.len() as int))
    }
}

// twice(s) lists every item of the row two times: each code x becomes the inner Seq [x, x],
// and flatten concatenates the inner Seqs in order.
pub open spec fn twice(s: Seq<u32>) -> Seq<u32> {
    s.map_values(|x: u32| seq![x, x]).flatten()
}

// ==== Part R ==================================================================================

// R1 · a `while` loop whose index moves by 1 or by 2 changes the GOAL LIST like any loop, and
// needs two invariants a `for` loop gives for free: `i <= n` (after the loop, !(i < n) and
// i <= n give i == n), and `n == v.len()` (loop isolation: the facts from before the loop are
// not known inside, so v[i] would not be known in range). A look-ahead read v[i + 1] goes after
// its bounds test: `&&` checks its right side only when the left side holds.
fn r1_stride(v: &Vec<u32>) -> (k: usize)
    ensures
        k == v.len(),
{
    let n = v.len();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,  // ◀ R1
            n == v.len(),  // ◀ R1
        decreases n - i,
    {
        // ? if v[i + 1] == 0 && i + 1 < n { }
        if i + 1 < n && v[i + 1] == 0 {
            i = i + 2;
        } else {
            i = i + 1;
        }
    }
    i
}

// R2 · `assert(s.subrange(i, n).subrange(1, n - i) =~= s.subrange(i + 1, n));` changes the
// CONTEXT. fill unfolds at the suffix s.subrange(i, n) into its first entry and
// fill(s.subrange(i, n).subrange(1, n - i)), the suffix of the suffix. The verifier does not see
// by itself that this is s.subrange(i + 1, n); `=~=` compares the two entry by entry. To drop
// k entries at once, write .subrange(k, n - i) and s.subrange(i + k, n).
proof fn r2_suffix(s: Seq<u32>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        fill(s.subrange(i, s.len() as int))
            == seq![if s[i] == 0 { 9u32 } else { s[i] }] + fill(s.subrange(i + 1, s.len() as int)),
{
    assert(s.subrange(i, s.len() as int).subrange(1, s.len() - i) =~= s.subrange(i + 1, s.len() as int));  // ◀ R2
}

// R3 · `assert(s.subrange(0, s.len()) =~= s);` changes the CONTEXT: the whole row written as a
// suffix (from 0) is the row. A loop that tracks "the part not scanned yet" as s.subrange(i, n)
// needs it at i = 0.
proof fn r3_whole(s: Seq<u32>)
    ensures
        fill(s.subrange(0, s.len() as int)) == fill(s),
{
    assert(s.subrange(0, s.len() as int) =~= s);  // ◀ R3
}

// R4 · `assert((seq![x] + t).map_values(f).drop_first() =~= t.map_values(f));` changes the
// CONTEXT. flatten peels off the FIRST inner Seq: q.flatten() is q[0] + q.drop_first().flatten().
// So twice(seq![x] + t) unfolds to [x, x] followed by the flatten of the mapped Seq without its
// first entry, and `=~=` shows that this mapped Seq is t's. Regrouping `+` is automatic.
proof fn r4_twice_cons(x: u32, t: Seq<u32>)
    ensures
        twice(seq![x] + t) == seq![x, x] + twice(t),
{
    assert((seq![x] + t).map_values(|y: u32| seq![y, y]).drop_first() =~= t.map_values(|y: u32| seq![y, y]));  // ◀ R4
    // ? assert(twice(seq![x] + t) == seq![x] + (seq![x] + twice(t)));
}

// R5 · a recursive call inside a `proof fn` with `decreases` is an induction step: it changes
// the CONTEXT with the lemma's own `ensures` at the smaller argument (the induction hypothesis).
// Follow the spec fn's cases: call the lemma where the spec fn calls itself, on the same suffix.
proof fn r5_fill_len(s: Seq<u32>)
    ensures
        fill(s).len() == s.len(),
    decreases s.len(),
{
    if s.len() >= 1 {
        r5_fill_len(s.subrange(1, s.len() as int));  // ◀ R5
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: compute fill in one loop. The invariant is about the work LEFT: what w holds,
// followed by fill of the part not scanned yet, is fill of the whole row. R3 makes it true at
// i = 0; in the body R2 unfolds fill on the suffix by the one entry this pass handles; at i == n
// the suffix is empty and the invariant is the postcondition.
fn w1_fill(v: &Vec<u32>) -> (w: Vec<u32>)
    ensures
        w@ == fill(v@),
{
    let n = v.len();
    let mut w: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    assert(v@.subrange(0, n as int) =~= v@);  // ◀ W1
    while i < n
        invariant
            i <= n,
            n == v.len(),
            w@ + fill(v@.subrange(i as int, n as int)) == fill(v@),  // ◀ W1
        decreases n - i,
    {
        assert(v@.subrange(i as int, n as int).subrange(1, n - i) =~= v@.subrange(i + 1, n as int));  // ◀ W1
        if v[i] == 0 {
            w.push(9);
        } else {
            w.push(v[i]);
        }
        i = i + 1;
    }
    w
}

// W2 · R4 + R5: an induction that follows the row's front entry. Write s as its first entry
// followed by the rest with `=~=` (R4's lemma talks about seq![x] + t, so s must have that
// shape), call R4's lemma, and call the lemma itself on the rest (R5).
proof fn w2_twice_len(s: Seq<u32>)
    ensures
        twice(s).len() == 2 * s.len(),
    decreases s.len(),
{
    if s.len() >= 1 {
        let rest = s.subrange(1, s.len() as int);
        w2_twice_len(rest);  // ◀ W2
        assert(s =~= seq![s[0]] + rest);  // ◀ W2
        r4_twice_cons(s[0], rest);  // ◀ W2
    }
}

} // verus!
