/* Guide for M084 (Separate-chaining hash table).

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
  - From a terminal: `tools/check-file verus/medium/06_heap_data_structures/M084_chained_hash_table/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M084` runs every experiment and
    prints what it says. Plain `./check verus M084` prints only the last 25 lines of a failing run;
    `./check -v verus M084` prints all of it. tools/check-file accepts only problem.rs, solution.rs
    and guide.rs (a scratch copy gives "not a problem file"): to try a SKELETON checkpoint, edit
    problem.rs in place, save, run `./check -v verus M084`, and undo afterwards.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a parcel depot, not a key/value
table).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, Vec and
v@, spec fn, proof fn, exists/forall), old(x)/final(x) on a `&mut` parameter (E096, M076), and the
loop condition `j < len && row[j] != p` that tests the length first (M055).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A parcel depot: sh[s] is the list of parcel numbers on shelf s. With n = sh.len() shelves,
// parcel p's home shelf is p % n.
// stocked(sh, p): parcel p sits on some shelf s at some position j (an exists over two indices).
// at_home(sh): every parcel sits on its home shelf.
// In spec code sh[s][j] is entry j of shelf s; on a Seq<Vec<u32>> it means sh[s]@[j].
pub open spec fn stocked(sh: Seq<Vec<u32>>, p: u32) -> bool {
    exists|s: int, j: int| 0 <= s < sh.len() && 0 <= j < sh[s].len() && #[trigger] sh[s][j] == p
}

pub open spec fn at_home(sh: Seq<Vec<u32>>) -> bool {
    forall|s: int, j: int| 0 <= s < sh.len() && 0 <= j < sh[s].len()
        ==> (#[trigger] sh[s][j]) as int % (sh.len() as int) == s
}

// ==== Part R ==================================================================================

// R1 · loop isolation (M037's R3) covers more than `requires`: a fact about a local computed
// BEFORE the loop, such as h's value, is not known inside it either (h itself is). It changes the
// CONTEXT inside the loop: restate both the `requires` and h's value in the invariant. Together
// they give h < sh.len(), the bound that the index sh[h] in the loop condition needs. After the
// loop, `found ==> stocked` needs nothing: the loop condition read sh[h][j], and that read is the
// witness (R4).
fn r1_scan(sh: &Vec<Vec<u32>>, p: u32) -> (found: bool)
    requires
        sh.len() > 0,
    ensures
        found ==> stocked(sh@, p),
{
    let h = (p as usize) % sh.len();
    // ? assert(h < sh.len());
    let mut j: usize = 0;
    while j < sh[h].len() && sh[h][j] != p
        invariant
            sh.len() > 0,  // ◀ R1
            h == (p as usize) % sh.len(),  // ◀ R1
        decreases sh[h as int].len() - j,
    {
        j = j + 1;
    }
    j < sh[h].len()
}

// R2 · the home rule at_home(sh) changes the GOAL "p is on no shelf" into "p is not on its home
// shelf". A parcel equal to p at (s, j) would have home shelf s = p % n, so only shelf h = p % n
// needs checking. The verifier does that case split by itself: at_home's trigger sh[s][j] fires on
// the witness that the goal's exists would need. Without the home rule, one shelf says nothing
// about the others.
proof fn r2_absent(sh: Seq<Vec<u32>>, p: u32, h: int)
    requires
        0 <= h < sh.len(),
        h == p as int % (sh.len() as int),
        at_home(sh),  // ◀ R2
        forall|j: int| 0 <= j < sh[h].len() ==> sh[h][j] != p,
    ensures
        !stocked(sh, p),
{
    // ? assert(forall|j: int| 0 <= j < sh[0].len() ==> sh[0][j] != p);
}

// R3 · `sh[s].push(p)` and `sh[s].set(j, q)` on `sh: &mut Vec<Vec<u32>>` change the CONTEXT: the
// outer Vec hands out shelf s for writing (IndexMut), and afterwards sh[s]@ is the old shelf with
// p appended (push) or entry j replaced (set). The number of shelves and every other shelf are
// unchanged, and the verifier knows that by itself. `set` needs j below the shelf's length.
fn r3_shelve(sh: &mut Vec<Vec<u32>>, s: usize, p: u32, q: u32)
    requires
        s < old(sh).len(),
    ensures
        final(sh).len() == old(sh).len(),
        final(sh)[s as int]@ == old(sh)[s as int]@.push(p).update(0, q),
        forall|t: int| 0 <= t < old(sh).len() && t != s ==> final(sh)[t] == old(sh)[t],
{
    sh[s].push(p);  // ◀ R3
    sh[s].set(0, q);  // ◀ R3
    // ? assert(sh[s as int].len() == old(sh)[s as int].len() + 1);
}

// R4 · `assert(sh[s as int][j] == p);` changes the CONTEXT: it puts the term sh[s][j] in front of
// the verifier. A goal `exists|s, j| … sh[s][j] == p` is proved only by trying terms sh[s][j] that
// already occur (the exists' trigger). Reading sh[s][j] in code makes such a term; a write does
// not. After a push nothing mentions the new last entry, so name it.
fn r4_witness(sh: &mut Vec<Vec<u32>>, s: usize, p: u32)
    requires
        s < old(sh).len(),
    ensures
        stocked(final(sh)@, p),
{
    sh[s].push(p);
    // ? assert(stocked(sh@, p));
    assert(sh[s as int][sh[s as int].len() - 1] == p);  // ◀ R4
}

// R5 · `assert(forall|t: int, j: int| … old(sh)[t][j] … ==> sh[t][j] == old(sh)[t][j]);` changes the
// CONTEXT: a frame fact, "every old entry is still in its place". A parcel stocked before has a
// witness position (t, j) in the OLD depot, but the goal needs one in the NEW depot, and no line
// mentions the new sh[t][j]. The forall fires on old(sh)[t][j] and supplies the new term with its
// value. R3's "every other shelf is unchanged" is a forall too, and nothing fires it here.
fn r5_frame(sh: &mut Vec<Vec<u32>>, s: usize, p: u32)
    requires
        s < old(sh).len(),
    ensures
        forall|q: u32| stocked(old(sh)@, q) ==> stocked(final(sh)@, q),
{
    sh[s].push(p);
    assert(forall|t: int, j: int| 0 <= t < old(sh).len() && 0 <= j < old(sh)[t].len() ==> sh[t][j] == old(sh)[t][j]);  // ◀ R5
}

// ==== Part W ==================================================================================

// W1 · R3 + R4 + R5 with `set`: relabel the parcel at (s, j) as q. The new label needs a witness
// (R4), and every other parcel needs the frame (R5), which now leaves out the overwritten entry:
// the probe below, without `!(t == s && i == j)`, is false at (s, j).
fn w1_relabel(sh: &mut Vec<Vec<u32>>, s: usize, j: usize, q: u32)
    requires
        s < old(sh).len(),
        j < old(sh)[s as int].len(),
    ensures
        stocked(final(sh)@, q),
        forall|p: u32| p != old(sh)[s as int][j as int] && stocked(old(sh)@, p) ==> stocked(final(sh)@, p),
{
    sh[s].set(j, q);
    assert(sh[s as int][j as int] == q);  // ◀ W1
    assert(forall|t: int, i: int| 0 <= t < old(sh).len() && 0 <= i < old(sh)[t].len() && !(t == s && i == j) ==> sh[t][i] == old(sh)[t][i]);  // ◀ W1
    // ? assert(forall|t: int, i: int| 0 <= t < old(sh).len() && 0 <= i < old(sh)[t].len() ==> sh[t][i] == old(sh)[t][i]);
}

} // verus!
