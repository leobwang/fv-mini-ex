/* Guide for H020 (K-way merge of sorted runs).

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
  - From a terminal: `tools/check-file verus/hard/03_vec_and_slice_algorithms/H020_kway_merge_runs/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H020` runs every experiment and prints what it says.
    `tools/guide_sync.py --verify FILE` (or `--folder PATH`) verifies a scratch copy: tools/check-file
    accepts only the four files of a problem folder, so a SKELETON checkpoint experiment otherwise
    edits problem.rs in place.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no multiset of a family, no
heads compared, nothing merged).
Assumed: Verus basics (fn, requires/ensures, while and for loops with invariants, u64, usize, Vec
and v@, push, spec fn, proof fn), `old(v)`/`final(v)` for a `&mut` parameter, and a recursive spec
fn that peels off the last element (M037, M039).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// taken(rs, pos) = pos[0] + pos[1] + ... + pos[rs.len() - 1]: how many entries lie before the
// cursors, when pos[k] is a cursor into row rs[k]. Like the exercise's ghost folds it peels off the
// LAST row and reads pos at that row's index. pos itself is never shortened: taken(rs.drop_last(),
// pos) reads the same pos, and simply stops one row earlier.
pub open spec fn taken(rs: Seq<Seq<u64>>, pos: Seq<usize>) -> nat
    decreases rs.len(),
{
    if rs.len() == 0 {
        0
    } else {
        taken(rs.drop_last(), pos) + pos[rs.len() - 1] as nat
    }
}

// ascending(t): every entry is <= every entry after it.
pub open spec fn ascending(t: Seq<u64>) -> bool {
    forall|a: int, b: int| 0 <= a <= b < t.len() ==> t[a] <= t[b]
}

// ==== Part R ==================================================================================

// R1 · a Vec of Vecs. `rows[k]` is row k (a Vec<u64>), `rows[k][j]` its entry j, and `rows[k]@`
// its view, a Seq<u64>. Reading `rows[k][j]` adds TWO goals to the GOAL LIST, k < rows.len() and
// j < rows[k].len() (each "index in bounds"). `rows@.map_values(|r: Vec<u64>| r@)` is the
// sequence of the rows' views: entry k is rows[k]@, which the verifier knows without help.
fn r1_cell(rows: &Vec<Vec<u64>>, k: usize, j: usize) -> (x: u64)
    requires
        k < rows.len(),
        j < rows[k as int].len(),  // ◀ R1
    ensures
        x == rows[k as int][j as int],
        x == rows@.map_values(|r: Vec<u64>| r@)[k as int][j as int],
{
    // ? assert(rows@.map_values(|r: Vec<u64>| r@)[k as int] == rows[k as int]@);
    rows[k][j]
}

// R2 · `pos[m] = pos[m] + 1` on a Vec<usize> changes the CONTEXT: pos@ becomes
// pos@.update(m, old value + 1), and every other cursor keeps its value. The write adds "index in
// bounds" and the `+ 1` adds an overflow goal, paid for by a bound on the cursor.
fn r2_advance(pos: &mut Vec<usize>, m: usize, n: usize)
    requires
        m < pos.len(),
        pos[m as int] < n,  // ◀ R2
    ensures
        final(pos)@ == old(pos)@.update(m as int, (old(pos)[m as int] + 1) as usize),
{
    pos[m] = pos[m] + 1;
    // ? assert(pos[m as int] == old(pos)[m as int] + 1);
}

// R3 · `(p + 1) as usize` in spec code is a cast from int: it TRUNCATES when p + 1 > usize::MAX.
// A spec that writes the advanced cursor as `s.update(m, (s[m] + 1) as usize)` therefore needs a
// bound in `requires` showing s[m] + 1 fits, or the update is not known to store s[m] + 1. Here
// the bound is an n with s[m] < n <= usize::MAX (the exercise's n is a run's length).
proof fn r3_cast(s: Seq<usize>, m: int, n: int)
    requires
        0 <= m < s.len(),
        s[m] < n,
        n <= usize::MAX,  // ◀ R3
    ensures
        s.update(m, (s[m] + 1) as usize)[m] == s[m] + 1,
{
    // ? assert((s[m] + 1) as usize == s[m] + 1);
}

// R4 · induction over a family of rows: a proof fn with `decreases rs.len()` that calls itself on
// rs.drop_last() changes the CONTEXT by the recursive call's ensures for the shorter family. The
// fold's last term is unfolded by the verifier itself; the rest of the fold needs the call. Here
// the FRAME fact: two cursor sequences that agree on the rows of rs give the same fold.
proof fn r4_frame(rs: Seq<Seq<u64>>, pos: Seq<usize>, q: Seq<usize>)
    requires
        rs.len() <= pos.len(),
        rs.len() <= q.len(),
        forall|k: int| 0 <= k < rs.len() ==> pos[k] == q[k],
    ensures
        taken(rs, pos) == taken(rs, q),
    decreases rs.len(),
{
    if rs.len() > 0 {
        r4_frame(rs.drop_last(), pos, q);  // ◀ R4
    }
}

// R5 · moving ONE cursor: an induction with a case split on where the changed index m sits. If m
// is the last row, the last term changes and the shorter family does not (call the frame lemma
// on rs.drop_last()); otherwise the last term is unchanged and the recursive call does the rest.
proof fn r5_set(rs: Seq<Seq<u64>>, pos: Seq<usize>, m: int, v: usize)
    requires
        0 <= m < rs.len() <= pos.len(),
    ensures
        taken(rs, pos.update(m, v)) == taken(rs, pos) - pos[m] + v,
    decreases rs.len(),
{
    if m == rs.len() - 1 {
        r4_frame(rs.drop_last(), pos, pos.update(m, v));  // ◀ R5
    } else {
        r5_set(rs.drop_last(), pos, m, v);  // ◀ R5
    }
}

// R6 · multisets. `broadcast use vstd::seq_lib::group_to_multiset_ensures;` changes the CONTEXT
// of the function (or block) it sits in: facts such as "t.push(x).to_multiset() is
// t.to_multiset().insert(x)" and "the empty Seq has the empty multiset" become known. A prefix one
// element longer is not seen to be a push until an `=~=` assert says so; then its multiset is the
// shorter prefix's with one more copy of t[p]. Regrouping `add` and `insert` needs no step.
proof fn r6_longer_prefix(t: Seq<u64>, p: int)
    requires
        0 <= p < t.len(),
    ensures
        t.subrange(0, p + 1).to_multiset() == t.subrange(0, p).to_multiset().insert(t[p]),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;  // ◀ R6

    assert(t.subrange(0, p + 1) =~= t.subrange(0, p).push(t[p]));  // ◀ R6
    // ? assert(t.to_multiset().add(t.subrange(0, p + 1).to_multiset()) == t.to_multiset().add(t.subrange(0, p).to_multiset()).insert(t[p]));
}

// R6 (second step) · the prefix of full length, t.subrange(0, t.len()), is not seen to be t when
// it sits inside to_multiset(…): an `=~=` assert says so, and then the two multisets are equal.
proof fn r6_full_prefix(t: Seq<u64>)
    ensures
        t.subrange(0, t.len() as int).to_multiset() == t.to_multiset(),
{
    assert(t.subrange(0, t.len() as int) =~= t);  // ◀ R6
}

// R7 · an `Option<usize>` result. `match res { None => A, Some(i) => B }` in `ensures` (or an
// invariant) is one boolean: which arm applies depends on res. The same can be written one line
// per arm: `res is None ==> A` (`is` tests which variant res is) and `res matches Some(i) ==> B`
// (`matches` tests the variant and binds i for the right of the `==>`); each line holds
// trivially when res is the other variant. `return Some(i);` inside a loop
// leaves the function at once, and only the ensures are checked there (no invariant); falling out
// of the loop reaches the code after it with the invariant at the end of the range.
fn r7_find(v: &[u64], x: u64) -> (res: Option<usize>)
    ensures
        match res {
            None => forall|k: int| 0 <= k < v.len() ==> v[k] != x,
            Some(i) => i < v.len() && v[i as int] == x,
        },
{
    for i in 0..v.len()
        invariant
            forall|k: int| 0 <= k < i ==> v[k] != x,  // ◀ R7
    {
        if v[i] == x {
            return Some(i);
        }
    }
    // ? assert(forall|k: int| 0 <= k < v.len() ==> v[k] != x);
    None
}

// R8 · `loop` with `invariant` and `decreases`, left by `return`. A `loop` has no condition: the
// body decides when to stop. `decreases e` adds the goal "e is smaller at the end of every pass"
// (and, for an int, still >= 0); without it Verus refuses the loop. After `if … { return …; }`
// the rest of the body knows the condition was false.
fn r8_first_zero(v: &[u64]) -> (r: usize)
    ensures
        r <= v.len(),
        r < v.len() ==> v[r as int] == 0,
{
    let mut i: usize = 0;
    loop
        invariant
            i <= v.len(),  // ◀ R8
        decreases v.len() - i,  // ◀ R8
    {
        if i == v.len() || v[i] == 0 {
            return i;
        }
        // ? assert(i < v.len());
        i = i + 1;
    }
}

// R9 · a sorted output built by push needs the LAST-ELEMENT invariant: the last entry pushed is
// <= everything that may still be pushed. ascending(out@) alone does not survive a push: the
// verifier must know that the new entry is >= the old last one, and the body does not compare
// them. With the invariant guarded by out.len() > 0, the push keeps ascending(out@).
fn r9_evens(v: &[u64]) -> (out: Vec<u64>)
    requires
        ascending(v@),
    ensures
        ascending(out@),
{
    let mut out: Vec<u64> = Vec::new();
    for i in 0..v.len()
        invariant
            ascending(v@),
            ascending(out@),
            out.len() > 0 ==> forall|k: int| i <= k < v.len() ==> out@.last() <= v[k],  // ◀ R9
    {
        // ? assert(out.len() > 0 ==> out@.last() <= v[i as int]);
        if v[i] % 2 == 0 {
            out.push(v[i]);
        }
    }
    out
}

// ==== Part W ==================================================================================

// W1 · R3 + R4 + R5: advancing cursor m by one raises taken by exactly one. R5 with
//   v = (pos[m] + 1) as usize, and R3's bound so that the cast stores pos[m] + 1. Here the bound
//   comes from a row length, as in the exercise: pos[m] < rs[m].len() <= usize::MAX.
proof fn w1_advance(rs: Seq<Seq<u64>>, pos: Seq<usize>, m: int)
    requires
        0 <= m < rs.len() <= pos.len(),
        pos[m] < rs[m].len(),
        rs[m].len() <= usize::MAX,  // ◀ W1
    ensures
        taken(rs, pos.update(m, (pos[m] + 1) as usize)) == taken(rs, pos) + 1,
{
    r5_set(rs, pos, m, (pos[m] + 1) as usize);  // ◀ W1
}

// W2 · R1 + R7: the index of a longest row, or None when every row is empty. One scan over the
//   rows with a candidate best: Option<usize>. The invariant is the ensures with rows.len()
//   replaced by k, one line per arm (`is`/`matches` as in R7). `#![auto]` at the start of a
//   `forall` accepts the trigger Verus picks and silences its low-confidence note.
fn w2_longest(rows: &Vec<Vec<u64>>) -> (res: Option<usize>)
    ensures
        res is None ==> forall|k: int| #![auto] 0 <= k < rows.len() ==> rows[k].len() == 0,
        res matches Some(i) ==> i < rows.len() && rows[i as int].len() > 0
            && forall|k: int| #![auto] 0 <= k < rows.len() ==> rows[k].len() <= rows[i as int].len(),
{
    let mut best: Option<usize> = None;
    for k in 0..rows.len()
        invariant
            best is None ==> forall|j: int| #![auto] 0 <= j < k ==> rows[j].len() == 0,  // ◀ W2
            best matches Some(i) ==> i < k && rows[i as int].len() > 0 && forall|j: int| #![auto] 0 <= j < k ==> rows[j].len() <= rows[i as int].len(),  // ◀ W2
    {
        let n = rows[k].len();
        if n > 0 {
            match best {
                None => {
                    best = Some(k);
                },
                Some(i) => {
                    if n > rows[i].len() {
                        best = Some(k);
                    }
                },
            }
        }
    }
    best
}

} // verus!
