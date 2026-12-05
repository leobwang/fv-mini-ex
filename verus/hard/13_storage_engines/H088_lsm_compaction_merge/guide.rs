/* Guide for H088 (LSM compaction merge with tombstones).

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
  - From a terminal: `tools/check-file verus/hard/13_storage_engines/H088_lsm_compaction_merge/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H088` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a settings log, sorted id
lists; no runs, no entries, no levels).
Assumed: Verus basics (fn, proof fn, spec fn, requires/ensures, while loops with invariants and
decreases, Vec and v@, tuples, Seq with subrange/push/drop_last, =~= on sequences, forall), and
M037's prefix invariant.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A device's settings are changed by a log of writes (setting id, value). settings(log) is the
// log as a Map: each setting's last written value. Like most recursive spec fns on sequences it
// peels off the LAST write: the log without it, then that write inserted.
spec fn settings(log: Seq<(u32, u8)>) -> Map<u32, u8>
    decreases log.len(),
{
    if log.len() == 0 {
        Map::empty()
    } else {
        settings(log.drop_last()).insert(log.last().0, log.last().1)
    }
}

// enabled(m): the settings whose value is not 0 (0 means "off").
spec fn enabled(m: Map<u32, u8>) -> Map<u32, u8> {
    m.restrict(m.dom().filter(|id: u32| m[id] != 0))
}

// ascending(s): the ids strictly increase.
spec fn ascending(s: Seq<u32>) -> bool {
    forall|a: int, b: int| 0 <= a < b < s.len() ==> s[a] < s[b]
}

// ==== Part R ==================================================================================

// R1 · `assert(log.push(w).drop_last() =~= log);` changes the CONTEXT. settings unfolds on a
// sequence only through drop_last, and the verifier does not see by itself that the log with w
// pushed, minus its last write, is the log. After the `=~=` it unfolds settings(log.push(w))
// one level, to settings(log).insert(w.0, w.1).
proof fn r1_push(log: Seq<(u32, u8)>, w: (u32, u8))
    ensures
        settings(log.push(w)) == settings(log).insert(w.0, w.1),
{
    assert(log.push(w).drop_last() =~= log);  // ◀ R1
}

// R2 · a prefix that grows by one, `s.subrange(0, n + 1)`, IS `s.subrange(0, n).push(s[n])`. One
// `=~=` shows it; then R1's lemma on the shorter prefix unfolds settings one level.
proof fn r2_prefix(log: Seq<(u32, u8)>, n: int)
    requires
        0 <= n < log.len(),
    ensures
        settings(log.subrange(0, n + 1)) == settings(log.subrange(0, n)).insert(log[n].0, log[n].1),
{
    assert(log.subrange(0, n + 1) =~= log.subrange(0, n).push(log[n]));  // ◀ R2
    r1_push(log.subrange(0, n), log[n]);  // ◀ R2
}

// R3 · a recursive call in a proof fn is an induction step: it changes the CONTEXT by adding the
// lemma's ensures for the shorter log (its requires must hold there). `decreases log.len()`
// says why the recursion stops. settings(log) is settings(log.drop_last()) with one write
// inserted, so the lemma for the shorter log plus that one write gives the lemma for log.
proof fn r3_absent(log: Seq<(u32, u8)>, id: u32)
    requires
        forall|a: int| 0 <= a < log.len() ==> log[a].0 != id,
    ensures
        !settings(log).dom().contains(id),
    decreases log.len(),
{
    if log.len() > 0 {
        r3_absent(log.drop_last(), id);  // ◀ R3
    }
}

// R4 · two cursors i, j in one loop `while i < a.len() || j < b.len()` change the GOAL LIST. The
// loop goes on while EITHER Vec has elements left, so in the body only the disjunction is known:
// each branch must say which cursor it reads (test `j == b.len()` before reading b[j]). The
// invariants `i <= a.len()`, `j <= b.len()` keep the cursors in range; at exit they give
// i == a.len() and j == b.len(). `decreases a.len() + b.len() - i - j` counts the work left, and
// the same bounds are what keep that count from going below 0.
fn r4_two_cursors(a: &Vec<u32>, b: &Vec<u32>) -> (r: (usize, usize))
    ensures
        r.0 == a.len(),
        r.1 == b.len(),
{
    let mut i: usize = 0;
    let mut j: usize = 0;
    while i < a.len() || j < b.len()
        invariant
            i <= a.len(),  // ◀ R4
            j <= b.len(),  // ◀ R4
        decreases a.len() + b.len() - i - j,
    {
        // ? let head = b[j];
        if j == b.len() || (i < a.len() && a[i] <= b[j]) {
            i = i + 1;
        } else {
            j = j + 1;
        }
    }
    (i, j)
}

// R5 · an invariant about a cursor's NEXT element is guarded by "that cursor has one":
// `forall|q: int| 0 <= q < w.len() ==> (i < a.len() ==> w[q] < a[i as int])`. Without the guard
// it mentions a[i] at i == a.len(), past the end. With it, after the last element is read the
// clause is vacuous, and while one is left it says everything written is below it.
fn r5_below_next(a: &Vec<u32>) -> (w: Vec<u32>)
    requires
        ascending(a@),
    ensures
        ascending(w@),
{
    let mut w: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    while i < a.len()
        invariant
            ascending(a@),
            i <= a.len(),
            ascending(w@),
            forall|q: int| 0 <= q < w.len() ==> (i < a.len() ==> w[q] < a[i as int]),  // ◀ R5
        decreases a.len() - i,
    {
        if a[i] % 2 == 0 {
            w.push(a[i]);
        }
        i = i + 1;
    }
    w
}

// R6 · `m.insert(k, v)` and `a.union_prefer_right(b)` change the CONTEXT. m.insert(k, v) has
// key k with value v and every other key of m unchanged. a.union_prefer_right(b) has the keys of
// both maps, and on a key both hold it takes b's value: the RIGHT map wins. So a write inserted
// into b always shows in the union, while one inserted into a shows only where b lacks the key.
proof fn r6_left_insert(a: Map<u32, u8>, b: Map<u32, u8>, id: u32, v: u8)
    requires
        !b.dom().contains(id),  // ◀ R6
    ensures
        a.insert(id, v).union_prefer_right(b) == a.union_prefer_right(b).insert(id, v),
{
    // ? assert(a.union_prefer_right(b.insert(id, v))[id] == v);
}

// R7 · `==` between two Maps in an `ensures`, `invariant` or `assert` changes the GOAL: Verus
// proves it key by key (same keys, same value at each key), with no step. Inside a spec fn body
// it does not: there `assert(x =~= y);` asks for the key-by-key comparison, the same as `=~=` on
// sequences.
spec fn right_wins(a: Map<u32, u8>, b: Map<u32, u8>, id: u32, v: u8) -> bool {
    a.union_prefer_right(b.insert(id, v)) == a.union_prefer_right(b).insert(id, v)
}

proof fn r7_extensional(a: Map<u32, u8>, b: Map<u32, u8>, id: u32, v: u8)
    ensures
        right_wins(a, b, id, v),
{
    // ? assert(right_wins(a, b, id, v));
    // ? assert(a.union_prefer_right(b.insert(id, v)) == a.union_prefer_right(b).insert(id, v));
    assert(a.union_prefer_right(b.insert(id, v)) =~= a.union_prefer_right(b).insert(id, v));  // ◀ R7
}

// R8 · `m.restrict(m.dom().filter(|k| P(k)))` changes the CONTEXT: it is m cut down to the keys
// that pass P. Writing a value that passes P inserts the key; writing one that fails P removes
// it, which changes nothing only when the key was not kept before.
proof fn r8_filter(m: Map<u32, u8>, id: u32, v: u8)
    requires
        !enabled(m).dom().contains(id),  // ◀ R8
        v != 0,  // ◀ R8
    ensures
        enabled(m.insert(id, 0)) == enabled(m),
        enabled(m.insert(id, v)) == enabled(m).insert(id, v),
{
}

// ==== Part W ==================================================================================

// W1 · R4 + R5: the union of two ascending id lists, as one ascending list. Equal heads are
// written once and both cursors move. The output is ascending because every id written is below
// both next heads (R5, once per list).
fn w1_union(a: &Vec<u32>, b: &Vec<u32>) -> (w: Vec<u32>)
    requires
        ascending(a@),
        ascending(b@),
    ensures
        ascending(w@),
{
    let mut w: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    let mut j: usize = 0;
    while i < a.len() || j < b.len()
        invariant
            ascending(a@),
            ascending(b@),  // ◀ W1
            i <= a.len(),
            j <= b.len(),
            ascending(w@),
            forall|q: int| 0 <= q < w.len() ==> (i < a.len() ==> w[q] < a[i as int]),  // ◀ W1
            forall|q: int| 0 <= q < w.len() ==> (j < b.len() ==> w[q] < b[j as int]),  // ◀ W1
        decreases a.len() + b.len() - i - j,
    {
        if j == b.len() || (i < a.len() && a[i] < b[j]) {
            w.push(a[i]);
            i = i + 1;
        } else if i == a.len() || b[j] < a[i] {
            w.push(b[j]);
            j = j + 1;
        } else {
            w.push(a[i]);
            i = i + 1;
            j = j + 1;
        }
    }
    w
}

// W2 · R1 + R2 + R3 + R5 + R8: copy the writes of an id-ascending log, dropping the 0 writes, so
// that the copy's settings are the enabled settings of the log. Invariant (M037's prefix shape):
// the copy's map is the answer for the prefix read so far, and the prefix grows by one write per
// pass (R2). A nonzero write is pushed (R1, R8). A 0 write is skipped, which is right because its
// id is not in the copy yet (R3, from R5's "everything written is below the next id"), so R8's
// filter has nothing to remove.
fn w2_drop_zeros(log: &Vec<(u32, u8)>) -> (out: Vec<(u32, u8)>)
    requires
        forall|a: int, b: int| 0 <= a < b < log.len() ==> log[a].0 < log[b].0,
    ensures
        settings(out@) == enabled(settings(log@)),
{
    let mut out: Vec<(u32, u8)> = Vec::new();
    let mut i: usize = 0;
    while i < log.len()
        invariant
            forall|a: int, b: int| 0 <= a < b < log.len() ==> log[a].0 < log[b].0,
            i <= log.len(),
            settings(out@) == enabled(settings(log@.subrange(0, i as int))),
            forall|q: int| 0 <= q < out.len() ==> (i < log.len() ==> out[q].0 < log[i as int].0),
        decreases log.len() - i,
    {
        let x = log[i];
        proof {
            r2_prefix(log@, i as int);  // ◀ W2
            r3_absent(out@, x.0);  // ◀ W2
            r1_push(out@, x);  // ◀ W2
        }
        if x.1 != 0 {
            out.push(x);
        }
        i = i + 1;
    }
    assert(log@.subrange(0, log.len() as int) =~= log@);  // ◀ W2
    out
}

} // verus!
