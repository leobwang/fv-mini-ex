// H088 | LSM compaction merge with tombstones | 1-1.5 h | two-pointer merge, recursive Map view of a run, Map::insert, Map::union_prefer_right, Map::restrict with Set::filter, Map extensionality, induction on drop_last, milestones
// GOAL
//   An LSM store (log-structured merge tree) keeps its data in runs: a run is a Vec of
//   (key, Entry) pairs whose keys strictly increase, sorted(run). An Entry is Put(v) (the key's
//   value is v) or Del (a tombstone: the key was deleted). Compaction merges two adjacent levels,
//   a newer run over an older run, into one new run.
//   run_map(run) is the run as a Map from keys to entries (a Map is a finite function: m.dom() is
//   its set of keys, m[k] the entry at k). It is recursive: the run without its last pair, then
//   that last pair inserted (m.insert(k, e) sets key k to e and keeps every other key).
//   merged(newer, older) = run_map(older).union_prefer_right(run_map(newer)): every key of either
//   run, and on a key both hold, newer's entry wins.
//   live(m) keeps only the keys whose entry is a Put: m.restrict(S) is m cut down to the keys in
//   the set S, and m.dom().filter(P) is the set of keys of m that pass P.
//   bottom says the new run is the last level. Nothing older lies below it, so a tombstone has
//   nothing left to hide and is dropped: compacted(m, bottom) is live(m) on bottom, else m.
//   Write compact: out is sorted, run_map(out) == compacted(merged(newer, older), bottom), and on
//   bottom no pair of out is a Del. Entry derives Structural, so an exec == or != on it means
//   spec == (E118).
//
// GUIDE
//   Entries R1–R8 and worked combinations W1, W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
#[derive(Clone, Copy, PartialEq, Eq, Structural)]
enum Entry {
    Put(u64),
    Del,
}

spec fn sorted(run: Seq<(u64, Entry)>) -> bool {
    forall|a: int, b: int| 0 <= a < b < run.len() ==> run[a].0 < run[b].0
}

spec fn run_map(run: Seq<(u64, Entry)>) -> Map<u64, Entry>
    decreases run.len(),
{
    if run.len() == 0 {
        Map::empty()
    } else {
        run_map(run.drop_last()).insert(run.last().0, run.last().1)
    }
}

spec fn merged(newer: Seq<(u64, Entry)>, older: Seq<(u64, Entry)>) -> Map<u64, Entry> {
    run_map(older).union_prefer_right(run_map(newer))
}

spec fn live(m: Map<u64, Entry>) -> Map<u64, Entry> {
    m.restrict(m.dom().filter(|k: u64| m[k] is Put))
}

spec fn compacted(m: Map<u64, Entry>, bottom: bool) -> Map<u64, Entry> {
    if bottom {
        live(m)
    } else {
        m
    }
}
// END SPEC

// MILESTONE (optional: change or delete)
// Pushing a pair onto a run inserts it into the run's map.
proof fn lemma_push(s: Seq<(u64, Entry)>, x: (u64, Entry))
    ensures
        run_map(s.push(x)) == run_map(s).insert(x.0, x.1),
{
    assert(s.push(x).drop_last() =~= s);  // WHY: run_map peels the last pair; this is what it peels to
}

// MILESTONE (optional: change or delete)
// The map of the first n + 1 pairs is the map of the first n pairs with pair n inserted.
proof fn lemma_prefix(s: Seq<(u64, Entry)>, n: int)
    requires
        0 <= n < s.len(),
    ensures
        run_map(s.subrange(0, n + 1)) == run_map(s.subrange(0, n)).insert(s[n].0, s[n].1),
{
    assert(s.subrange(0, n + 1) =~= s.subrange(0, n).push(s[n]));
    lemma_push(s.subrange(0, n), s[n]);
}

// MILESTONE (optional: change or delete)
// A key above every key of s is not a key of run_map(s).
proof fn lemma_fresh(s: Seq<(u64, Entry)>, k: u64)
    requires
        forall|a: int| 0 <= a < s.len() ==> s[a].0 < k,
    ensures
        !run_map(s).dom().contains(k),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_fresh(s.drop_last(), k);
    }
}

/* SKELETON · compact
  Prove the three milestones above first; compact calls them.
  1. lemma_push: run_map unfolds on s.push(x) once the verifier sees that s.push(x) without its
     last pair is s (one `=~=`).                                                              R1
  2. lemma_prefix: the prefix of n + 1 pairs IS the prefix of n pairs with s[n] pushed (one
     `=~=`), then call lemma_push on that shorter prefix.                                    R2
  3. lemma_fresh: induction on s.len(). If s is not empty, call lemma_fresh on s.drop_last();
     the last pair's key is below k, so inserting it does not add k.                         R3
  4. compact: a new Vec out, cursors i, j: usize from 0 into newer and older, and one loop
     `while i < newer.len() || j < older.len()` with decreases on the pairs left.             R4
  5. Invariants, one per line:
       sorted(newer@), sorted(older@)        restated from `requires`
       i <= newer.len(), j <= older.len()    where the cursors lie                           R4
       sorted(out@)                          the output so far is in order
       out's map is the answer for the prefixes read so far, newer@.subrange(0, i as int)
         and older@.subrange(0, j as int):  run_map(out@) == compacted(merged(…, …), bottom)  W2
       every out key is below newer's next key (guarded by i < newer.len())                  R5
       every out key is below older's next key (guarded by j < older.len())                  R5
       every key read from newer is below older's next key (guarded by j < older.len())       R5
       on bottom, every pair of out is a Put
  6. Body: pick the pair x to process and move the cursors, three cases:
       older is used up, or newer's key is smaller:  x = newer[i]; lemma_prefix on newer; i += 1
       newer is used up, or older's key is smaller:  x = older[j]; lemma_prefix on older; and
         lemma_fresh on newer's prefix, so newer has not already given x's key; j += 1     R6 R2
       equal keys: newer wins. x = newer[i]; lemma_prefix on both runs; i += 1 and j += 1    R6
     (The map of the longer prefixes is then the old one with x inserted: the verifier proves
     that Map `==` key by key on its own, R7.)
  7. Then push x, except a Del on bottom: skipping it is right because x's key is not in
     run_map(out@) (lemma_fresh on out@: every out key is below x's key). Before the push,
     lemma_push on out@ and x.                                                            R8 W2
  8. After the loop each prefix is the whole run: `assert(newer@.subrange(0, newer.len() as int)
     =~= newer@);` and the same for older.
  Checkpoints. Without the `=~=` in lemma_push or in lemma_prefix, without the lemma_push call
  in lemma_prefix, or without lemma_fresh's recursive call: "postcondition not satisfied" on
  that lemma's ensures. Without any one
  lemma_prefix call, without the lemma_fresh call on newer's prefix, or without lemma_fresh or
  lemma_push on out@: "invariant not satisfied at end of loop body" on the run_map invariant.
  Without the invariant "every key read from newer is below older's next key": "precondition not
  satisfied" at the lemma_fresh call on newer's prefix. Without either out-below invariant:
  "invariant not satisfied at end of loop body" on sorted(out@), and "precondition not
  satisfied" at lemma_fresh(out@, x.0). Without the restated sorted(older@): "invariant not
  satisfied at end of loop body" on the two invariants that compare with older's next key;
  without sorted(newer@): the same on the out-below-newer invariant. Without i <= newer.len():
  "postcondition not satisfied" on the run_map ensures, "precondition not satisfied" at
  newer[i] in the second test and at the lemma_fresh call on newer's prefix, plus "note:
  recommendation not met" at newer@.subrange(0, i as int) in the run_map invariant and in that
  call. Without j <= older.len(): "postcondition not satisfied" on the run_map ensures,
  "precondition not satisfied" at older[j] in both tests, plus "note: recommendation not met"
  at older@.subrange(0, j as int) in the run_map invariant. Without the invariant "on bottom,
  every pair of out is a Put": "postcondition not satisfied" on the ensures that out has no
  Del on bottom. Without either final `=~=`: "postcondition not satisfied" on the run_map
  ensures.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
fn compact(newer: &Vec<(u64, Entry)>, older: &Vec<(u64, Entry)>, bottom: bool) -> (out: Vec<(u64, Entry)>)
    requires
        sorted(newer@),
        sorted(older@),
    ensures
        sorted(out@),
        run_map(out@) == compacted(merged(newer@, older@), bottom),
        bottom ==> forall|a: int| 0 <= a < out.len() ==> out[a].1 is Put,
// END SPEC
{
    let mut out: Vec<(u64, Entry)> = Vec::new();
    let mut i: usize = 0;
    let mut j: usize = 0;
    while i < newer.len() || j < older.len()
        invariant
            sorted(newer@),
            sorted(older@),
            i <= newer.len(),
            j <= older.len(),
            sorted(out@),
            run_map(out@) == compacted(merged(newer@.subrange(0, i as int), older@.subrange(0, j as int)), bottom),
            forall|a: int| 0 <= a < out.len() ==> (i < newer.len() ==> out[a].0 < newer[i as int].0),
            forall|a: int| 0 <= a < out.len() ==> (j < older.len() ==> out[a].0 < older[j as int].0),
            forall|a: int| 0 <= a < i ==> (j < older.len() ==> newer[a].0 < older[j as int].0),
            bottom ==> forall|a: int| 0 <= a < out.len() ==> out[a].1 is Put,
        decreases newer.len() + older.len() - i - j,
    {
        let x;
        if j == older.len() || (i < newer.len() && newer[i].0 < older[j].0) {
            x = newer[i];
            proof { lemma_prefix(newer@, i as int); }
            i = i + 1;
        } else if i == newer.len() || older[j].0 < newer[i].0 {
            x = older[j];
            proof {
                lemma_prefix(older@, j as int);
                lemma_fresh(newer@.subrange(0, i as int), x.0);  // WHY: else newer's entry for x.0 would win
            }
            j = j + 1;
        } else {
            x = newer[i];  // WHY: equal keys: the newer entry wins, the older one is dropped
            proof {
                lemma_prefix(newer@, i as int);
                lemma_prefix(older@, j as int);
            }
            i = i + 1;
            j = j + 1;
        }
        proof {
            lemma_fresh(out@, x.0);  // WHY: skipping a Del on bottom is right only if out has no x.0
            lemma_push(out@, x);
        }
        if !bottom || x.1 != Entry::Del {
            out.push(x);
        }
    }
    proof {
        assert(newer@.subrange(0, newer.len() as int) =~= newer@);
        assert(older@.subrange(0, older.len() as int) =~= older@);
    }
    out
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Prove the milestones first: lemma_push is R1, lemma_prefix is R2, lemma_fresh is R3's
    induction. compact is W1's two-cursor loop (R4, R5) carrying W2's map invariant over the
    two prefixes read so far.
H2. The map invariant: run_map(out@) == compacted(merged(newer prefix, older prefix), bottom). Each
    pass grows one or both prefixes by one pair (lemma_prefix). Taking from older needs x's key
    absent from newer's prefix (R6), which lemma_fresh gives from "every key read from newer is
    below older's next key". Skipping a Del on bottom needs x's key absent from run_map(out@)
    (R8), which lemma_fresh gives from "every out key is below both next keys".
H3. invariant
        sorted(newer@), sorted(older@), i <= newer.len(), j <= older.len(), sorted(out@),
        run_map(out@) == compacted(merged(newer@.subrange(0, i as int), older@.subrange(0, j as int)), bottom),
        forall|a: int| 0 <= a < out.len() ==> (i < newer.len() ==> out[a].0 < newer[i as int].0),
        forall|a: int| 0 <= a < out.len() ==> (j < older.len() ==> out[a].0 < older[j as int].0),
        forall|a: int| 0 <= a < i ==> (j < older.len() ==> newer[a].0 < older[j as int].0),
        bottom ==> forall|a: int| 0 <= a < out.len() ==> out[a].1 is Put,
    lemmas: assert(s.push(x).drop_last() =~= s);
            assert(s.subrange(0, n + 1) =~= s.subrange(0, n).push(s[n])); lemma_push(s.subrange(0, n), s[n]);
            if s.len() > 0 { lemma_fresh(s.drop_last(), k); }
    after the cursor moves: proof { lemma_fresh(out@, x.0); lemma_push(out@, x); }
    then: if !bottom || x.1 != Entry::Del { out.push(x); }
*/
