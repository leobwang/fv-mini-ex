// H020 | K-way merge of sorted runs | 1.5-2 h | Vec<Vec<u64>>, map_values, cursor Vec, Multiset fold over a family, induction on drop_last, loop with return and decreases, Option argmin, last-element invariant, milestones
// GOAL
//   Merge sorted runs into one sorted Vec: the merge step of an external sort. Keep a cursor
//   pos[k] into every run k; each pass takes the smallest head runs[m][pos[m]], found by a
//   linear scan over the heads (it stands in for a priority queue), and advances that cursor.
//   The runs are in-memory Vecs: no I/O, no failures, no buffer limit. sorted(s) means
//   s[i] <= s[j] whenever i < j. runs@ is the sequence of the runs (each a Vec<u64>), and
//   views(runs@) applies `r@` to each (map_values maps a function over a Seq), giving a
//   Seq<Seq<u64>>. t.to_multiset() counts how often each value occurs in t; `add` sums two
//   such counts, and all_ms(rs) is the sum over every run of rs. So the result must be sorted
//   and hold exactly the elements of all runs, each as often as in the runs together.
//   Concatenating and sorting would also meet the spec; write the cursor merge.
//
// GUIDE
//   Entries R1–R9: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · merge_runs
  Work bottom-up: the milestones below the spec first, merge_runs last.
  1. Read the contract. runs[k]@ is run k's view, and views(runs@)[k] is the same Seq, known
     without help (R1). all_ms peels off the LAST run. The ghost helpers below the spec do the
     same: consumed(rs, pos) is the multiset of the taken prefixes rs[k][0..pos[k]) and
     remaining(rs, pos) counts what is left. They read pos at the run's index and never shorten
     pos, so a lemma about rs.drop_last() still sees the whole pos. `#![auto]` after
     `forall|k: int|` only accepts Verus's trigger and silences the low-confidence note;
     give your own invariants' `forall`s the same (cheatsheet, Reading the verifier output).  R1
  2. The four lemmas, each by induction: `decreases rs.len()`, `if rs.len() > 0 { … }`, and a
     recursive call on rs.drop_last() (R4).                                                   R4
       lemma_nothing_consumed   every cursor 0: consumed is empty (needs R6's broadcast use)  R6
       lemma_frame              cursors that agree on the runs of rs: same consumed and
                                remaining (R4's frame step)                                   R4
       lemma_consume_one        advance cursor m: consumed gains rs[m][pos[m]], remaining
                                drops. Split on m == rs.len() - 1 (frame on rs.drop_last(),
                                then R6's longer prefix on rs.last()) or not (recursive call).
                                The requires rs[m].len() <= usize::MAX is R3's cast bound. R5 R6 R3 W1
       lemma_all_consumed       every cursor at its run's end: consumed == all_ms; the prefix
                                of full length is the run itself (R6's second `=~=`)       R4 R6
  3. argmin_head: a candidate best: Option<usize> = None and one `for k in 0..runs.len()`.
     The invariant is the ensures with runs.len() replaced by k, one line per arm (W2), plus the
     requires restated: a loop does not see the requires (loop isolation, see Traps).      R7 W2
  4. merge_runs: pos = vec![0usize; runs.len()], an empty r, and in a proof block the
     broadcast use plus lemma_nothing_consumed for the multiset invariant below.              R6
  5. One `loop` with `decreases remaining(views(runs@), pos@)` and these invariants:          R8
       pos.len() == runs.len()                  one cursor per run
       every run sorted                         restated from `requires` (loop isolation)
       every pos[k] <= runs[k].len()            cursors in range (argmin_head's requires)
       r@.to_multiset() == consumed(views(runs@), pos@)    r holds what was taken             R6
       sorted(r@)                               the output so far is in order                 R9
       the LAST-ELEMENT invariant (the creative one): when r is not empty, r@.last() is <=
         every head still to come, runs[k][pos[k]] for each k with pos[k] < runs[k].len()     R9
  6. Body: match argmin_head(runs, &pos). None: lemma_all_consumed in a proof block, then
     `return r;`. Some(m): broadcast use again (the body does not see the one before the loop);
     read x = runs[m][pos[m]] (R1); call lemma_consume_one(views(runs@), pos@, m as int) while
     pos is still the old one; then r.push(x) and pos[m] = pos[m] + 1 (R2).                 R1 R2
  Checkpoints. Without the lemma_consume_one call: "decreases not satisfied at end of loop" and
  "invariant not satisfied at end of loop body" on the multiset invariant. Without the
  broadcast use in the body: the same invariant error alone; without the one before the loop,
  or without lemma_nothing_consumed: "invariant not satisfied before loop" on it. Without the
  last-element invariant: "invariant not satisfied at end of loop body" on sorted(r@); without
  the restated sortedness of the runs: the same on the last-element invariant. Without the
  lemma_all_consumed call: "postcondition not satisfied" on the multiset ensures. Without the
  decreases: "loop must have a decreases clause". In lemma_consume_one, without the frame call
  or the recursive call: "postcondition not satisfied" on both ensures; without the `=~=` on
  the longer prefix or without its broadcast use: "postcondition not satisfied" on the
  consumed ensures; without rs[m].len() <= usize::MAX: the same on both ensures. In
  lemma_all_consumed without the `=~=`: "postcondition not satisfied". "recommendation not
  met" notes may appear next to these errors; they are not extra errors.
*/
// BEGIN SPEC
spec fn sorted(s: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] <= s[j]
}

spec fn views(runs: Seq<Vec<u64>>) -> Seq<Seq<u64>> {
    runs.map_values(|r: Vec<u64>| r@)
}

spec fn all_ms(rs: Seq<Seq<u64>>) -> vstd::multiset::Multiset<u64>
    decreases rs.len(),
{
    if rs.len() == 0 {
        vstd::multiset::Multiset::empty()
    } else {
        all_ms(rs.drop_last()).add(rs.last().to_multiset())
    }
}

fn merge_runs(runs: &Vec<Vec<u64>>) -> (r: Vec<u64>)
    requires
        forall|k: int| #![auto] 0 <= k < runs.len() ==> sorted(runs[k]@),
    ensures
        sorted(r@),
        r@.to_multiset() == all_ms(views(runs@)),
// END SPEC
{
    let mut pos: Vec<usize> = vec![0usize; runs.len()];
    let mut r: Vec<u64> = Vec::new();
    proof {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        lemma_nothing_consumed(views(runs@), pos@);
    }
    loop
        invariant
            pos.len() == runs.len(),
            forall|k: int| #![auto] 0 <= k < runs.len() ==> sorted(runs[k]@),
            forall|k: int| #![auto] 0 <= k < runs.len() ==> pos[k] <= runs[k].len(),
            r@.to_multiset() == consumed(views(runs@), pos@),
            sorted(r@),
            r.len() > 0 ==> forall|k: int| #![auto]
                0 <= k < runs.len() && pos[k] < runs[k].len() ==> r@.last() <= runs[k][pos[k] as int],
        decreases remaining(views(runs@), pos@),
    {
        match argmin_head(runs, &pos) {
            None => {
                proof {
                    lemma_all_consumed(views(runs@), pos@);
                }
                return r;
            },
            Some(m) => {
                // WHY: the body does not see the broadcast use before the loop; push needs it.
                broadcast use vstd::seq_lib::group_to_multiset_ensures;

                let x = runs[m][pos[m]];
                // WHY: call it before the cursor moves: its facts are about the old pos@.
                proof {
                    lemma_consume_one(views(runs@), pos@, m as int);
                }
                r.push(x);
                pos[m] = pos[m] + 1;
            },
        }
    }
}

// Ghost helpers for the milestones (change them if you like). Both peel off the LAST run, as
// all_ms does, and read pos at that run's index; pos itself is never shortened.
// consumed(rs, pos): the multiset of the taken prefixes rs[k][0..pos[k]), over every run k.
spec fn consumed(rs: Seq<Seq<u64>>, pos: Seq<usize>) -> vstd::multiset::Multiset<u64>
    decreases rs.len(),
{
    if rs.len() == 0 {
        vstd::multiset::Multiset::empty()
    } else {
        consumed(rs.drop_last(), pos).add(
            rs.last().subrange(0, pos[rs.len() - 1] as int).to_multiset(),
        )
    }
}

// remaining(rs, pos): how many entries are still to take; the main loop's termination measure.
spec fn remaining(rs: Seq<Seq<u64>>, pos: Seq<usize>) -> nat
    decreases rs.len(),
{
    if rs.len() == 0 {
        0
    } else {
        remaining(rs.drop_last(), pos) + (rs.last().len() - pos[rs.len() - 1]) as nat
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_nothing_consumed(rs: Seq<Seq<u64>>, pos: Seq<usize>)
    requires
        rs.len() <= pos.len(),
        forall|k: int| 0 <= k < rs.len() ==> pos[k] == 0,
    ensures
        consumed(rs, pos) == vstd::multiset::Multiset::<u64>::empty(),
    decreases rs.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    if rs.len() > 0 {
        lemma_nothing_consumed(rs.drop_last(), pos);
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_frame(rs: Seq<Seq<u64>>, pos: Seq<usize>, q: Seq<usize>)
    requires
        rs.len() <= pos.len(),
        rs.len() <= q.len(),
        forall|k: int| 0 <= k < rs.len() ==> pos[k] == q[k],
    ensures
        consumed(rs, pos) == consumed(rs, q),
        remaining(rs, pos) == remaining(rs, q),
    decreases rs.len(),
{
    if rs.len() > 0 {
        lemma_frame(rs.drop_last(), pos, q);
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_consume_one(rs: Seq<Seq<u64>>, pos: Seq<usize>, m: int)
    requires
        0 <= m < rs.len() <= pos.len(),
        pos[m] < rs[m].len(),
        rs[m].len() <= usize::MAX,
    ensures
        consumed(rs, pos.update(m, (pos[m] + 1) as usize)) == consumed(rs, pos).insert(rs[m][pos[m] as int]),
        remaining(rs, pos.update(m, (pos[m] + 1) as usize)) < remaining(rs, pos),
    decreases rs.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    if m == rs.len() - 1 {
        // WHY: the shorter family does not contain run m, so the update is invisible to it.
        lemma_frame(rs.drop_last(), pos, pos.update(m, (pos[m] + 1) as usize));
        let t = rs.last();
        assert(t.subrange(0, pos[m] + 1) =~= t.subrange(0, pos[m] as int).push(t[pos[m] as int]));
    } else {
        lemma_consume_one(rs.drop_last(), pos, m);
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_all_consumed(rs: Seq<Seq<u64>>, pos: Seq<usize>)
    requires
        rs.len() <= pos.len(),
        forall|k: int| #![auto] 0 <= k < rs.len() ==> pos[k] == rs[k].len(),
    ensures
        consumed(rs, pos) == all_ms(rs),
    decreases rs.len(),
{
    if rs.len() > 0 {
        lemma_all_consumed(rs.drop_last(), pos);
        assert(rs.last().subrange(0, rs.last().len() as int) =~= rs.last());
    }
}

// MILESTONE (optional: change or delete)
// The run whose head is smallest, or None when every run is used up.
fn argmin_head(runs: &Vec<Vec<u64>>, pos: &Vec<usize>) -> (res: Option<usize>)
    requires
        pos.len() == runs.len(),
        forall|k: int| #![auto] 0 <= k < runs.len() ==> pos[k] <= runs[k].len(),
    ensures
        res is None ==> forall|k: int| #![auto] 0 <= k < runs.len() ==> pos[k] == runs[k].len(),
        res matches Some(m) ==> m < runs.len() && pos[m as int] < runs[m as int].len()
            && forall|k: int| #![auto] 0 <= k < runs.len() && pos[k] < runs[k].len()
                ==> runs[m as int][pos[m as int] as int] <= runs[k][pos[k] as int],
{
    let mut best: Option<usize> = None;
    for k in 0..runs.len()
        invariant
            pos.len() == runs.len(),
            forall|j: int| #![auto] 0 <= j < runs.len() ==> pos[j] <= runs[j].len(),
            best is None ==> forall|j: int| #![auto] 0 <= j < k ==> pos[j] == runs[j].len(),
            best matches Some(m) ==> m < k && pos[m as int] < runs[m as int].len()
                && forall|j: int| #![auto] 0 <= j < k && pos[j] < runs[j].len()
                    ==> runs[m as int][pos[m as int] as int] <= runs[j][pos[j] as int],
    {
        if pos[k] < runs[k].len() {
            match best {
                None => {
                    best = Some(k);
                },
                Some(m) => {
                    if runs[k][pos[k]] < runs[m][pos[m]] {
                        best = Some(k);
                    }
                },
            }
        }
    }
    best
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The lemmas are about the ghost folds over rs = views(runs@), proved like R4/R5 on the
    guide's taken: induction on rs.len(), recursive call on rs.drop_last(), and in
    lemma_consume_one a split on whether m is the last run (W1). The main loop keeps r's
    multiset equal to consumed and r sorted; argmin_head is W2's scan with heads in place of
    lengths.
H2. lemma_consume_one: last run: lemma_frame(rs.drop_last(), pos, the updated pos), then R6's
    `=~=` on rs.last()'s prefix one longer (broadcast use at the top); otherwise the recursive
    call. lemma_all_consumed: the recursive call and `=~=` between rs.last()'s full prefix and
    rs.last(). Main loop: the five invariants of step 5 plus the last-element one (R9), with
    decreases remaining(views(runs@), pos@) (R8); in the body, lemma_consume_one before
    pos[m] = pos[m] + 1.
H3. invariant
      r@.to_multiset() == consumed(views(runs@), pos@), sorted(r@),
      r.len() > 0 ==> forall|k: int| #![auto] 0 <= k < runs.len() && pos[k] < runs[k].len()
          ==> r@.last() <= runs[k][pos[k] as int],
    (plus pos.len() == runs.len(), every runs[k]@ sorted, every pos[k] <= runs[k].len()).
    body: match argmin_head(runs, &pos) { None => { proof { lemma_all_consumed(views(runs@),
      pos@); } return r; }, Some(m) => { broadcast use vstd::seq_lib::group_to_multiset_ensures;
      let x = runs[m][pos[m]]; proof { lemma_consume_one(views(runs@), pos@, m as int); }
      r.push(x); pos[m] = pos[m] + 1; } }
    lemma_consume_one, last run: let t = rs.last();
      assert(t.subrange(0, pos[m] + 1) =~= t.subrange(0, pos[m] as int).push(t[pos[m] as int]));
*/
