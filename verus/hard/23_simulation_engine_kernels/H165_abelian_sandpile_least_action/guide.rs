/* Guide for H165 (Abelian sandpile: every stabilization topples the same cells equally often).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet).
  - When a check fails, the ✔/✘ tree under the error (--expand-errors) shows which part the
    verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/23_simulation_engine_kernels/H165_abelian_sandpile_least_action/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H165` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no grid, no toppling).
Assumed: Verus basics, recursive spec fns (M037), proof fns that call themselves,
`by (nonlinear_arith)` (E147), quantifiers.
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// times(log, b) = how often the entry b occurs in log. It peels off the LAST entry, like every
// recursive spec fn here.
spec fn times(log: Seq<int>, b: int) -> nat
    decreases log.len(),
{
    if log.len() == 0 { 0 } else { times(log.drop_last(), b) + if log.last() == b { 1nat } else { 0nat } }
}

// The log of a game: entry 0 is a goal (3 points), entry 1 is a foul (1 point less).
// score(x, log) = the score after the game, when it started at x.
spec fn score(x: int, log: Seq<int>) -> int
    decreases log.len(),
{
    if log.len() == 0 { x } else { score(x, log.drop_last()) + if log.last() == 0 { 3int } else { -1int } }
}

// Every entry of log is a goal or a foul.
spec fn known(log: Seq<int>) -> bool {
    forall|i: int| 0 <= i < log.len() ==> (#[trigger] log[i] == 0 || log[i] == 1)
}

// A fair log: a foul is written down only while the score is at least 1.
spec fn fair(x: int, log: Seq<int>) -> bool
    decreases log.len(),
{
    log.len() == 0 || {
        &&& fair(x, log.drop_last())
        &&& log.last() == 0 || (log.last() == 1 && score(x, log.drop_last()) >= 1)
    }
}

// raise(s) = s with 1 added to every entry, built from the front to the back.
spec fn raise(s: Seq<int>) -> Seq<int>
    decreases s.len(),
{
    if s.len() == 0 { s } else { raise(s.drop_last()).push(s.last() + 1) }
}

// An assembly line with stations 0, 1, ..., m - 1. At the start, w parts wait in front of station 0.
// A station works on one part at a time and hands it to the next station. The log lists which station
// worked, in order. supply(w, log, v) = the number of parts that have reached station v so far.
spec fn supply(w: nat, log: Seq<int>, v: int) -> nat {
    if v == 0 { w } else { times(log, v - 1) }
}

// Every station in the log had a part to work on when its turn came.
spec fn feasible(w: nat, m: int, log: Seq<int>) -> bool
    decreases log.len(),
{
    log.len() == 0 || {
        let (p, v) = (log.drop_last(), log.last());
        feasible(w, m, p) && 0 <= v < m && times(p, v) < supply(w, p, v)
    }
}

// After the log, no station has a part left.
spec fn idle(w: nat, m: int, log: Seq<int>) -> bool {
    forall|v: int| 0 <= v < m ==> #[trigger] times(log, v) >= supply(w, log, v)
}

// ==== Part R ==================================================================================

// R1 · from "the last entry is fine, and so is the rest" to "every entry is fine". The recursive call
// changes the CONTEXT: the claim is known for log.drop_last(). But that claim is about the terms
// log.drop_last()[i], and the goal is about log[i]. The `assert` mentions the first term and says that the
// two are equal; then the verifier uses the claim at i.
proof fn r1_every_entry(x: int, log: Seq<int>)
    requires
        fair(x, log),
    ensures
        known(log),
    decreases log.len(),
{
    if log.len() > 0 {
        // ? assert(fair(x, log.drop_last()));
        // ? assert(known(log.drop_last()));
        r1_every_entry(x, log.drop_last());  // ◀ R1
        assert forall|i: int| 0 <= i < log.len() implies (#[trigger] log[i] == 0 || log[i] == 1) by {
            if i < log.len() - 1 {
                assert(log.drop_last()[i] == log[i]);  // ◀ R1
            }
        }
    }
}

// R2 · when are two flat indices equal? On a calendar with w days in a week, day k is weekday k % w of
// week k / w, and weekday d of week z is day z * w + d. The two library lemmas change the CONTEXT, one for
// each direction: k == w * (k / w) + k % w, and (z * w + d) / w == z with (z * w + d) % w == d. The first
// writes the product as w * (k / w), the flat index as (k / w) * w: the last step says that they are equal.
proof fn r2_same_day(w: int, z: int, d: int, k: int)
    requires
        0 <= d < w,
    ensures
        z * w + d == k <==> z == k / w && d == k % w,
{
    lemma_fundamental_div_mod(k, w);  // ◀ R2
    lemma_fundamental_div_mod_converse(z * w + d, w, z, d);  // ◀ R2
    assert(w * (k / w) == (k / w) * w) by (nonlinear_arith);  // ◀ R2
}

// R3 · a closed form changes the CONTEXT for everyone who calls it: the result of a replay is written with
// counts alone, and the order of the entries is gone. The proof is an induction on the last entry.
proof fn r3_closed(x: int, log: Seq<int>)
    requires
        known(log),
    ensures
        score(x, log) == x + 3 * times(log, 0) - times(log, 1),
    decreases log.len(),
{
    if log.len() > 0 {
        r3_closed(x, log.drop_last());  // ◀ R3
    }
}

// Its use: two logs with the same counts end with the same score, although nothing is known about how
// their entries are ordered.
proof fn r3_order(x: int, a: Seq<int>, b: Seq<int>)
    requires
        known(a),
        known(b),
        times(a, 0) == times(b, 0),
        times(a, 1) == times(b, 1),
    ensures
        score(x, a) == score(x, b),
{
    // ? assert(score(x, a) == score(x, b));
    r3_closed(x, a);  // ◀ R3
    r3_closed(x, b);  // ◀ R3
}

// A helper for R4: an induction about one b.
proof fn times_le_len(log: Seq<int>, b: int)
    ensures
        times(log, b) <= log.len(),
    decreases log.len(),
{
    if log.len() > 0 {
        times_le_len(log.drop_last(), b);
    }
}

// R4 · a lemma about ONE b, used for EVERY b. `assert forall|b| P(b) by { … }` takes an arbitrary b and
// proves P(b) in the block, where the lemma can be called with that b. It changes the CONTEXT: afterwards
// forall|b| P(b) is known. With a condition, write `assert forall|b| A(b) implies P(b) by { … }`.
proof fn r4_every(log: Seq<int>)
    ensures
        forall|b: int| times(log, b) <= log.len(),
{
    // ? assert(forall|b: int| times(log, b) <= log.len());
    assert forall|b: int| times(log, b) <= log.len() by {
        times_le_len(log, b);  // ◀ R4
    }
}

// R5 · one more entry changes one count. If every count of p is at most the one of b, then after v is
// added to p this can fail at v only, and only if the two counts of v were equal. So the induction step has
// a single bad case, and the work is to exclude it.
proof fn r5_one_more(a: Seq<int>, b: Seq<int>)
    requires
        a.len() > 0,
        forall|k: int| times(a.drop_last(), k) <= times(b, k),
        times(a.drop_last(), a.last()) != times(b, a.last()),  // ◀ R5
    ensures
        forall|k: int| times(a, k) <= times(b, k),
{
}

proof fn r5_others(a: Seq<int>, b: Seq<int>)
    requires
        a.len() > 0,
        forall|k: int| times(a.drop_last(), k) <= times(b, k),
{
    // ? assert(forall|k: int| k != a.last() ==> times(a, k) <= times(b, k));
    // ? assert(times(a, a.last()) <= times(b, a.last()) + 1);
    // ? assert(times(a, a.last()) <= times(b, a.last()));
}

// ==== Part W ==================================================================================

// A helper for W1: what raise does to one entry.
proof fn raise_at(s: Seq<int>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        raise(s).len() == s.len(),
        raise(s)[k] == s[k] + 1,
    decreases s.len(),
{
    if s.len() > 1 {
        raise_at(s.drop_last(), if k < s.len() - 1 { k } else { 0 });
    } else {
        assert(raise(s.drop_last()).len() == 0);
    }
}

// W1 · R4 over several steps. s becomes s1, and s1 becomes raise(s1). Take one arbitrary entry k and follow
// it: one call of the one-step lemma per step, each about the sequence BEFORE that step, all at the same k.
proof fn w1_twice(s: Seq<int>)
    ensures
        forall|k: int| 0 <= k < s.len() ==> raise(raise(s))[k] == s[k] + 2,
{
    let s1 = raise(s);
    assert forall|k: int| 0 <= k < s.len() implies raise(raise(s))[k] == s[k] + 2 by {
        raise_at(s, k);  // ◀ W1
        // ? assert(raise(s1)[k] == s1[k] + 1);
        raise_at(s1, k);  // ◀ W1
    }
}

// W2 · R1 + R5: no feasible log makes a station work more often than a log that leaves the line idle.
// Induction on a. Its last entry is station v, and p is the log before that. The only bad case (R5) is that v
// had already worked as often in p as in all of b. It cannot be: v had a part to work on after p, and by the
// recursive call at least as many parts reached v in b, where none is left over.
proof fn w2_least_work(w: nat, m: int, a: Seq<int>, b: Seq<int>)
    requires
        feasible(w, m, a),
        idle(w, m, b),
    ensures
        forall|k: int| times(a, k) <= times(b, k),
    decreases a.len(),
{
    if a.len() > 0 {
        let p = a.drop_last();
        let v = a.last();
        // ? assert(times(p, v) < supply(w, p, v));
        // ? assert(supply(w, p, v) <= supply(w, b, v));
        w2_least_work(w, m, p, b);  // ◀ W2
        // ? assert(times(p, v) < times(b, v));
    }
}

// W3 · W2 in both directions: <= both ways is ==. The lemma asks different things of its two logs, so both
// logs must be feasible and both must leave the line idle.
proof fn w3_same_work(w: nat, m: int, a: Seq<int>, b: Seq<int>)
    requires
        feasible(w, m, a),
        idle(w, m, a),
        feasible(w, m, b),
        idle(w, m, b),
    ensures
        forall|k: int| times(a, k) == times(b, k),
{
    w2_least_work(w, m, a, b);  // ◀ W3
    // ? assert(forall|k: int| times(a, k) <= times(b, k));
    // ? assert(forall|k: int| times(a, k) == times(b, k));
    w2_least_work(w, m, b, a);  // ◀ W3
}

} // verus!
