/* Guide for H090 (The WAL rule makes redo recovery correct).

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
  - From a terminal: `tools/check-file verus/hard/13_storage_engines/H090_wal_redo_recovery/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H090` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no log, no pages, no redo).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, u32/u64, Vec and v@,
spec fn, proof fn, Seq, recursive spec fns with decreases).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Three recursive spec fns on sequences. Like most of them, each peels off the LAST entry:
// f(s) is defined from f(s.drop_last()).

// raise(m, s): start from m and raise it to every entry of s that is larger (a high-water mark).
spec fn raise(m: nat, s: Seq<nat>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        m
    } else {
        let t = raise(m, s.drop_last());
        if s.last() > t { s.last() } else { t }
    }
}

// bump(c, s): a Seq of counters c; each entry k of s adds 1 to c[k] when k is a counter index.
spec fn bump(c: Seq<int>, s: Seq<nat>) -> Seq<int>
    decreases s.len(),
{
    if s.len() == 0 {
        c
    } else {
        let t = bump(c, s.drop_last());
        let k = s.last();
        if k < t.len() { t.update(k as int, t[k as int] + 1) } else { t }
    }
}

// tally(s, k): how many entries of s equal k.
spec fn tally(s: Seq<nat>, k: nat) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        tally(s.drop_last(), k) + if s.last() == k { 1nat } else { 0nat }
    }
}

// a helper lemma (not an entry): raise never lowers its start value
proof fn raise_ge(m: nat, s: Seq<nat>)
    ensures
        raise(m, s) >= m,
    decreases s.len(),
{
    if s.len() > 0 {
        raise_ge(m, s.drop_last());
    }
}

// A gauge that records readings. peak is the highest reading; saved is how many readings were
// persisted. Restart keeps only the persisted readings and recomputes peak from them.
struct Gauge {
    readings: Seq<nat>,
    peak: nat,
    saved: nat,
}

enum Op {
    Read(nat),
    Persist,
    Restart,
}

spec fn gstart(g: Gauge) -> bool {
    g.readings.len() == 0 && g.peak == 0 && g.saved == 0
}

spec fn gstep(g: Gauge, g2: Gauge, op: Op) -> bool {
    match op {
        Op::Read(x) => g2 == Gauge { readings: g.readings.push(x), peak: if x > g.peak { x } else { g.peak }, ..g },
        Op::Persist => g2 == Gauge { saved: g.readings.len(), ..g },
        Op::Restart => g2 == Gauge {
            readings: g.readings.take(g.saved as int),
            peak: raise(0, g.readings.take(g.saved as int)),
            ..g
        },
    }
}

spec fn ginv(g: Gauge) -> bool {
    g.saved <= g.readings.len() && g.peak == raise(0, g.readings)
}

// a run: gs[0] is a start state and ops[k] is a step from gs[k] to gs[k + 1]
spec fn is_run(gs: Seq<Gauge>, ops: Seq<Op>) -> bool {
    &&& gs.len() >= 1
    &&& ops.len() == gs.len() - 1
    &&& gstart(gs[0])
    &&& forall|k: int| 0 <= k < ops.len() ==> gstep(gs[k], gs[k + 1], #[trigger] ops[k])
}

// ==== Part R ==================================================================================

// R1 · a proof fn that calls itself on s.drop_last() (with `decreases s.len()`) changes the
// CONTEXT: the call is the induction hypothesis, and after it the lemma's ensures is known for
// the shorter sequence. The verifier unfolds bump(c, s) one level by itself, into
// bump(c, s.drop_last()) and an update, but knows nothing about the shorter call's length.
proof fn r1_bump_len(c: Seq<int>, s: Seq<nat>)
    ensures
        bump(c, s).len() == c.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        // ? assert(bump(c, s.drop_last()).len() == c.len());
        r1_bump_len(c, s.drop_last());  // ◀ R1
    }
}

// R2 · induction over a prefix length k (`decreases k`) changes the CONTEXT twice. raise on
// s.take(k) unfolds into raise on s.take(k).drop_last(), which the verifier does not see is
// s.take(k - 1): `assert(s.take(k).drop_last() =~= s.take(k - 1));` makes it compare the two
// element by element. Then the call at k - 1 gives the induction hypothesis about s.take(k - 1).
proof fn r2_absorb(m: nat, s: Seq<nat>, k: int)
    requires
        0 <= k <= s.len(),
        forall|j: int| 0 <= j < k ==> s[j] <= m,
    ensures
        raise(m, s.take(k)) == m,
    decreases k,
{
    if k > 0 {
        assert(s.take(k).drop_last() =~= s.take(k - 1));  // ◀ R2
        r2_absorb(m, s, k - 1);  // ◀ R2
    }
}

// R3 · `assert(s.push(x).drop_last() =~= s);` changes the CONTEXT: tally(s.push(x), k) unfolds
// into tally(s.push(x).drop_last(), k), and only after this step does the verifier know that
// this is tally(s, k).
proof fn r3_push(s: Seq<nat>, x: nat, k: nat)
    ensures
        tally(s.push(x), k) == tally(s, k) + if x == k { 1nat } else { 0nat },
{
    assert(s.push(x).drop_last() =~= s);  // ◀ R3
}

// R4 · `assert(s.push(x).take(n) =~= s.take(n));` (n <= s.len()) changes the CONTEXT: a prefix
// of the longer sequence is the same prefix of the shorter one. A Seq equality needed inside a
// spec fn's argument (raise(m, …) here) is not compared element by element unless you ask. The
// same holds for a prefix of a prefix: s.take(a).take(b) =~= s.take(b) when b <= a.
proof fn r4_prefix(s: Seq<nat>, x: nat, m: nat, n: int)
    requires
        0 <= n <= s.len(),
    ensures
        raise(m, s.push(x).take(n)) == raise(m, s.take(n)),
{
    // ? assert(s.push(x).take(n) == s.take(n));
    assert(s.push(x).take(n) =~= s.take(n));  // ◀ R4
}

// R5 · `assert(s.take(s.len() as int) =~= s);` changes the CONTEXT: a prefix that is all of s
// is s. A lemma proved about every prefix s.take(k) reaches s itself only through this step.
proof fn r5_whole(s: Seq<nat>, k: nat)
    ensures
        tally(s.take(s.len() as int), k) == tally(s, k),
{
    assert(s.take(s.len() as int) =~= s);  // ◀ R5
}

// R6 · `assert forall|i| R(i) implies Q(i) by { lemma(i); }` changes the CONTEXT: the by block
// proves Q(i) for an arbitrary i, with R(i) known, and may call a lemma at that i, which no line
// outside could do. Afterwards the forall is known; what the block itself learned is not.
proof fn r6_each(ms: Seq<nat>, s: Seq<nat>)
    ensures
        forall|i: int| 0 <= i < ms.len() ==> raise(#[trigger] ms[i], s) >= ms[i],
{
    assert forall|i: int| 0 <= i < ms.len() implies raise(#[trigger] ms[i], s) >= ms[i] by {
        raise_ge(ms[i], s);  // ◀ R6
    }
}

// R7 · `match op { … }` in a proof fn changes the CONTEXT: each arm knows which step was taken,
// with its payload (x in Read(x)), so gstep's struct update gives every field of g2. A step that
// is true for one variant only goes in its arm. (Gauge { f: e, ..g } is g with field f
// replaced by e.)
proof fn r7_step(g: Gauge, g2: Gauge, op: Op)
    requires
        ginv(g),
        gstep(g, g2, op),
    ensures
        ginv(g2),
{
    // ? assert(g2.readings.drop_last() =~= g.readings);
    match op {
        Op::Read(x) => {
            assert(g2.readings.drop_last() =~= g.readings);  // ◀ R7
        },
        Op::Persist => {
            // ? assert(g2.readings == g.readings);
        },
        Op::Restart => {},
    }
}

// ==== Part W ==================================================================================

// W1 · R2 + R5: a lemma about every prefix, used at the full length. If no entry is above m,
// raise(m, s) is m: r2_absorb at k = s.len(), then the whole prefix is s.
proof fn w1_all_absorbed(m: nat, s: Seq<nat>)
    requires
        forall|j: int| 0 <= j < s.len() ==> s[j] <= m,
    ensures
        raise(m, s) == m,
{
    r2_absorb(m, s, s.len() as int);  // ◀ W1
    assert(s.take(s.len() as int) =~= s);  // ◀ W1
}

// W2 · R7 + R6 with an induction over the steps of a run: ginv holds at every state.
//   w2_inv_at: induction on k. k == 0: gstart gives ginv (here the verifier sees that alone).
//   k > 0: the call at k - 1, then the step lemma r7_step on gs[k - 1], gs[k] and ops[k - 1].
//   w2_run_saved: an assert forall whose by block calls w2_inv_at at k (R6).
proof fn w2_inv_at(gs: Seq<Gauge>, ops: Seq<Op>, k: int)
    requires
        is_run(gs, ops),
        0 <= k < gs.len(),
    ensures
        ginv(gs[k]),
    decreases k,
{
    if k > 0 {
        w2_inv_at(gs, ops, k - 1);  // ◀ W2
        r7_step(gs[k - 1], gs[k], ops[k - 1]);  // ◀ W2
    }
}

proof fn w2_run_saved(gs: Seq<Gauge>, ops: Seq<Op>)
    requires
        is_run(gs, ops),
    ensures
        forall|k: int| 0 <= k < gs.len() ==> #[trigger] gs[k].saved <= gs[k].readings.len(),
{
    assert forall|k: int| 0 <= k < gs.len() implies #[trigger] gs[k].saved <= gs[k].readings.len() by {
        w2_inv_at(gs, ops, k);  // ◀ W2
    }
}

} // verus!
