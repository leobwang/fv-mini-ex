// H114 | LRU has no Belady anomaly | 1-2 h | induction over traces, generalized start state, recursive Seq spec fns, Seq extensionality, counting monotonicity, milestones [R39]
// GOAL
//   LRU page replacement with c frames; pages are nat. The state s is the Seq of resident pages,
//   most recently used (MRU) first. mem(s, x): x occurs in s. erase(s, x): s with every x
//   removed. trunc(s, c): the first min(c, s.len()) entries of s. seq![x] + s is x followed by s.
//   An access to x moves x to the front and keeps at most c pages:
//   lru_step(s, x, c) = trunc(seq![x] + erase(s, x), c), so a miss on a full state drops the
//   last (least recently used) page. lru_run(t, c, s) is the state after the trace t (a Seq of
//   pages) from s; lru_hits(t, c, s) counts the accesses of t whose page is already resident.
//   All five recursive spec fns (mem, erase, trunc, lru_run, lru_hits) peel the FRONT of their
//   Seq. Prove, for every trace t and every c, starting empty: the c-frame state is the first c
//   pages of the (c+1)-frame state (Mattson's inclusion property: LRU is a stack algorithm), and
//   so c+1 frames hit at least as often as c frames. FIFO has no such property: see E132.
//
// GUIDE
//   Entries R1–R7 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two proof fns below have SKELETONs: the order in which those entries are used. The
//   work is in the five milestones at the end of the file.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub open spec fn mem(s: Seq<nat>, x: nat) -> bool
    decreases s.len(),
{
    if s.len() == 0 { false } else { s[0] == x || mem(s.drop_first(), x) }
}

pub open spec fn erase(s: Seq<nat>, x: nat) -> Seq<nat>
    decreases s.len(),
{
    if s.len() == 0 {
        s
    } else if s[0] == x {
        erase(s.drop_first(), x)
    } else {
        seq![s[0]] + erase(s.drop_first(), x)
    }
}

pub open spec fn trunc(s: Seq<nat>, c: nat) -> Seq<nat>
    decreases s.len(),
{
    if s.len() == 0 || c == 0 {
        seq![]
    } else {
        seq![s[0]] + trunc(s.drop_first(), (c - 1) as nat)
    }
}

pub open spec fn lru_step(s: Seq<nat>, x: nat, c: nat) -> Seq<nat> {
    trunc(seq![x] + erase(s, x), c)
}

pub open spec fn lru_run(t: Seq<nat>, c: nat, s: Seq<nat>) -> Seq<nat>
    decreases t.len(),
{
    if t.len() == 0 { s } else { lru_run(t.drop_first(), c, lru_step(s, t[0], c)) }
}

pub open spec fn lru_hits(t: Seq<nat>, c: nat, s: Seq<nat>) -> nat
    decreases t.len(),
{
    if t.len() == 0 {
        0
    } else {
        (if mem(s, t[0]) { 1nat } else { 0nat }) + lru_hits(t.drop_first(), c, lru_step(s, t[0], c))
    }
}
// END SPEC

/* SKELETON · lru_inclusion
  The statement starts from the empty state, but an induction on t moves on to states that are
  not empty. So prove a stronger lemma for any two start states related the same way
  (milestone 5), built from four smaller milestones at the end of the file. distinct(s), defined
  there, says no page occurs twice: every LRU state has it, and the erase/trunc facts need it.
  Milestones 1-3 are inductions on s that peel the front (`decreases s.len()` is already in
  their signatures): when s.len() > 0, recursive calls on the tail r = s.drop_first().          R1
  1. lemma_erase. The mem fact comes from the recursive call on r at the same y. The distinct
     fact also asks whether s[0] survives in erase(r, x): the same lemma at another y.          R3
     When s[0] is kept, erase(s, x) has the form seq![a] + r', and mem and distinct look into
     it only after its unfolding assert.                                                        R2
  2. lemma_trunc. The same plan, but trunc recurses on s and c together, so the recursive calls
     step c (and d) down as well, under c > 0. Unfold trunc(s, c), which is seq![a] + r'.  R4 R3 R2
  3. lemma_erase_trunc. Name tr for the truncated tail inside trunc(s, c) and unfold
     trunc(s, c) once. Then split on whether s[0] is x:                                         R2
       s[0] == x: distinct(s) says x is not in r. Milestone 2's mem fact, read backwards, says
       x is not in tr either, and its third fact collapses the double trunc. Milestone 1's
       second fact, on tr and on r, says erase leaves both alone.                               R3
       s[0] != x, c >= 2: the recursive call with c stepped down, plus one unfolding assert for
       each side's seq![s[0]] + ...                                                          R4 R2
       s[0] != x, c == 1: both sides are trunc(·, 0) == seq![]. Nothing to add.
  4. lemma_step_inclusion. Name big for the untruncated step seq![x] + erase(s, x). Milestone 2
     on big, with the two frame counts, gives the trunc-of-trunc and distinct facts; milestone 1
     says x is gone from erase(s, x); big needs its unfolding assert. When c >= 1, also
     milestone 3 and the unfolding assert for the small side's seq![x] + ...; when c == 0 both
     sides are seq![].                                                                       R3 R2
  5. lemma_run_inclusion: induction on t, with the start states changing. When t.len() > 0, the
     recursive call on the tail of t at the two stepped states. Before it, milestone 4 supplies
     the call's requires (R6), and "a hit in small is a hit in big", milestone 2's mem fact at
     the accessed page, supplies the hit count (R7). W1 is this lemma's shape on other
     objects.                                                                         R5 R6 R7 W1
  6. lru_inclusion: one call to milestone 5 with both start states empty (trunc and distinct of
     seq![] unfold by themselves).                                                               R5
  Checkpoints (try them on a copy with tools/check-file <copy>.rs).
  lemma_erase without the call at the other y: "postcondition not satisfied" on the distinct
  clause; without the call at the same y: on the mem clause; without the unfolding assert: on
  both. lemma_trunc: the same three, on its mem and distinct clauses.
  lemma_erase_trunc without any one of its calls or asserts: "postcondition not satisfied" on
  its ensures. lemma_step_inclusion without milestone 1: "postcondition not satisfied" on the
  distinct clause only; without milestone 3 or the small side's assert: on the == clause only;
  without milestone 2 or big's assert: on both clauses.
  lemma_run_inclusion without milestone 4: "precondition not satisfied" at the recursive call;
  without milestone 2: "postcondition not satisfied" on the lru_hits clause. lru_inclusion
  without its call: "postcondition not satisfied".
*/
// BEGIN SPEC
proof fn lru_inclusion(t: Seq<nat>, c: nat)
    ensures
        lru_run(t, c, seq![]) == trunc(lru_run(t, c + 1, seq![]), c),
// END SPEC
{
    lemma_run_inclusion(t, c, seq![], seq![]);
}

/* SKELETON · lru_no_belady_anomaly
  1. The same call as in lru_inclusion: milestone 5 at small = big = seq![]. Its second clause
     is this ensures.                                                                           R5
  Checkpoints. Without the call: "postcondition not satisfied" on the ensures.
*/
// BEGIN SPEC
proof fn lru_no_belady_anomaly(t: Seq<nat>, c: nat)
    ensures
        lru_hits(t, c, seq![]) <= lru_hits(t, c + 1, seq![]),
// END SPEC
{
    lemma_run_inclusion(t, c, seq![], seq![]);
}

/// No page occurs twice in s (peels the front, like mem).
pub open spec fn distinct(s: Seq<nat>) -> bool
    decreases s.len(),
{
    s.len() == 0 || (!mem(s.drop_first(), s[0]) && distinct(s.drop_first()))
}

// MILESTONE (optional: change or delete)
proof fn lemma_erase(s: Seq<nat>, x: nat, y: nat)
    ensures
        mem(erase(s, x), y) == (mem(s, y) && y != x),
        !mem(s, x) ==> erase(s, x) == s,
        distinct(s) ==> distinct(erase(s, x)),
    decreases s.len(),
{
    if s.len() > 0 {
        let r = s.drop_first();
        lemma_erase(r, x, y);
        // WHY: distinct(s) asks whether s[0] survives in erase(r, x): the same lemma, at y = s[0].
        lemma_erase(r, x, s[0]);
        if s[0] != x {
            // WHY: mem and distinct unfold seq![s[0]] + erase(r, x) only once its tail is known.
            assert((seq![s[0]] + erase(r, x)).drop_first() =~= erase(r, x));
        }
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_trunc(s: Seq<nat>, c: nat, d: nat, y: nat)
    ensures
        mem(trunc(s, c), y) ==> mem(s, y),
        distinct(s) ==> distinct(trunc(s, c)),
        d <= c ==> trunc(trunc(s, c), d) == trunc(s, d),
    decreases s.len(),
{
    if s.len() > 0 && c > 0 {
        let r = s.drop_first();
        lemma_trunc(r, (c - 1) as nat, (d - 1) as nat, y);
        lemma_trunc(r, (c - 1) as nat, (d - 1) as nat, s[0]);
        assert((seq![s[0]] + trunc(r, (c - 1) as nat)).drop_first() =~= trunc(r, (c - 1) as nat));
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_erase_trunc(s: Seq<nat>, x: nat, c: nat)
    requires
        c >= 1,
        distinct(s),
    ensures
        trunc(erase(trunc(s, c), x), (c - 1) as nat) == trunc(erase(s, x), (c - 1) as nat),
    decreases s.len(),
{
    if s.len() > 0 {
        let r = s.drop_first();
        let tr = trunc(r, (c - 1) as nat);
        assert((seq![s[0]] + tr).drop_first() =~= tr);
        if s[0] == x {
            // WHY: distinct(s) says !mem(r, x); read backwards, the mem fact gives !mem(tr, x).
            lemma_trunc(r, (c - 1) as nat, (c - 1) as nat, x);
            lemma_erase(tr, x, x);
            lemma_erase(r, x, x);
        } else if c >= 2 {
            lemma_erase_trunc(r, x, (c - 1) as nat);
            assert((seq![s[0]] + erase(tr, x)).drop_first() =~= erase(tr, x));
            assert((seq![s[0]] + erase(r, x)).drop_first() =~= erase(r, x));
        }
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_step_inclusion(s: Seq<nat>, x: nat, c: nat)
    requires
        distinct(s),
    ensures
        lru_step(trunc(s, c), x, c) == trunc(lru_step(s, x, c + 1), c),
        distinct(lru_step(s, x, c + 1)),
{
    let big = seq![x] + erase(s, x);
    lemma_trunc(big, c + 1, c, x);
    lemma_erase(s, x, x);
    assert(big.drop_first() =~= erase(s, x));
    if c >= 1 {
        lemma_erase_trunc(s, x, c);
        let small = seq![x] + erase(trunc(s, c), x);
        assert(small.drop_first() =~= erase(trunc(s, c), x));
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_run_inclusion(t: Seq<nat>, c: nat, small: Seq<nat>, big: Seq<nat>)
    requires
        distinct(big),
        small == trunc(big, c),
    ensures
        lru_run(t, c, small) == trunc(lru_run(t, c + 1, big), c),
        lru_hits(t, c, small) <= lru_hits(t, c + 1, big),
    decreases t.len(),
{
    if t.len() > 0 {
        // WHY: the recursive call's requires: the stepped big state is distinct, and the stepped
        // small state is its truncation.
        lemma_step_inclusion(big, t[0], c);
        lemma_trunc(big, c, c, t[0]);
        lemma_run_inclusion(t.drop_first(), c, lru_step(small, t[0], c), lru_step(big, t[0], c + 1));
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The induction on t visits non-empty states, so generalize: two arbitrary start states with
    small == trunc(big, c) and big distinct (R5, W1). Everything below that is facts about erase
    and trunc, each an induction on s that peels the front (R1) and unfolds seq![a] + r (R2).
H2. Order: erase facts, trunc facts, erase/trunc commute, one step keeps the relation, then the
    run lemma. The distinct facts need a second recursive call at s[0] (R3); trunc recurses on
    s and c together with (c - 1) as nat (R4). In the run lemma the recursive call's requires
    come from lemma_step_inclusion (R6), and the hit count from lemma_trunc's mem fact (R7).
H3. lemma_erase: if s.len() > 0 { let r = s.drop_first(); lemma_erase(r, x, y);
        lemma_erase(r, x, s[0]);
        if s[0] != x { assert((seq![s[0]] + erase(r, x)).drop_first() =~= erase(r, x)); } }
    lemma_trunc: if s.len() > 0 && c > 0 { let r = s.drop_first();
        lemma_trunc(r, (c - 1) as nat, (d - 1) as nat, y);
        lemma_trunc(r, (c - 1) as nat, (d - 1) as nat, s[0]);
        assert((seq![s[0]] + trunc(r, (c - 1) as nat)).drop_first() =~= trunc(r, (c - 1) as nat)); }
    lemma_erase_trunc: if s.len() > 0 { let r = s.drop_first(); let tr = trunc(r, (c - 1) as nat);
        assert((seq![s[0]] + tr).drop_first() =~= tr);
        if s[0] == x { lemma_trunc(r, (c - 1) as nat, (c - 1) as nat, x);
                       lemma_erase(tr, x, x); lemma_erase(r, x, x); }
        else if c >= 2 { lemma_erase_trunc(r, x, (c - 1) as nat);
            assert((seq![s[0]] + erase(tr, x)).drop_first() =~= erase(tr, x));
            assert((seq![s[0]] + erase(r, x)).drop_first() =~= erase(r, x)); } }
    lemma_step_inclusion: let big = seq![x] + erase(s, x); lemma_trunc(big, c + 1, c, x);
        lemma_erase(s, x, x); assert(big.drop_first() =~= erase(s, x));
        if c >= 1 { lemma_erase_trunc(s, x, c);
            let small = seq![x] + erase(trunc(s, c), x);
            assert(small.drop_first() =~= erase(trunc(s, c), x)); }
    lemma_run_inclusion: if t.len() > 0 { lemma_step_inclusion(big, t[0], c);
        lemma_trunc(big, c, c, t[0]);
        lemma_run_inclusion(t.drop_first(), c, lru_step(small, t[0], c),
                            lru_step(big, t[0], c + 1)); }
    lru_inclusion and lru_no_belady_anomaly: lemma_run_inclusion(t, c, seq![], seq![]);
*/
