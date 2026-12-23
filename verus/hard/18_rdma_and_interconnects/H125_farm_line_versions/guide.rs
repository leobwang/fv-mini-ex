/* Guide for H125 (FaRM per-line versions make one READ consistent).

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
  - From a terminal: `tools/check-file verus/hard/18_rdma_and_interconnects/H125_farm_line_versions/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H125` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit a copy of problem.rs or solution.rs and run
    `tools/check-file <copy>` on it (the learner's settings, without the frozen-spec check).
  - `./check verus H125` prints the last 25 lines of Verus's output, which can cut off the top
    of a long ✔/✘ tree, and only the message and location of each earlier error.
    `./check -v verus H125` prints all of it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a teapot that pours cups; a
depot whose crates are stamped with the last digit of the week they were packed, and an auditor
who photographs one).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, if/else, match, Seq, structs and
enums, `o is Some` and `o->0`), struct update syntax `S { f: e, ..s }` (M227), and M192's
`assert forall … implies … by { … }`.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A teapot holds water for `water` more cups and has poured `cups` so far. Pour pours one cup
// while there is water; Wait changes nothing. A run is a sequence of teapots from the start
// (full: 10 cups of water, none poured), moving by one act at a time; acts[k] is the act from
// ps[k] to ps[k + 1].
pub struct Teapot {
    pub water: int,
    pub cups: int,
}

pub enum Act {
    Pour,
    Wait,
}

pub open spec fn pot_start(p: Teapot) -> bool {
    p.water == 10 && p.cups == 0
}

pub open spec fn pot_next(p: Teapot, p2: Teapot, a: Act) -> bool {
    match a {
        Act::Pour => p.water > 0 && p2 == Teapot { water: p.water - 1, cups: p.cups + 1 },
        Act::Wait => p2 == p,
    }
}

pub open spec fn pot_run(ps: Seq<Teapot>, acts: Seq<Act>) -> bool {
    &&& ps.len() >= 1
    &&& acts.len() == ps.len() - 1
    &&& pot_start(ps[0])
    &&& forall|k: int| 0 <= k < acts.len() ==> pot_next(ps[k], ps[k + 1], #[trigger] acts[k])
}

// the property we care about: never more than 10 cups
pub open spec fn pot_ok(p: Teapot) -> bool {
    p.cups <= 10
}

// A crate packed in week t carries the tag stamp(t): the last digit of t, and its weight 3 * t.
// The digit alone repeats every 10 weeks.
pub struct Tag {
    pub digit: nat,
    pub weight: int,
}

pub open spec fn stamp(t: nat) -> Tag {
    Tag { digit: t % 10, weight: 3 * t as int }
}

// ==== Part R ==================================================================================

// R1 · an INVARIANT for a state machine changes the GOAL LIST: instead of "every state of every
// run is ok" (a statement about whole runs), prove inv at the start, inv kept by every step, and
// inv ==> ok. pot_ok alone is not kept: the state water == 5, cups == 10 is ok, and one Pour
// makes it not ok. No run reaches that state, but the step lemma does not know that: such a state
// is a COUNTEREXAMPLE TO INDUCTION. The fix is a conjunct that rules it out, here
// water + cups == 10. The ✘ line of the failing `ensures r1_inv(p2)` names the part that broke.
pub open spec fn r1_inv(p: Teapot) -> bool {
    &&& pot_ok(p)
    &&& p.water + p.cups == 10  // ◀ R1
}

proof fn r1_pour_keeps(p: Teapot, p2: Teapot)
    requires
        r1_inv(p),
        pot_next(p, p2, Act::Pour),
    ensures
        r1_inv(p2),
{
}

// R2 · a GOAL `exists|t| P(t)` is proved only from a term that matches the exists' trigger,
// here stamp(t): the verifier does not search for a value. `assert(c == stamp(w));` puts the
// term stamp(w) in the context, and the goal follows at t = w. An exists FACT in the context is
// the other way round: the verifier names its value by itself, and the facts about it are known
// (r2_use needs no step).
proof fn r2_some_week(c: Tag, w: nat)
    requires
        c.digit == w % 10,
        c.weight == 3 * w,
    ensures
        exists|t: nat| t <= w && c == #[trigger] stamp(t),
{
    assert(c == stamp(w));  // ◀ R2
}

proof fn r2_use(c: Tag, w: nat)
    requires
        exists|t: nat| t <= w && c == #[trigger] stamp(t),
    ensures
        c.digit < 10,
{
    // ? assert(c.weight <= 3 * w);
    // ? assert(c.weight == 3 * w);
}

// R3 · a BOUND makes a wrapped number name one value. a % 10 == b % 10 says only that a and b
// differ by a multiple of 10; once both lie in a window of 10 consecutive values
// (lo <= a, b <= lo + 9) they differ by less than 10, so they are equal. With a literal modulus
// the verifier does this arithmetic by itself: the bounds are the whole proof.
proof fn r3_same_week(a: nat, b: nat, lo: nat)
    requires
        a % 10 == b % 10,
        lo <= a <= lo + 9,
        lo <= b,
        b <= lo + 9,  // ◀ R3
    ensures
        a == b,
{
}

// R4 · `s.update(i, x)` changes the CONTEXT only when 0 <= i < s.len() is known: then the result
// has s's length, x at index i, and s[j] at every other index. Without the length, `0 <= i < 3`
// says nothing about s.len(), and nothing about the updated sequence is known. A rack of 3 pegs:
// a fact over the indices 0..3 needs `pegs.len() == 3` beside it.
proof fn r4_update(pegs: Seq<int>, i: int, x: int)
    requires
        pegs.len() == 3,  // ◀ R4
        0 <= i < 3,
    ensures
        pegs.update(i, x).len() == 3,
        pegs.update(i, x)[i] == x,
{
}

// R5 · a recursive proof fn with `decreases k` is an INDUCTION on k: the call at k - 1 is the
// induction hypothesis, and it changes the CONTEXT: afterwards the invariant at ps[k - 1] is
// known. Together with the act from ps[k - 1] to ps[k] (pot_run, at acts[k - 1]) and the step
// lemma it gives the invariant at ps[k]. k == 0 is the start, which the verifier checks alone.
proof fn r5_inv_at(ps: Seq<Teapot>, acts: Seq<Act>, k: int)
    requires
        pot_run(ps, acts),
        0 <= k < ps.len(),
    ensures
        r1_inv(ps[k]),
    decreases k,
{
    if k > 0 {
        r5_inv_at(ps, acts, k - 1);  // ◀ R5
        match acts[k - 1] {
            Act::Pour => r1_pour_keeps(ps[k - 1], ps[k]),
            Act::Wait => {},
        }
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: a depot. week counts the weeks in full, and the crate on the loading bay is
// always the one packed this week (Tick moves to the next week and repacks). An auditor opens an
// audit in week since and later takes ONE photo snap of the bay. Tick may not go more than 9
// weeks past the opening while the audit is open. The auditor accepts the photo when its digit
// is since's last digit, and then claims the crate was packed in week since (audit_ok).
// audit_ok is not inductive. w1_inv adds, one conjunct per line:
//   what the bay holds now (Photo copies it);
//   the window: the week stays within since .. since + 9 while the audit is open;
//   what the photo shows: a crate packed in SOME week between since and the current week.
// The photo is a copy taken in the past: it is not today's crate (the probe), but the week it
// shows stays inside the window, because the week only grows.
pub struct Depot {
    pub week: nat,
    pub bay: Tag,
    pub audit: bool,
    pub since: nat,
    pub snap: Option<Tag>,
}

pub enum Op {
    Tick,
    Open,
    Photo,
}

pub open spec fn depot_next(d: Depot, d2: Depot, op: Op) -> bool {
    match op {
        Op::Tick => {
            &&& d.audit ==> d.week < d.since + 9
            &&& d2 == Depot { week: d.week + 1, bay: stamp(d.week + 1), ..d }
        },
        Op::Open => !d.audit && d2 == Depot { audit: true, since: d.week, snap: None, ..d },
        Op::Photo => d.audit && d.snap is None && d2 == Depot { snap: Some(d.bay), ..d },
    }
}

pub open spec fn audit_ok(d: Depot) -> bool {
    d.audit && d.snap is Some && d.snap->0.digit == d.since % 10 ==> d.snap->0.weight == 3 * d.since
}

pub open spec fn w1_inv(d: Depot) -> bool {
    &&& d.bay == stamp(d.week)  // ◀ W1
    &&& d.audit ==> d.since <= d.week <= d.since + 9  // ◀ W1
    &&& d.audit && d.snap is Some ==> exists|t: nat| d.since <= t <= d.week && d.snap->0 == #[trigger] stamp(t)  // ◀ W1
    // ? &&& d.audit && d.snap is Some ==> d.snap->0 == stamp(d.week)
}

proof fn w1_keeps(d: Depot, d2: Depot, op: Op)
    requires
        w1_inv(d),
        depot_next(d, d2, op),
    ensures
        w1_inv(d2),
{
}

proof fn w1_ok(d: Depot)
    requires
        w1_inv(d),
    ensures
        audit_ok(d),
{
}

// W2 · R5 + M192's assert forall: every teapot of a run is ok. The by block calls the induction
// lemma at k, and inv ==> ok needs nothing more, since pot_ok is a conjunct of r1_inv.
proof fn w2_run_ok(ps: Seq<Teapot>, acts: Seq<Act>)
    requires
        pot_run(ps, acts),
    ensures
        forall|k: int| 0 <= k < ps.len() ==> pot_ok(#[trigger] ps[k]),
{
    assert forall|k: int| 0 <= k < ps.len() implies pot_ok(#[trigger] ps[k]) by { r5_inv_at(ps, acts, k); }  // ◀ W2
}

} // verus!
