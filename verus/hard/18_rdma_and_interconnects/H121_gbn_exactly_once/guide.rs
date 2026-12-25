/* Guide for H121 (Go-Back-N delivers an ordered prefix and never acknowledges a missing WRITE).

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
  - From a terminal: `tools/check-file verus/hard/18_rdma_and_interconnects/H121_gbn_exactly_once/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H121` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit a copy of problem.rs or solution.rs and run
    `tools/check-file <copy>` on it (the learner's settings, without the frozen-spec check).
  - `./check verus H121` prints the last 25 lines of Verus's output, which can cut off the top
    of a long ✔/✘ tree, and only the message and location of each earlier error.
    `./check -v verus H121` prints all of it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a jukebox's song list and the
songs it has played; jars on a conveyor belt, stamped with a two-digit lot number).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, if/else, match, Seq, structs and
enums), and M192's `assert forall … implies … by { … }`.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A tank: level is the water in it, inflow the water the next Fill adds. Each Fill adds inflow
// and opens the valve one notch more. A run is a sequence of tanks from the start, one Fill at a
// time; ts[k + 1] is ts[k] after one Fill.
pub struct Tank {
    pub level: int,
    pub inflow: int,
}

pub open spec fn tank_start(t: Tank) -> bool {
    t.level == 0 && t.inflow == 0
}

pub open spec fn tank_fill(t: Tank, t2: Tank) -> bool {
    t2 == Tank { level: t.level + t.inflow, inflow: t.inflow + 1 }
}

pub open spec fn tank_run(ts: Seq<Tank>) -> bool {
    &&& ts.len() >= 1
    &&& tank_start(ts[0])
    &&& forall|k: int| 0 <= k < ts.len() - 1 ==> tank_fill(#[trigger] ts[k], ts[k + 1])
}

// the property we care about: the tank never shows a negative level
pub open spec fn tank_ok(t: Tank) -> bool {
    t.level >= 0
}

// stamp(base, n): the two-digit lot stamp on the jars of lot n, counting from the first lot's
// stamp base. It wraps after 99.
pub open spec fn stamp(base: int, n: int) -> int {
    (base + n) % 100
}

// A jar on the belt: its printed stamp, its true lot number, and what it was filled with.
// made[n] is what lot n is filled with.
pub struct Jar {
    pub stamp: int,
    pub lot: nat,
    pub fill: int,
}

// prefix_of(a, s): a is the first a.len() entries of s
pub open spec fn prefix_of(a: Seq<int>, s: Seq<int>) -> bool {
    a.len() <= s.len() && a == s.take(a.len() as int)
}

pub open spec fn jar_ok(j: Jar, made: Seq<int>, base: int) -> bool {
    &&& j.lot < made.len()
    &&& j.fill == made[j.lot as int]
    &&& j.stamp == stamp(base, j.lot as int)
}

// ==== Part R ==================================================================================

// R1 · an INVARIANT for a state machine changes the GOAL LIST: instead of "every state of every
// run is ok" (a statement about whole runs), prove inv at the start, inv kept by every step, and
// inv ==> ok. tank_ok alone is not kept: a tank with level 0 and inflow -5 is ok, and one Fill
// makes it not ok. No run reaches that tank, but the step lemma does not know that: such a state
// is a COUNTEREXAMPLE TO INDUCTION. The fix is a conjunct that rules it out, here inflow >= 0.
// The ✘ line of the failing `ensures r1_inv(t2)` names the part that broke.
pub open spec fn r1_inv(t: Tank) -> bool {
    &&& tank_ok(t)
    &&& t.inflow >= 0  // ◀ R1
}

proof fn r1_fill_keeps(t: Tank, t2: Tank)
    requires
        r1_inv(t),
        tank_fill(t, t2),
    ensures
        r1_inv(t2),
{
}

// R2 · `assert(s.take(n + 1) =~= s.take(n).push(s[n]));` changes the CONTEXT. A prefix that grows
// by one entry is the shorter prefix with s[n] pushed, but the verifier does not see that when
// the equation sits inside a spec fn (prefix_of here, inv in the exercise): `=~=` makes it
// compare the two sequences entry by entry (extensionality), and afterwards it knows they are
// equal. The same holds for the empty prefix, s.take(0). (A bare `==` between two sequences at
// the top of an assert or ensures is compared entry by entry automatically: the probe.)
proof fn r2_take_grows(songs: Seq<int>, played: Seq<int>)
    requires
        prefix_of(played, songs),
        played.len() < songs.len(),
    ensures
        prefix_of(Seq::<int>::empty(), songs),
        prefix_of(played.push(songs[played.len() as int]), songs),
{
    // ? assert(songs.take(played.len() as int + 1) == played.push(songs[played.len() as int]));
    assert(songs.take(0) =~= Seq::<int>::empty());  // ◀ R2
    assert(songs.take(played.len() as int + 1) =~= played.push(songs[played.len() as int]));  // ◀ R2
}

// R3 · `assert(s.push(x).take(n) =~= s.take(n));` changes the CONTEXT: a push at the end leaves
// every prefix of length n <= s.len() as it was. Again the verifier needs `=~=` to compare entry
// by entry. The entry at n of the longer sequence is x only for n == s.len() (the probe).
proof fn r3_push_keeps_prefix(songs: Seq<int>, played: Seq<int>, x: int)
    requires
        prefix_of(played, songs),
    ensures
        prefix_of(played, songs.push(x)),
{
    // ? assert(songs.push(x)[played.len() as int] == x);
    assert(songs.push(x).take(played.len() as int) =~= songs.take(played.len() as int));  // ◀ R3
}

// R4 · a forall over the indices of a sequence, `forall|k: int| 0 <= k < q.len() ==> P(q[k])`,
// as a fact in the CONTEXT survives what a lossy first-in-first-out line does to q, with no help:
// push(x) when P(x) holds, remove(i) (an entry lost anywhere) and drop_first() (the head taken
// off). The verifier knows each new entry's old index (remove(i)[k] is q[k] below i and q[k + 1]
// from i on), so the fact fires at that index. What it cannot do is invent the fact: it has to
// be in the requires (in the exercise: in inv).
proof fn r4_belt(belt: Seq<Jar>, made: Seq<int>, base: int, i: int, j: Jar)
    requires
        forall|k: int| 0 <= k < belt.len() ==> jar_ok(#[trigger] belt[k], made, base),  // ◀ R4
        0 <= i < belt.len(),
        jar_ok(j, made, base),
    ensures
        forall|k: int| 0 <= k < belt.len() + 1 ==> jar_ok(#[trigger] belt.push(j)[k], made, base),
        forall|k: int| 0 <= k < belt.len() - 1 ==> jar_ok(#[trigger] belt.remove(i)[k], made, base),
        forall|k: int| 0 <= k < belt.len() - 1 ==> jar_ok(#[trigger] belt.drop_first()[k], made, base),
{
    // ? assert(jar_ok(belt.drop_first()[0], made, base));
}

// R5 · a BOUND in the requires makes a wrapped number name one position. stamp wraps after 99,
// so stamp(base, 3) == stamp(base, 103): equal stamps alone say nothing. With both lot numbers in
// 0..99, they differ by less than 100, and equal stamps then mean equal numbers. The verifier
// proves this from the bounds alone (% by the literal 100 is linear); drop a bound and it fails.
proof fn r5_stamp_names_lot(base: int, m: int, n: int)
    requires
        0 <= m < 100,  // ◀ R5
        0 <= n < 100,
        stamp(base, m) == stamp(base, n),
    ensures
        m == n,
{
    // ? assert(stamp(base, 3) == stamp(base, 103));
}

// R6 · a recursive proof fn with `decreases k` is an INDUCTION on k: the call at k - 1 is the
// induction hypothesis, and it changes the CONTEXT: afterwards the invariant at ts[k - 1] is
// known. With the step from ts[k - 1] to ts[k] (tank_run) the verifier gets the invariant at
// ts[k]. k == 0 is the start, where r1_inv holds by itself here. The assert names that step
// (tank_run's forall at k - 1); without it, the experiment below runs out of resources instead
// of failing cleanly.
proof fn r6_inv_at(ts: Seq<Tank>, k: int)
    requires
        tank_run(ts),
        0 <= k < ts.len(),
    ensures
        r1_inv(ts[k]),
    decreases k,
{
    if k > 0 {
        r6_inv_at(ts, k - 1);  // ◀ R6
        assert(tank_fill(ts[k - 1], ts[k]));
    }
}

// ==== Part W ==================================================================================

// A jukebox: songs is the list queued so far, played the songs it has played, in order. A Tune
// step queues a song at the end, or plays the next unplayed one. A run starts empty; moves[k] is
// the step from ps[k] to ps[k + 1]. Its invariant: played is the start of songs.
pub struct Jukebox {
    pub songs: Seq<int>,
    pub played: Seq<int>,
}

pub enum Tune {
    Queue(int),
    Play,
}

pub open spec fn box_start(p: Jukebox) -> bool {
    p.songs == Seq::<int>::empty() && p.played == Seq::<int>::empty()
}

pub open spec fn box_next(p: Jukebox, p2: Jukebox, mv: Tune) -> bool {
    match mv {
        Tune::Queue(x) => p2 == Jukebox { songs: p.songs.push(x), ..p },
        Tune::Play => {
            &&& p.played.len() < p.songs.len()
            &&& p2 == Jukebox { played: p.played.push(p.songs[p.played.len() as int]), ..p }
        },
    }
}

pub open spec fn box_run(ps: Seq<Jukebox>, moves: Seq<Tune>) -> bool {
    &&& ps.len() >= 1
    &&& moves.len() == ps.len() - 1
    &&& box_start(ps[0])
    &&& forall|k: int| 0 <= k < moves.len() ==> box_next(ps[k], ps[k + 1], #[trigger] moves[k])
}

pub open spec fn box_inv(p: Jukebox) -> bool {
    prefix_of(p.played, p.songs)
}

// W1 · R2 + R3 inside a `match` on the step: each arm proves the invariant for its own kind of
// step, and an arm binds the step's parameter (x in Queue(x)) for the lemma it calls. Queue
// pushes at the end of songs (R3 keeps the played prefix); Play pushes the next song onto played
// (R2 grows the prefix by one).
proof fn w1_step_keeps(p: Jukebox, p2: Jukebox, mv: Tune)
    requires
        box_inv(p),
        box_next(p, p2, mv),
    ensures
        box_inv(p2),
{
    match mv {
        Tune::Queue(x) => {
            r3_push_keeps_prefix(p.songs, p.played, x);  // ◀ W1
        },
        Tune::Play => {
            r2_take_grows(p.songs, p.played);  // ◀ W1
        },
    }
}

// W2 · R4 + R5: the packer at the end of the belt takes the head jar only if its stamp is the
// stamp of the lot it wants next. Then the head IS that lot, and holds what that lot was filled
// with, because every jar on the belt is stamped with its own lot (R4's fact) and fewer than 100
// lots were made (R5's bound).
proof fn w2_head_is_wanted(belt: Seq<Jar>, made: Seq<int>, base: int, want: int)
    requires
        made.len() < 100,  // ◀ W2
        0 <= want <= made.len(),
        forall|k: int| 0 <= k < belt.len() ==> jar_ok(#[trigger] belt[k], made, base),  // ◀ W2
        belt.len() > 0,
        belt[0].stamp == stamp(base, want),
    ensures
        belt[0].lot == want,
        belt[0].fill == made[want],
{
}

// W3 · R6 + R2 + W1 + M192's assert forall: every state of a jukebox run satisfies box_inv. Here
// the start needs a step too: at k == 0 both lists are empty, and that played is songs.take(0)
// takes R2's `=~=`. For k > 0: the call at k - 1 (R6), then the step lemma W1 for moves[k - 1].
// w3_run_in_order then calls the induction at every k, inside an assert forall.
proof fn w3_inv_at(ps: Seq<Jukebox>, moves: Seq<Tune>, k: int)
    requires
        box_run(ps, moves),
        0 <= k < ps.len(),
    ensures
        box_inv(ps[k]),
    decreases k,
{
    if k == 0 {
        assert(ps[0].songs.take(0) =~= ps[0].played);  // ◀ W3
    } else {
        w3_inv_at(ps, moves, k - 1);  // ◀ W3
        w1_step_keeps(ps[k - 1], ps[k], moves[k - 1]);  // ◀ W3
    }
}

proof fn w3_run_in_order(ps: Seq<Jukebox>, moves: Seq<Tune>)
    requires
        box_run(ps, moves),
    ensures
        forall|k: int| 0 <= k < ps.len() ==> box_inv(#[trigger] ps[k]),
{
    assert forall|k: int| 0 <= k < ps.len() implies box_inv(#[trigger] ps[k]) by { w3_inv_at(ps, moves, k); }  // ◀ W3
}

} // verus!
