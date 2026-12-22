/* Guide for H049 (Ticket lock model: exclusion and FIFO entry).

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
  - From a terminal: `tools/check-file verus/hard/08_concurrency/H049_ticket_lock_model_fifo/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H049` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit a copy of solution.rs and run `tools/check-file <copy>` on it
    (the learner's settings, without the frozen-spec check).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a pot of money and a baton; no
tickets, no queue).
Assumed: Verus basics (requires/ensures, structs with `..s`, int, nat and bool, spec fn, proof fn,
&&& lists), Seq (s[i], len, push, update, take) and reading a forall with #[trigger].
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Hands is a pair of numbers that starts at x == 0, y == 1. One move adds 2 to x or 2 to y.
struct Hands {
    x: int,
    y: int,
}

spec fn move_x(s: Hands, t: Hands) -> bool {
    t == Hands { x: s.x + 2, ..s }
}

spec fn move_y(s: Hands, t: Hands) -> bool {
    t == Hands { y: s.y + 2, ..s }
}

// tally(vs, by): vs lists the values of a counter over time. It starts at 0, and by[k] >= 0 is the
// amount added between vs[k] and vs[k + 1].
spec fn added(v: int, w: int, d: int) -> bool {
    d >= 0 && w == v + d
}

spec fn tally(vs: Seq<int>, by: Seq<int>) -> bool {
    &&& vs.len() == by.len() + 1
    &&& vs[0] == 0
    &&& forall|k: int| 0 <= k < by.len() ==> added(vs[k], vs[k + 1], #[trigger] by[k])
}

// played(done, songs): done, the songs played so far, is the start (a prefix) of the list songs.
spec fn played(done: Seq<int>, songs: Seq<int>) -> bool {
    done.len() <= songs.len() && done == songs.take(done.len() as int)
}

// the same sentence, with =~= in place of ==
spec fn played_ext(done: Seq<int>, songs: Seq<int>) -> bool {
    done.len() <= songs.len() && done =~= songs.take(done.len() as int)
}

// ==== Part R ==================================================================================

// R1 · an INVARIANT of a transition system changes the GOAL LIST: it holds at the start, and every
// step keeps it. In the step proof the verifier knows of the old state only what the invariant
// says. `x != y` is true in every state that a run reaches, but a move does not keep it: from
// x == 2, y == 4, which it allows, move_x goes to x == 4. No run reaches that old state. A second
// fact that rules it out repairs the proof (strengthening).
spec fn r1_apart(s: Hands) -> bool {
    &&& s.x != s.y
    &&& s.x % 2 == 0 && s.y % 2 == 1  // ◀ R1
}

proof fn r1_keeps(s: Hands, t: Hands)
    requires
        r1_apart(s),
        move_x(s, t) || move_y(s, t),
    ensures
        r1_apart(t),
{
    // ? assert(!(s.x == 2 && s.y == 4));
}

// R2 · `=~=` between sequences changes the CONTEXT: it makes the verifier compare them entry by
// entry. An `==` written inside a spec fn, as in played, is not compared that way (the probe). So
// either write the spec fn with =~= in the first place, as played_ext, or prove the =~= form first:
// once it is proved, == is known too. The new prefix is the old one with the next song pushed.
proof fn r2_next_song(done: Seq<int>, songs: Seq<int>)
    requires
        played(done, songs),
        done.len() < songs.len(),
    ensures
        played(done.push(songs[done.len() as int]), songs),
{
    // ? assert(played(done.push(songs[done.len() as int]), songs));
    assert(played_ext(done.push(songs[done.len() as int]), songs));  // ◀ R2
}

// R3 · one fact for every thread, and a step of one of them. The step changes the entries of i and a
// shared variable. Verus splits the new forall by itself: the new entry (known only if i is inside
// the sequence, so the lengths belong to the facts) and all others, whose old fact has to survive
// the change of the shared variable. Here climber k has climbed to high[k] if on[k], top is the
// largest height so far, and it only grows: that is why `high[k] <= top` survives.
proof fn r3_climb(on: Seq<bool>, high: Seq<int>, top: int, i: int, h: int)
    requires
        0 <= i < on.len(),
        high.len() == on.len(),  // ◀ R3
        forall|k: int| 0 <= k < on.len() && #[trigger] on[k] ==> high[k] <= top,  // ◀ R3
        h > top,
    ensures
        forall|k: int| 0 <= k < on.len() && #[trigger] on.update(i, true)[k] ==> high.update(i, h)[k] <= h,
{
    // ? assert(forall|k: int| 0 <= k < on.len() && #[trigger] on.update(i, true)[k] ==> high.update(i, h)[k] <= top);
}

// R4 · a table that leads back from the number to its owner changes the CONTEXT: two owners cannot
// have the same number, because book[room[g]] would have to be both g and h. This is one forall
// over single guests. A forall over pairs of guests is not needed.
proof fn r4_one_guest(room: Seq<int>, book: Seq<int>, g: int, h: int)
    requires
        0 <= g < room.len(),
        0 <= h < room.len(),
        forall|k: int| 0 <= k < room.len() ==> book[#[trigger] room[k]] == k,  // ◀ R4
        g != h,
    ensures
        room[g] != room[h],
{
    // ? assert(book[room[h]] == h);
}

// R5 · INDUCTION over a run: the call at k - 1 adds the fact at the previous state to the CONTEXT.
// The step from there to vs[k] is one instance of the forall in tally. Its trigger is by[k], so
// the verifier uses it only once by[k - 1] is written somewhere: the assert does that.
proof fn r5_total_ok(vs: Seq<int>, by: Seq<int>, k: int)
    requires
        tally(vs, by),
        0 <= k < vs.len(),
    ensures
        vs[k] >= 0,
    decreases k,
{
    if k > 0 {
        r5_total_ok(vs, by, k - 1);  // ◀ R5
        // ? assert(vs[k] >= vs[k - 1]);
        assert(added(vs[k - 1], vs[k], by[k - 1]));  // ◀ R5
    }
}

// R6 · a claim about TWO moments a <= b of a run: induction on the distance b - a, with a fixed.
// The call at b - 1 gives the ensures there, and nothing more. So the ensures has to be a sentence
// that each step keeps. "vs[b] is not vs[a] - 1" is true, but it is not kept: a value below that
// could come back up. State the reason as well, "vs[b] is at least vs[a]", and both are proved.
proof fn r6_grows(vs: Seq<int>, by: Seq<int>, a: int, b: int)
    requires
        tally(vs, by),
        0 <= a <= b < vs.len(),
    ensures
        vs[a] <= vs[b],  // ◀ R6
        vs[b] != vs[a] - 1,
    decreases b - a,
{
    if a < b {
        r6_grows(vs, by, a, b - 1);  // ◀ R6
        assert(added(vs[b - 1], vs[b], by[b - 1]));
    }
}

// ==== Part W ==================================================================================

// A pot of money that several people add to, one coin at a time. A person reads the total into a
// copy (grab), and later writes copy + 1 back (put). Only the person whom the baton names may
// grab, and a put hands the baton to anybody. adds counts the puts.
struct Pot {
    total: int,       // shared
    baton: int,       // shared: the person who may grab
    at: Seq<int>,     // at[i]: 0 = away, 1 = between grab and put
    copy: Seq<int>,   // copy[i]: the total that person i read
    adds: int,        // ghost: how many puts there have been
}

spec fn grab(s: Pot, t: Pot, i: int) -> bool {
    &&& s.at[i] == 0 && s.baton == i
    &&& t == Pot { copy: s.copy.update(i, s.total), at: s.at.update(i, 1), ..s }
}

spec fn put(s: Pot, t: Pot, i: int) -> bool {
    &&& s.at[i] == 1
    &&& t == Pot { total: s.copy[i] + 1, baton: t.baton, at: s.at.update(i, 0), adds: s.adds + 1, ..s }
}

spec fn act(s: Pot, t: Pot, i: int) -> bool {
    0 <= i < s.at.len() && (grab(s, t, i) || put(s, t, i))
}

spec fn pot_start(s: Pot) -> bool {
    &&& s.total == 0 && s.adds == 0
    &&& s.copy.len() == s.at.len()
    &&& forall|k: int| 0 <= k < s.at.len() ==> #[trigger] s.at[k] == 0
}

spec fn pot_run(ps: Seq<Pot>, by: Seq<int>) -> bool {
    &&& ps.len() == by.len() + 1
    &&& pot_start(ps[0])
    &&& forall|k: int| 0 <= k < by.len() ==> act(ps[k], ps[k + 1], #[trigger] by[k])
}

// W1 · R1 + R3: the whole invariant of the pot. No coin is lost: total == adds. That fact alone is
// not kept by put, which writes copy[i] + 1: the copy has to be right still. It is, because nobody
// else can put in between, and that is what the baton fact says. Each fact is there because a step
// needs it. The step proof itself is empty: Verus tries both actions.
spec fn w1_good(s: Pot) -> bool {
    &&& s.copy.len() == s.at.len()
    &&& s.total == s.adds
    &&& forall|k: int| 0 <= k < s.at.len() && #[trigger] s.at[k] == 1 ==> s.baton == k  // ◀ W1
    &&& forall|k: int| 0 <= k < s.at.len() && #[trigger] s.at[k] == 1 ==> s.copy[k] == s.total  // ◀ W1
}

proof fn w1_keeps(s: Pot, t: Pot, i: int)
    requires
        w1_good(s),
        act(s, t, i),
    ensures
        w1_good(t),
{
}

// W2 · R5 with W1: the invariant holds in every state of a run. At k == 0 Verus unfolds pot_start
// and w1_good. For k > 0: the call at k - 1, then the step lemma. The call of w1_keeps mentions
// by[k - 1], so the assert of R5 is not needed here.
proof fn w2_good_at(ps: Seq<Pot>, by: Seq<int>, k: int)
    requires
        pot_run(ps, by),
        0 <= k < ps.len(),
    ensures
        w1_good(ps[k]),
    decreases k,
{
    if k > 0 {
        w2_good_at(ps, by, k - 1);  // ◀ W2
        w1_keeps(ps[k - 1], ps[k], by[k - 1]);  // ◀ W2
    }
}

// W3 · R6 + R5 + W2: while person i stays between grab and put, the total does not change. The
// hypothesis is about every moment from a to b, and it gives the same hypothesis for a to b - 1.
// The number of people is in the ensures too: without it, i might not be a person at b - 1.
// One step needs three facts about b - 1: this lemma there, the invariant there (only i has the
// baton, so nobody else puts), and the step itself.
proof fn w3_undisturbed(ps: Seq<Pot>, by: Seq<int>, a: int, b: int, i: int)
    requires
        pot_run(ps, by),
        0 <= a <= b < ps.len(),
        0 <= i < ps[a].at.len(),
        forall|k: int| a <= k <= b ==> (#[trigger] ps[k]).at[i] == 1,
    ensures
        ps[b].at.len() == ps[a].at.len(),  // ◀ W3
        ps[b].total == ps[a].total,
    decreases b - a,
{
    if a < b {
        w3_undisturbed(ps, by, a, b - 1, i);  // ◀ W3
        w2_good_at(ps, by, b - 1);  // ◀ W3
        assert(act(ps[b - 1], ps[b], by[b - 1]));  // ◀ W3
    }
}

} // verus!
