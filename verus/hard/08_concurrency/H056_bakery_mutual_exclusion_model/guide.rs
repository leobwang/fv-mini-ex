/* Guide for H056 (Lamport's bakery for three threads).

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
  - From a terminal: `tools/check-file verus/hard/08_concurrency/H056_bakery_mutual_exclusion_model/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H056` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit a copy of your own problem.rs and run `tools/check-file <copy>`
    on it (the learner's settings, without the frozen-spec check). You do not need solution.rs for
    this; it shows the answer.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a notice board, and guards who
walk past doors; no tickets, nobody waits).
Assumed: Verus basics (requires/ensures, structs with `..s`, int, nat and bool, spec fn, proof fn,
&&& lists), Seq (s[i], len, update) and reading a forall with #[trigger].
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Duo is a pair of numbers that starts at x == 0, y == 1. One move turns (x, y) into (y, x + y).
struct Duo {
    x: int,
    y: int,
}

spec fn grow(s: Duo, t: Duo) -> bool {
    t == Duo { x: s.y, y: s.x + s.y }
}

// sooner(d1, s1, d2, s2): a train on day d1 with number s1 goes before one on day d2 with number
// s2. The day decides, and on the same day the number does.
spec fn sooner(d1: int, s1: int, d2: int, s2: int) -> bool {
    d1 < d2 || (d1 == d2 && s1 < s2)
}

// Guard i has walked past the doors 0 .. pos[i] - 1.
spec fn behind(pos: Seq<int>, i: int, d: int) -> bool {
    d < pos[i]
}

// "Every door behind a guard is locked", written twice. The two mean the same. In doors_named the
// trigger is the named condition behind(pos, i, d); in doors_raw it is the two entries pos[i] and
// locked[d].
spec fn doors_named(pos: Seq<int>, locked: Seq<bool>) -> bool {
    forall|i: int, d: int|
        0 <= i < pos.len() && 0 <= d < locked.len() && #[trigger] behind(pos, i, d) ==> locked[d]
}

spec fn doors_raw(pos: Seq<int>, locked: Seq<bool>) -> bool {
    forall|i: int, d: int|
        0 <= i < pos.len() && 0 <= d < locked.len() && d < #[trigger] pos[i] ==> #[trigger] locked[d]
}

// tank(vs, by): vs lists the water level of a tank over time. It starts at 0, and by[n] >= 0 is the
// amount poured in between vs[n] and vs[n + 1].
spec fn poured(v: int, w: int, d: int) -> bool {
    d >= 0 && w == v + d
}

spec fn tank(vs: Seq<int>, by: Seq<int>) -> bool {
    &&& vs.len() == by.len() + 1
    &&& vs[0] == 0
    &&& forall|n: int| 0 <= n < by.len() ==> poured(vs[n], vs[n + 1], #[trigger] by[n])
}

// ==== Part R ==================================================================================

// R1 · an INVARIANT of a transition system changes the GOAL LIST: it holds at the start, and every
// step keeps it. In the step proof the verifier knows of the old state only what the invariant
// says. `y >= 1` is true in every state that a run reaches, but a move does not keep it: from
// x == -5, y == 1, which it allows, the move goes to y == -4. No run reaches that old state. A
// second fact that rules it out repairs the proof (strengthening).
spec fn r1_positive(s: Duo) -> bool {
    &&& s.y >= 1
    &&& s.x >= 0  // ◀ R1
}

proof fn r1_keeps(s: Duo, t: Duo)
    requires
        r1_positive(s),
        grow(s, t),
    ensures
        r1_positive(t),
{
    // ? assert(!(s.x == -5 && s.y == 1));
}

// R2 · a fact about every ordered PAIR (i, j), and a step that changes the entry of one member w.
// The GOAL is the same forall about the new sequence, and Verus splits it by itself into three
// kinds of pairs: w is the first member, w is the second member, w is not in the pair. The old fact
// gives only the third kind. The other two are two different things to know, so when a step of w
// breaks a pair fact, ask in which place w stands. Here h[i] <= h[j] for i < j (people stand in
// order of height), and person w is replaced by one of height v.
proof fn r2_replace(h: Seq<int>, w: int, v: int)
    requires
        0 <= w < h.len(),
        forall|i: int, j: int| 0 <= i < j < h.len() ==> #[trigger] h[i] <= #[trigger] h[j],  // ◀ R2
        forall|j: int| w < j < h.len() ==> v <= #[trigger] h[j],  // ◀ R2
        forall|i: int| 0 <= i < w ==> #[trigger] h[i] <= v,  // ◀ R2
    ensures
        forall|i: int, j: int|
            0 <= i < j < h.len() ==> #[trigger] h.update(w, v)[i] <= #[trigger] h.update(w, v)[j],
{
}

// R3 · a half-finished SCAN: the counter k says which entries have been read, so the fact about the
// running maximum speaks only about indices below k. One pass moves k by one. If the table can
// change while the scan runs, the fact about an entry read earlier can be lost (second probe). It
// is kept for an entry whose new value is not larger than best (third probe).
proof fn r3_scan(a: Seq<int>, k: int, best: int, w: int, v: int)
    requires
        0 <= k < a.len(),
        0 <= w < k,
        forall|x: int| 0 <= x < k ==> #[trigger] a[x] <= best,  // ◀ R3
    ensures
        forall|x: int| 0 <= x < k + 1 ==> #[trigger] a[x] <= (if a[k] > best { a[k] } else { best }),
{
    // ? assert(a[k] <= best);
    // ? assert(forall|x: int| 0 <= x < k ==> #[trigger] a.update(w, v)[x] <= best);
    // ? assert(v <= best ==> forall|x: int| 0 <= x < k ==> #[trigger] a.update(w, v)[x] <= best);
}

// R4 · an order that compares (day, number): the number decides when the days are equal. Verus
// unfolds sooner by itself. For two different numbers exactly one of the two trains goes first. So
// "not after" becomes "before", which is this lemma, and never do both go first (the second probe).
proof fn r4_not_after(d1: int, s1: int, d2: int, s2: int)
    requires
        s1 != s2,  // ◀ R4
        !sooner(d2, s2, d1, s1),
    ensures
        sooner(d1, s1, d2, s2),
{
    // ? assert(d1 < d2);
    // ? assert(!(sooner(d1, s1, d2, s2) && sooner(d2, s2, d1, s1)));
}

// R5 · the TRIGGER of a forall changes the CONTEXT: the verifier uses the forall only at terms that
// match it. The goal is about the new pos and the old fact about the old one. Only the raw form
// connects them: an entry pos.update(w, ..)[i] leads the verifier to the old entry pos[i], which
// is the trigger of doors_raw. Nothing leads it to behind(pos, i, d), the trigger of doors_named.
// If you leave the trigger out, Verus picks the named condition as well. So put #[trigger] on the
// entries of the state, also when the condition itself has a name.
proof fn r5_next_door(pos: Seq<int>, locked: Seq<bool>, w: int)
    requires
        0 <= w < pos.len(),
        0 <= pos[w] < locked.len(),
        locked[pos[w]],
        doors_named(pos, locked),
        doors_raw(pos, locked),  // ◀ R5
    ensures
        doors_raw(pos.update(w, pos[w] + 1), locked),
{
    // ? assert(doors_named(pos.update(w, pos[w] + 1), locked));
}

// R6 · INDUCTION over a run: the call at n - 1 adds the fact at the previous state to the CONTEXT.
// The step from there to vs[n] is one instance of the forall in tank. Its trigger is by[n], so the
// verifier uses it only once by[n - 1] is written somewhere: the assert does that.
proof fn r6_never_empty(vs: Seq<int>, by: Seq<int>, n: int)
    requires
        tank(vs, by),
        0 <= n < vs.len(),
    ensures
        vs[n] >= 0,
    decreases n,
{
    if n > 0 {
        r6_never_empty(vs, by, n - 1);  // ◀ R6
        // ? assert(vs[n] >= vs[n - 1]);
        assert(poured(vs[n - 1], vs[n], by[n - 1]));  // ◀ R6
    }
}

// ==== Part W ==================================================================================

// A notice board shows a price. The editor changes it in two actions: draft (compute the new price
// in a private copy, with busy up) and post (write the copy to the board, busy down). The manager
// sets a new lowest allowed price, up or down, but only after a look at the flag and at the board.
struct Board {
    price: int,   // shared
    lowest: int,  // shared: the lowest allowed price
    busy: bool,   // shared: the editor is between draft and post
    copy: int,    // the editor's own
}

spec fn draft(s: Board, t: Board) -> bool {
    &&& !s.busy
    &&& t.copy >= s.lowest
    &&& t == Board { copy: t.copy, busy: true, ..s }
}

spec fn post(s: Board, t: Board) -> bool {
    &&& s.busy
    &&& t == Board { price: s.copy, busy: false, ..s }
}

spec fn set_lowest(s: Board, t: Board) -> bool {
    &&& !s.busy  // ◀ W1
    &&& t.lowest <= s.price
    &&& t == Board { lowest: t.lowest, ..s }
}

// W1 · R1, with a value that has been computed and not written yet. `lowest <= price` alone is not
// kept by post, which writes the copy: the invariant also has to speak about the copy while the
// editor is in between. And set_lowest keeps that second fact only because it looks at the flag first:
// the copy of an editor who is in between was made for the old lowest.
spec fn w1_good(s: Board) -> bool {
    &&& s.lowest <= s.price
    &&& s.busy ==> s.lowest <= s.copy  // ◀ W1
}

proof fn w1_keeps(s: Board, t: Board)
    requires
        w1_good(s),
        draft(s, t) || post(s, t) || set_lowest(s, t),
    ensures
        w1_good(t),
{
}

// Guards walk past a row of doors. Guard i looks at door pos[i] and finds it locked (look), and then
// walks on (walk). These are two actions. Anybody may lock a door at any time (lock).
struct Hall {
    locked: Seq<bool>,  // shared
    at: Seq<int>,       // at[i]: 0 = in front of door pos[i], 1 = has seen that it is locked
    pos: Seq<int>,      // pos[i]: guard i's own counter
}

spec fn look(s: Hall, t: Hall, i: int) -> bool {
    &&& s.at[i] == 0 && s.pos[i] < s.locked.len()
    &&& s.locked[s.pos[i]]
    &&& t == Hall { at: s.at.update(i, 1), ..s }
}

spec fn walk(s: Hall, t: Hall, i: int) -> bool {
    &&& s.at[i] == 1
    &&& t == Hall { pos: s.pos.update(i, s.pos[i] + 1), at: s.at.update(i, 0), ..s }
}

spec fn lock(s: Hall, t: Hall) -> bool {
    exists|d: int| t == Hall { locked: #[trigger] s.locked.update(d, true), ..s }
}

spec fn act(s: Hall, t: Hall, i: int) -> bool {
    0 <= i < s.at.len() && (look(s, t, i) || walk(s, t, i) || lock(s, t))
}

spec fn hall_start(s: Hall) -> bool {
    &&& s.pos.len() == s.at.len()
    &&& forall|i: int| 0 <= i < s.at.len() ==> s.at[i] == 0 && #[trigger] s.pos[i] == 0
}

spec fn hall_run(hs: Seq<Hall>, by: Seq<int>) -> bool {
    &&& hs.len() == by.len() + 1
    &&& hall_start(hs[0])
    &&& forall|n: int| 0 <= n < by.len() ==> act(hs[n], hs[n + 1], #[trigger] by[n])
}

// W2 · R2 + R3 + R5 with a check that takes two actions: walk itself does not look at the door. That
// the door is locked was seen one action earlier, and at[i] == 1 is all that is left of it. So the
// invariant says what at[i] == 1 means. The facts before it are the sizes and ranges that make
// pos[i] a door. The step proof is empty: Verus tries all three actions.
spec fn w2_good(s: Hall) -> bool {
    &&& s.pos.len() == s.at.len()  // ◀ W2
    &&& forall|i: int| 0 <= i < s.at.len() ==> 0 <= #[trigger] s.pos[i] <= s.locked.len()  // ◀ W2
    &&& forall|i: int| 0 <= i < s.at.len() && #[trigger] s.at[i] == 1 ==> s.pos[i] < s.locked.len() && s.locked[s.pos[i]]  // ◀ W2
    &&& doors_raw(s.pos, s.locked)
}

proof fn w2_keeps(s: Hall, t: Hall, i: int)
    requires
        w2_good(s),
        act(s, t, i),
    ensures
        w2_good(t),
{
}

// W3 · R6 with W2: the invariant holds in every state of a run. At n == 0 Verus unfolds hall_start
// and w2_good. For n > 0: the call at n - 1, then the step lemma. The call of w2_keeps mentions
// by[n - 1], so the assert of R6 is not needed here.
proof fn w3_good_at(hs: Seq<Hall>, by: Seq<int>, n: int)
    requires
        hall_run(hs, by),
        0 <= n < hs.len(),
    ensures
        w2_good(hs[n]),
    decreases n,
{
    if n > 0 {
        w3_good_at(hs, by, n - 1);  // ◀ W3
        w2_keeps(hs[n - 1], hs[n], by[n - 1]);  // ◀ W3
    }
}

} // verus!
