/* Guide for M105 (Peterson's algorithm: find the invariant).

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
  - From a terminal: `tools/check-file verus/medium/08_concurrency/M105_peterson_mutual_exclusion_model/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M105` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no flag, no turn, no waiting).
Assumed: Verus basics (requires/ensures, structs, int and bool, spec fn, proof fn, &&& lists),
Seq (s[i], len, seq![..]) and reading a forall.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Slot is a state with two fields, and bump(s, t) says that t is s with x one larger. walk is a
// transition system on one int: it starts at 0, and each step adds 2.
struct Slot {
    x: int,
    y: int,
}

spec fn bump(s: Slot, t: Slot) -> bool {
    t == Slot { x: s.x + 1, ..s }
}

spec fn walk(a: int, b: int) -> bool {
    b == a + 2
}

// ==== Part R ==================================================================================

// R1 · a step relation says what the new state is, and that changes the CONTEXT. A field that the
// relation does not mention is unknown afterwards, not unchanged. t is described field by field.
// u is described by bump, whose `Slot { x: .., ..s }` says both at once: x is new, and every other
// field is s's.
proof fn r1_frame(s: Slot, t: Slot, u: Slot)
    requires
        t.x == s.x + 1,
        t.y == s.y,  // ◀ R1
        bump(s, u),
    ensures
        u.y == s.y,
        t == u,
{
    // ? assert(u.x == s.x);
}

// R2 · `p.update(i, v)` is p with entry i replaced by v; the other entries and the length stay.
// This changes the CONTEXT. That the new entry is v is known only for an index i inside p, so the
// length of p must be known. (The other entries and the length need no such fact.)
proof fn r2_update(p: Seq<int>, q: Seq<int>, i: int)
    requires
        p.len() == 2,  // ◀ R2
        i == 0 || i == 1,
        q == p.update(i, 7),
    ensures
        q[i] == 7,
        q[1 - i] == p[1 - i],
{
    // ? assert(q.len() == 2);
}

// R3 · an INVARIANT of a transition system changes the GOAL LIST: it holds at the start, and
// every step keeps it. In the step proof the verifier knows of the old state only what the
// invariant says. `a != 7` is true in every state the walk reaches (0, 2, 4, ..), but a step does
// not keep it: from a == 5, which it allows, the walk goes to 7. A second fact that rules 5 out
// repairs the proof. This is called strengthening.
spec fn r3_good(a: int) -> bool {
    &&& a != 7
    &&& a % 2 == 0  // ◀ R3
}

proof fn r3_start()
    ensures
        r3_good(0),
{
}

proof fn r3_step(a: int, b: int)
    requires
        r3_good(a),
        walk(a, b),
    ensures
        r3_good(b),
{
    // ? assert(a != 5);
}

// R4 · one fact for both indices: `forall|i: int| 0 <= i < 2 && .. ==> ..`, with 1 - i for the
// other index. It changes the CONTEXT at the terms that match its TRIGGER, the term marked
// #[trigger]: here every p[k] that appears gives the fact for i = k.
proof fn r4_other(p: Seq<int>)
    requires
        forall|i: int| 0 <= i < 2 && #[trigger] p[i] == 5 ==> p[1 - i] == 0,  // ◀ R4
        p[1] == 5,
    ensures
        p[0] == 0,
{
    // ? assert(forall|i: int| 0 <= i < 2 && p[i] == 5 ==> p[1 - i] == 0);
}

// R5 · an extra `requires` in your own copy of a failing step proof changes the CONTEXT to fewer
// old states. If the copy then verifies, the excluded states were the only trouble. Ask why no run
// reaches them: the answer is the missing fact (R3).
spec fn r5_weak(a: int) -> bool {
    a != 7
}

proof fn r5_look(a: int, b: int)
    requires
        r5_weak(a),
        walk(a, b),
        a != 5,  // ◀ R5
    ensures
        r5_weak(b),
{
    // ? assert(a % 2 == 0);
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4: two runners and one baton. at[i] is 0 (resting) or 1 (running). Runner i
// starts only when baton == i, and passes the baton when it stops. Never both running: a runner
// that runs has the baton, and the baton is in one place.
struct Relay {
    baton: int,
    at: Seq<int>,
}

spec fn w1_next(s: Relay, t: Relay, i: int) -> bool {
    &&& 0 <= i < 2
    &&& {
        ||| s.at[i] == 0 && s.baton == i && t == Relay { at: s.at.update(i, 1), ..s }
        ||| s.at[i] == 1 && t == Relay { baton: 1 - i, at: s.at.update(i, 0) }
    }
}

spec fn w1_good(s: Relay) -> bool {
    &&& s.at.len() == 2  // ◀ W1
    &&& forall|i: int| 0 <= i < 2 && #[trigger] s.at[i] == 1 ==> s.baton == i  // ◀ W1
}

proof fn w1_keeps(s: Relay, t: Relay, i: int)
    requires
        w1_good(s),
        w1_next(s, t, i),
    ensures
        w1_good(t),
{
}

proof fn w1_apart(s: Relay)
    requires
        w1_good(s),
    ensures
        s.at[0] != 1 || s.at[1] != 1,
{
}

// W2 · R2 + R3 + R4: a room with one bit, busy. Person i goes in only when busy is false. Here the
// property "not both inside" is itself one of the facts, and a step keeps it only with a second
// fact that ties the shared bit to where each person is.
struct Room {
    busy: bool,
    at: Seq<int>,
}

spec fn w2_next(s: Room, t: Room, i: int) -> bool {
    &&& 0 <= i < 2
    &&& {
        ||| s.at[i] == 0 && !s.busy && t == Room { busy: true, at: s.at.update(i, 1) }
        ||| s.at[i] == 1 && t == Room { busy: false, at: s.at.update(i, 0) }
    }
}

spec fn w2_good(s: Room) -> bool {
    &&& s.at.len() == 2
    &&& s.at[0] != 1 || s.at[1] != 1  // ◀ W2
    &&& forall|i: int| 0 <= i < 2 && #[trigger] s.at[i] == 1 ==> s.busy  // ◀ W2
}

proof fn w2_keeps(s: Room, t: Room, i: int)
    requires
        w2_good(s),
        w2_next(s, t, i),
    ensures
        w2_good(t),
{
    // ? assert(s.at[1 - i] != 1);
}

} // verus!
