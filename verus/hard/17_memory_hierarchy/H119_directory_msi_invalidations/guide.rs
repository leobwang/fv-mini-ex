/* Guide for H119 (Directory MSI with in-flight invalidations).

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
  - From a terminal: `tools/check-file verus/hard/17_memory_hierarchy/H119_directory_msi_invalidations/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H119` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit a copy of problem.rs or solution.rs and run
    `tools/check-file <copy>` on it (the learner's settings, without the frozen-spec check).
  - `./check verus H119` prints the last 25 lines of Verus's output, which can cut off the top
    of a long ✔/✘ tree, and only the message and location of each earlier error.
    `./check -v verus H119` prints all of it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a relay race with one baton,
passed by notes that can be lost or arrive in any order).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, if/else, match, Seq, Set, structs and
enums, struct update syntax, #[verifier::opaque] and reveal), and H108's state machine with an invariant you write, induction
over a behavior and `assert forall … implies … by { … }`.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A relay of four runners, the ids 0..3, with one baton. holder is the runner holding it, if
// anyone does. notes is the set of notes in flight: Pass(k) (the baton is on its way to runner
// k) and Thanks(k) (runner k caught it). A note can be lost, and notes arrive in any order.
pub enum Note {
    Pass(int),
    Thanks(int),
}

pub struct Relay {
    pub holder: Option<int>,
    pub notes: Set<Note>,
}

pub open spec fn is_runner(k: int) -> bool {
    0 <= k < 4
}

// the holder throws the baton to runner k
pub open spec fn throw(r: Relay, r2: Relay, k: int) -> bool {
    &&& r.holder is Some
    &&& is_runner(k)
    &&& r2 == Relay { holder: None, notes: r.notes.insert(Note::Pass(k)) }
}

// runner k catches a baton thrown to it, and says thanks
pub open spec fn catch(r: Relay, r2: Relay, k: int) -> bool {
    &&& r.notes.contains(Note::Pass(k))
    &&& r2 == Relay { holder: Some(k), notes: r.notes.remove(Note::Pass(k)).insert(Note::Thanks(k)) }
}

// the holder hands the baton on to the next runner by a note
pub open spec fn hand_on(r: Relay, r2: Relay) -> bool {
    &&& r.holder is Some
    &&& r.holder->0 < 3
    &&& r2 == Relay { holder: None, notes: r.notes.insert(Note::Pass(r.holder->0 + 1)) }
}

// passes(h): a Pass note to every runner in h (R3 only: a relay has one baton)
pub open spec fn passes(h: Set<int>) -> Set<Note> {
    h.map(|x: int| Note::Pass(x))
}

// the property we care about: one baton. If someone holds it, none is in flight.
pub open spec fn one_baton(r: Relay) -> bool {
    r.holder is Some ==> forall|k: int| !(#[trigger] r.notes.contains(Note::Pass(k)))
}

// ==== Part R ==================================================================================

// R1 · an INVARIANT conjunct about TWO messages changes the GOAL LIST. one_baton alone is not
// kept by catch: with nobody holding the baton and both Pass(1) and Pass(2) in flight, one_baton
// holds; runner 1 catches, and Pass(2) is still in flight. No run reaches that state, but the
// step lemma does not know it (a counterexample to induction). The conjunct that rules it out
// talks about two notes at once: two Pass notes in flight are the same note.
pub open spec fn r1_inv(r: Relay) -> bool {
    &&& one_baton(r)
    &&& forall|j: int, k: int| #[trigger] r.notes.contains(Note::Pass(j)) && #[trigger] r.notes.contains(Note::Pass(k)) ==> j == k  // ◀ R1
}

proof fn r1_catch_keeps(r: Relay, r2: Relay, k: int)
    requires
        r1_inv(r),
        catch(r, r2, k),
    ensures
        r1_inv(r2),
{
}

// R2 · a forall over the notes of ONE KIND in a Set, `forall|k| net.contains(Note::Pass(k)) ==>
// P(k)`, is a CONTEXT fact that survives what the network does, with no help: insert(n) of a
// note of the other kind, insert(Pass(j)) when P(j) holds, remove(n) (a note lost or taken).
// The verifier knows that Pass(k) and Thanks(j) are different notes, and that a set after
// insert/remove contains what it contained, plus or minus that one note. What it cannot do is
// invent the fact: it must be in the requires (in the exercise: in inv).
proof fn r2_kind(notes: Set<Note>, n: Note, j: int)
    requires
        forall|k: int| #[trigger] notes.contains(Note::Pass(k)) ==> is_runner(k),  // ◀ R2
        is_runner(j),
    ensures
        forall|k: int| #[trigger] notes.remove(n).contains(Note::Pass(k)) ==> is_runner(k),
        forall|k: int| #[trigger] notes.insert(Note::Thanks(j + 7)).contains(Note::Pass(k)) ==> is_runner(k),
        forall|k: int| #[trigger] notes.insert(Note::Pass(j)).contains(Note::Pass(k)) ==> is_runner(k),
{
    // ? assert(notes.insert(Note::Thanks(9)).contains(Note::Pass(9)) ==> notes.contains(Note::Pass(9)));
}

// R3 · `h.map(|x: int| Note::Pass(x))` (passes(h) here) is the set of Pass notes to every member
// of h: one note to each, as a broadcast does. As a CONTEXT fact, `h.map(f).contains(n)` means "some x in h has
// f(x) == n" (an exists), and the verifier unpacks that by itself: Pass(k) == Pass(x) gives
// k == x. So a fact about every member of h carries to every note of net.union(h.map(f)).
proof fn r3_broadcast(notes: Set<Note>, h: Set<int>)
    requires
        forall|k: int| #[trigger] notes.contains(Note::Pass(k)) ==> is_runner(k),
        forall|k: int| #[trigger] h.contains(k) ==> is_runner(k),  // ◀ R3
    ensures
        forall|k: int| #[trigger] notes.union(passes(h)).contains(Note::Pass(k)) ==> is_runner(k),
        forall|k: int| !(#[trigger] passes(h).contains(Note::Thanks(k))),
{
    // ? assert(h.contains(2) ==> passes(h).contains(Note::Pass(2)));
}

// R4 · a fact about the payload of an Option field goes under `o is Some ==>`: `o->0` of a None
// is an unknown value, so a CONTEXT fact `o is Some ==> P(o->0)` is what makes P(o->0) known in a
// step that requires `o is Some`. `o == Some(k)` says both at once: o is Some and o->0 == k.
proof fn r4_payload(r: Relay, r2: Relay)
    requires
        r.holder is Some ==> is_runner(r.holder->0),  // ◀ R4
        forall|k: int| #[trigger] r.notes.contains(Note::Pass(k)) ==> is_runner(k),
        hand_on(r, r2),
    ensures
        forall|k: int| #[trigger] r2.notes.contains(Note::Pass(k)) ==> is_runner(k),
{
    // ? assert(is_runner(r.holder->0 + 1));
}

// R5 · #[verifier::opaque] on an invariant hides its body everywhere, also in this file:
// r5_inv(r) is then only a name. A known r5_inv(r) proves the goal r5_inv(r) and nothing else.
// `reveal(r5_inv);` changes the CONTEXT: from that line to the end of the block the body is
// known, in the requires and in the ensures, which the tree then splits into conjuncts. So
// the lemmas that need the body (start, step, invariant ==> property) reveal it, and every
// other proof only calls them.
#[verifier::opaque]
pub open spec fn r5_inv(r: Relay) -> bool {
    &&& one_baton(r)
    &&& forall|j: int, k: int| #[trigger] r.notes.contains(Note::Pass(j)) && #[trigger] r.notes.contains(Note::Pass(k)) ==> j == k
}

proof fn r5_start(r: Relay)
    requires
        r.holder == Some(0int),
        r.notes == Set::<Note>::empty(),
    ensures
        r5_inv(r),
{
    reveal(r5_inv);
}

proof fn r5_catch_keeps(r: Relay, r2: Relay, k: int)
    requires
        r5_inv(r),
        catch(r, r2, k),
    ensures
        r5_inv(r2),
{
    reveal(r5_inv);  // ◀ R5
}

proof fn r5_ok(r: Relay)
    requires
        r5_inv(r),
    ensures
        one_baton(r),
{
    reveal(r5_inv);
}

// R6 · a recursive proof fn with `decreases k` is an INDUCTION on k (as in H108): the call at
// k - 1 is the induction hypothesis, and it changes the CONTEXT: afterwards the invariant at
// rs[k - 1] is known; the step from rs[k - 1] to rs[k] then gives it at rs[k]. Here the step is
// a catch (relay_run), and r5_catch_keeps is the step lemma. The invariant is opaque (R5), so
// k == 0 needs the start lemma too.
pub open spec fn relay_run(rs: Seq<Relay>, who: Seq<int>) -> bool {
    &&& rs.len() >= 1
    &&& who.len() == rs.len() - 1
    &&& rs[0].holder == Some(0int)
    &&& rs[0].notes == Set::<Note>::empty()
    &&& forall|k: int| 0 <= k < who.len() ==> catch(rs[k], rs[k + 1], #[trigger] who[k])
}

proof fn r6_inv_at(rs: Seq<Relay>, who: Seq<int>, k: int)
    requires
        relay_run(rs, who),
        0 <= k < rs.len(),
    ensures
        r5_inv(rs[k]),
    decreases k,
{
    if k == 0 {
        r5_start(rs[0]);  // ◀ R6
    } else {
        r6_inv_at(rs, who, k - 1);  // ◀ R6
        r5_catch_keeps(rs[k - 1], rs[k], who[k - 1]);
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R4: one invariant for every step of the relay. With the right conjuncts the
// step lemma needs no proof at all: the verifier unfolds the invariant, splits relay_next's
// match, and the set facts need no help. Each conjunct below is a step: drop one and some move
// breaks one_baton or another conjunct (a counterexample to induction, as in R1).
pub enum Move {
    Throw(int),
    Catch(int),
    HandOn,
    Lose(Note),
}

pub open spec fn relay_next(r: Relay, r2: Relay, mv: Move) -> bool {
    match mv {
        Move::Throw(k) => throw(r, r2, k),
        Move::Catch(k) => catch(r, r2, k),
        Move::HandOn => hand_on(r, r2),
        Move::Lose(n) => r.notes.contains(n) && r2 == Relay { notes: r.notes.remove(n), ..r },
    }
}

pub open spec fn relay_inv(r: Relay) -> bool {
    &&& one_baton(r)
    &&& forall|j: int, k: int| #[trigger] r.notes.contains(Note::Pass(j)) && #[trigger] r.notes.contains(Note::Pass(k)) ==> j == k  // ◀ W1
    &&& r.holder is Some ==> is_runner(r.holder->0)  // ◀ W1
    &&& forall|k: int| #[trigger] r.notes.contains(Note::Pass(k)) ==> is_runner(k)  // ◀ W1
}

proof fn w1_step_keeps(r: Relay, r2: Relay, mv: Move)
    requires
        relay_inv(r),
        relay_next(r, r2, mv),
    ensures
        relay_inv(r2),
{
}

// W2 · R5 + R6 + H108's assert forall: every relay of a run is ok. The by block calls the
// induction at each k, then r5_ok: r5_inv is opaque, so one_baton does not follow from it by
// unfolding (the probe, with only the induction).
proof fn w2_run_ok(rs: Seq<Relay>, who: Seq<int>)
    requires
        relay_run(rs, who),
    ensures
        forall|k: int| 0 <= k < rs.len() ==> one_baton(#[trigger] rs[k]),
{
    // ? assert forall|k: int| 0 <= k < rs.len() implies one_baton(#[trigger] rs[k]) by { r6_inv_at(rs, who, k); }
    assert forall|k: int| 0 <= k < rs.len() implies one_baton(#[trigger] rs[k]) by { r6_inv_at(rs, who, k); r5_ok(rs[k]); }  // ◀ W2
}

} // verus!
