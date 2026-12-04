/* Guide for M094 (Name registry with duplicable receipts).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or precondition fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/07_ghost_and_tracked_resources/M094_name_registry_receipts/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M094` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Registry, no names/vals).
Assumed: Verus basics (fn, requires/ensures, &mut parameters with old/final, structs, Vec, for
loops with invariants, spec Map/Seq, proof fn), M037 (restating facts in a loop invariant), M046
(`broadcast use vstd::seq_lib::group_seq_properties;`), M087 (`.borrow_mut()` on a Tracked
field) and E099 (GhostMapAuth, GhostPointsTo, agree, Loc ids).
*/
use vstd::prelude::*;
use vstd::resource::map::{GhostMapAuth, GhostPersistentPointsTo};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A memorial wall: bricks numbered by u32, each engraved at most once with a name code (a u32).
// The wall's book is a ghost map resource:
//   b: GhostMapAuth<u32, u32>              the authority: b@ maps each engraved brick to its code
//   p, q: GhostPersistentPointsTo<u32, u32> plaques: p.key() is a brick, p.value() its code,
//                                          p.id() the book it belongs to; p@ == (p.key(), p.value())
// A Wall is an exec struct that holds its book in a Tracked field.
struct Wall {
    book: Tracked<GhostMapAuth<u32, u32>>,
}

// ==== Part R ==================================================================================

// R1 · the clause "every key of the map is in the list" changes the CONTEXT: with it, "x is not
// in the list" gives "x is not a key of the map". The other direction (every list entry is a
// key) cannot give that. The clause fires only on a term that matches its trigger: with
// #[trigger] on m.contains_key(k), the goal !m.contains_key(x) is such a term. r1_no_trigger
// shows the same clause without the mark: Verus then picks s.contains(k), which no line
// mentions, and nothing follows.
proof fn r1_not_engraved(m: Map<u32, u32>, s: Seq<u32>, x: u32)
    requires
        forall|k: u32| #[trigger] m.contains_key(k) ==> s.contains(k),  // ◀ R1
        forall|j: int| 0 <= j < s.len() ==> s[j] != x,
    ensures
        !m.contains_key(x),
{
}

proof fn r1_no_trigger(m: Map<u32, u32>, s: Seq<u32>, x: u32)
    requires
        forall|k: u32| m.contains_key(k) ==> s.contains(k),
        forall|j: int| 0 <= j < s.len() ==> s[j] != x,
{
    // ? assert(!m.contains_key(x));
}

// R2 · `let tracked (b, _all) = GhostMapAuth::<u32, u32>::new(m);` changes the CONTEXT: b is a
// new authority whose map is m, with a fresh id. The second half of the pair is a submap that
// owns every key of m; binding it to `_all` lets it drop. GhostMapAuth::dummy() also returns an
// authority, but its ensures say nothing about its map.
proof fn r2_new_book() -> (tracked b: GhostMapAuth<u32, u32>)
    ensures
        b@ == map![1u32 => 10u32],
{
    let tracked (b, _all) = GhostMapAuth::<u32, u32>::new(map![1u32 => 10u32]);
    // ? let tracked b = GhostMapAuth::<u32, u32>::dummy();
    b
}

// R3 · a scan whose invariant says "x is not among v[0..i)" changes the GOAL LIST after the
// loop: when x is known to be in v, the code after the loop is unreachable (even `false` is
// known there), so the loop can only end through its `return`. Any value of the right type
// will do after the loop. The requires is known again after the loop (v is not modified).
fn r3_position(v: &Vec<u32>, x: u32) -> (i: usize)
    requires
        v@.contains(x),
    ensures
        i < v.len(),
        v[i as int] == x,
{
    for i in 0..v.len()
        invariant
            forall|j: int| 0 <= j < i ==> v[j] != x,  // ◀ R3
    {
        if v[i] == x {
            return i;
        }
    }
    // ? assert(false);
    0
}

// R4 · `b.insert(k, c)` (b: tracked &mut authority) changes the CONTEXT: afterwards
// b@ == old b@.insert(k, c), the id is unchanged, and the result is a plain points-to with
// @ == (k, c) at that id. Its requires, a GOAL at the call: k is not a key of b@ yet. insert
// never overwrites an existing key: changing a key's value takes that key's exclusive points-to
// (update), and persist (R5) gives that points-to up.
proof fn r4_engrave(tracked b: &mut GhostMapAuth<u32, u32>, k: u32, c: u32)
    requires
        !old(b)@.contains_key(k),
    ensures
        final(b)@ == old(b)@.insert(k, c),
        final(b).id() == old(b).id(),
{
    let tracked _pt = b.insert(k, c);  // ◀ R4
    // ? let tracked _again = b.insert(k, c);
}

// R5 · `pt.persist()` changes the CONTEXT: it consumes the points-to pt and returns a
// persistent one with the same id, key and value (p@ == pt@). A persistent points-to has no
// update: once persisted, the binding k -> c can never change. There is no step to toggle here:
// without the call there is no plaque to return.
proof fn r5_plaque(tracked b: &mut GhostMapAuth<u32, u32>, k: u32, c: u32) -> (tracked p:
    GhostPersistentPointsTo<u32, u32>)
    requires
        !old(b)@.contains_key(k),
    ensures
        p.id() == final(b).id(),
        p@ == (k, c),
{
    let tracked pt = b.insert(k, c);
    let tracked p = pt.persist();
    // ? assert(p.key() == k && p.value() == c);
    p
}

// R6 · `p.agree(wall.book.borrow())` in proof code changes the CONTEXT: with p.id() equal to the
// book's id (the GOAL agree adds), afterwards wall.book@@ has the key p.key(), mapped to
// p.value(). `wall.book.borrow()` lends the authority inside the Tracked field as
// &GhostMapAuth; `wall.book@` would be a spec copy, which agree does not take.
fn r6_read(wall: &Wall, Tracked(p): Tracked<&GhostPersistentPointsTo<u32, u32>>)
    requires
        p.id() == wall.book@.id(),
    ensures
        wall.book@@.contains_key(p.key()),
        wall.book@@[p.key()] == p.value(),
{
    // ? assert(wall.book@@.contains_key(p.key()));
    proof { p.agree(wall.book.borrow()); }  // ◀ R6
}

// R7 · `p.duplicate()` (p: a lent persistent points-to) changes the CONTEXT: it returns a second
// persistent points-to with the same id and the same @ as p, and p is still there. Plain
// tracked values are never copied (using one twice is E0382); persistent ones are copied with
// duplicate. Again no step: without the call there is no copy.
proof fn r7_copy(tracked p: &GhostPersistentPointsTo<u32, u32>) -> (tracked q:
    GhostPersistentPointsTo<u32, u32>)
    ensures
        q.id() == p.id(),
        q@ == p@,
{
    let tracked q = p.duplicate();
    // ? assert(q.key() == p.key() && q.value() == p.value());
    q
}

// ==== Part W ==================================================================================

// W1 · R4 + R5 in exec code: engrave a brick of a Wall held by &mut, through
// wall.book.borrow_mut() (M087's R2), and hand back the plaque wrapped as Tracked(..).
fn w1_engrave(wall: &mut Wall, k: u32, c: u32) -> (r: Tracked<GhostPersistentPointsTo<u32, u32>>)
    requires
        !old(wall).book@@.contains_key(k),
    ensures
        final(wall).book@@ == old(wall).book@@.insert(k, c),
        final(wall).book@.id() == old(wall).book@.id(),
        r@.id() == final(wall).book@.id(),
        r@@ == (k, c),
{
    let tracked pt = wall.book.borrow_mut().insert(k, c);
    Tracked(pt.persist())
}

// W2 · R6 twice: two plaques of one wall for the same brick carry the same code. Each agree
// gives one plaque's code as the book's entry; both are needed.
fn w2_same_code(
    wall: &Wall,
    Tracked(p): Tracked<&GhostPersistentPointsTo<u32, u32>>,
    Tracked(q): Tracked<&GhostPersistentPointsTo<u32, u32>>,
)
    requires
        p.id() == wall.book@.id(),
        q.id() == wall.book@.id(),
        p.key() == q.key(),
    ensures
        p.value() == q.value(),
{
    proof {
        p.agree(wall.book.borrow());  // ◀ W2
        q.agree(wall.book.borrow());  // ◀ W2
    }
}

} // verus!
