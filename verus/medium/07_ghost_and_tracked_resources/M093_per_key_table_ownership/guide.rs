/* Guide for M093 (Per-key ownership of a table).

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
  - From a terminal: `tools/check-file verus/medium/07_ghost_and_tracked_resources/M093_per_key_table_ownership/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M093` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Table, no vals).
Assumed: Verus basics (fn, requires/ensures, &mut parameters with old/final, structs, Vec and
v@, spec fn, proof fn, map! literals), E099 (GhostMapAuth, GhostPointsTo, agree, ids), M086
(Tracked<T>, `let tracked`, lending a tracked value as Tracked(&k)) and M087 (.borrow_mut() on a
Tracked field, an exec field kept in step with a tracked one).
*/
use vstd::prelude::*;
use vstd::resource::map::{GhostMapAuth, GhostPointsTo, GhostSubmap};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A cloakroom with three lockers, numbered 0, 1, 2. `coats` is the exec count of coats in each
// locker. `book` is the authority of a ghost map from locker number to coat count (nat to u32):
// book@ is the whole map. A claim ticket for one locker is a GhostPointsTo<nat, u32>: it owns
// that locker's entry, t.key() holding t.value(). A bundle of tickets is a
// GhostSubmap<nat, u32>, owning the keys of its map s@. l.book@ is the authority in the Tracked
// field and l.book@@ its map. ok(l) says that map has exactly the lockers 0 to 2 (i < 3) and
// agrees with coats.
struct Lockers {
    coats: Vec<u32>,
    book: Tracked<GhostMapAuth<nat, u32>>,
}

spec fn ok(l: &Lockers) -> bool {
    &&& l.coats@.len() == 3
    &&& forall|i: nat| l.book@@.contains_key(i) <==> i < 3
    &&& forall|i: nat| i < 3 ==> l.book@@[i] == l.coats@[i as int]
}

// ==== Part R ==================================================================================

// R1 · `let tracked (book, tickets) = GhostMapAuth::new(m);` changes the CONTEXT: it makes a
// fresh ghost map, as two pieces with the same id: the authority (book@ == m) and a submap that
// owns every key of m (tickets@ == m). It is a proof fn: the right side of a `let tracked`, which
// may stand in an exec body. There is no step to toggle: without the call there are no pieces.
fn r1_open() -> (r: (Lockers, Tracked<GhostSubmap<nat, u32>>))
    ensures
        ok(&r.0),
        r.1@.id() == r.0.book@.id(),
        r.1@@.dom().len() == 3,
{
    let tracked (book, tickets) = GhostMapAuth::new(map![0nat => 5u32, 1nat => 0u32, 2nat => 2u32]);
    // ? assert(tickets@ == book@);
    // ? assert(tickets.id() == book.id());
    // ? assert(book@.contains_key(3));
    (Lockers { coats: vec![5, 0, 2], book: Tracked(book) }, Tracked(tickets))
}

// R2 · `proof { t.agree(l.book.borrow()); }` changes the CONTEXT: t.key() is a key of book@,
// holding t.value(). With ok(l) that is also "i < 3" (so coats[i] is in bounds) and
// "coats[i] == t.value()". `.borrow()` lends the authority inside the Tracked field as
// `&GhostMapAuth`, which is what agree takes.
fn r2_has_coats(l: &Lockers, i: usize, Tracked(t): Tracked<&GhostPointsTo<nat, u32>>) -> (r: bool)
    requires
        ok(l),
        t.id() == l.book@.id(),
        t.key() == i as nat,
    ensures
        r == (t.value() > 0),
{
    // ? assert(i < 3);
    proof { t.agree(l.book.borrow()); }  // ◀ R2
    // ? assert(l.coats@[i as int] == t.value());
    l.coats[i] > 0
}

// R3 · `t.update(a, v);` (a proof fn of the ticket) changes the CONTEXT for both pieces at once:
// afterwards t.value() == v with the same key and id, and a@ is the old map with t.key() now
// holding v. Its one requires, a GOAL at the call, is t.id() == a.id(). Only the holder of the
// ticket can change that entry, and only together with the authority.
proof fn r3_empty(tracked a: &mut GhostMapAuth<nat, u32>, tracked t: &mut GhostPointsTo<nat, u32>)
    requires
        old(t).id() == old(a).id(),
    ensures
        final(a)@ == old(a)@.insert(old(t).key(), 0),
        final(t).value() == 0,
{
    t.update(a, 0);  // ◀ R3
    // ? assert(final(t).key() == old(t).key());
}

// R4 · `let tracked t = s.split_points_to(k);` on a `&mut GhostSubmap` changes the CONTEXT: t is
// the ticket of key k, holding old(s)@[k] and with s's id, and s no longer owns k
// (s@ == old(s)@.remove(k)). Its requires, a GOAL, is s@.contains_key(k): a key can be split
// off only once. There is no step: without the call there is no ticket.
proof fn r4_claim(tracked s: &mut GhostSubmap<nat, u32>) -> (tracked t: GhostPointsTo<nat, u32>)
    requires
        old(s)@.contains_key(2),
    ensures
        t.id() == old(s).id(),
        t.key() == 2,
        t.value() == old(s)@[2],
        final(s)@ == old(s)@.remove(2),
{
    let tracked t = s.split_points_to(2);
    // ? assert(t.value() == old(s)@[2]);
    // ? let tracked u = s.split_points_to(2);
    t
}

// R5 · `s.combine_points_to(t);` changes the CONTEXT: the ticket goes back into the bundle,
// s@ == old(s)@.insert(t.key(), t.value()), and t is used up. After the call you also know the
// key was not in old(s) (two tickets of one key cannot exist). Its requires, a GOAL, is the id equality.
// Leaving t unused is no error by itself: Verus lets a tracked value be dropped, and the
// ensures that wants it back is what fails.
proof fn r5_hand_back(tracked s: &mut GhostSubmap<nat, u32>, tracked t: GhostPointsTo<nat, u32>)
    requires
        old(s).id() == t.id(),
    ensures
        final(s)@ == old(s)@.insert(t.key(), t.value()),
{
    s.combine_points_to(t);  // ◀ R5
    // ? assert(!old(s)@.contains_key(t.key()));
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 through a Tracked field: add n coats to locker i. agree (R2) gives the bound and
// the current count; the update (R3) gets the authority from `l.book.borrow_mut()`; then the
// exec count follows, so ok() holds again.
fn w1_add_coats(l: &mut Lockers, i: usize, Tracked(t): Tracked<&mut GhostPointsTo<nat, u32>>, n: u32)
    requires
        ok(old(l)),
        old(t).id() == old(l).book@.id(),
        old(t).key() == i as nat,
        old(t).value() + n <= u32::MAX,
    ensures
        ok(final(l)),
        final(l).book@.id() == old(l).book@.id(),
        final(t).id() == old(t).id(),
        final(t).key() == old(t).key(),
        final(t).value() == old(t).value() + n,
{
    proof { t.agree(l.book.borrow()); }
    let c = l.coats[i] + n;
    proof { t.update(l.book.borrow_mut(), c); }  // ◀ W1
    l.coats.set(i, c);
}

// W2 · R4 + R3 + R5 in proof code: empty locker 2 of a bundle. Take its ticket out (R4), update
// it together with the authority (R3), and put it back (R5).
proof fn w2_empty_locker(tracked a: &mut GhostMapAuth<nat, u32>, tracked s: &mut GhostSubmap<nat, u32>)
    requires
        old(s).id() == old(a).id(),
        old(s)@.contains_key(2),
    ensures
        final(s).id() == old(s).id(),
        final(s)@ == old(s)@.insert(2, 0),
        final(a)@ == old(a)@.insert(2, 0),
{
    let tracked mut t = s.split_points_to(2);
    // ? assert(s@.contains_key(2));
    t.update(a, 0);
    s.combine_points_to(t);  // ◀ W2
}

} // verus!
