/* Guide for H045 (RefCell borrow flags with permissions and reader tokens).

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
  - From a terminal: `tools/check-file verus/hard/07_ghost_and_tracked_resources/H045_refcell_borrow_flags/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H045` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no RefCell, no readers or
writer, no ReadTok).
Assumed: Verus basics (fn, requires/ensures, &mut parameters with old/final, structs, spec Map
and Set, proof fn, proof { } blocks), E098 (PCell, PointsTo, read), M087 (.borrow_mut() on a
Tracked field), M089 (Tracked<Option<PointsTo>>: tracked_take, Tracked(Some(p))) and M094
(GhostMapAuth::new, insert, agree through .borrow()).
*/
use vstd::prelude::*;
use vstd::cell::pcell::{PCell, PointsTo};
use vstd::resource::map::{GhostMapAuth, GhostPointsTo};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A garage hands out numbered parking tickets. Its ticket book is a ghost map resource, held as
// two kinds of tracked (proof-only, uncopyable) values:
//   b: GhostMapAuth<nat, u32>    the authority: b@ maps each ticket number still out to its bay
//   t: GhostPointsTo<nat, u32>   one ticket: number t.key(), bay t.value(), book t.id()
// b@.dom() is the set of ticket numbers still out, and b@.dom().len() how many there are.
//
// A Shed lends one saw. The saw's wear count sits in the cell saw: PCell<u32>; its permission
// hangs on the hook while the saw is home. Members in the shed hold cards from its card book.
// ok() says: while any card is out, the saw is home, and a permission on the hook is the saw's.
struct Shed {
    saw: PCell<u32>,
    hook: Tracked<Option<PointsTo<u32>>>,
    cards: Tracked<GhostMapAuth<nat, u32>>,
}

impl Shed {
    spec fn ok(&self) -> bool {
        &&& self.cards@@.dom().len() > 0 ==> self.hook@ is Some
        &&& self.hook@ is Some ==> self.hook@->0.id() == self.saw.id()
    }

    // A lemma about a Shed's tracked fields, used by R5 and W1: its receiver is `tracked &self`,
    // so its body may lend self.cards to agree (R3). With a plain `&self` (spec) the agree line
    // is "expression has mode spec, expected mode proof".
    proof fn card_keeps_saw_home(tracked &self, tracked c: &GhostPointsTo<nat, u32>)
        requires
            self.ok(),
            c.id() == self.cards@.id(),
        ensures
            self.hook@ is Some,
    {
        c.agree(self.cards.borrow());
    }
}

// ==== Part R ==================================================================================

// R1 · the clause "every key is below n", `forall|k: nat| m.contains_key(k) ==> k < n`, changes
// the CONTEXT: n itself is then known not to be a key, so `b.insert(n, ..)` may use it (insert's
// requires, a GOAL at the call, is that the key is new). After the insert n is a key, so the
// counter must move on: the clause holds again for n + 1, not for n.
proof fn r1_issue(tracked b: &mut GhostMapAuth<nat, u32>, n: nat, bay: u32) -> (tracked t:
    GhostPointsTo<nat, u32>)
    requires
        forall|k: nat| #[trigger] old(b)@.contains_key(k) ==> k < n,  // ◀ R1
    ensures
        final(b)@ == old(b)@.insert(n, bay),
        t.key() == n,
        t.id() == final(b).id(),
{
    // ? assert(!b@.contains_key(n));
    let tracked t = b.insert(n, bay);
    // ? assert(forall|k: nat| #[trigger] b@.contains_key(k) ==> k < n);
    // ? assert(forall|k: nat| #[trigger] b@.contains_key(k) ==> k < n + 1);
    t
}

// R2 · `m.dom().len()` counts the keys of a map, and inserting a key changes the count by one
// only if the key is new: the GOAL `len + 1` needs `!m.contains_key(k)` in the CONTEXT. (With k
// already there, insert only changes its value.)
proof fn r2_count(m: Map<nat, u32>, k: nat)
    requires
        !m.contains_key(k),  // ◀ R2
    ensures
        m.insert(k, 5).dom().len() == m.dom().len() + 1,
{
    // ? assert(m.insert(k, 5).dom().len() >= m.dom().len());
}

// R3 · `t.agree(b)` changes the CONTEXT: t's number is a key of b@, so b@.dom() is not empty and
// b@.dom().len() > 0. Holding a ticket proves that the count of tickets out is positive: the
// verifier gets `len > 0` from "contains a key" by itself, once agree has said so.
proof fn r3_someone_parked(tracked b: &GhostMapAuth<nat, u32>, tracked t: &GhostPointsTo<nat, u32>)
    requires
        t.id() == b.id(),
    ensures
        b@.dom().len() > 0,
{
    // ? assert(b@.dom().len() > 0);
    t.agree(b);  // ◀ R3
    // ? assert(b@.dom().contains(t.key()));
}

// R4 · `b.delete_points_to(t)` changes the CONTEXT: it consumes the ticket t (moved into the
// call, gone afterwards) and b@ loses t's key, with the id unchanged. The count drops by one only
// if the key was there: agree first (R3), or `len - 1` is not known.
proof fn r4_return(tracked b: &mut GhostMapAuth<nat, u32>, tracked t: GhostPointsTo<nat, u32>)
    requires
        t.id() == old(b).id(),
    ensures
        final(b)@.dom().len() + 1 == old(b)@.dom().len(),
        final(b).id() == old(b).id(),
{
    t.agree(b);  // ◀ R4
    b.delete_points_to(t);  // ◀ R4
    // ? let tracked again = t;
}

// R5 · `proof { s.card_keeps_saw_home(c); }` in an exec fn changes the CONTEXT: the lemma's
// ensures (about s's tracked fields) become known. The lemma needs a `tracked &self` receiver:
// its body lends s.cards to agree with .borrow(), which a spec `&self` cannot do. Exec code may
// pass its own `s` (and a lent `c`) to it inside `proof { }`.
fn r5_saw_home(s: &Shed, Tracked(c): Tracked<&GhostPointsTo<nat, u32>>)
    requires
        s.ok(),
        c.id() == s.cards@.id(),
    ensures
        s.hook@ is Some,
{
    // ? s.card_keeps_saw_home(c);
    proof { s.card_keeps_saw_home(c); }  // ◀ R5
}

// R6 · `s.hook.borrow().tracked_borrow()` lends the permission inside the Option inside the
// Tracked field, as &PointsTo<u32>, without moving it: `.borrow()` lends the Option, and
// `tracked_borrow()` its Some content. It adds the GOAL `s.hook@ is Some`. A borrowed struct
// cannot give up a tracked field, so no `Tracked(..)` pattern can take the permission out.
fn r6_wear(s: &Shed) -> (w: u32)
    requires
        s.ok(),
        s.hook@ is Some,  // ◀ R6
    ensures
        w == *s.hook@->0.value(),
{
    // ? let Tracked(o) = s.hook;
    // ? let Tracked(o) = &s.hook;
    // ? let w2 = s.saw.read(Tracked(s.hook@.tracked_borrow()));
    s.saw.read(Tracked(s.hook.borrow().tracked_borrow()))
}

// ==== Part W ==================================================================================

// W1 · R5 + R6: a member with a card reads the saw's wear. The card proves the saw is home
// (R5); then the permission is lent off the hook to read (R6).
fn w1_check_wear(s: &Shed, Tracked(c): Tracked<&GhostPointsTo<nat, u32>>) -> (w: u32)
    requires
        s.ok(),
        c.id() == s.cards@.id(),
    ensures
        w == *s.hook@->0.value(),
{
    proof { s.card_keeps_saw_home(c); }  // ◀ W1
    s.saw.read(Tracked(s.hook.borrow().tracked_borrow()))
}

// W2 · R4 + R1 in proof code: one car leaves and another comes in. Returning ticket t drops the
// count (R4, agree first); the new ticket gets number n, below which every number lies (R1). The
// count ends where it started.
proof fn w2_one_out_one_in(
    tracked b: &mut GhostMapAuth<nat, u32>,
    tracked t: GhostPointsTo<nat, u32>,
    n: nat,
) -> (tracked u: GhostPointsTo<nat, u32>)
    requires
        forall|k: nat| #[trigger] old(b)@.contains_key(k) ==> k < n,
        t.id() == old(b).id(),
    ensures
        final(b)@.dom().len() == old(b)@.dom().len(),
        u.key() == n,
        u.id() == final(b).id(),
{
    t.agree(b);  // ◀ W2
    b.delete_points_to(t);
    let tracked u = b.insert(n, 1);
    // ? let tracked u2 = b.insert(n, 2);
    u
}

} // verus!
