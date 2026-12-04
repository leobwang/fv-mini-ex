/* Guide for M095 (Recycled IDs stay unique).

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
  - From a terminal: `tools/check-file verus/medium/07_ghost_and_tracked_resources/M095_recycled_ids_stay_unique/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M095` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no IdPool, no free list).
Assumed: Verus basics (fn, requires/ensures, &mut parameters with old/final, structs, Vec, Seq,
spec fn, proof fn), M086 (Tracked<T>, `let tracked`), M087 (`.borrow_mut()` on a Tracked field,
an exec number kept in step with tracked state by a predicate) and E099 (a ghost resource's
authority, its pieces, `agree`, and ids of type Loc).
*/
use vstd::prelude::*;
use vstd::resource::set::{GhostSetAuth, GhostSingleton};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A raffle sells numbered tickets 0, 1, 2, ... in order. `sold` is how many have been sold.
// `stubs` is a ghost set authority: stubs@@ (a Set<u32>) is the set of ticket numbers that are
// out right now, and each buyer holds a GhostSingleton<u32> t, a tracked stub with t@ its number.
// ok() says every number out is below `sold`.
struct Raffle {
    sold: u32,
    stubs: Tracked<GhostSetAuth<u32>>,
}

impl Raffle {
    spec fn ok(&self) -> bool {
        forall|x: u32| #[trigger] self.stubs@@.contains(x) ==> x < self.sold
    }
}

// ==== Part R ==================================================================================

// R1 · a bound on every member, `forall|x| #[trigger] a@.contains(x) ==> x < n`, changes the
// CONTEXT: it makes n (and anything >= n) known to be absent, which is what insert (R4) needs.
// A set is described by membership like this: Set::new(..) returns an Option in this vstd.
proof fn r1_fresh(tracked a: &mut GhostSetAuth<u32>, n: u32) -> (tracked t: GhostSingleton<u32>)
    requires
        forall|x: u32| #[trigger] old(a)@.contains(x) ==> x < n,  // ◀ R1
    ensures
        t@ == n,
{
    // ? assert(!a@.contains(n));
    a.insert(n)
}

// R2 · `s.no_duplicates()` changes the CONTEXT: entries at different indices differ. So after
// dropping the last entry, no remaining entry equals it. Without it, the last value may also sit
// earlier in s.
proof fn r2_pop_once(s: Seq<u32>)
    requires
        s.len() > 0,
        s.no_duplicates(),  // ◀ R2
    ensures
        forall|i: int| 0 <= i < s.len() - 1 ==> s.drop_last()[i] != s.last(),
{
    // ? assert(s.drop_last().len() == s.len() - 1);
}

// R3 · `let tracked (a, _all) = GhostSetAuth::new(s);` changes the CONTEXT: a is a new authority
// whose set a@ is s (here empty), and _all is a GhostSubset of all of s with the same id (unused
// here, so dropped). `let tracked` is proof code allowed in an exec body. GhostSetAuth::dummy()
// also makes an authority, but nothing is known about its set.
fn r3_open() -> (r: Raffle)
    ensures
        r.ok(),
        r.sold == 0,
{
    let tracked (a, _all) = GhostSetAuth::<u32>::new(Set::empty());
    // ? assert(a@ == Set::<u32>::empty());
    // ? let tracked a = GhostSetAuth::<u32>::dummy();
    Raffle { sold: 0, stubs: Tracked(a) }
}

// R4 · `let tracked t = a.insert(v);` (a: &mut GhostSetAuth) changes the CONTEXT: afterwards
// final(a)@ == old(a)@.insert(v), t@ == v and t.id() == a.id(). Its requires, `v` not already
// in a@, is a GOAL at the call: one value never gets two singletons.
proof fn r4_issue(tracked a: &mut GhostSetAuth<u32>, v: u32) -> (tracked t: GhostSingleton<u32>)
    requires
        !old(a)@.contains(v),  // ◀ R4
    ensures
        t@ == v,
        t.id() == final(a).id(),
        final(a)@ == old(a)@.insert(v),
{
    let tracked t = a.insert(v);
    // ? assert(a@.contains(v));
    // ? let tracked t2 = a.insert(v);
    t
}

// R5 · `t.agree(a);` (t: &GhostSingleton, a: &GhostSetAuth) changes the CONTEXT: afterwards
// a@.contains(t@). Its one requires, t.id() == a.id(), is a GOAL. Before the call nothing ties
// t@ to a@, even with the ids equal.
proof fn r5_check(tracked a: &GhostSetAuth<u32>, tracked t: &GhostSingleton<u32>, n: u32)
    requires
        t.id() == a.id(),
        forall|x: u32| #[trigger] a@.contains(x) ==> x < n,
    ensures
        t@ < n,
{
    // ? assert(a@.contains(t@));
    t.agree(a);  // ◀ R5
}

// R6 · `a.delete_singleton(t);` (a: &mut GhostSetAuth, t moved in) changes the CONTEXT:
// afterwards final(a)@ == old(a)@.remove(t@), and t is gone. Its requires is t.id() == a.id().
proof fn r6_return(tracked a: &mut GhostSetAuth<u32>, tracked t: GhostSingleton<u32>)
    requires
        t.id() == old(a).id(),
    ensures
        final(a).id() == old(a).id(),
        !final(a)@.contains(t@),
{
    a.delete_singleton(t);  // ◀ R6
}

// R7 · `s.disjoint(t);` (s: &mut GhostSingleton, t: &GhostSingleton, same id) changes the
// CONTEXT: afterwards s@ != t@. Two singletons of one set never stand for one value; s is
// unchanged (final(s)@ == old(s)@).
proof fn r7_apart(tracked s: &mut GhostSingleton<u32>, tracked t: &GhostSingleton<u32>)
    requires
        old(s).id() == t.id(),
        t@ == 7,
    ensures
        final(s)@ != 7,
{
    // ? assert(s@ != 7);
    s.disjoint(t);  // ◀ R7
}

// ==== Part W ==================================================================================

// W1 · R1 + R4 through a field: sell the next ticket. ok() bounds every number out by `sold`
// (R1), so `sold` itself is fresh; insert it through r.stubs.borrow_mut() (R4), then raise sold.
fn w1_sell(r: &mut Raffle) -> (t: Tracked<GhostSingleton<u32>>)
    requires
        old(r).ok(),
        old(r).sold < u32::MAX,
    ensures
        final(r).ok(),
        final(r).stubs@.id() == old(r).stubs@.id(),
        t@.id() == old(r).stubs@.id(),
        t@@ == old(r).sold,
{
    let tracked t = r.stubs.borrow_mut().insert(r.sold);
    r.sold = r.sold + 1;  // ◀ W1
    Tracked(t)
}

// W2 · R5 + R6 through a field: take a stub back and report its number. agree needs the
// authority only by reference, so lend it with r.stubs.borrow(); delete_singleton changes it, so
// lend it with r.stubs.borrow_mut(). Both in one proof block, agree first: delete consumes t.
fn w2_refund(r: &mut Raffle, Tracked(t): Tracked<GhostSingleton<u32>>) -> (n: Ghost<u32>)
    requires
        old(r).ok(),
        t.id() == old(r).stubs@.id(),
    ensures
        final(r).ok(),
        final(r).sold == old(r).sold,
        final(r).stubs@.id() == old(r).stubs@.id(),
        n@ == t@,
        n@ < old(r).sold,
        !final(r).stubs@@.contains(n@),
{
    let ghost v = t@;
    proof {
        t.agree(r.stubs.borrow());  // ◀ W2
        r.stubs.borrow_mut().delete_singleton(t);  // ◀ W2
    }
    Ghost(v)
}

// W3 · R7 on a token returned in a Tracked: sell a ticket while someone holds a stub `held`, and
// show the new ticket is not held's number. w1_sell's ensures say nothing about held@. The new
// stub t is a Tracked<GhostSingleton<u32>> in an exec variable; disjoint needs it by &mut, so
// declare it `mut` and lend it with t.borrow_mut() inside a proof block (`t@` would be a spec copy).
fn w3_sell_beside(r: &mut Raffle, Tracked(held): Tracked<&GhostSingleton<u32>>) -> (t: Tracked<
    GhostSingleton<u32>,
>)
    requires
        old(r).ok(),
        old(r).sold < u32::MAX,
        held.id() == old(r).stubs@.id(),
    ensures
        final(r).ok(),
        t@@ != held@,
{
    let mut t = w1_sell(r);
    proof {
        t.borrow_mut().disjoint(held);  // ◀ W3
    }
    t
}

} // verus!
