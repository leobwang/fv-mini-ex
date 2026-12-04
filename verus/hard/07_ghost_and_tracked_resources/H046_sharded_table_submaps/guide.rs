/* Guide for H046 (Sharded table with submap ownership).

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
  - From a terminal: `tools/check-file verus/hard/07_ghost_and_tracked_resources/H046_sharded_table_submaps/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H046` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Table, no shards of eight
keys, no add_range).
Assumed: Verus basics (fn, requires/ensures, &mut parameters with old/final, structs, Vec and
v@, for loops with invariants, spec fn, proof fn, map! and set! literals), E099 (GhostMapAuth,
ids, agree), M086 (Tracked<T>, `let tracked`, lending a tracked value), M087 (.borrow_mut() on a
Tracked field, an exec field kept in step with a tracked one) and M093 (GhostSubmap,
split_points_to, combine_points_to, a points-to as the proof of a bound).
*/
use vstd::prelude::*;
use vstd::resource::map::{GhostMapAuth, GhostSubmap};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A community garden with three plots, numbered 0, 1, 2. `plants` is the exec count of plants in
// each plot. `ledger` is the authority of a ghost map from plot number to plant count (nat to
// u32): ledger@ is the whole map, written g.ledger@@ in code (the field is a Tracked: the first @
// opens it, the second is the authority's map). A gardener's patch is a GhostSubmap<nat, u32>: it
// owns the plots that are keys of its map p@, and no other piece of the same map owns them. ok(g)
// says the ledger has exactly the plots 0, 1 and 2 and agrees with plants.
struct Garden {
    plants: Vec<u32>,
    ledger: Tracked<GhostMapAuth<nat, u32>>,
}

spec fn ok(g: &Garden) -> bool {
    &&& g.plants@.len() == 3
    &&& forall|i: nat| g.ledger@@.contains_key(i) <==> i < 3
    &&& forall|i: nat| i < 3 ==> g.ledger@@[i] == g.plants@[i as int]
}

// ==== Part R ==================================================================================

// R1 · `proof { p.agree(g.ledger.borrow()); }` on a GhostSubmap changes the CONTEXT: p@ <= ledger@
// (p@ is a submap of ledger@), a forall over p's plots: each is a plot of the ledger, with the
// same count. Verus applies that forall to plot i only once a line mentions the ledger at i:
// the assert names it, and then ok(g) gives i < 3 and plants[i] == p@[i].
fn r1_has_plants(g: &Garden, i: usize, Tracked(p): Tracked<&GhostSubmap<nat, u32>>) -> (r: bool)
    requires
        ok(g),
        p.id() == g.ledger@.id(),
        p@.contains_key(i as nat),
    ensures
        r == (p@[i as nat] > 0),
{
    // ? assert(i < 3);
    proof { p.agree(g.ledger.borrow()); }  // ◀ R1
    assert(g.ledger@@.contains_key(i as nat));  // ◀ R1
    // ? assert(g.plants@[i as int] == p@[i as nat]);
    g.plants[i] > 0
}

// R2 · `p.update(a, m);` (a proof fn of the patch, with the authority as `&mut`) changes the
// CONTEXT for both pieces: afterwards p@ == old(p)@.union_prefer_right(m) and
// a@ == old(a)@.union_prefer_right(m), ids unchanged. m may hold several plots. Its requires, a
// GOAL at the call: every key of m is a plot of p, and p.id() == a.id(). Verus compares the
// resulting maps with an `insert` chain by itself.
proof fn r2_clear_two(tracked a: &mut GhostMapAuth<nat, u32>, tracked p: &mut GhostSubmap<nat, u32>)
    requires
        old(p).id() == old(a).id(),
        old(p)@.contains_key(0),
        old(p)@.contains_key(1),
    ensures
        final(p)@ == old(p)@.insert(0, 0).insert(1, 0),
        final(a)@ == old(a)@.insert(0, 0).insert(1, 0),
{
    p.update(a, map![0nat => 0u32, 1nat => 0u32]);  // ◀ R2
    // ? p.update(a, map![5nat => 0u32]);
}

// R3 · `let tracked q = p.split(ks);` on a `&mut GhostSubmap` changes the CONTEXT: q is a new
// patch with p's id that owns exactly the plots ks (q@ == old(p)@.restrict(ks)), and p keeps the
// rest (p@ == old(p)@.remove_keys(ks)). Its requires, a GOAL, is ks <= p@.dom(): only plots p
// owns can be split off, once. There is no step: without the call there is no q.
proof fn r3_hand_off(tracked p: &mut GhostSubmap<nat, u32>) -> (tracked q: GhostSubmap<nat, u32>)
    requires
        old(p)@.contains_key(0),
        old(p)@.contains_key(1),
    ensures
        q.id() == old(p).id(),
        q@.dom() == set![0nat, 1nat],
        !final(p)@.contains_key(1),
{
    let tracked q = p.split(set![0nat, 1nat]);
    // ? assert(q@ == old(p)@.restrict(set![0nat, 1nat]));
    // ? assert(p@ == old(p)@.remove_keys(set![0nat, 1nat]));
    // ? let tracked again = p.split(set![1nat]);
    q
}

// R4 · `p.combine(q);` changes the CONTEXT: q's plots join p, p@ == old(p)@.union_prefer_right(q@),
// and q is used up. It also says the two had no plot in common (old(p)@.dom().disjoint(q@.dom())):
// two patches of one map never own the same plot. Its requires, a GOAL, is p.id() == q.id().
// Leaving q unused is no error by itself; the ensures that wants it back is what fails.
proof fn r4_take_back(tracked p: &mut GhostSubmap<nat, u32>, tracked q: GhostSubmap<nat, u32>)
    requires
        old(p).id() == q.id(),
    ensures
        final(p)@ == old(p)@.union_prefer_right(q@),
{
    // ? assert(!q@.contains_key(0) || !old(p)@.contains_key(0));
    p.combine(q);  // ◀ R4
    // ? assert(old(p)@.dom().disjoint(q@.dom()));
}

// R5 · a loop that changes a tracked `&mut` patch keeps it alive only through the invariant (the
// GOAL LIST of R2 in M037). In the body p@ is the current map and old(p)@ the map at entry. The
// function's requires are not known inside (loop isolation), and every fact about p must be
// restated: the id equality the update needs, that p keeps its plots, the requires about the
// plots still to come, and the plots done so far.
fn r5_clear_first(
    Tracked(a): Tracked<&mut GhostMapAuth<nat, u32>>,
    Tracked(p): Tracked<&mut GhostSubmap<nat, u32>>,
    n: usize,
)
    requires
        old(p).id() == old(a).id(),
        forall|k: nat| k < n ==> old(p)@.contains_key(k),
    ensures
        final(p)@.dom() == old(p)@.dom(),
        forall|k: nat| k < n ==> final(p)@[k] == 0,
{
    for i in 0..n
        invariant
            p.id() == a.id(),  // ◀ R5
            p@.dom() == old(p)@.dom(),  // ◀ R5
            forall|k: nat| k < n ==> old(p)@.contains_key(k),  // ◀ R5
            forall|k: nat| k < i ==> p@[k] == 0,  // ◀ R5
    {
        // ? assert(old(p).id() == old(a).id());
        proof { p.update(a, map![i as nat => 0u32]); }
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 through Tracked fields: clear plot i of a garden. agree (R1) gives the bound for
// the Vec write; the update (R2) gets the authority from `g.ledger.borrow_mut()`; then the exec
// count follows, so ok() holds again. The patch is a `&mut` borrow and stays the caller's.
fn w1_clear_plot(g: &mut Garden, Tracked(p): Tracked<&mut GhostSubmap<nat, u32>>, i: usize)
    requires
        ok(old(g)),
        old(p).id() == old(g).ledger@.id(),
        old(p)@.contains_key(i as nat),
    ensures
        ok(final(g)),
        final(g).ledger@.id() == old(g).ledger@.id(),
        final(p).id() == old(p).id(),
        final(p)@ == old(p)@.insert(i as nat, 0),
{
    proof { p.agree(g.ledger.borrow()); }
    assert(g.ledger@@.contains_key(i as nat));  // ◀ W1
    proof { p.update(g.ledger.borrow_mut(), map![i as nat => 0u32]); }  // ◀ W1
    g.plants.set(i, 0);
}

// W2 · R3 + R4 on one patch: lend plot 0 out and take it back. The whole patch is as before.
proof fn w2_lend_back(tracked p: &mut GhostSubmap<nat, u32>)
    requires
        old(p)@.contains_key(0),
    ensures
        final(p)@ == old(p)@,
{
    let tracked q = p.split(set![0nat]);
    // ? assert(!p@.contains_key(0));
    p.combine(q);  // ◀ W2
}

// W3 · W1 twice on one borrowed patch: `Tracked(p)` lends the caller's `&mut` again on each call,
// so p is still usable afterwards, and each call's ensures describes the next p@.
fn w3_clear_two(g: &mut Garden, Tracked(p): Tracked<&mut GhostSubmap<nat, u32>>)
    requires
        ok(old(g)),
        old(p).id() == old(g).ledger@.id(),
        old(p)@.contains_key(0),
        old(p)@.contains_key(2),
    ensures
        ok(final(g)),
        final(p)@ == old(p)@.insert(0, 0).insert(2, 0),
{
    w1_clear_plot(g, Tracked(p), 0);
    w1_clear_plot(g, Tracked(p), 2);  // ◀ W3
    // ? w1_clear_plot(g, Tracked(p), 7);
}

} // verus!
