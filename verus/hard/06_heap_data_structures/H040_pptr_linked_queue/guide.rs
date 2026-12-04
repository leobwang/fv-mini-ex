/* Guide for H040 (Linked queue with head and tail PPtrs).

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
  - From a terminal: `tools/check-file verus/hard/06_heap_data_structures/H040_pptr_linked_queue/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H040` runs every experiment and
    prints what it says. check-file takes only problem.rs, solution.rs or guide.rs (it refuses a
    renamed copy such as x1.rs): to try a SKELETON checkpoint in problem.rs, edit problem.rs in
    place, save, and undo afterwards. On problem.rs, check-file runs `./check -v verus H040`,
    which prints all of Verus's output; the plain `./check verus H040` prints only its last 25
    lines, so with several errors the first ones are cut off.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a string of lamps that grows
at the FRONT: no links between lamps, no exec pointers to either end).
Assumed: Verus basics (fn, requires/ensures, spec fn, proof fn, &mut with old/final, Seq and
Map, forall with #[trigger], assert forall … implies … by), E095 (PPtr, PointsTo, PPtr::new,
borrow, into_inner, Tracked(..) permissions) and M082 (a Tracked<Map<nat, PointsTo<T>>> field,
tracked_insert, tracked_remove, assigning a Ghost field, naming one instance of a forall,
re-proving a forall about self after a write).
*/
use vstd::prelude::*;
use vstd::simple_pptr::{PPtr, PointsTo};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A string of lamps. Each lamp is a heap cell (a PPtr<Lamp>) with a wattage and a colour. The
// strip keeps a ghost sequence `lamps` of the lamp pointers (from position 0) and a tracked map
// `owns` from a position k: nat to the permission for that position's lamp. lamp_ok(k): the map
// holds k, that permission is for lamps[k], and the lamp holds a value. all_ok: lamp_ok at every
// position of lamps.
struct Lamp {
    watts: u32,
    color: u32,
}

struct Strip {
    lamps: Ghost<Seq<PPtr<Lamp>>>,
    owns: Tracked<Map<nat, PointsTo<Lamp>>>,
}

// ==== Part R ==================================================================================

// R1 · `let v = l.take(Tracked(perm));` then `l.put(Tracked(perm), e);`, with
// `perm: &mut PointsTo<T>`, change the CONTEXT: take moves the value out and leaves the cell
// EMPTY (perm.is_init() is now false); put needs an empty cell and fills it with e. Together they
// rewrite a cell in place, keeping its address. (`write` would do it in one call, but only for a
// Copy type; Lamp is not Copy.) A `&mut` permission's ensures restate pptr() and is_init() of
// final(perm): a caller knows only what the ensures say.
fn r1_rewatt(l: PPtr<Lamp>, Tracked(perm): Tracked<&mut PointsTo<Lamp>>, w: u32)
    requires
        old(perm).pptr() == l,
        old(perm).is_init(),
    ensures
        final(perm).pptr() == l,
        final(perm).is_init(),
        final(perm).value().watts == w,
        final(perm).value().color == old(perm).value().color,
{
    let lamp = l.take(Tracked(perm));
    // ? assert(perm.is_init());
    l.put(Tracked(perm), Lamp { watts: w, color: lamp.color });  // ◀ R1
}

impl Strip {
    spec fn lamp_ok(&self, k: nat) -> bool {
        &&& self.owns@.dom().contains(k)
        &&& self.owns@[k].pptr() == self.lamps@[k as int]
        &&& self.owns@[k].is_init()
    }

    spec fn all_ok(&self) -> bool {
        forall|i: nat| i < self.lamps@.len() ==> #[trigger] self.lamp_ok(i)
    }

    // R2 · `self.owns.borrow_mut().tracked_borrow_mut(k)` adds the GOAL that the map holds k,
    // then lends the permission at k as `&mut`, without taking it out of the map: wrapped in
    // Tracked(..) it can be passed to a fn that takes `Tracked<&mut PointsTo<T>>`. Afterwards
    // (CONTEXT) the map is the old map with k mapped to the permission as the callee left it.
    fn r2_rewatt_at(&mut self, k: u32, l: PPtr<Lamp>, w: u32)
        requires
            old(self).owns@.dom().contains(k as nat),  // ◀ R2
            old(self).owns@[k as nat].pptr() == l,
            old(self).owns@[k as nat].is_init(),
        ensures
            final(self).owns@ == old(self).owns@.insert(k as nat, final(self).owns@[k as nat]),
            final(self).owns@[k as nat].value().watts == w,
    {
        r1_rewatt(l, Tracked(self.owns.borrow_mut().tracked_borrow_mut(k as nat)), w);
        // ? assert(self.owns@.dom() == old(self).owns@.dom());
    }
}

// R3 · `m.tracked_map_keys_in_place(key_map)` renames the keys of a tracked map, inside proof
// code. key_map: Map<nat, nat> sends each NEW key to the OLD key whose value it gets; build it
// with `Map::new(Set::range(lo, hi), |i: nat| …)` (new keys lo ..= hi - 1). It adds the GOAL that every
// old key it names is in the map (and that no two new keys name the same old key), then changes
// the CONTEXT: the map's keys are exactly key_map's keys, and m[j] == old m[key_map[j]]. Keys
// that key_map does not name are dropped. Here: shift every key up by one, freeing key 0.
proof fn r3_shift_up(tracked m: &mut Map<nat, PointsTo<Lamp>>, n: nat)
    requires
        forall|i: nat| i < n ==> #[trigger] old(m).dom().contains(i),  // ◀ R3
    ensures
        forall|i: nat| #[trigger] final(m).dom().contains(i) <==> 0 < i <= n,
        forall|i: nat| 0 < i <= n ==> #[trigger] final(m)[i] == old(m)[(i - 1) as nat],
{
    let ghost key_map = Map::<nat, nat>::new(Set::<nat>::range(1, n + 1), |i: nat| (i - 1) as nat);
    m.tracked_map_keys_in_place(key_map);
    // ? assert(m.dom().contains(0));
}

impl Strip {
    // R4 · `assert forall|i: nat| i < n implies #[trigger] self.owns@.dom().contains(i) by { assert(self.lamp_ok(i)); }`
    // changes the CONTEXT: it proves a forall in the shape a callee's requires asks for (here R3's
    // "the map holds every key below n") from a forall of another shape (all_ok, whose trigger is
    // self.lamp_ok(i)). The requires mentions only `dom().contains(i)`, so all_ok never fires by
    // itself; inside the `by` block, name lamp_ok(i) at the arbitrary i.
    fn r4_make_room(&mut self)
        requires
            old(self).all_ok(),
        ensures
            forall|i: nat| 0 < i <= old(self).lamps@.len() ==> #[trigger] final(self).owns@.dom().contains(i),
    {
        proof {
            let ghost n = self.lamps@.len();
            // ? assert(forall|i: nat| i < n ==> #[trigger] self.owns@.dom().contains(i));
            assert forall|i: nat| i < n implies #[trigger] self.owns@.dom().contains(i) by {
                assert(self.lamp_ok(i));  // ◀ R4
            }
            r3_shift_up(self.owns.borrow_mut(), n);
        }
    }

    // ==== Part W ==============================================================================

    // W1 · R4 + R3, then M082's tracked_insert, ghost update and forall re-proof: put a new lamp
    // at position 0 and move every old lamp up one position. The new lamp's permission goes in
    // at key 0, which R3 has just freed. In the re-proof, a position i > 0 of the new strip was
    // position i - 1 of the old one, so that is where the old fact is named; position 0 comes
    // from the insert.
    fn w1_push_front(&mut self, w: u32, c: u32)
        requires
            old(self).all_ok(),
        ensures
            final(self).all_ok(),
            final(self).lamps@.len() == old(self).lamps@.len() + 1,
            final(self).owns@[0].value().watts == w,
    {
        let (l, Tracked(pl)) = PPtr::new(Lamp { watts: w, color: c });
        proof {
            let ghost n = self.lamps@.len();
            assert forall|i: nat| i < n implies #[trigger] self.owns@.dom().contains(i) by {
                assert(self.lamp_ok(i));  // ◀ W1
            }
            r3_shift_up(self.owns.borrow_mut(), n);
            self.owns.borrow_mut().tracked_insert(0, pl);
            self.lamps@ = seq![l] + self.lamps@;
            assert forall|i: nat| i < self.lamps@.len() implies #[trigger] self.lamp_ok(i) by {
                if i > 0 {
                    assert(old(self).lamp_ok((i - 1) as nat));  // ◀ W1
                }
            }
        }
    }
}

} // verus!
