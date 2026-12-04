/* Guide for M082 (PPtr stack with a tracked permission map).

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
  - From a terminal: `tools/check-file verus/medium/06_heap_data_structures/M082_pptr_stack_tracked_map/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M082` runs every experiment and
    prints what it says. check-file takes only problem.rs, solution.rs or guide.rs (it refuses a
    renamed copy such as x1.rs): to try a SKELETON checkpoint in problem.rs, edit problem.rs in
    place, save, and undo afterwards. On problem.rs, check-file runs `./check -v verus M082`,
    which prints all of Verus's output; the plain `./check verus M082` prints only its last 25
    lines, so with several errors the first ones are cut off.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a jar is replaced in place:
no links between cells, nothing added at or removed from the end).
Assumed: Verus basics (fn, requires/ensures, spec fn, &mut with old/final, Seq push/update,
Map dom/index, forall with #[trigger], assert forall … implies … by), and E095: PPtr,
PointsTo, PPtr::new, borrow, into_inner, Tracked(..) permissions.
*/
use vstd::prelude::*;
use vstd::simple_pptr::{PPtr, PointsTo};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A shelf of jars. Each jar is a heap cell (a PPtr<Jar>) holding a bean count. The shelf has an
// exec label, a ghost sequence `jars` of the jar pointers (by slot, from slot 0), and a tracked
// map `owns` from a slot number k: nat to the permission for that slot's jar. jar_ok(k): the map
// holds slot k, that permission is for jars[k], and the jar holds a value. all_ok: jar_ok at every
// slot of jars. The forall's trigger is `self.jar_ok(i)`: a term about one particular shelf value.
struct Jar {
    beans: u32,
}

struct Shelf {
    label: u32,
    jars: Ghost<Seq<PPtr<Jar>>>,
    owns: Tracked<Map<nat, PointsTo<Jar>>>,
}

impl Shelf {
    spec fn jar_ok(&self, k: nat) -> bool {
        &&& self.owns@.dom().contains(k)
        &&& self.owns@[k].pptr() == self.jars@[k as int]
        &&& self.owns@[k].is_init()
    }

    spec fn all_ok(&self) -> bool {
        forall|i: nat| i < self.jars@.len() ==> #[trigger] self.jar_ok(i)
    }

    // ==== Part R ==============================================================================

    // R1 · `self.owns.borrow_mut().tracked_insert(k, pj);` inside `proof { }` changes the
    // CONTEXT: afterwards self.owns@ is the old map with k mapped to pj (an old entry at k is
    // replaced). pj is a tracked value, so it moves into the map: it cannot be used afterwards.
    // `borrow_mut()` lends the map inside the Tracked field as `&mut`.
    fn r1_shelve(&mut self, k: u32, b: u32) -> (q: PPtr<Jar>)
        ensures
            final(self).owns@.dom().contains(k as nat),
            final(self).owns@[k as nat].pptr() == q,
            final(self).owns@[k as nat].value().beans == b,
    {
        let (q, Tracked(pj)) = PPtr::new(Jar { beans: b });
        proof {
            self.owns.borrow_mut().tracked_insert(k as nat, pj);  // ◀ R1
        }
        // ? assert(self.owns@ == old(self).owns@.insert(k as nat, pj));
        q
    }

    // R2 · `let tracked pj = self.owns.borrow_mut().tracked_remove(k);` adds the GOAL that the map
    // holds k, then changes the CONTEXT: pj is the old entry at k (owned, so it can be given away,
    // to into_inner say), and self.owns@ is the old map without k. tracked_insert has no goal;
    // tracked_remove has this one.
    fn r2_unshelve(&mut self, k: u32, q: PPtr<Jar>) -> (b: u32)
        requires
            old(self).owns@.dom().contains(k as nat),  // ◀ R2
            old(self).owns@[k as nat].pptr() == q,
            old(self).owns@[k as nat].is_init(),
        ensures
            b == old(self).owns@[k as nat].value().beans,
            !final(self).owns@.dom().contains(k as nat),
    {
        let tracked pj = self.owns.borrow_mut().tracked_remove(k as nat);
        // ? assert(pj == old(self).owns@[k as nat]);
        let jar = q.into_inner(Tracked(pj));
        jar.beans
    }

    // R3 · `self.jars@ = e;` inside `proof { }` changes the CONTEXT: a Ghost field is assigned
    // in ghost code (no exec code runs), and afterwards self.jars@ == e. Ghost state changes only
    // when a line says so: allocating a jar does not add it to jars.
    fn r3_note(&mut self, q: PPtr<Jar>)
        ensures
            final(self).jars@ == old(self).jars@.push(q),
    {
        proof {
            self.jars@ = self.jars@.push(q);  // ◀ R3
        }
    }

    // R4 · `assert(self.jar_ok(k));` changes the CONTEXT. all_ok is a forall whose trigger is
    // self.jar_ok(i): it is used only at slots where that term appears. A call that needs a fact
    // about slot k (here: the map holds k) does not mention jar_ok(k), so the forall stays
    // unused. The assert names the term: the forall fires at k, and the three facts of jar_ok(k)
    // become known.
    fn r4_empty_jar(&mut self, k: u32, q: PPtr<Jar>) -> (b: u32)
        requires
            old(self).all_ok(),
            k < old(self).jars@.len(),
            q == old(self).jars@[k as int],
    {
        // ? assert(self.owns@.dom().contains(k as nat));
        assert(self.jar_ok(k as nat));  // ◀ R4
        let tracked pj = self.owns.borrow_mut().tracked_remove(k as nat);
        let jar = q.into_inner(Tracked(pj));
        jar.beans
    }

    // R5 · `assert forall|i: nat| i < n implies #[trigger] self.jar_ok(i) by { assert(old(self).jar_ok(i)); }`
    // changes the CONTEXT. After ANY write to self, even to a field the forall never reads, all_ok
    // of the new self is a new goal: its terms are self.jar_ok(i), while the known forall is about
    // old(self) and fires only at old(self).jar_ok(i). Nothing mentions that term, so the verifier
    // cannot carry the old facts over. The assert forall takes an arbitrary slot i and names the
    // old term inside; jar_ok of the new self then follows (owns and jars did not change).
    fn r5_relabel(&mut self, l: u32)
        requires
            old(self).all_ok(),
        ensures
            final(self).all_ok(),
    {
        self.label = l;
        proof {
            // ? assert(self.owns@ == old(self).owns@);
            assert forall|i: nat| i < self.jars@.len() implies #[trigger] self.jar_ok(i) by {
                assert(old(self).jar_ok(i));  // ◀ R5
            }
        }
    }

    // ==== Part W ==============================================================================

    // W1 · R4 + R2 + R1 + R3 + R5: replace the jar at slot k by a fresh jar holding b, freeing the
    // old one. The old permission comes out of the map (R4 names the fact R2 needs), the new one
    // goes in at the same slot (R1), and jars gets the new pointer at k (R3, with update). Then
    // all_ok is re-proved for the new shelf (R5). Every slot of the new shelf was a slot of the
    // old one, so the old fact can be named at every i: at i != k it gives jar_ok directly, and
    // at k the new map entry does.
    fn w1_replace(&mut self, k: u32, q: PPtr<Jar>, b: u32)
        requires
            old(self).all_ok(),
            k < old(self).jars@.len(),
            q == old(self).jars@[k as int],
        ensures
            final(self).all_ok(),
            final(self).jars@.len() == old(self).jars@.len(),
            final(self).owns@[k as nat].value().beans == b,
    {
        assert(self.jar_ok(k as nat));  // ◀ W1
        let tracked pj_old = self.owns.borrow_mut().tracked_remove(k as nat);
        let _ = q.into_inner(Tracked(pj_old));
        let (q2, Tracked(pj)) = PPtr::new(Jar { beans: b });
        proof {
            self.owns.borrow_mut().tracked_insert(k as nat, pj);
            self.jars@ = self.jars@.update(k as int, q2);
            assert forall|i: nat| i < self.jars@.len() implies #[trigger] self.jar_ok(i) by {
                assert(old(self).jar_ok(i));  // ◀ W1
            }
        }
    }
}

} // verus!
