/* Guide for M256 (O(1) scheduler priority bitmap).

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
  - From a terminal: `./check -v --scratch verus/medium/21_kernel_services/M256_o1_scheduler_bitmap/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M256` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a car park of 32 bays stands
in for the queues, a u32 occupancy word for the bitmap; no tasks, no priorities).
Assumed: Verus basics (fn, requires/ensures, u32/u64, Vec and v@, push, Vec::set, spec fn,
&mut parameters and methods with old/final, forall with #[trigger]), by (bit_vector) with
requires and x.trailing_zeros() (E108).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// bit32(w, k) says bit k of the u32 w is 1, bit 0 the least significant: the u32 version of the
// exercise's bit.
pub open spec fn bit32(w: u32, k: u32) -> bool {
    (w >> k) & 1 == 1
}

// A car park with 32 bays in a row, bay 0 nearest the gate. bays[k] is the plate number of the
// car in bay k, 0 when the bay is free. ok() says: 32 bays, and bit k of taken is 1 exactly when
// bay k holds a car.
pub struct Park {
    pub taken: u32,
    pub bays: Vec<u32>,
}

impl Park {
    pub open spec fn ok(&self) -> bool {
        &&& self.bays.len() == 32
        &&& forall|k: u32| k < 32 ==> (#[trigger] bit32(self.taken, k) <==> self.bays[k as int] != 0)
    }
}

// ==== Part R ==================================================================================

// R1 · `rows[i].push(x)` on a Vec<Vec<u32>> changes the CONTEXT. `rows[i]` adds the goal
// i < rows.len(); then the outer view is the old one with entry i replaced, so row i is the old
// row i with x appended, the number of rows is unchanged, and every other row is unchanged. The
// last two need no step. (shelves: rows of item codes, front first.)
fn r1_stock(shelves: &mut Vec<Vec<u32>>, i: usize, x: u32)
    requires
        i < old(shelves).len(),  // ◀ R1
    ensures
        final(shelves).len() == old(shelves).len(),
        final(shelves)[i as int]@ == old(shelves)[i as int]@.push(x),
        forall|j: int| 0 <= j < old(shelves).len() && j != i ==> final(shelves)[j]@ == old(shelves)[j]@,
{
    shelves[i].push(x);  // ◀ R1
    // ? assert(shelves.len() == old(shelves).len());
    // ? assert(forall|j: int| 0 <= j < shelves.len() && j != i ==> shelves[j]@ == old(shelves)[j]@);
}

// R2 · a forall `by (bit_vector)` about a word with one bit changed changes the CONTEXT: for
// r = w | (1u32 << k), "bit j of r is 1 exactly when j is k or bit j of w is 1" becomes known
// for every j at once. The ordinary solver knows nothing about | or <<. The exec shift adds the
// goal k < 32. Clearing is the same with r = w & !(1u32 << k) (W2).
fn r2_mark(w: u32, k: u32) -> (r: u32)
    requires
        k < 32,  // ◀ R2
    ensures
        forall|j: u32| j < 32 ==> (#[trigger] bit32(r, j) <==> (j == k || bit32(w, j))),
{
    let r = w | (1u32 << k);
    // ? assert(bit32(r, k));
    assert(forall|j: u32| j < 32 ==> (#[trigger] bit32(r, j) == (j == k || bit32(w, j)))) by (bit_vector) requires r == w | (1u32 << k);  // ◀ R2
    r
}

// R3 · `assert forall|q: int| 0 <= q < k implies P(q) by { … }` changes the CONTEXT: inside the
// block q is an arbitrary int with 0 <= q < k, and the block proves P(q); afterwards the forall
// is known. Here the block asserts that bit q of the word is 0 (true by trailing_zeros), and
// that term, bit32(park.taken, q as u32), is the trigger of ok()'s forall, which then gives
// "bay q is free". At k == 32 (an empty word) it says every bay is free.
fn r3_free_below(park: &Park) -> (k: u32)
    requires
        park.ok(),
    ensures
        k <= 32,
        forall|q: int| 0 <= q < k ==> park.bays[q] == 0,
{
    let w = park.taken;
    let k = w.trailing_zeros();
    // ? assert(forall|q: int| 0 <= q < k ==> park.bays[q] == 0);
    assert forall|q: int| 0 <= q < k implies park.bays[q] == 0 by {
        assert(!bit32(w, q as u32));  // ◀ R3
    }
    // ? assert(k == 32 ==> forall|q: int| 0 <= q < 32 ==> park.bays[q] == 0);
    k
}

// R4 · `assert(bit32(w, k));` changes the CONTEXT by naming a trigger term. trailing_zeros' spec
// speaks about the raw term (w >> k) & 1, which does not mention bit32, so ok()'s forall is
// never used at k. The assert is proved by unfolding bit32, and afterwards bit32(park.taken, k) is
// a term: the forall fires there and says bay k holds a car.
fn r4_first_taken(park: &Park) -> (k: u32)
    requires
        park.ok(),
        park.taken != 0,
    ensures
        k < 32,
        park.bays[k as int] != 0,
{
    let w = park.taken;
    let k = w.trailing_zeros();
    // ? assert((w >> k) & 1 == 1);
    // ? assert(park.bays[k as int] != 0);
    assert(bit32(w, k));  // ◀ R4
    k
}

// R5 · `rows[i].remove(0)` changes the GOAL LIST, then the CONTEXT. It adds the goal that row i
// is nonempty. Afterwards the returned value is the old front, and row i is the old row without
// its front, which the verifier equates with subrange(1, len) by itself.
fn r5_take_front(shelves: &mut Vec<Vec<u32>>, i: usize) -> (x: u32)
    requires
        i < old(shelves).len(),
        old(shelves)[i as int].len() > 0,  // ◀ R5
    ensures
        x == old(shelves)[i as int][0],
        final(shelves)[i as int]@ == old(shelves)[i as int]@.subrange(1, old(shelves)[i as int].len() as int),
{
    let x = shelves[i].remove(0);
    // ? assert(shelves[i as int].len() == old(shelves)[i as int].len() - 1);
    x
}

// ==== Part W ==================================================================================

impl Park {
    // W1 · R2 on a struct: park a car in a free bay k. by (bit_vector) reads plain variables
    // only, so the word is named in a local (let w = self.taken) before that assert; Verus
    // rejects a field there. Whether the local comes before or after set does not matter: set
    // does not touch taken. Set the bay, build r with bit k set, prove R2's forall, store r.
    fn w1_park(&mut self, k: usize, plate: u32)
        requires
            old(self).ok(),
            k < 32,
            plate != 0,
        ensures
            final(self).ok(),
            final(self).bays@ == old(self).bays@.update(k as int, plate),
    {
        let w = self.taken;
        self.bays.set(k, plate);
        let r = w | (1u32 << k as u32);
        // ? assert(forall|j: u32| j < 32 ==> (#[trigger] bit32(r, j) == (j == k as u32 || bit32(self.taken, j)))) by (bit_vector) requires r == self.taken | (1u32 << k as u32);
        assert(forall|j: u32| j < 32 ==> (#[trigger] bit32(r, j) == (j == k as u32 || bit32(w, j)))) by (bit_vector) requires r == w | (1u32 << k as u32);  // ◀ W1
        self.taken = r;
    }

    // W2 · R4 + R3 + R2: the car nearest the gate leaves. trailing_zeros finds its bay k; R4's
    // assert gives "bay k holds a car", R3's assert forall gives "every bay below k is free";
    // then free the bay and clear bit k with R2's forall for `& !`. A bay holds one car, so
    // the bit is always cleared.
    fn w2_leave_first(&mut self) -> (k: u32)
        requires
            old(self).ok(),
            old(self).taken != 0,
        ensures
            final(self).ok(),
            k < 32,
            old(self).bays[k as int] != 0,
            forall|q: int| 0 <= q < k ==> old(self).bays[q] == 0,
            final(self).bays@ == old(self).bays@.update(k as int, 0),
    {
        let w = self.taken;
        let k = w.trailing_zeros();
        assert(bit32(w, k));  // ◀ W2
        assert forall|q: int| 0 <= q < k implies self.bays[q] == 0 by {
            assert(!bit32(w, q as u32));  // ◀ W2
        }
        self.bays.set(k as usize, 0);
        let r = w & !(1u32 << k);
        assert(forall|j: u32| j < 32 ==> (#[trigger] bit32(r, j) == (j != k && bit32(w, j)))) by (bit_vector) requires r == w & !(1u32 << k);  // ◀ W2
        self.taken = r;
        k
    }
}

} // verus!
