/* Guide for H089 (Buffer pool refines a page map).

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
  - From a terminal: `tools/check-file verus/hard/13_storage_engines/H089_buffer_pool_refines_page_map/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H089` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a cafe with a ghost tab, no
buffer pool).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, structs, Vec and v@,
v.set, spec fn, proof fn, forall, match on Option), M165's struct update `T { f: x, ..t }`, and
&mut self methods with old(self) / final(self).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A cafe with 3 tables and guests numbered 0..5. A taken Table seats `guest`, who has run up
// `bill` so far.
#[derive(Clone, Copy)]
struct Table {
    taken: bool,
    guest: u8,
    bill: u32,
}

// seated(ts, g): some taken table of ts seats guest g. An exists: proving it needs a table
// that does (a witness).
spec fn seated(ts: Seq<Table>, g: u8) -> bool {
    exists|k: int| 0 <= k < ts.len() && (#[trigger] ts[k]).taken && ts[k].guest == g
}

// tab: what each guest owes, as a ghost map (spec-only state, never compiled).
struct Cafe {
    tables: Vec<Table>,
    tab: Ghost<Map<u8, u32>>,
}

// ==== Part R ==================================================================================

// R1 · an `exists` as a GOAL (seated(…) in an ensures) is proved only from a term in view that
// has the property: the verifier does not search for a witness. After ts.set(k, x) no term
// ts[k] exists yet; any assert that mentions it supplies the witness.
fn r1_seat(ts: &mut Vec<Table>, k: usize, g: u8)
    requires
        k < old(ts).len(),
    ensures
        seated(final(ts)@, g),
{
    ts.set(k, Table { taken: true, guest: g, bill: 0 });
    assert(ts[k as int].taken);  // ◀ R1
}

// R2 · a `Ghost<Map<K, V>>` field changes the CONTEXT. Build the map in a `let ghost` with
// Map::empty() and .insert(k, v) calls: each insert adds k to the domain with value v, and the
// solver then proves a domain stated with forall (`dom().contains(g) <==> g < 3`) by itself.
// Update the field with `c.tab = Ghost(c.tab@.insert(g, v));`: afterwards c.tab@[g] == v, every
// other key keeps its value, and the domain gains g.
fn r2_open() -> (c: Cafe)
    ensures
        forall|g: u8| c.tab@.dom().contains(g) <==> g < 3,
        forall|g: u8| g < 3 ==> c.tab@[g] == 0,
{
    let ghost mut m = Map::<u8, u32>::empty().insert(0, 0).insert(1, 0);
    // ? assert(m.dom().contains(1u8));
    proof { m = m.insert(2, 0); }  // ◀ R2
    Cafe { tables: Vec::new(), tab: Ghost(m) }
}

fn r2_charge(c: &mut Cafe, g: u8, v: u32)
    requires
        forall|h: u8| old(c).tab@.dom().contains(h) <==> h < 3,
        g < 3,
    ensures
        forall|h: u8| final(c).tab@.dom().contains(h) <==> h < 3,
        final(c).tab@[g] == v,
        forall|h: u8| h != g ==> final(c).tab@[h] == old(c).tab@[h],
{
    c.tab = Ghost(c.tab@.insert(g, v));  // ◀ R2
}

// R3 · after ts.set(k, x), the fact "every other entry is unchanged" changes the CONTEXT only at
// NEW entries: Verus learns ts[j] == old(ts)[j] when a term ts[j] appears. A witness of
// seated(old(ts)@, g) is an OLD entry old(ts)[j], so it does not reach ts. An assert of the
// same fact with the old entry as its #[trigger] carries the witness across.
fn r3_keep(ts: &mut Vec<Table>, k: usize, g: u8)
    requires
        k < old(ts).len(),
        seated(old(ts)@, g),
        !(old(ts)[k as int].taken && old(ts)[k as int].guest == g),
    ensures
        seated(final(ts)@, g),
{
    let t = ts[k];
    ts.set(k, Table { taken: false, ..t });
    // ? assert(seated(ts@, g));
    assert(forall|j: int| 0 <= j < ts.len() && j != k ==> #[trigger] old(ts)[j] == ts[j]);  // ◀ R3
}

// R4 · a lemma whose `ensures` is a forall changes the CONTEXT for every key at once. Its
// requires (the sequences agree off index k) is proved at the call from set's facts; inside the
// lemma that forall fires on either side, so R3's witness moves both ways with an empty body.
// Call it in proof { } right after the change.
proof fn r4_moves(a: Seq<Table>, b: Seq<Table>, k: int)
    requires
        a.len() == 3,
        b.len() == 3,
        0 <= k < 3,
        forall|j: int| 0 <= j < 3 && j != k ==> a[j] == b[j],
    ensures
        forall|g: u8|
            !(a[k].taken && a[k].guest == g) && !(b[k].taken && b[k].guest == g) ==> (seated(a, g) <==> seated(b, g)),
        b[k].taken ==> seated(b, b[k].guest),
{
}

fn r4_clear(ts: &mut Vec<Table>, k: usize)
    requires
        old(ts).len() == 3,
        k < 3,
    ensures
        forall|g: u8| !(old(ts)[k as int].taken && old(ts)[k as int].guest == g)
            ==> (seated(old(ts)@, g) <==> seated(final(ts)@, g)),
{
    let t = ts[k];
    ts.set(k, Table { taken: false, ..t });
    proof { r4_moves(old(ts)@, ts@, k as int); }  // ◀ R4
}

// R5 · a search loop with an early `return Some(i)` changes the GOAL LIST: the return proves the
// ensures right there, and the `None` after the loop proves it from the invariant at i = 3. So
// the invariant says "no table before i matches", and restates the length (loop isolation).
fn r5_free(ts: &Vec<Table>) -> (r: Option<usize>)
    requires
        ts.len() == 3,
    ensures
        r matches Some(k) ==> k < 3 && !ts[k as int].taken,
        r is None ==> forall|k: int| 0 <= k < 3 ==> ts[k].taken,
{
    for i in 0..3
        invariant
            ts.len() == 3,  // ◀ R5
            forall|k: int| 0 <= k < i ==> ts[k].taken,  // ◀ R5
    {
        if !ts[i].taken {
            return Some(i);
        }
    }
    None
}

// R6 · a call `self.m(…)` on &mut self changes the CONTEXT: afterwards the caller knows about
// self only what m's ensures say about final(self). So a chain of calls works only if each
// ensures keeps what the later code needs, including "every other table is unchanged".
impl Cafe {
    fn r6_clear(&mut self, k: usize)
        requires
            old(self).tables.len() == 3,
            k < 3,
        ensures
            final(self).tables.len() == 3,
            !final(self).tables[k as int].taken,
            forall|j: int| 0 <= j < 3 && j != k ==> final(self).tables[j] == old(self).tables[j],  // ◀ R6
    {
        let t = self.tables[k];
        self.tables.set(k, Table { taken: false, ..t });
    }

    fn r6_clear_two(&mut self, k: usize, j: usize)
        requires
            old(self).tables.len() == 3,
            k < 3,
            j < 3,
        ensures
            !final(self).tables[k as int].taken,
            !final(self).tables[j as int].taken,
    {
        self.r6_clear(k);
        // ? assert(self.tables.len() == 3);
        self.r6_clear(j);
    }
}

// ==== Part W ==================================================================================

impl Cafe {
    // ok(): the cafe's invariant. 3 tables; a taken table seats a guest < 6; two taken tables
    // seat different guests; a taken table's bill is the guest's tab; a guest < 6 who is not
    // seated owes nothing.
    spec fn ok(&self) -> bool {
        &&& self.tables.len() == 3
        &&& forall|k: int| 0 <= k < 3 && (#[trigger] self.tables[k]).taken ==> self.tables[k].guest < 6
        &&& forall|i: int, j: int| 0 <= i < 3 && 0 <= j < 3 && i != j && (#[trigger] self.tables[i]).taken && (#[trigger] self.tables[j]).taken ==> self.tables[i].guest != self.tables[j].guest  // ◀ W2
        &&& forall|k: int| 0 <= k < 3 && (#[trigger] self.tables[k]).taken ==> self.tab@[self.tables[k].guest] == self.tables[k].bill
        &&& forall|g: u8| g < 6 && !seated(self.tables@, g) ==> #[trigger] self.tab@[g] == 0
    }

    // W1 · R2 + R4: the guest at table k pays and leaves. ok's last conjunct then asks the guest's
    // tab to be 0, so the invariant forces the payment; the lemma call (R4) handles every other
    // guest.
    fn w1_leave(&mut self, k: usize)
        requires
            old(self).ok(),
            k < 3,
            old(self).tables[k as int].taken,
        ensures
            final(self).ok(),
            !final(self).tables[k as int].taken,
    {
        let t = self.tables[k];
        self.tables.set(k, Table { taken: false, ..t });
        self.tab = Ghost(self.tab@.insert(t.guest, 0));  // ◀ W1
        proof { r4_moves(old(self).tables@, self.tables@, k as int); }  // ◀ W1
    }

    // W2 · R2 + R4: set table k's bill and the guest's tab together. The tab update is R2; the
    // lemma call is R4 (table k still seats the same guest, so its part 2 keeps them seated). The
    // "different guests" conjunct of ok is what keeps every OTHER table's bill equal to its tab.
    fn w2_charge(&mut self, k: usize, amt: u32)
        requires
            old(self).ok(),
            k < 3,
            old(self).tables[k as int].taken,
        ensures
            final(self).ok(),
            final(self).tab@ == old(self).tab@.insert(old(self).tables[k as int].guest, amt),
    {
        let t = self.tables[k];
        self.tables.set(k, Table { bill: amt, ..t });
        self.tab = Ghost(self.tab@.insert(t.guest, amt));  // ◀ W2
        proof { r4_moves(old(self).tables@, self.tables@, k as int); }  // ◀ W2
    }
}

} // verus!
