/* Guide for M192 (KV block pool).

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
  - From a terminal: `tools/check-file verus/medium/16_ml_llm_systems/M192_kv_block_pool/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M192` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, copy solution.rs (or your finished problem.rs) outside the repo,
    e.g. to /tmp/m192.rs, delete that step there and run `tools/check-file /tmp/m192.rs`: it
    verifies any .rs file with the learner's settings, without the frozen-spec check.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a car park: its open bays stand
in for a list of free ids, the ghost set of parked bays for the ids handed out).
Assumed: Verus basics (fn, requires/ensures, u32/u64, Vec and v@, spec fn, proof fn, if/else),
`for` loops that build a Vec with push (M037), structs with `&mut self` methods, old/final.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A car park with bays 0 .. cap - 1. `open` lists the open bays, in any order. `parked` is ghost
// state: the set of bays with a car in them. inv says every listed bay exists (is below cap) and
// every bay below cap that has no car is listed.
struct Lot {
    open: Vec<u32>,
    cap: u32,
    parked: Ghost<Set<nat>>,
}

impl Lot {
    spec fn inv(&self) -> bool {
        &&& forall|i: int| 0 <= i < self.open.len() ==> self.open[i] < self.cap
        &&& forall|x: u32| x < self.cap && !self.parked@.contains(x as nat) ==> self.open@.contains(x)
    }
}

// ==== Part R ==================================================================================

// R1 · a GOAL `s.contains(x)` is an exists: `exists|i: int| 0 <= i < s.len() && s[i] == x`. The
// verifier does not search for the index. `assert(s[k] == x);` at the right k names the entry,
// and then the goal is proved. Here seat numbers start at 100: entry i is seat i + 100.
proof fn r1_seat_listed(s: Seq<u32>, x: u32)
    requires
        forall|i: int| 0 <= i < s.len() ==> s[i] == i + 100,
        100 <= x < 100 + s.len(),
    ensures
        s.contains(x),
{
    // ? assert(s.contains(x));
    assert(s[x - 100] == x);  // ◀ R1
}

// R2 · a KNOWN `s.contains(x)` (from requires, an invariant, a struct invariant) is used with
// `let j = choose|j: int| 0 <= j < s.len() && s[j] == x;`: j is an index with that property, and
// nothing else is known about it. To show that x is still listed in a changed list, name the
// same entry there (R1).
proof fn r2_still_listed(s: Seq<u32>, x: u32, y: u32)
    requires
        s.contains(x),
    ensures
        s.push(y).contains(x),
{
    // ? assert(s.push(y).contains(x));
    let j = choose|j: int| 0 <= j < s.len() && s[j] == x;
    assert(s.push(y)[j] == x);  // ◀ R2
}

// R3 · `assert forall|x| P(x) implies Q(x) by { … }` changes the CONTEXT: it proves Q(x) for an
// arbitrary x with P(x), using the `by { }` body, then the forall is known. A forall goal whose every
// instance needs its own witness (R1) is proved this way: the witness is a formula in x. Here
// entry i is 2 * i, so every even x below 2 * n is listed, at index x / 2.
proof fn r3_evens_listed(s: Seq<u32>, n: u32)
    requires
        s.len() == n,
        forall|i: int| 0 <= i < n ==> s[i] == 2 * i,
    ensures
        forall|x: u32| x < 2 * n && x % 2 == 0 ==> s.contains(x),
{
    // ? assert forall|x: u32| x < 2 * n && x % 2 == 0 implies s.contains(x) by { }
    assert forall|x: u32| x < 2 * n && x % 2 == 0 implies s.contains(x) by { assert(s[(x / 2) as int] == x); }  // ◀ R3
}

// R4 · a `Ghost<Set<nat>>` field is updated in a proof block: `proof { self.g@ = self.g@.insert(v); }`.
// It changes the CONTEXT: afterwards self.g@ is the new set. It costs nothing at run time, and
// the exec fields are untouched. Without the update, the ghost field keeps its old value.
impl Lot {
    fn r4_note_car(&mut self, x: u32)
        ensures
            final(self).parked@ == old(self).parked@.insert(x as nat),
            final(self).open@ == old(self).open@,
    {
        proof { self.parked@ = self.parked@.insert(x as nat); }  // ◀ R4
    }
}

// R5 · an explicit struct invariant on a `&mut self` method: `requires old(self).inv()` puts it
// in the CONTEXT at the start, and `ensures final(self).inv()` adds it to the GOAL LIST at every
// return. Nothing carries it over by itself: without the requires, nothing is known about the
// fields and the ensures fails even when the body changes nothing it mentions.
impl Lot {
    fn r5_car_arrives(&mut self, x: u32)
        requires
            old(self).inv(),  // ◀ R5
        ensures
            final(self).inv(),
            final(self).parked@ == old(self).parked@.insert(x as nat),
    {
        proof { self.parked@ = self.parked@.insert(x as nat); }
    }
}

// R6 · Set sizes after insert and remove are automatic, given membership: with !s.contains(x),
// s.insert(x).len() == s.len() + 1; with s.contains(x), s.remove(x).len() == s.len() - 1. Without
// the membership fact neither is known (an insert of an element already present changes nothing).
proof fn r6_one_more(s: Set<nat>, x: nat)
    requires
        !s.contains(x),  // ◀ R6
    ensures
        s.insert(x).len() == s.len() + 1,
{
    // ? assert(s.insert(x).remove(x).len() == s.len());
}

// ==== Part W ==================================================================================

// W1 · loop + R3: list bays 0 .. cap - 1 in DESCENDING order (entry k is cap - 1 - k), then prove
// that every bay is listed. The loop's invariant pins every entry pushed so far; after the loop,
// one assert forall names the witness for bay x: the index where x sits in this order.
fn w1_list_desc(cap: u32) -> (v: Vec<u32>)
    ensures
        v.len() == cap,
        forall|x: u32| x < cap ==> v@.contains(x),
{
    let mut v: Vec<u32> = Vec::new();
    for i in 0..cap
        invariant
            v.len() == i,
            forall|k: int| 0 <= k < i ==> v[k] == cap - 1 - k,  // ◀ W1
    {
        v.push(cap - 1 - i);
    }
    assert forall|x: u32| x < cap implies v@.contains(x) by { assert(v[cap - 1 - x] == x); }  // ◀ W1
    v
}

// W2 · R2 + R3 + R4 + R5: a car takes the last listed bay. Pop it, record it as parked (R4), and
// give inv back (R5). The cover part of inv is a forall over bays (R3): a bay y with no car now
// had no car before, so inv listed it at some index j (R2, choose). j is not the popped position
// (that bay is parked now), so the same entry still lists y.
impl Lot {
    fn w2_take_last(&mut self) -> (x: u32)
        requires
            old(self).inv(),
            old(self).open.len() > 0,
        ensures
            final(self).inv(),
            final(self).parked@ == old(self).parked@.insert(x as nat),
    {
        let ghost before = self.open@;
        let x = self.open.pop().unwrap();
        proof { self.parked@ = self.parked@.insert(x as nat); }  // ◀ W2
        assert forall|y: u32| y < self.cap && !self.parked@.contains(y as nat) implies self.open@.contains(y) by {
            let j = choose|j: int| 0 <= j < before.len() && before[j] == y;
            assert(self.open@[j] == y);  // ◀ W2
        }
        x
    }
}

} // verus!
