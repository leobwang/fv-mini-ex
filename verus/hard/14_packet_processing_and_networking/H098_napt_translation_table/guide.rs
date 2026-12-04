/* Guide for H098 (NAPT translation table).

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
  - From a terminal: `tools/check-file verus/hard/14_packet_processing_and_networking/H098_napt_translation_table/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H098` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no endpoints, no ports, no
translation table).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, structs, Vec and v@,
Seq and Map, spec fn, proof fn, proof { } blocks, assert forall, &mut self with old/final),
use_type_invariant (E089) and writing inv (E090).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// R1, R2, R7, R8 and W1 work on a parking garage with 100 spaces, the struct Garage below: cars
// holds the licence plates of the parked cars, free counts the empty spaces. Its type invariant:
// the parked cars and the free spaces add up to 100, and no plate is parked twice.
// R3–R6 work on a price list: a Seq of (item, price) lines, read as a Map from item to price by
// prices(s). It folds from the front, so a later line for the same item overrides an earlier one.
pub struct Garage {
    cars: Vec<u64>,
    free: u32,
}

pub open spec fn prices(s: Seq<(u8, u64)>) -> Map<u8, u64>
    decreases s.len(),
{
    if s.len() == 0 {
        Map::empty()
    } else {
        prices(s.drop_last()).insert(s.last().0, s.last().1)
    }
}

// ==== Part R ==================================================================================

impl Garage {
    // R1 · `#[verifier::type_invariant] spec fn inv(self) -> bool` changes the GOAL LIST: every
    // struct literal adds the goal "inv holds of the new value" (the probe: 99 free spaces and no
    // car break the count). In exchange, a method may ask for inv of any existing Garage (R2):
    // each conjunct is a fact the methods can use. Commenting out the count conjunct takes that
    // fact away from r2_is_full.
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        &&& self.cars.len() + self.free == 100  // ◀ R1
        &&& forall|i: int, j: int| 0 <= i < j < self.cars.len() ==> self.cars[i] != self.cars[j]
    }

    fn r1_open() -> (g: Garage)
        ensures
            g.cars.len() == 0,
    {
        // ? let bad = Garage { cars: Vec::new(), free: 99 };
        Garage { cars: Vec::new(), free: 100 }
    }

    // R2 · `proof { use_type_invariant(self); }` changes the CONTEXT: inv of self is known from
    // here on. Before it, nothing about self's fields is known (the probe). For a `&mut self`,
    // write `use_type_invariant(&*self)`.
    fn r2_is_full(&self) -> (r: bool)
        ensures
            r == (self.cars.len() == 100),
    {
        // ? assert(self.cars.len() + self.free == 100);
        proof { use_type_invariant(self); }  // ◀ R2
        self.free == 0
    }
}

// R3 · `assert(s.push(x).drop_last() =~= s);` changes the CONTEXT. prices unfolds one step by
// itself, but prices(s.push(x)) unfolds to prices(s.push(x).drop_last()), and the verifier does
// not see that this Seq is s until `=~=` makes it compare them element by element.
proof fn r3_push(s: Seq<(u8, u64)>, x: (u8, u64))
    ensures
        prices(s.push(x)) == prices(s).insert(x.0, x.1),
{
    assert(s.push(x).drop_last() =~= s);  // ◀ R3
}

// R4 · an induction lemma over drop_last changes the CONTEXT twice. The recursive call on
// t = s.drop_last() gives the ensures for t (the induction hypothesis). Its facts are about t[i],
// and an entry of t is matched with the same entry of s only when a term asks for it:
// `assert(t[i] == s[i]);` for i below t.len(). The last line of s needs neither.
proof fn r4_listed(s: Seq<(u8, u64)>)
    ensures
        forall|i: int| 0 <= i < s.len() ==> prices(s).contains_key((#[trigger] s[i]).0),
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        r4_listed(t);  // ◀ R4
        assert forall|i: int| 0 <= i < s.len() implies prices(s).contains_key((#[trigger] s[i]).0) by {
            if i < t.len() {
                assert(t[i] == s[i]);  // ◀ R4
            }
        }
    }
}

// R5 · an `exists` in the ensures of a recursive call is usable only when its `forall` fires:
// the call below promises, for each k with `prices(t).contains_key(k)`, a line of t with item
// k. That trigger term must appear. So for a key other than the last line's item, assert that
// the shorter Map contains it; the `exists` then gives the line, and it is a line of s too. It
// changes the CONTEXT.
proof fn r5_from_list(s: Seq<(u8, u64)>)
    ensures
        forall|k: u8| #[trigger] prices(s).contains_key(k) ==> exists|i: int| 0 <= i < s.len() && s[i].0 == k,
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        r5_from_list(t);
        assert forall|k: u8| #[trigger] prices(s).contains_key(k) implies exists|i: int| 0 <= i < s.len() && s[i].0 == k by {
            if k != s.last().0 {
                assert(prices(t).contains_key(k));  // ◀ R5
            }
        }
    }
}

// R6 · m.len() (the number of keys) by induction. An insert adds at most one key, and exactly one
// when the key is fresh (the probe: known without help). So the recursive call alone gives
// "at most one key per line". "Exactly one key per line" also needs the last line's item to be
// fresh in the shorter Map, a fact about all of t's lines (R5's kind), passed to this step.
proof fn r6_count(s: Seq<(u8, u64)>)
    ensures
        prices(s).len() <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        // ? assert(!prices(s.drop_last()).contains_key(s.last().0) ==> prices(s).len() == prices(s.drop_last()).len() + 1);
        r6_count(s.drop_last());  // ◀ R6
    }
}

impl Garage {
    // R7 · a scan that returns at the first match keeps the invariant "nothing before i
    // matches". After the loop i is the length, so the invariant is the not-found ensures. It
    // changes the GOAL LIST (kept by the body, used after the loop).
    fn r7_find(&self, plate: u64) -> (r: Option<usize>)
        ensures
            r matches Some(i) ==> i < self.cars.len() && self.cars[i as int] == plate,
            r is None ==> forall|i: int| 0 <= i < self.cars.len() ==> self.cars[i] != plate,
    {
        let mut i: usize = 0;
        while i < self.cars.len()
            invariant
                i <= self.cars.len(),
                forall|j: int| 0 <= j < i ==> self.cars[j] != plate,  // ◀ R7
            decreases self.cars.len() - i,
        {
            if self.cars[i] == plate {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    // R8 · `self.cars.push(x)` is refused on a struct with a type invariant (the probe: Verus
    // stops before verifying). push could panic halfway and leave inv broken, so Verus passes a
    // &mut to such a field only to a callee marked no_unwind, and Vec::push is not one. Take the
    // whole struct out instead: swap self with a valid
    // placeholder, destructure the old value into locals, change them, and rebuild self with one
    // literal. That literal adds the GOAL inv of the new fields, checked once (R1). Without the
    // rebuild, self keeps the placeholder.
    fn r8_park(&mut self, plate: u64)
        requires
            old(self).free > 0,
            forall|i: int| 0 <= i < old(self).cars.len() ==> old(self).cars[i] != plate,
        ensures
            final(self).cars@ == old(self).cars@.push(plate),
    {
        proof { use_type_invariant(&*self); }
        // ? self.cars.push(plate);
        let mut tmp = Garage::r1_open();
        std::mem::swap(self, &mut tmp);
        let Garage { mut cars, free } = tmp;
        cars.push(plate);
        *self = Garage { cars, free: free - 1 };  // ◀ R8
    }
}

// ==== Part W ==================================================================================

impl Garage {
    // W1 · R2 + R7: the space of a plate, as an exact answer. "Some(i) exactly when space i holds
    // the plate" has two directions. The scan gives "the found space holds it". "No OTHER space
    // holds it" is injectivity: it comes only from inv's no-plate-twice conjunct, so the step
    // asks for inv. Without it, a second space with the same plate could exist.
    fn w1_space(&self, plate: u64) -> (r: Option<usize>)
        ensures
            forall|i: usize| r == Some(i) <==> (i < self.cars.len() && self.cars[i as int] == plate),
    {
        proof { use_type_invariant(self); }  // ◀ W1
        self.r7_find(plate)
    }
}

} // verus!
