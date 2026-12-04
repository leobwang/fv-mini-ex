/* Guide for M249 (Price ladder with a cached best bid).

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
  - From a terminal: `tools/check-file verus/medium/20_trading_systems/M249_price_ladder_best_bid/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M249` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a table of slots whose
cache is a plain usize with a sentinel, refreshed by an upward scan).
Assumed: Verus basics (fn, requires/ensures, if/else, while loops with invariants, u8/u64/usize,
Vec and v@, struct, Option, spec fn), and `&mut` parameters with old/final (E142).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A row of 10 lamps. level[k] is the brightness of lamp k (0 = off). `low` caches the lowest
// lamp that is on, so a reader need not scan. ok(): level has 10 entries; low == Some(i) means
// lamp i is on and every lamp below i is off; low == None means every lamp is off.
struct Row {
    level: Vec<u8>,
    low: Option<usize>,
}

impl Row {
    spec fn ok(&self) -> bool {
        &&& self.level.len() == 10
        &&& match self.low {
            Some(i) => i < 10 && self.level[i as int] > 0
                && forall|j: int| 0 <= j < i ==> self.level[j] == 0,
            None => forall|j: int| 0 <= j < 10 ==> self.level[j] == 0,
        }
    }
}

// ==== Part R ==================================================================================

// R1 · `self.v.set(k, x)` on a Vec field changes the CONTEXT: afterwards self.v@ is
// old(self).v@.update(k, x), the same length with entry k replaced. It needs k < self.v.len().
// The struct's other fields are not touched: a field the body does not assign keeps its old
// value, so `final(self).low == old(self).low` holds with nothing to write.
impl Row {
    fn r1_set(&mut self, k: usize, x: u8)
        requires
            old(self).level.len() == 10,
            k < 10,
        ensures
            final(self).level@ == old(self).level@.update(k as int, x),
            final(self).low == old(self).low,
    {
        self.level.set(k, x);  // ◀ R1
        // ? assert(self.level.len() == 10);
        // ? assert(self.level[k as int] == x);
    }
}

// R2 · a cache field of type Option<usize>, kept right by a wf predicate, changes the GOAL
// LIST: `ensures final(self).ok()` is a goal at every return, so after a change to level the
// body must assign the cache whenever the old value no longer fits, `self.low = Some(k);`.
// Where the old value still fits, leave it: it keeps its old value.
impl Row {
    fn r2_light(&mut self, k: usize)
        requires
            old(self).ok(),
            k < 10,
        ensures
            final(self).ok(),
            final(self).level@ == old(self).level@.update(k as int, 200),
    {
        self.level.set(k, 200);
        let lower = match self.low {
            Some(b) => k < b,
            None => true,
        };
        if lower { self.low = Some(k); }  // ◀ R2
        // ? self.low = None;
    }
}

// R3 · a downward scan `while i > 0 && v[i - 1] == 0 … decreases i` changes the GOAL LIST.
// `i - 1` on a usize has an underflow goal, and `&&` evaluates its right side knowing the left
// side was true, so the guard reads v[i - 1] only when i > 0. `decreases i` adds the goal that
// each pass makes i smaller (a usize is never below 0, so `>= 0` holds by its type); the body's
// `i = i - 1` does that, and the guard i > 0 is what keeps that `i - 1` from underflowing. After
// the loop the guard is false: i == 0, or v[i - 1] != 0. Inside a loop the `requires` are
// forgotten (loop isolation), so the bound for the index, i <= v.len(), is an invariant.
fn r3_down(v: &Vec<u8>, from: usize) -> (i: usize)
    requires
        from <= v.len(),
    ensures
        i <= from,
        i == 0 || v[i - 1] != 0,
{
    let mut i = from;
    // ? let first = v[i - 1];
    while i > 0 && v[i - 1] == 0
        invariant
            i <= from,
            from <= v.len(),  // ◀ R3
        decreases i,
    {
        i = i - 1;
    }
    // ? assert(i == 0 || v[i - 1] != 0);
    i
}

// R4 · the invariant "every entry scanned so far fails the test",
// `forall|j: int| i <= j < from ==> v[j] < 100`, changes the GOAL LIST: it holds at the start
// (i == from: nothing scanned) and each pass keeps it, because the guard said v[i - 1] < 100
// before i went down. After the loop it combines with the false guard: either i == 0 and every
// entry below from fails, or v[i - 1] passes and is the highest entry below from that does. It
// says nothing about the entries at or above from: the scan never read them.
fn r4_highest_loud_below(v: &Vec<u8>, from: usize) -> (r: Option<usize>)
    requires
        from <= v.len(),
    ensures
        r is None ==> forall|j: int| 0 <= j < from ==> v[j] < 100,
        r is Some ==> r->0 < from && v[r->0 as int] >= 100
            && forall|j: int| r->0 < j < from ==> v[j] < 100,
{
    let mut i = from;
    while i > 0 && v[i - 1] < 100
        invariant
            i <= from,
            from <= v.len(),
            forall|j: int| i <= j < from ==> v[j] < 100,  // ◀ R4
        decreases i,
    {
        i = i - 1;
    }
    // ? assert(forall|j: int| i <= j < v.len() ==> v[j] < 100);
    if i == 0 { None } else { Some(i - 1) }
}

// ==== Part W ==================================================================================

// W1's own objects: a table of 10 slots. owner[k] is the id of the task holding slot k
// (0 = free). `free` caches the lowest free slot, or 10 when every slot is taken (a sentinel,
// not an Option). ok(): owner has 10 entries, free <= 10, every slot below free is taken, and
// slot free is free when free < 10.
struct Slots {
    owner: Vec<u8>,
    free: usize,
}

impl Slots {
    spec fn ok(&self) -> bool {
        &&& self.owner.len() == 10
        &&& self.free <= 10
        &&& forall|j: int| 0 <= j < self.free ==> self.owner[j] != 0
        &&& (self.free < 10 ==> self.owner[self.free as int] == 0)
    }
}

// W1 · R1 + R2 + R3 + R4: give the lowest free slot to task id (id > 0). Taking it always
// invalidates the cache, so there is no case split: write the slot (R1), then scan UPWARD from
// the next slot for the first free one. The scan's invariant: the bound on i, the field's length
// restated (loop isolation, R3), and "every slot below i is taken" (R4), which holds at the start
// because ok() said every slot below the old free was taken and set gave that slot to id. After
// the loop, assign the cache (R2): i itself, which is 10 when every slot is taken.
impl Slots {
    fn w1_take(&mut self, id: u8)
        requires
            old(self).ok(),
            old(self).free < 10,
            id > 0,
        ensures
            final(self).ok(),
            final(self).owner@ == old(self).owner@.update(old(self).free as int, id),
    {
        let k = self.free;
        self.owner.set(k, id);
        let mut i = k + 1;
        while i < 10 && self.owner[i] != 0
            invariant
                i <= 10,  // ◀ W1
                self.owner.len() == 10,  // ◀ W1
                forall|j: int| 0 <= j < i ==> self.owner[j] != 0,  // ◀ W1
            decreases 10 - i,
        {
            i = i + 1;
        }
        // ? assert(self.owner@ == old(self).owner@.update(k as int, id));
        self.free = i;  // ◀ W1
    }
}

} // verus!
