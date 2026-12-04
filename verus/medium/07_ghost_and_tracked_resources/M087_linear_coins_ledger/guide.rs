/* Guide for M087 (Coins that cannot be forged or copied).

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
  - From a terminal: `tools/check-file verus/medium/07_ghost_and_tracked_resources/M087_linear_coins_ledger/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M087` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Coins, no Wallet).
Assumed: Verus basics (fn, requires/ensures, &mut parameters with old/final, structs, u32/u64,
spec fn, proof fn) and M086 (Tracked<T>, `let tracked`, `Tracked(..)` in results and patterns).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Water is a tracked (proof-only) amount of water, ml() millilitres. Its one field is private to
// module `water`, so code outside the module cannot build Water from nothing: it can only pour
// some off Water it already holds (pour_off) or pour Water it holds into other Water (pour_in).
// ml() is `closed`: outside the module it is only a name, and the two ensures below are all
// that is known about it.
mod water {
    use vstd::prelude::*;

    pub tracked struct Water {
        ghost ml: nat,
    }

    impl Water {
        pub closed spec fn ml(self) -> nat {
            self.ml
        }

        // take n ml off self, as new Water
        pub proof fn pour_off(tracked &mut self, n: nat) -> (tracked cup: Water)
            requires
                n <= old(self).ml(),
            ensures
                final(self).ml() + n == old(self).ml(),
                cup.ml() == n,
        {
            self.ml = (self.ml - n) as nat;
            Water { ml: n }
        }

        // add all of cup to self
        pub proof fn pour_in(tracked &mut self, tracked cup: Water)
            ensures
                final(self).ml() == old(self).ml() + cup.ml(),
        {
            self.ml = self.ml + cup.ml;
        }
    }
}

use water::Water;

// A Jug is an exec struct: `ml` is a run-time number, `water` the tracked Water it holds. ok()
// says the number tells the truth.
struct Jug {
    ml: u32,
    water: Tracked<Water>,
}

impl Jug {
    spec fn ok(&self) -> bool {
        self.ml == self.water@.ml()
    }
}

// ==== Part R ==================================================================================

// R1 · a proof fn with a `tracked &mut self` receiver, called on tracked Water (`c.pour_in(b)`),
// changes the CONTEXT: afterwards its ensures hold, with old(self) the Water before the call and
// final(self) the Water after. Its requires is a GOAL at the call. `b` is moved into the call and
// is gone afterwards: a tracked value is never copied.
proof fn r1_pour(tracked a: Water, tracked b: Water) -> (tracked c: Water)
    ensures
        c.ml() == a.ml() + b.ml(),
{
    let tracked mut c = a;
    // ? assert(c.ml() == a.ml());
    c.pour_in(b);  // ◀ R1
    c
}

proof fn r1_sip(tracked a: &mut Water) -> (tracked sip: Water)
    requires
        old(a).ml() >= 10,
    ensures
        final(a).ml() == old(a).ml() - 10,
        sip.ml() == 10,
{
    // ? let tracked big = a.pour_off(a.ml() + 1);
    a.pour_off(10)
}

// R2 · `j.water.borrow_mut()` in proof code changes the CONTEXT: it lends the Water inside the
// Tracked field as `&mut Water`, so an R1 call updates it in place, and afterwards j.water@ is
// the new Water. This is how tracked state behind `&mut j` changes: it cannot be moved out of a
// borrowed struct. Proof code is a `proof { }` block or the right side of `let tracked` (R3 and W1
// use that form, with no block); a proof fn called in a plain exec statement is a mode error.
fn r2_fill(j: &mut Jug, Tracked(w): Tracked<Water>, n: u32)
    requires
        old(j).ok(),
        w.ml() == n,
        old(j).ml + n <= u32::MAX,
    ensures
        final(j).ok(),
        final(j).ml == old(j).ml + n,
{
    proof { j.water.borrow_mut().pour_in(w); }  // ◀ R2
    // ? assert(j.water@.ml() == old(j).ml + n);
    j.ml = j.ml + n;
}

// R3 · the exec field must follow the tracked one. ok() is a GOAL only where it is in an ensures
// (here, at the return): in between, after the Water changed and before `ml` did, it is false,
// and that is fine. The update of `ml` is the step that makes it true again.
fn r3_drain(j: &mut Jug, n: u32) -> (r: Tracked<Water>)
    requires
        old(j).ok(),
        n <= old(j).ml,
    ensures
        final(j).ok(),
        final(j).ml == old(j).ml - n,
        r@.ml() == n,
{
    let tracked cup = j.water.borrow_mut().pour_off(n as nat);
    // ? assert(j.ok());
    j.ml = j.ml - n;  // ◀ R3
    Tracked(cup)
}

// R4 · `let Jug { ml, water: Tracked(w) } = j;` on a Jug owned here (not borrowed) changes the
// CONTEXT: w is the tracked Water itself, now owned by this function, and what was known about
// j becomes known about the parts (j.ok() gives w.ml() == ml). Write `Tracked(mut w)` when w
// will change (W2). There is no step to toggle here: without the pattern, w does not exist.
fn r4_unpack(j: Jug) -> (r: (u32, Tracked<Water>))
    requires
        j.ok(),
    ensures
        r.0 == r.1@.ml(),
{
    let Jug { ml, water: Tracked(w) } = j;
    // ? assert(w.ml() == ml);
    (ml, Tracked(w))
}

// ==== Part W ==================================================================================

// W1 · R2 + R1 + R3: pour half of a Jug into a new Jug. The Water comes off j's Water in place
// (R2, R1); j.ml follows it (R3); the new Jug wraps the poured-off Water as Tracked(cup).
fn w1_pour_half(j: &mut Jug) -> (r: Jug)
    requires
        old(j).ok(),
    ensures
        final(j).ok(),
        r.ok(),
        final(j).ml + r.ml == old(j).ml,
{
    let half = j.ml / 2;
    let tracked cup = j.water.borrow_mut().pour_off(half as nat);
    j.ml = j.ml - half;  // ◀ W1
    Jug { ml: half, water: Tracked(cup) }
}

// W2 · R4 + R1: top up an owned Jug with extra Water. Take the Jug apart (R4), pour in (R1), and
// build a new Jug from the parts.
fn w2_top_up(j: Jug, Tracked(extra): Tracked<Water>, n: u32) -> (r: Jug)
    requires
        j.ok(),
        extra.ml() == n,
        j.ml + n <= u32::MAX,
    ensures
        r.ok(),
        r.ml == j.ml + n,
{
    let Jug { ml, water: Tracked(mut w) } = j;
    proof { w.pour_in(extra); }  // ◀ W2
    Jug { ml: ml + n, water: Tracked(w) }
}

} // verus!
