/* Guide for E100 (Aligned bump offset).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet).
  - When a postcondition or overflow check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/easy/E100_atomic_ghost_aligned_offset/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus E100` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on an object that is not the exercise's (no Bump).
Assumed: Verus basics (fn, requires/ensures, u64, spec fn, Ghost<T> and its value x@).
*/
use vstd::prelude::*;
use vstd::atomic_ghost::{AtomicU64, atomic_with_ghost};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// struct_with_invariants! declares a struct and a spec fn (here `ok`). `invariant on a` is a rule
// that the value in the atomic field a obeys at every moment, whichever thread writes it. In
// `is (v, g)`, v is that value and g a ghost value stored next to it (here (): nothing).
// `with (lo)` lets the rule mention the struct's field lo.

// Floor: an atomic u64 that never goes below the ghost number lo.
struct_with_invariants!{
    pub struct Floor {
        pub a: AtomicU64<_, (), _>,
        pub lo: Ghost<int>,
    }

    pub open spec fn ok(&self) -> bool {
        invariant on a with (lo) is (v: u64, g: ()) {
            v >= lo@
        }
    }
}

// ==== Part R ==================================================================================

// R1 · `atomic_with_ghost!(&x.a => load(); ghost g => { })` changes the CONTEXT: it runs one
// atomic load with the invariant opened around it, so the value it returns is known to satisfy
// the invariant. The plain method `f.a.load()` reads the same value but promises nothing about
// it. A second load may return another value (another thread may have written in between): only
// the invariant holds for both.
fn r1_load(f: &Floor) -> (r: u64)
    requires
        f.ok(),
    ensures
        r >= f.lo@,
{
    let r = f.a.load();
    // ? assert(r >= f.lo@);
    let r = atomic_with_ghost!(&f.a => load(); ghost g => { });  // ◀ R1
    let r2 = atomic_with_ghost!(&f.a => load(); ghost g => { });
    // ? assert(r2 >= f.lo@);
    // ? assert(r2 == r);
    r
}

// R2 · `predicate { P }` in struct_with_invariants! changes the CONTEXT: P is a plain part of
// `ok`, about the struct's non-atomic fields. It is known wherever `x.ok()` is, before any atomic
// operation. The invariant relates the value to the ghost field; the predicate says what the ghost
// field can be. Capped: an atomic u64 that is at most cap, and cap is at most 1000.
struct_with_invariants!{
    pub struct Capped {
        pub a: AtomicU64<_, (), _>,
        pub cap: Ghost<int>,
    }

    pub open spec fn ok(&self) -> bool {
        predicate {
            &&& self.cap@ >= 0
            &&& self.cap@ <= 1000  // ◀ R2
        }

        invariant on a with (cap) is (v: u64, g: ()) {
            v <= cap@
        }
    }
}

fn r2_predicate(c: &Capped) -> (r: u64)
    requires
        c.ok(),
    ensures
        r <= 1000,
{
    // ? assert(c.cap@ <= 1000);
    let r = atomic_with_ghost!(&c.a => load(); ghost g => { });
    // ? assert(r <= c.cap@);
    r
}

// ==== Part W ==================================================================================

// Paged: an atomic address that moves around, but always inside the page (100 bytes) with the
// ghost number page.
struct_with_invariants!{
    pub struct Paged {
        pub addr: AtomicU64<_, (), _>,
        pub page: Ghost<int>,
    }

    pub open spec fn ok(&self) -> bool {
        invariant on addr with (page) is (v: u64, g: ()) {
            100 * page@ <= v < 100 * page@ + 100
        }
    }
}

// W1 · R1 + a computation: the address is not fixed, but the number of its page is. Ghost data
// cannot be read by compiled code; it can be computed from a loaded value when the facts in `ok`
// leave only one possibility.
fn w1_page_number(p: &Paged) -> (r: u64)
    requires
        p.ok(),
    ensures
        r == p.page@,
{
    let v = p.addr.load();
    let v = atomic_with_ghost!(&p.addr => load(); ghost g => { });  // ◀ W1
    // ? assert(v == 100 * p.page@);
    v / 100
}

} // verus!
