/* Guide for M153 (Bitmap frame allocator).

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
  - From a terminal: `tools/check-file verus/medium/12_kernel_memory_management/M153_bitmap_frame_allocator/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M153` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (32-bit flag words, no frames).
Assumed: Verus basics (fn, requires/ensures, loops with invariants, u32/u64, Vec and v@, spec fn,
proof fn), by (bit_vector) with requires, x.trailing_zeros(), and the allocator pattern of E115
(a &mut self method, a Ghost<Set<nat>> field, a wf()-style predicate, an Option result).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// on(d, k) says flag k of the 32-bit flag word d is set: bit k of d is 1, counting from 0 at the
// least significant end.
pub open spec fn on(d: u32, k: u32) -> bool {
    (d >> k) & 1 == 1
}

// A Shelf holds bins of items: bins[i] is how many items bin i holds.
struct Shelf {
    bins: Vec<u32>,
}

// Flags hands out the 32 flags of one word d. marks is the ghost set of flags handed out so far;
// ok() says it is exactly the set of flags that are on.
struct Flags {
    d: u32,
    marks: Ghost<Set<nat>>,
}

impl Flags {
    spec fn ok(&self) -> bool {
        forall|k: nat| #[trigger] self.marks@.contains(k) <==> k < 32 && on(self.d, k as u32)
    }
}

// ==== Part R ==================================================================================

// R1 · `assert(x != 0u32) by (bit_vector) requires x == !d, d != 0xFFFF_FFFFu32;` changes the CONTEXT
// before a call `x.trailing_zeros()`. The spec of trailing_zeros gives r < 32 only when x != 0 is
// known (on x == 0 it returns 32). Outside `by (bit_vector)` the verifier knows nothing about `!`,
// so "d is not all ones" does not tell it that !d is nonzero: the bit-vector solver must say so.
fn r1_lowest_clear(d: u32) -> (r: u32)
    requires
        d != 0xFFFF_FFFF,
    ensures
        r < 32,
{
    let x = !d;
    // ? assert(x != 0);
    assert(x != 0u32) by (bit_vector) requires x == !d, d != 0xFFFF_FFFFu32;  // ◀ R1
    x.trailing_zeros()
}

// R2 · a bit_vector assert that carries a fact from !d back to d changes the CONTEXT. After
// `r = x.trailing_zeros()` with x = !d, the verifier knows bit r of x is 1, which is a fact about
// x only. `assert(!on(d, r)) by (bit_vector) requires x == !d, (x >> r) & 1u32 == 1u32;` turns it into
// "flag r of d is off". Both requires are needed: the solver sees neither the `let` nor the
// trailing_zeros fact unless the requires lists them. (r < 32 is not needed: for r >= 32 the
// shift gives 0, so the second requires is false and there is nothing to prove.)
fn r2_clear_at(d: u32) -> (r: u32)
    requires
        d != 0xFFFF_FFFF,
    ensures
        r < 32,
        !on(d, r),
{
    let x = !d;
    assert(x != 0u32) by (bit_vector) requires x == !d, d != 0xFFFF_FFFFu32;
    let r = x.trailing_zeros();
    // ? assert((x >> r) & 1 == 1);
    // ? assert(!on(d, r));
    // ? assert(!on(d, r)) by (bit_vector) requires (x >> r) & 1u32 == 1u32;
    assert(!on(d, r)) by (bit_vector) requires x == !d, (x >> r) & 1u32 == 1u32;  // ◀ R2
    r
}

// R3 · the set-bit assert changes the CONTEXT: after `e = d | (1u32 << k)`, one bit_vector assert
// says flag k of e is on and every other flag j < 32 of e is flag j of d. Its requires: the
// definition of e, and k < 32 (in the bit-vector solver 1u32 << 32 is 0, so e would be d).
fn r3_set(d: u32, k: u32) -> (e: u32)
    requires
        k < 32,
    ensures
        on(e, k),
        forall|j: u32| j < 32 && j != k ==> on(e, j) == on(d, j),
{
    let e = d | (1u32 << k);
    // ? assert(on(e, k) && forall|j: u32| j < 32u32 && j != k ==> on(e, j) == on(d, j)) by (bit_vector) requires e == d | (1u32 << k);
    assert(on(e, k) && forall|j: u32| j < 32u32 && j != k ==> on(e, j) == on(d, j)) by (bit_vector) requires e == d | (1u32 << k), k < 32u32;  // ◀ R3
    e
}

// R4 · the all-ones assert changes the CONTEXT: `assert(forall|j: u32| j < 32u32 ==>
// on(0xFFFF_FFFFu32, j)) by (bit_vector);` states every flag of the all-ones word, about the
// constant itself. It is then used wherever a word is known to EQUAL that constant: the verifier
// matches on(d, j) with on(0xFFFF_FFFFu32, j) once d == 0xFFFF_FFFF is known.
proof fn r4_full(d: u32)
    requires
        d == 0xFFFF_FFFF,
    ensures
        forall|j: u32| j < 32 ==> on(d, j),
{
    // ? assert(on(d, 5));
    assert(forall|j: u32| j < 32u32 ==> on(0xFFFF_FFFFu32, j)) by (bit_vector);  // ◀ R4
}

// R5 · a scan loop with an "everything before i failed the test" invariant changes the GOAL LIST.
// The loop returns at the first word that passes the test. If it never returns, the invariant at
// i = v.len() is the None clause: every word failed the test.
fn r5_first_open(v: &Vec<u32>) -> (r: Option<usize>)
    ensures
        match r {
            Some(i) => i < v.len() && v[i as int] != 0xFFFF_FFFF,
            None => forall|w: int| 0 <= w < v.len() ==> v[w] == 0xFFFF_FFFF,
        },
{
    for i in 0..v.len()
        invariant
            forall|w: int| 0 <= w < i ==> v[w] == 0xFFFF_FFFF,  // ◀ R5
    {
        if v[i] != 0xFFFF_FFFF {
            // ? assert((i * 32 + 7) / 32 == i && (i * 32 + 7) % 32 == 7);
            return Some(i);
        }
    }
    None
}

impl Shelf {
    // R6 · a loop in a `&mut self` method whose body writes self only right before a `return`
    // changes the CONTEXT inside the loop: Verus counts self as modified by the loop, so inside it
    // (and after it) self is unknown, even its length. `invariant *self == *old(self)` says no
    // write happened on the paths that go round again; it gives back every fact about old(self),
    // and makes the "nothing changed" arm provable after the loop.
    fn r6_take_one(&mut self) -> (r: Option<usize>)
        ensures
            match r {
                Some(i) => i < old(self).bins.len() && old(self).bins[i as int] > 0
                    && final(self).bins@ == old(self).bins@.update(i as int, (old(self).bins[i as int] - 1) as u32),
                None => *final(self) == *old(self),
            },
    {
        for i in 0..self.bins.len()
            invariant
                *self == *old(self),  // ◀ R6
        {
            // ? assert(i < self.bins.len());
            let c = self.bins[i];
            if c > 0 {
                self.bins.set(i, c - 1);
                return Some(i);
            }
        }
        None
    }
}

// R7 · the clear-bit assert changes the CONTEXT: after `e = d & !(1u32 << k)`, flag k of e is off
// and every other flag j < 32 of e is flag j of d. Its only requires is the definition of e: for
// k >= 32 the mask is 0, its complement all ones, and e == d, whose flag k (>= 32) is off anyway.
fn r7_clear(d: u32, k: u32) -> (e: u32)
    requires
        k < 32,
    ensures
        !on(e, k),
        forall|j: u32| j < 32 && j != k ==> on(e, j) == on(d, j),
{
    let e = d & !(1u32 << k);
    // ? assert(!on(e, k));
    assert(!on(e, k) && forall|j: u32| j < 32u32 && j != k ==> on(e, j) == on(d, j)) by (bit_vector) requires e == d & !(1u32 << k);  // ◀ R7
    e
}

// ==== Part W ==================================================================================

impl Flags {
    // W1 · R4 + R1 + R2 + R3 and E115's ghost update: hand out the lowest flag that is off. When
    // every flag is on, fail, with R4 for "every flag is in marks". Otherwise the lowest 0 bit of
    // d is the lowest 1 bit of !d (R1, R2); set it (R3); record it in marks. ok() for the new
    // state and freshness need no further assert: the set-bit facts and ok() at entry give them.
    fn w1_take(&mut self) -> (r: Option<u32>)
        requires
            old(self).ok(),
        ensures
            final(self).ok(),
            match r {
                Some(k) => k < 32 && !old(self).marks@.contains(k as nat)
                    && final(self).marks@ == old(self).marks@.insert(k as nat),
                None => (forall|k: nat| k < 32 ==> old(self).marks@.contains(k)) && *final(self) == *old(self),
            },
    {
        let d = self.d;
        if d == 0xFFFF_FFFF {
            assert(forall|j: u32| j < 32u32 ==> on(0xFFFF_FFFFu32, j)) by (bit_vector);  // ◀ W1
            return None;
        }
        let x = !d;
        assert(x != 0u32) by (bit_vector) requires x == !d, d != 0xFFFF_FFFFu32;
        let k = x.trailing_zeros();
        assert(!on(d, k)) by (bit_vector) requires x == !d, (x >> k) & 1u32 == 1u32;  // ◀ W1
        let e = d | (1u32 << k);
        assert(on(e, k) && forall|j: u32| j < 32u32 && j != k ==> on(e, j) == on(d, j)) by (bit_vector) requires e == d | (1u32 << k), k < 32u32;  // ◀ W1
        self.d = e;
        proof { self.marks@ = self.marks@.insert(k as nat); }  // ◀ W1
        Some(k)
    }
}

} // verus!
