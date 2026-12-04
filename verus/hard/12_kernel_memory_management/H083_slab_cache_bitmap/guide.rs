/* Guide for H083 (Slab cache with double-free detection).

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
  - From a terminal: `tools/check-file verus/hard/12_kernel_memory_management/H083_slab_cache_bitmap/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H083` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (32-bit flag words and tallies
of readings, no pages, no addresses).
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

// odd(x) says the reading x is odd.
pub open spec fn odd(x: u32) -> bool {
    x % 2 == 1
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

// A Tally keeps readings v and the ghost set tags of the labels 10 * i of its odd readings.
// ok() is a set-builder: tags is exactly { 10 * i : 0 <= i < v.len(), v[i] odd }, written as a
// forall over n with an exists inside, the exists triggered on odd(v[i]).
struct Tally {
    v: Vec<u32>,
    tags: Ghost<Set<int>>,
}

impl Tally {
    spec fn ok(&self) -> bool {
        forall|n: int| #[trigger] self.tags@.contains(n) <==>
            exists|i: int| 0 <= i < self.v.len() && #[trigger] odd(self.v[i]) && n == 10 * i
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
// trailing_zeros fact unless the requires lists them.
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

// R4 · the clear-bit assert changes the CONTEXT: after `e = d & !(1u32 << k)`, flag k of e is off
// and every other flag j < 32 of e is flag j of d. Its only requires is the definition of e: for
// k >= 32 the mask is 0, its complement all ones, and e == d, whose flag k (>= 32) is off anyway.
fn r4_clear(d: u32, k: u32) -> (e: u32)
    requires
        k < 32,
    ensures
        !on(e, k),
        forall|j: u32| j < 32 && j != k ==> on(e, j) == on(d, j),
{
    let e = d & !(1u32 << k);
    // ? assert(!on(e, k));
    assert(!on(e, k) && forall|j: u32| j < 32u32 && j != k ==> on(e, j) == on(d, j)) by (bit_vector) requires e == d & !(1u32 << k);  // ◀ R4
    e
}

// R5 · the all-ones assert changes the CONTEXT: `assert(forall|j: u32| j < 32u32 ==>
// on(0xFFFF_FFFFu32, j)) by (bit_vector);` states every flag of the all-ones word, about the
// constant itself. It is then used wherever a word is known to EQUAL that constant: the verifier
// matches on(d, j) with on(0xFFFF_FFFFu32, j) once d == 0xFFFF_FFFF is known.
proof fn r5_full(d: u32)
    requires
        d == 0xFFFF_FFFF,
    ensures
        forall|j: u32| j < 32 ==> on(d, j),
{
    // ? assert(on(d, 5));
    assert(forall|j: u32| j < 32u32 ==> on(0xFFFF_FFFFu32, j)) by (bit_vector);  // ◀ R5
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

// R7 · a search loop with the invariant "no entry before i is x" changes the GOAL LIST. After the
// loop it holds at i = v.len(), and that gives `!v@.contains(x)` with no further step:
// `contains` is an exists over the index, and the invariant's forall rules out every witness.
fn r7_find(v: &Vec<u32>, x: u32) -> (r: Option<usize>)
    ensures
        match r {
            Some(i) => i < v.len() && v[i as int] == x,
            None => !v@.contains(x),
        },
{
    for i in 0..v.len()
        invariant
            forall|k: int| 0 <= k < i ==> v[k] != x,  // ◀ R7
    {
        if v[i] == x {
            return Some(i);
        }
    }
    None
}

// R8 · a WITNESS TERM changes the CONTEXT when the goal is membership in a set-builder. ok() says
// `tags.contains(n) <==> exists|i| … odd(v[i]) && n == 10 * i`, so `tags.contains(10 * i)` is
// an exists goal. The verifier does not search for a witness: it tries only the terms that match
// the trigger odd(v[_]). Knowing `v[i] == 7` mentions v[i] but not odd(v[i]);
// `assert(odd(t.v[i]));` puts the trigger term in, and the exists is proved with witness i.
proof fn r8_witness(t: Tally, i: int)
    requires
        t.ok(),
        0 <= i < t.v.len(),
        t.v[i] == 7,
    ensures
        t.tags@.contains(10 * i),
{
    // ? assert(t.v[i] % 2 == 1);
    assert(odd(t.v[i]));  // ◀ R8
}

// R9 · `let i = choose|i: int| P(i);` changes the CONTEXT: when the exists `exists|i| P(i)` is
// known, choose NAMES a witness, so later lines can write terms about it. Here n is a tag of t,
// so some odd reading of t has label n, but that reading has no name. u has the same readings
// plus one at the end; to show n is a tag of u, the witness term odd(u.v[i]) (R8) needs that
// reading's index i, and choose supplies it.
proof fn r9_choose(t: Tally, u: Tally, n: int)
    requires
        t.ok(),
        u.ok(),
        u.v@ == t.v@.push(4),
        t.tags@.contains(n),
    ensures
        u.tags@.contains(n),
{
    let i = choose|i: int| 0 <= i < t.v.len() && #[trigger] odd(t.v[i]) && n == 10 * i;
    assert(odd(u.v[i]));  // ◀ R9
}

// R10 · `assert forall|n| A(n) <==> B(n) by { … }` changes the CONTEXT: it re-proves a
// set-builder ok() after a change, one arbitrary n at a time. ok() for u is a forall with an
// exists inside, which the verifier never proves by itself; the assert forall states the body of
// ok() for an arbitrary n, and its block proves it. A two-sided `<==>` needs a witness in each
// direction (R8), after choosing the other side's witness (R9). Here u has the readings of t
// plus 2 (same parity) and the same tags.
proof fn r10_same_parity(t: Tally, u: Tally)
    requires
        t.ok(),
        u.v.len() == t.v.len(),
        forall|i: int| 0 <= i < t.v.len() ==> #[trigger] u.v[i] == t.v[i] + 2,
        u.tags@ == t.tags@,
    ensures
        u.ok(),
{
    assert forall|n: int| u.tags@.contains(n) <==>
        exists|i: int| 0 <= i < u.v.len() && #[trigger] odd(u.v[i]) && n == 10 * i by {
        if u.tags@.contains(n) {
            let i = choose|i: int| 0 <= i < t.v.len() && #[trigger] odd(t.v[i]) && n == 10 * i;
            assert(odd(u.v[i]));  // ◀ R10
        }
        if exists|i: int| 0 <= i < u.v.len() && #[trigger] odd(u.v[i]) && n == 10 * i {
            let i = choose|i: int| 0 <= i < u.v.len() && #[trigger] odd(u.v[i]) && n == 10 * i;
            assert(odd(t.v[i]));  // ◀ R10
        }
    }
}

// R11 · `/` and `%` by a LITERAL change the CONTEXT with no step: for x == 10 * i + k with
// 0 <= k < 10, the verifier knows x / 10 == i and x % 10 == k by itself (linear arithmetic). By a
// variable divisor m it knows only bounds, so the same split by m fails.
proof fn r11_split(i: int, k: int, m: int)
    requires
        i >= 0,
        0 <= k < 10,
        m > 10,
{
    // ? assert((10 * i + k) / 10 == i && (10 * i + k) % 10 == k);
    // ? assert((m * i + k) / m == i);
}

// ==== Part W ==================================================================================

impl Flags {
    // W1 · R1 + R2 + R3 and E115's ghost update: hand out the lowest flag that is off. The lowest
    // 0 bit of d is the lowest 1 bit of !d (R1, R2); set it (R3); record it in marks. ok() for the
    // new state and freshness need no further assert: the set-bit facts and ok() at entry give
    // them.
    fn w1_take(&mut self) -> (r: Option<u32>)
        requires
            old(self).ok(),
        ensures
            final(self).ok(),
            match r {
                Some(k) => k < 32 && !old(self).marks@.contains(k as nat)
                    && final(self).marks@ == old(self).marks@.insert(k as nat),
                None => *final(self) == *old(self),
            },
    {
        let d = self.d;
        if d == 0xFFFF_FFFF {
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

// W2 · R9 + R10 in a two-state lemma, called from a `&mut self` method: reading i drops to 0
// (even), so its label 10 * i leaves the tags. The lemma takes the state before (t) and after (u)
// and proves u.ok(); the method calls it with *old(self) and *self after its writes. Only the
// direction "a tag of u has a witness in u" needs work: choose t's witness (R9), which is not i
// because 10 * i is no longer a tag, and name its term in u (R8). The other direction is proved
// without help.
proof fn w2_lemma(t: Tally, u: Tally, i: int)
    requires
        t.ok(),
        0 <= i < t.v.len(),
        u.v@ == t.v@.update(i, 0),
        u.tags@ == t.tags@.remove(10 * i),
    ensures
        u.ok(),
{
    assert forall|n: int| u.tags@.contains(n) <==>
        exists|j: int| 0 <= j < u.v.len() && #[trigger] odd(u.v[j]) && n == 10 * j by {
        if u.tags@.contains(n) {
            let j = choose|j: int| 0 <= j < t.v.len() && #[trigger] odd(t.v[j]) && n == 10 * j;
            assert(odd(u.v[j]));  // ◀ W2
        }
    }
}

impl Tally {
    fn w2_zero(&mut self, i: usize)
        requires
            old(self).ok(),
            i < old(self).v.len(),
        ensures
            final(self).ok(),
            final(self).tags@ == old(self).tags@.remove(10 * i),
    {
        self.v.set(i, 0);
        proof {
            self.tags@ = self.tags@.remove(10 * i);
            w2_lemma(*old(self), *self, i as int);  // ◀ W2
        }
    }
}

} // verus!
