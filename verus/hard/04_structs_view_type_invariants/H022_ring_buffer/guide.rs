/* Guide for H022 (Ring buffer queue).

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
  - From a terminal: `tools/check-file verus/hard/04_structs_view_type_invariants/H022_ring_buffer/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H022` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no ring buffer, no wrap-around).
Assumed: Verus basics (fn, requires/ensures, structs and impl blocks, u32/u64/usize, Vec and v@,
spec fn, Seq).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Meter: a log of sensor readings and the slot of the latest one.
struct Meter {
    readings: Vec<u32>,
    last: usize,
}

impl Meter {
    spec fn wf(&self) -> bool {
        &&& self.readings.len() <= 1000  // a second conjunct, so wf keeps a body when R1's step is off
        &&& self.last < self.readings.len()  // ◀ R1
    }
}

// Tally: a hit counter with a fixed budget cap, split into hits so far and hits left.
struct Tally {
    hits: u64,
    left: u64,
    cap: u64,
}

impl Tally {
    spec fn wf(&self) -> bool {
        &&& self.hits + self.left == self.cap
    }
}

// Backwards: a Vec whose abstract value is its contents read from the end.
struct Backwards {
    v: Vec<u32>,
}

impl View for Backwards {
    type V = Seq<u32>;

    closed spec fn view(&self) -> Seq<u32> {
        Seq::new(self.v.len() as nat, |i: int| self.v[self.v.len() - 1 - i])
    }
}

// ==== Part R ==================================================================================

// R1 · a struct invariant `wf` (a spec fn of `&&&` conjuncts) changes the CONTEXT: a method that
// `requires self.wf()` knows every conjunct. (`&&& A &&& B` is `A && B` written one conjunct per
// line; a leading `&&&` before the first conjunct is allowed.) Each conjunct is there because some method needs it:
// r1_latest reads readings[last], which needs last < readings.len(). (R1's step is in Meter's wf,
// in the guide's objects above.)
impl Meter {
    fn r1_latest(&self) -> (r: u32)
        requires
            self.wf(),
        ensures
            r == self.readings[self.last as int],
    {
        // ? assert(self.readings.len() > 0);
        self.readings[self.last]
    }
}

// R2 · `&mut self` with `old(self)` and `final(self)` changes the GOAL LIST: `old(self)` is self at
// entry, `final(self)` self at exit, and each ensures about final(self) is a goal at the return.
// A caller knows NOTHING about the new value beyond those ensures: `final(self).wf()` is what lets
// the next call's `requires old(self).wf()` hold, and a field the method keeps (cap) must be said
// too, or the caller cannot rule out that it changed.
impl Tally {
    fn r2_bump(&mut self)
        requires
            old(self).wf(),
            old(self).left > 0,
        ensures
            final(self).wf(),  // ◀ R2
            final(self).cap == old(self).cap,  // ◀ R2
            final(self).hits == old(self).hits + 1,
    {
        self.hits = self.hits + 1;
        self.left = self.left - 1;
    }
}

fn r2_bump_twice(t: &mut Tally)
    requires
        old(t).wf(),
        old(t).left >= 2,
    ensures
        final(t).hits == old(t).hits + 2,
{
    t.r2_bump();
    // ? assert(t.left > 0);
    t.r2_bump();
}

// R3 · `impl View` with `Seq::new(n, |i: int| f(i))` changes the CONTEXT: wherever self@ appears,
// the verifier knows self@.len() == n and self@[i] == f(i) for 0 <= i < n. (`closed` hides the
// body outside this module only.) A requires about self@ is therefore a fact about the fields.
impl Backwards {
    fn r3_at(&self, i: usize) -> (r: u32)
        requires
            i < self@.len(),  // ◀ R3
        ensures
            r == self@[i as int],
    {
        // ? assert(self@[i as int] == self.v[self.v.len() - 1 - i]);
        self.v[self.v.len() - 1 - i]
    }
}

// R4 · `vec![x; n]` changes the CONTEXT: the new Vec has length n and every entry is x.
fn r4_vec(n: usize) -> (r: u32)
    requires
        n > 2,  // ◀ R4
    ensures
        r == 0,
{
    let v = vec![0u32; n];
    // ? assert(v@ == Seq::new(n as nat, |i: int| 0u32));
    v[2]
}

// R5 · exec `a + b` on usize adds an OVERFLOW goal, even inside a comparison `a + b <= m`. When
// a <= m is known, compare with the difference instead: `b <= m - a` means the same and cannot
// overflow. The subtraction itself adds an underflow goal, which a <= m discharges.
fn r5_fits(used: usize, extra: usize, cap: usize) -> (r: bool)
    requires
        used <= cap,  // ◀ R5
    ensures
        r == (used + extra <= cap),
{
    // ? let bad = used + extra <= cap;
    extra <= cap - used
}

// R6 · `self.v.set(k, x)` through `&mut self` changes the CONTEXT: afterwards self.v@ is the old
// self.v@ with entry k replaced, so the view changes at exactly the positions that read slot k. An
// ensures `final(self)@ == old(self)@.update(i, x)` between two Seqs is then proved element by
// element by the verifier on its own (`==` on Seq in an ensures is compared extensionally).
impl Backwards {
    fn r6_put(&mut self, i: usize, x: u32)
        requires
            i < old(self)@.len(),
        ensures
            final(self)@ == old(self)@.update(i as int, x),
    {
        let k = self.v.len() - 1 - i;
        self.v.set(k, x);  // ◀ R6
        // ? assert(self@[i as int] == x);
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R6: a bounded stack. The view is the first n slots of buf; push writes slot n
// and grows n, keeps wf and the capacity, and the view gains y at the end.
struct Stack {
    buf: Vec<u32>,
    n: usize,
}

impl View for Stack {
    type V = Seq<u32>;

    closed spec fn view(&self) -> Seq<u32> {
        Seq::new(self.n as nat, |i: int| self.buf[i])
    }
}

impl Stack {
    spec fn wf(&self) -> bool {
        &&& self.n <= self.buf.len()
    }

    fn push(&mut self, y: u32)
        requires
            old(self).wf(),
            old(self).n < old(self).buf.len(),
        ensures
            final(self).wf(),
            final(self).buf.len() == old(self).buf.len(),
            final(self)@ == old(self)@.push(y),
    {
        self.buf.set(self.n, y);  // ◀ W1
        self.n = self.n + 1;  // ◀ W1
    }
}

// W2 · R1 + R2 + R3: the unread tail of a Vec. The view starts at slot `start`; skip returns the
// first element of the view and moves start on, so the view loses its first element. Read before
// you move: after the move, v[start] is the next element.
struct Tail {
    v: Vec<u32>,
    start: usize,
}

impl View for Tail {
    type V = Seq<u32>;

    closed spec fn view(&self) -> Seq<u32> {
        Seq::new((self.v.len() - self.start) as nat, |i: int| self.v[self.start + i])
    }
}

impl Tail {
    spec fn wf(&self) -> bool {
        &&& self.start <= self.v.len()
    }

    fn skip(&mut self) -> (r: u32)
        requires
            old(self).wf(),  // ◀ W2
            old(self)@.len() > 0,
        ensures
            final(self).wf(),
            r == old(self)@[0],
            old(self)@.drop_first() == final(self)@,
    {
        let r = self.v[self.start];
        self.start = self.start + 1;  // ◀ W2
        r
    }
}

} // verus!
