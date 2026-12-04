/* Guide for H030 (Cache safe under any eviction policy).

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
  - From a terminal: `tools/check-file verus/hard/05_traits_generics_closures_iterators/H030_cache_generic_over_eviction_policy/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H030` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no cache, no policy, no slots).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, Vec and v@, Option,
spec fn), and M061/M062: a trait with spec fns and method contracts, impl Trait for S, a generic
client, old/final of &mut self.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A trait Gate: a toll gate that sends cars down one of `lanes` lanes. Its state is seen only
// through spec fns with no body: ready(lanes) (set up for that many lanes) and last(j) (lane j
// was the last one used). go(j, ..) sends a car down lane j; pick(..) chooses a lane. `lanes` is
// a Ghost<nat> parameter: a spec value, passed as Ghost(e).
trait Gate {
    spec fn ready(&self, lanes: nat) -> bool;

    spec fn last(&self, j: int) -> bool;

    fn go(&mut self, j: usize, Ghost(lanes): Ghost<nat>)
        requires
            self.ready(lanes),
            j < lanes,
        ensures
            final(self).ready(lanes),
            final(self).last(j as int),
    ;

    fn pick(&mut self, Ghost(lanes): Ghost<nat>) -> (j: usize)
        requires
            self.ready(lanes),
            lanes > 0,
        ensures
            j < lanes,
            final(self).ready(lanes),
    ;
}

// present(s, x): some entry of s equals x.
spec fn present(s: Seq<u32>, x: u32) -> bool {
    exists|i: int| 0 <= i < s.len() && s[i] == x
}

// A Booth<G> keeps one toll per lane, and a gate g of ANY type G that implements Gate.
struct Booth<G: Gate> {
    tolls: Vec<u32>,
    g: G,
}

// ==== Part R ==================================================================================

// R1 · a `Ghost(e)` argument to a trait method changes the GOAL and then the CONTEXT: the call's
// requires are goals with lanes := e, and afterwards its ensures are known with lanes := e. In a
// fn generic over G: Gate, ready() and last() have no body, so last(1) can come only from the
// ensures of a call: nothing else can prove it.
fn r1_two_cars<G: Gate>(g: &mut G, n: usize)
    requires
        g.ready(n as nat),
        n > 1,
    ensures
        final(g).ready(n as nat),
        final(g).last(1),
{
    g.go(0, Ghost(n as nat));
    // ? g.go(1, Ghost(n as nat + 1));
    g.go(1, Ghost(n as nat));  // ◀ R1
}

impl<G: Gate> Booth<G> {
    // ok: at least one lane, and the gate is ready for as many lanes as there are tolls.
    spec fn ok(&self) -> bool {
        &&& self.tolls.len() > 0
        &&& self.g.ready(self.tolls.len() as nat)
    }

    // R2 · a `&mut` call on one field, self.g.go(..), changes the CONTEXT for that field only:
    // afterwards the verifier knows about self.g exactly go's ensures, and it knows by itself
    // that the other fields (self.tolls) are unchanged. The ghost argument is the tolls' length,
    // so ok() is kept.
    fn r2_send(&mut self, j: usize)
        requires
            self.ok(),
            j < self.tolls.len(),
        ensures
            final(self).ok(),
            final(self).tolls@ == old(self).tolls@,
            final(self).g.last(j as int),
    {
        self.g.go(j, Ghost(self.tolls.len() as nat));  // ◀ R2
        // ? assert(self.tolls@ == old(self).tolls@);
    }
}

// R3 · a search loop `for i in 0..n` with an early `return Some(i)` changes the GOAL LIST: at the
// return the ensures must hold for Some(i), from the branch condition; after the loop (the None
// case) only the invariant is known, at i = n. So the invariant says "no index before i matches".
fn r3_find(v: &Vec<u32>, x: u32) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i < v.len() && v[i as int] == x,
        r is None ==> !present(v@, x),
{
    for i in 0..v.len()
        invariant
            forall|j: int| 0 <= j < i ==> v[j] != x,  // ◀ R3
    {
        if v[i] == x {
            return Some(i);
        }
    }
    None
}

// R4 · a goal `present(s, x)` (an exists, behind a spec fn) changes the GOAL LIST to "find a
// witness": the verifier does not search for an index. After w.set(j, x) it knows w@[j] == x
// only once a line mentions w@[j]; `assert(w@[j as int] == x);` supplies the term, and the
// exists is proved with i := j.
fn r4_witness(w: &mut Vec<u32>, j: usize, x: u32)
    requires
        j < w.len(),
    ensures
        present(final(w)@, x),
{
    w.set(j, x);
    assert(w@[j as int] == x);  // ◀ R4
}

// R5 · `assert forall|y| A(y) implies B(y) by { let i = choose|i| P(i, y); … }` changes the
// CONTEXT: inside the block y is arbitrary and A(y) is known; when A(y) is an exists (present(s, y)),
// choose names its witness i, with P(i, y) known. Prove B(y) from it (a witness for B, R4), and
// afterwards `forall y. A(y) ==> B(y)` is known. Here: after a set at j, every value that was
// held somewhere other than j is still held.
fn r5_still_held(w: &mut Vec<u32>, j: usize, x: u32)
    requires
        j < w.len(),
    ensures
        forall|y: u32| present(old(w)@, y) && y != old(w)[j as int] ==> present(final(w)@, y),
{
    let ghost w0 = w@;
    let gone = w[j];
    w.set(j, x);
    assert forall|y: u32| present(w0, y) && y != gone implies present(w@, y) by {
        let i = choose|i: int| 0 <= i < w0.len() && w0[i] == y;
        // ? assert(i != j);
        // ? assert(present(w@, y));
        assert(w@[i] == y);  // ◀ R5
    }
}

// Turnstile: sends cars down lanes 0, 1, ..., size - 1, 0, ... in turn; at is the next lane.
struct Turnstile {
    at: usize,
    size: usize,
}

// R6 · `impl Gate for Turnstile` changes the GOAL LIST: each fn proves Gate's ensures, with
// Turnstile's spec fn bodies (known inside the impl). The Ghost `lanes` cannot be read in exec
// code, but ready() ties it to a field (size == lanes), and exec code reads the field. pick must
// keep at < size: stepping past the last lane wraps to 0.
impl Gate for Turnstile {
    spec fn ready(&self, lanes: nat) -> bool {
        self.size == lanes && self.at < self.size
    }

    spec fn last(&self, j: int) -> bool {
        true
    }

    fn go(&mut self, j: usize, Ghost(lanes): Ghost<nat>) {
    }

    fn pick(&mut self, Ghost(lanes): Ghost<nat>) -> (j: usize) {
        // ? assert(self.size == lanes);
        let j = self.at;
        self.at = self.at + 1;
        if self.at == self.size {
            self.at = 0;  // ◀ R6
        }
        j
    }
}

// R7 · a counter `now` kept above every entry (all marks[i] < now) is kept by
// marks.set(j, now) followed by now + 1: the new entry is the old now, below the new now, and
// above every other entry. `now + 1` may overflow: guard it with `if now < u64::MAX`. At the
// maximum now stays, so the bound is weakened to "now == u64::MAX, or every entry is below now",
// and so is "marks[j] is above every other entry".
struct Marks {
    marks: Vec<u64>,
    now: u64,
}

impl Marks {
    fn r7_mark(&mut self, j: usize)
        requires
            j < self.marks.len(),
            self.now == u64::MAX
                || forall|i: int| 0 <= i < self.marks.len() ==> self.marks[i] < self.now,
        ensures
            final(self).now == u64::MAX
                || forall|i: int| 0 <= i < final(self).marks.len()
                    ==> final(self).marks[i] < final(self).now,
            final(self).now == u64::MAX
                || forall|i: int| 0 <= i < final(self).marks.len() && i != j
                    ==> final(self).marks[i] < final(self).marks[j as int],
    {
        self.marks.set(j, self.now);  // ◀ R7
        // ? self.now = self.now + 1;
        if self.now < u64::MAX {
            self.now = self.now + 1;  // ◀ R7
        }
    }
}

// R8 · a running extremum, `for i in 1..n` with a best index m, needs two invariants (GOAL LIST):
// m < i keeps v[m] in bounds and gives the first ensures; "v[m] beats every v[j] with j < i" is
// the second ensures with the bound n replaced by i. Starting at 1 with m = 0 makes both true at
// entry (v.len() > 0 gives 1 <= v.len()).
fn r8_argmax(v: &Vec<u32>) -> (m: usize)
    requires
        v.len() > 0,
    ensures
        m < v.len(),
        forall|j: int| 0 <= j < v.len() ==> v[j] <= v[m as int],
{
    let mut m: usize = 0;
    for i in 1..v.len()
        invariant
            m < i,  // ◀ R8
            forall|j: int| 0 <= j < i ==> v[j] <= v[m as int],  // ◀ R8
    {
        if v[i] > v[m] {
            m = i;
        }
    }
    m
}

// ==== Part W ==================================================================================

// W1 · R1 + R3: a generic client. Find the lane whose toll is x (R3); if there is one, send a car
// down it (R1). The ghost argument is the number of tolls, which ready() is about.
fn w1_send_to<G: Gate>(g: &mut G, tolls: &Vec<u32>, x: u32) -> (r: Option<usize>)
    requires
        g.ready(tolls.len() as nat),
    ensures
        final(g).ready(tolls.len() as nat),
        r matches Some(i) ==> tolls[i as int] == x && final(g).last(i as int),
        r is None ==> !present(tolls@, x),
{
    match r3_find(tolls, x) {
        Some(i) => {
            g.go(i, Ghost(tolls.len() as nat));  // ◀ W1
            Some(i)
        },
        None => None,
    }
}

impl<G: Gate> Booth<G> {
    // W2 · R2 + R4 + R5: set lane j's toll to x, send a car down lane j, and prove what the
    // tolls hold now: x, and every old toll except the one overwritten.
    //   a ghost snapshot of tolls before the set; the set, then the call on self.g (R2);
    //   a witness for present(.., x) (R4); an assert forall for the old tolls, with choose (R5).
    fn w2_retoll(&mut self, j: usize, x: u32)
        requires
            self.ok(),
            j < self.tolls.len(),
        ensures
            final(self).ok(),
            present(final(self).tolls@, x),
            final(self).g.last(j as int),
            forall|y: u32| present(old(self).tolls@, y) && y != old(self).tolls[j as int]
                ==> present(final(self).tolls@, y),
    {
        let ghost t0 = self.tolls@;
        let gone = self.tolls[j];
        self.tolls.set(j, x);
        self.g.go(j, Ghost(self.tolls.len() as nat));  // ◀ W2
        assert(self.tolls@[j as int] == x);  // ◀ W2
        assert forall|y: u32| present(t0, y) && y != gone implies present(self.tolls@, y) by {
            let i = choose|i: int| 0 <= i < t0.len() && t0[i] == y;
            assert(self.tolls@[i] == y);  // ◀ W2
        }
    }
}

} // verus!
