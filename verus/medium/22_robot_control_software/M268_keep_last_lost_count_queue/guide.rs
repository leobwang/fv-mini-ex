/* Guide for M268 (ROS 2 KEEP_LAST(depth) queue with a lost-message count).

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
  - From a terminal: `tools/check-file verus/medium/22_robot_control_software/M268_keep_last_lost_count_queue/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M268` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on an object that is not the exercise's (a stack of plates, no ring).
Assumed: Verus basics (fn, requires/ensures, Vec and v@, Seq, Option, spec fn, structs with a wf
predicate).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A museum turnstile. The machine only knows how many visitors are inside. The ghost fields keep
// the books: how many ever came in, how many ever left.
struct Turnstile {
    inside: u32,
    came: Ghost<int>,
    left: Ghost<int>,
}

impl Turnstile {
    spec fn books(&self) -> bool {
        &&& 0 <= self.left@ <= self.came@ < 0x1000_0000
        &&& self.inside == self.came@ - self.left@
    }
}

// top_down(v): a pile stored bottom first in v, listed from the top. Entry i is v's entry
// v.len() - 1 - i.
spec fn top_down(v: Seq<u8>) -> Seq<u8> {
    Seq::new(v.len(), |i: int| v[v.len() - 1 - i])
}

// A pile of plates and the order in which they have to come off: menu is the whole order, done is
// how many plates are already off, and left_over is the number still to come.
struct Plates {
    v: Vec<u8>,
    left_over: usize,
    menu: Ghost<Seq<u8>>,
    done: Ghost<int>,
}

impl Plates {
    spec fn ok(&self) -> bool {
        &&& 0 <= self.done@ <= self.menu@.len()
        &&& top_down(self.v@) == self.menu@.subrange(self.done@, self.menu@.len() as int)
        &&& self.left_over == self.menu@.len() - self.done@
    }
}

// ==== Part R ==================================================================================

// R1 · a `Ghost<T>` field with `self.g = Ghost(e);` changes the CONTEXT: afterwards self.g@ == e.
// Ghost fields cost nothing at run time, and nothing updates them for you: an invariant that ties
// an exec counter to ghost ones breaks as soon as only one side moves.
fn r1_leave(t: &mut Turnstile)
    requires
        old(t).books(),
        old(t).inside > 0,
    ensures
        final(t).books(),
        final(t).came@ == old(t).came@,
{
    t.inside = t.inside - 1;  // ◀ R1
    // ? assert(t.books());
    t.left = Ghost(t.left@ + 1);  // ◀ R1
    // ? assert(t.left@ == old(t).left@ + 1);
}

// R2 · going round a ring without `%`: add, then subtract n once if the sum is past the end. This
// changes the GOAL into linear arithmetic, one case per branch. About `x % n` with a variable n
// the verifier knows only 0 <= x % n < n. (Seat k places after seat s, at a round table of n.)
fn r2_seat(s: usize, k: usize, n: usize) -> (t: usize)
    requires
        s < n <= 1000,
        k < n,
    ensures
        t < n,
        t == s + k || t == s + k - n,
{
    let mut t = s + k;
    if t >= n { t = t - n; }  // ◀ R2
    // ? assert(t == (s + k) % (n as int));
    t
}

// R3 · the length of a view changes the CONTEXT only when you mention it. A view that equals a slice
// `p.subrange(a, b)` has b - a entries, but the verifier uses that only once a line contains the
// view's len(). (Here: how many plates are on the pile, when p lists them from entry a on.)
fn r3_len(v: &Vec<u8>, Ghost(p): Ghost<Seq<u8>>, Ghost(a): Ghost<int>) -> (n: usize)
    requires
        0 <= a <= p.len(),
        top_down(v@) == p.subrange(a, p.len() as int),
    ensures
        n == p.len() - a,
{
    // ? assert(v.len() == p.len() - a);
    assert(top_down(v@).len() == v.len());  // ◀ R3
    v.len()
}

// R4 · `let ghost p0 = …;` names a view before the code changes the data; `assert forall|i| R(i)
// implies Q(i) by {}` then changes the CONTEXT: it relates each entry of the new view to an entry
// of p0, here at an index shifted by one. That mentions p0's entries, so
// what is known about them (here: the slice of p) carries over to the new view.
fn r4_shift(v: &mut Vec<u8>, x: u8, Ghost(p): Ghost<Seq<u8>>, Ghost(a): Ghost<int>)
    requires
        0 <= a <= p.len(),
        old(v).len() == p.len() - a,
        top_down(old(v)@) == p.subrange(a, p.len() as int),
    ensures
        forall|i: int| 1 <= i <= p.len() - a ==> #[trigger] top_down(final(v)@)[i] == p[a + i - 1],
{
    let ghost p0 = top_down(v@);
    v.push(x);
    // ? assert(top_down(v@)[0] == x);
    // ? assert forall|i: int| 0 <= i < p0.len() implies top_down(v@)[i] == p0[i] by {}
    assert forall|i: int| 1 <= i <= p0.len() implies top_down(v@)[i] == p0[i - 1] by {}  // ◀ R4
}

// R5 · `assert(s =~= t);` changes the CONTEXT: it compares two sequences entry by entry, and then
// s == t is known. An `==` inside a predicate (ok, here) is not compared that way by itself, not
// even between two empty sequences.
fn r5_ext(Ghost(p): Ghost<Seq<u8>>) -> (q: Plates)
    requires
        p.len() == 0,
    ensures
        q.ok(),
{
    let q = Plates { v: Vec::new(), left_over: 0, menu: Ghost(p), done: Ghost(0) };
    assert(top_down(q.v@) =~= q.menu@.subrange(0, q.menu@.len() as int));  // ◀ R5
    q
}

// R6 · one entry of a view changes the CONTEXT as its length does (R3): the equality with a slice of p says
// something about p[a] only once a line contains entry 0 of the view, top_down(v@)[0].
fn r6_entry(v: &Vec<u8>, Ghost(p): Ghost<Seq<u8>>, Ghost(a): Ghost<int>) -> (x: u8)
    requires
        0 <= a < p.len(),
        v.len() == p.len() - a,
        top_down(v@) == p.subrange(a, p.len() as int),
    ensures
        x == p[a],
{
    let x = v[v.len() - 1];
    // ? assert(x == p[a]);
    assert(x == top_down(v@)[0]);  // ◀ R6
    x
}

// ==== Part W ==================================================================================

// W1 · R1 + R3 + R4 + R5 + R6: take the top plate off. The view loses its first entry, so every
// entry moves up by one, and the part of the menu still to come starts one later.
fn w1_top(s: &mut Plates) -> (x: u8)
    requires
        old(s).ok(),
        old(s).left_over > 0,
    ensures
        final(s).ok(),
        final(s).menu@ == old(s).menu@,
        x == old(s).menu@[old(s).done@],
{
    let ghost p0 = top_down(s.v@);
    assert(p0.len() == s.v.len());  // ◀ W1
    let x = s.v.pop().unwrap();
    assert(x == p0[0]);  // ◀ W1
    s.left_over = s.left_over - 1;
    s.done = Ghost(s.done@ + 1);  // ◀ W1
    // ? assert(top_down(s.v@) =~= p0.drop_first());
    assert forall|i: int| 0 <= i < s.v.len() implies top_down(s.v@)[i] == p0[i + 1] by {}  // ◀ W1
    assert(top_down(s.v@) =~= s.menu@.subrange(s.done@, s.menu@.len() as int));  // ◀ W1
    x
}

} // verus!
