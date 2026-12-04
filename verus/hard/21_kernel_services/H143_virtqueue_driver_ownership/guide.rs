/* Guide for H143 (virtqueue driver: driver xor device ownership).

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
  - From a terminal: `tools/check-file verus/hard/21_kernel_services/H143_virtqueue_driver_ownership/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H143` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a car park: bay numbers stand in
for descriptor ids, the stack of open bays for the free list, the occupied flags for device
ownership, the count of open bays for num_free; u32 where the exercise uses u16).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, Vec and v@, push, pop,
set, spec fn, proof fn, Option), &mut parameters with old/final, and M192's contains witness.
*/
use vstd::prelude::*;
use vstd::set_lib::lemma_len_subset;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
pub const BAYS: u32 = 6;

// A car park with BAYS bays, numbered 0..BAYS-1. open: a stack of the open bay numbers;
// occupied[b]: a car is in bay b; n_open: how many bays are open; served: how many cars have
// left, a counter that wraps at 2^32.
pub struct Park {
    pub open: Vec<u32>,
    pub occupied: Vec<bool>,
    pub n_open: u32,
    pub served: u32,
}

// ==== Part R ==================================================================================

// R1 · `s.unique_seq_to_set()` changes the CONTEXT: under its requires s.no_duplicates(), it adds
// s.to_set().len() == s.len(). Verus never counts the elements of a set by itself, so without
// the call the size of s.to_set() is unknown, even its bound by s.len().
proof fn r1_set_size(s: Seq<u32>)
    requires
        s.no_duplicates(),
    ensures
        s.to_set().len() == s.len(),
{
    // ? assert(s.to_set().len() <= s.len());
    s.unique_seq_to_set();  // ◀ R1
}

// R2 · `lemma_len_subset(a, b)` changes the CONTEXT: its requires a.subset_of(b) is a goal at
// the call, and afterwards a.len() <= b.len() is known. Set::<u32>::range(lo, hi) is the set
// {lo, ..., hi - 1}: its membership and its size hi - lo are known without help. Together: n
// distinct numbers below 6 are at most 6.
proof fn r2_bound(s: Seq<u32>)
    requires
        s.no_duplicates(),
        forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k] < BAYS,
    ensures
        s.len() <= BAYS,
{
    s.unique_seq_to_set();
    // ? assert(Set::<u32>::range(0, BAYS).len() == BAYS);
    // ? assert(s.to_set().subset_of(Set::<u32>::range(0, BAYS)));
    lemma_len_subset(s.to_set(), Set::<u32>::range(0, BAYS));  // ◀ R2
}

// R3 · `let k = choose|k: int| 0 <= k < s.len() && s[k] == x;` and then `assert(t[k] == x);`
// change the CONTEXT. s.contains(x) is an `exists` over indices; choose names one, k. The goal
// t.contains(x), for t an edited copy of s, is an `exists` too, and Verus does not search for its
// witness: the assert mentions t at k, which supplies it.
proof fn r3_witness(s: Seq<u32>, x: u32, y: u32)
    requires
        s.len() > 0,
        s.contains(x),
        x != s[0],
    ensures
        s.update(0, y).contains(x),
{
    let k = choose|k: int| 0 <= k < s.len() && s[k] == x;
    // ? assert(k != 0);
    assert(s.update(0, y)[k] == x);  // ◀ R3
}

// R4 · `assert(a =~= b);` for two sets changes the CONTEXT: it compares them element by element
// (extensionality), and afterwards a == b is known. An `==` written directly in an ensures gets
// that comparison by itself; an `==` inside a spec fn's body does not, so a spec fn that states a
// set equality needs the assert first.
pub open spec fn halves_cover() -> bool {
    Set::<u32>::range(0, BAYS).filter(|i: u32| i % 2 == 0) + Set::<u32>::range(0, BAYS).filter(|i: u32| i % 2 == 1)
        == Set::<u32>::range(0, BAYS)
}

proof fn r4_cover()
    ensures
        halves_cover(),
{
    // ? assert(Set::<u32>::range(0, BAYS).filter(|i: u32| i % 2 == 0).contains(4));
    assert(Set::<u32>::range(0, BAYS).filter(|i: u32| i % 2 == 0) + Set::<u32>::range(0, BAYS).filter(|i: u32| i % 2 == 1) =~= Set::<u32>::range(0, BAYS));  // ◀ R4
}

// R5 · a struct invariant `ok(&self)` in `requires old(self).ok()` and `ensures final(self).ok()`
// changes the CONTEXT at the start (ok() of the old value is known) and the GOAL LIST at every
// return (ok() of the new value is a goal). Only what ok() says is known about the fields: here
// the counter n_open says the stack is non-empty only through the conjunct that links the two.
// A conjunct that some operation needs but ok() lacks shows up as a failure in that operation.
impl Park {
    pub closed spec fn ok(&self) -> bool {
        &&& self.n_open == self.open.len()  // ◀ R5
        &&& self.occupied.len() == BAYS  // ◀ W3
    }

    // Hand out the bay on top of the open stack, or None when every bay is taken.
    fn take_open(&mut self) -> (r: Option<u32>)
        requires
            old(self).ok(),
        ensures
            final(self).ok(),
            r is None ==> old(self).open.len() == 0,
            r is Some ==> final(self).open@ == old(self).open@.drop_last(),
    {
        if self.n_open == 0 {
            return None;
        }
        let b = self.open.pop().unwrap();
        self.n_open = self.n_open - 1;
        Some(b)
    }
}

// R6 · `x.wrapping_add(1)` changes the GOAL LIST: an exec `x + 1` adds the overflow goal
// x + 1 < 2^32, which no bound on a free-running counter can meet; wrapping_add adds no goal, and
// its value is (x + 1) % 2^32. A ring index is then `x % N`, which is always below N.
fn r6_next(x: u32) -> (r: (u32, usize))
    ensures
        r.0 == (x + 1) % 0x1_0000_0000,
        r.1 == x % 4,
{
    // ? let bad: u32 = x + 1;
    (x.wrapping_add(1), (x % 4) as usize)
}

// R7 · in `if b >= BAYS || !flags[b as usize] { … }` the left test changes the CONTEXT of the
// right one: `||` evaluates its right side only when the left is false, so the read flags[b]
// knows b < BAYS. A number that comes from outside (a driver, a device) is tested in that order:
// first the range, then the table.
fn r7_check(flags: &Vec<bool>, b: u32) -> (r: bool)
    requires
        flags.len() == BAYS,
    ensures
        r <==> b < BAYS && flags@[b as int],
{
    // ? if !flags[b as usize] || b >= BAYS { return false; }
    if b >= BAYS || !flags[b as usize] {
        return false;
    }
    true
}

// ==== Part W ==================================================================================

// W1 · R3 twice, on a stack that loses its FIRST entry: s.subrange(1, n) keeps every entry but
// s[0]. The direction "x in s, x != s[0] ==> x in the rest" needs the witness k - 1 (its index
// in the shorter sequence); the other direction, distinctness and the set equality Verus proves
// alone.
proof fn w1_drop_first(s: Seq<u32>)
    requires
        s.no_duplicates(),
        s.len() > 0,
    ensures
        s.subrange(1, s.len() as int).no_duplicates(),
        forall|x: u32| #[trigger] s.subrange(1, s.len() as int).contains(x) <==> s.contains(x) && x != s[0],
        s.subrange(1, s.len() as int).to_set() == s.to_set().remove(s[0]),
{
    assert forall|x: u32| s.contains(x) && x != s[0] implies #[trigger] s.subrange(1, s.len() as int).contains(x) by {
        let k = choose|k: int| 0 <= k < s.len() && s[k] == x;
        assert(s.subrange(1, s.len() as int)[k - 1] == x);  // ◀ W1
    }
}

// W2 · R1 + R2: a count n that mirrors a list of distinct bay numbers can take + 1. The bound
// comes from r2_bound, called on the list (a lemma call in exec code goes in a proof block).
fn w2_one_more(open: &Vec<u32>, n: u32) -> (m: u32)
    requires
        n == open.len(),
        open@.no_duplicates(),
        forall|k: int| 0 <= k < open.len() ==> #[trigger] open@[k] < BAYS,
    ensures
        m == n + 1,
{
    proof {
        r2_bound(open@);  // ◀ W2
    }
    n + 1
}

// W3 · R5 + R6 + R7: a car leaves bay b. b comes from outside, so it is checked before it is
// used: in range, then occupied (R7). A bad b changes nothing. A good one clears the flag and
// steps the wrapping counter (R6). ok() needs the occupied flags' length for the read and the
// write (R5): that conjunct is the W3 step in ok() above.
impl Park {
    fn leave(&mut self, b: u32) -> (r: bool)
        requires
            old(self).ok(),
        ensures
            final(self).ok(),
            r <==> b < BAYS && old(self).occupied@[b as int],
            r ==> final(self).occupied@ == old(self).occupied@.update(b as int, false)
                && final(self).served == (old(self).served + 1) % 0x1_0000_0000,
            !r ==> *final(self) == *old(self),
    {
        if b >= BAYS || !self.occupied[b as usize] { return false; }  // ◀ W3
        self.occupied.set(b as usize, false);
        // ? self.served = self.served + 1;
        self.served = self.served.wrapping_add(1);
        true
    }
}

} // verus!
