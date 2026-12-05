/* Guide for M210 (Store buffer forwarding).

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
  - From a terminal: `tools/check-file verus/medium/17_memory_hierarchy/M210_store_buffer_forwarding/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M210` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no memory, no store buffer).
Assumed: Verus basics (fn, proof fn, requires/ensures, while loops with invariants and
`decreases`, assert, proof { } blocks in exec code, Vec and v@, Seq, tuples, structs with
spec fns).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// last_odd(d, s) = the last odd entry of s, or d when s has none. Like a log replayed oldest
// first, it peels off the FIRST entry: an odd s[0] becomes the new default for the rest.
pub open spec fn last_odd(d: u32, s: Seq<u32>) -> u32
    decreases s.len(),
{
    if s.len() == 0 {
        d
    } else {
        last_odd(if s[0] % 2 == 1 { s[0] } else { d }, s.drop_first())
    }
}

// wipe(c, s) = the screen c (one u8 per pixel) after every pixel listed in s is set to 0, oldest
// entry first.
pub open spec fn wipe(c: Seq<u8>, s: Seq<u64>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() == 0 {
        c
    } else {
        wipe(c.update(s[0] as int, 0u8), s.drop_first())
    }
}

// A screen with a list of pixels still to clear; shown() is what the user sees.
pub struct Screen {
    pub px: Vec<u8>,
    pub todo: Vec<u64>,
}

impl Screen {
    pub open spec fn shown(&self) -> Seq<u8> {
        wipe(self.px@, self.todo@)
    }
}

// ==== Part R ==================================================================================

// R1 · a recursive call of the lemma itself changes the CONTEXT: it is the induction hypothesis.
// Call it on exactly the arguments the spec fn recurses on (here c with s[0] cleared, and
// s.drop_first()); `decreases s.len()` makes the call legal. Afterwards the claim is known for
// the shorter list, and one unfolding of wipe finishes the proof.
proof fn r1_wipe_len(c: Seq<u8>, s: Seq<u64>)
    ensures
        wipe(c, s).len() == c.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        // ? assert(wipe(c.update(s[0] as int, 0u8), s.drop_first()).len() == c.len());
        r1_wipe_len(c.update(s[0] as int, 0u8), s.drop_first());  // ◀ R1
    }
}

// R2 · `assert(s.push(x).drop_first() =~= s.drop_first().push(x));` changes the CONTEXT. A spec
// fn that peels off the FIRST entry, applied to s.push(x), recurses on s.push(x).drop_first().
// An induction hypothesis about the rest talks about s.drop_first().push(x). They are the same
// sequence, but only `=~=` (element by element) makes the verifier see it.
proof fn r2_push_front(d: u32, s: Seq<u32>, x: u32)
    requires
        s.len() > 0,
    ensures
        last_odd(d, s.push(x)) == last_odd(if s[0] % 2 == 1 { s[0] } else { d }, s.drop_first().push(x)),
{
    // ? assert(s.push(x)[0] == s[0]);
    assert(s.push(x).drop_first() =~= s.drop_first().push(x));  // ◀ R2
}

// R3 · `reveal_with_fuel(f, 2);` changes the CONTEXT: a recursive spec fn normally unfolds one
// level, and s.push(x) with s empty needs two (one for x, one for the empty rest). From this line
// on f unfolds two levels.
proof fn r3_base(d: u32, s: Seq<u32>, x: u32)
    requires
        s.len() == 0,
    ensures
        last_odd(d, s.push(x)) == if x % 2 == 1 { x } else { d },
{
    // ? assert(s.push(x).drop_first().len() == 0);
    reveal_with_fuel(last_odd, 2);  // ◀ R3
}

// R4 · `s.take(i)` is the first i entries. Two `=~=` facts change the CONTEXT: take(i + 1) is
// take(i) with s[i] pushed (so a push lemma applies to it), and take(s.len()) is s itself. Both
// are true but not seen without `=~=` when they sit inside a spec fn's argument. take(0) has
// length 0 without help.
proof fn r4_take(d: u32, s: Seq<u32>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        last_odd(d, s.take(i + 1)) == last_odd(d, s.take(i).push(s[i])),
        last_odd(d, s.take(s.len() as int)) == last_odd(d, s),
{
    // ? assert(s.take(0).len() == 0);
    assert(s.take(i + 1) =~= s.take(i).push(s[i]));  // ◀ R4
    assert(s.take(s.len() as int) =~= s);  // ◀ R4
}

// R5 · a loop counting DOWN, `while i > 0 … decreases i`, changes the GOAL LIST like any loop:
// the invariant must hold before, be kept by one pass, and give the ensures afterwards. Here it
// says "no entry from i up to n is 0" (the scanned, younger part); `return` inside the body ends
// the loop, and that path proves the ensures directly. The function's `requires` are not known
// inside the loop: restate what the reads need.
fn r5_last_zero(v: &Vec<u8>, n: usize) -> (r: Option<usize>)
    requires
        n <= v.len(),
    ensures
        r matches Some(k) ==> k < n && v[k as int] == 0 && forall|j: int| k < j < n ==> v[j] != 0,
        r is None ==> forall|j: int| 0 <= j < n ==> v[j] != 0,
{
    let mut i = n;
    while i > 0
        invariant
            i <= n,
            n <= v.len(),  // ◀ R5
            forall|j: int| i <= j < n ==> v[j] != 0,  // ◀ R5
        decreases i,
    {
        if v[i - 1] == 0 {
            return Some(i - 1);
        }
        i = i - 1;
    }
    None
}

// R6 · `t.update(i, v)[i] == v` is known only when 0 <= i < t.len() is known, while
// `t.update(i, v)[j] == t[j]` for j != i needs no bound. When t is a recursive spec fn's result,
// its length comes from a length lemma (R1's): calling it changes the CONTEXT.
proof fn r6_update(c: Seq<u8>, s: Seq<u64>, i: int, j: int)
    requires
        0 <= i < c.len(),
        j != i,
    ensures
        wipe(c, s).update(i, 9u8)[i] == 9,
        wipe(c, s).update(i, 9u8)[j] == wipe(c, s)[j],
{
    r1_wipe_len(c, s);  // ◀ R6
}

// R7 · in a `&mut self` fn the ensures compare final(self) (at the return) with old(self) (at the
// start). After `self.todo.push(p)` the verifier knows self.todo@ == old(self).todo@.push(p) and
// that px did not change, but nothing about shown(). A lemma call about each side, in a proof
// block, changes the CONTEXT.
impl Screen {
    fn clear_later(&mut self, p: u64)
        ensures
            final(self).todo@ == old(self).todo@.push(p),
            final(self).shown().len() == old(self).shown().len(),
    {
        self.todo.push(p);
        proof {
            // ? assert(self.todo@ == old(self).todo@.push(p));
            r1_wipe_len(self.px@, self.todo@);  // ◀ R7
            r1_wipe_len(old(self).px@, old(self).todo@);  // ◀ R7
        }
    }
}

// R8 · `q.remove(0)` changes the CONTEXT: it returns old(q)[0] and leaves
// q@ == old(q)@.remove(0), the rest shifted down. `c.set(k, x)` adds the GOAL k < c.len(); a
// `forall` over old(q) in `requires` gives it at index 0, since the returned value is old(q)[0].
// A u64 known to be below a usize length casts to usize exactly.
fn r8_pop_and_clear(c: &mut Vec<u8>, q: &mut Vec<u64>)
    requires
        old(q).len() > 0,
        forall|i: int| 0 <= i < old(q).len() ==> (#[trigger] old(q)[i]) < old(c).len(),  // ◀ R8
    ensures
        final(q)@ == old(q)@.drop_first(),
        final(c)@ == old(c)@.update(old(q)[0] as int, 0u8),
{
    let p = q.remove(0);
    // ? assert(p == old(q)[0]);
    c.set(p as usize, 0);
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: one more entry at the end of the log, proved by induction that follows
// last_odd's own recursion. Base case: fuel (R3). Step: the recursive call (R1) and the =~=
// that lines up the two sequences (R2).
proof fn w1_last_odd_push(d: u32, s: Seq<u32>, x: u32)
    ensures
        last_odd(d, s.push(x)) == if x % 2 == 1 { x } else { last_odd(d, s) },
    decreases s.len(),
{
    if s.len() == 0 {
        reveal_with_fuel(last_odd, 2);  // ◀ W1
    } else {
        w1_last_odd_push(if s[0] % 2 == 1 { s[0] } else { d }, s.drop_first(), x);  // ◀ W1
        assert(s.push(x).drop_first() =~= s.drop_first().push(x));  // ◀ W1
    }
}

// W2 · R4 + R5 + W1: find last_odd(0, v@) by scanning from the END. Invariant: the answer is
// last_odd of the unscanned prefix take(i), since the scanned entries (from i on) are all even.
// Before the loop take(len) is v@ (R4); each pass splits take(i) into take(i - 1) plus v[i - 1]
// (R4) and applies W1 to it; an odd v[i - 1] is the answer (early return, R5).
fn w2_youngest_odd(v: &Vec<u32>) -> (r: u32)
    ensures
        r == last_odd(0, v@),
{
    let mut i = v.len();
    assert(v@.take(i as int) =~= v@);  // ◀ W2
    while i > 0
        invariant
            i <= v.len(),
            last_odd(0, v@) == last_odd(0, v@.take(i as int)),  // ◀ W2
        decreases i,
    {
        let x = v[i - 1];
        proof {
            assert(v@.take(i as int) =~= v@.take(i - 1).push(x));  // ◀ W2
            w1_last_odd_push(0, v@.take(i - 1), x);  // ◀ W2
        }
        if x % 2 == 1 {
            return x;
        }
        i = i - 1;
    }
    0
}

} // verus!
