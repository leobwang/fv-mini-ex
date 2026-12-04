/* Guide for H141 (Descriptor tables with shared open-file refcounts).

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
  - From a terminal: `tools/check-file verus/hard/21_kernel_services/H141_fd_refcounts_two_processes/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H141` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a storage rack: two shelves of
4 bins, each bin holding a weight, stand in for the two descriptor tables, and the rack's load
counter stands in for the reference counts; weights are summed, where the exercise counts).
Assumed: Verus basics (fn, spec fn, proof fn, requires/ensures, for loops with invariants, Vec
and v@, structs with a well-formedness predicate, &mut self with old(self)/final(self)), and
M253's entries.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// total(s) = the sum of the weights in s. Like count in the exercise it peels off the LAST
// element: total(s) is defined from total(s.drop_last()).
pub open spec fn total(s: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { total(s.drop_last()) + s.last() as nat }
}

// A scale: 4 bins and the sum of their weights.
pub struct Scale {
    pub w: Vec<u8>,
    pub sum: u64,
}

impl Scale {
    pub open spec fn ok(&self) -> bool {
        &&& self.w.len() == 4
        &&& self.sum == total(self.w@)
    }
}

// A rack: two shelves of 4 bins, and the load of both shelves together.
pub struct Rack {
    pub shelves: Vec<Vec<u8>>,
    pub load: u32,
}

impl Rack {
    pub open spec fn ok(&self) -> bool {
        &&& self.shelves.len() == 2
        &&& self.shelves[0]@.len() == 4
        &&& self.shelves[1]@.len() == 4
        &&& self.load == total(self.shelves[0]@) + total(self.shelves[1]@)
    }
}

// ==== Part R ==================================================================================

// R1 · an induction lemma about `s.update(i, x)` changes the GOAL of each case. total peels the
// last element, so the proof follows it: decreases s.len(), and the recursive call at
// s.drop_last() is the induction hypothesis. When i is the last index, dropping the last element
// of s.update(i, x) gives s.drop_last(); otherwise update and drop_last commute. Neither is seen
// without an assert of the sequence equality (`=~=`, or `==` in an assert). Written without subtraction: total(new) + old entry == total(s) + x.
// It is declared `broadcast` for R2; a direct call works as for any lemma.
pub broadcast proof fn r1_total_update(s: Seq<u8>, i: int, x: u8)
    requires
        0 <= i < s.len(),
    ensures
        #[trigger] total(s.update(i, x)) + s[i] == total(s) + x,
    decreases s.len(),
{
    if i == s.len() - 1 {
        assert(s.update(i, x).drop_last() =~= s.drop_last());  // ◀ R1
    } else {
        r1_total_update(s.drop_last(), i, x);  // ◀ R1
        // ? assert(s.update(i, x).drop_last() == s.drop_last().update(i, x));
        assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x));  // ◀ R1
    }
}

// R2 · `broadcast use l;` changes the CONTEXT: from that line on, the `ensures` of the broadcast
// proof fn l holds for every argument whose trigger term appears in the function. No call is
// needed. A term counts even when it is only mentioned: an assert that is always true because a
// nat is >= 0 still puts total(s.update(i, 0)) into play, and the lemma's fact about it follows.
// (A syntactically trivial assert such as f(c) == f(c) is different: the solver drops it.)
proof fn r2_heavy(s: Seq<u8>, i: int)
    requires
        0 <= i < s.len(),
        s[i] == 200,
    ensures
        total(s) >= 200,
{
    broadcast use r1_total_update;  // ◀ R2
    // ? assert(total(s) >= 200);
    assert(total(s.update(i, 0)) >= 0);  // ◀ R2
}

// R3 · a bound lemma, proved by induction, then called before an exec `+`, changes the CONTEXT:
// the verifier has no idea how large total(s) is, so `t + 1` on a u32 equal to it may overflow.
// After the call it knows t <= 255 * 4 = 1020.
pub proof fn r3_total_bound(s: Seq<u8>)
    ensures
        total(s) <= 255 * s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        r3_total_bound(s.drop_last());  // ◀ R3
    }
}

fn r3_add_one(v: &Vec<u8>, t: u32) -> (r: u32)
    requires
        v.len() == 4,
        t == total(v@),
    ensures
        r == total(v@) + 1,
{
    proof {
        r3_total_bound(v@);  // ◀ R3
    }
    t + 1
}

// R4 · `r[p].set(i, x)` on a Vec<Vec<u8>> changes the CONTEXT: row p's view is the old one
// updated at i, and the number of rows and every other row are unchanged. It adds two goals:
// p < r.len() for the outer index and i < r[p].len() for the set.
fn r4_nested_set(r: &mut Vec<Vec<u8>>, p: usize, i: usize, x: u8)
    requires
        old(r).len() == 2,
        p < 2,
        i < old(r)[p as int].len(),  // ◀ R4
    ensures
        final(r).len() == 2,
        final(r)[p as int]@ == old(r)[p as int]@.update(i as int, x),
        final(r)[1 - p]@ == old(r)[1 - p]@,
{
    r[p].set(i, x);
    // ? assert(r[1 - p as int] == old(r)[1 - p as int]);
}

// R5 · a lemma about two states, called as `l(old(self), self, …)` after the writes, changes the
// CONTEXT: old(self) is the struct at entry and self the struct now, so the lemma's `ensures`
// (here "the new state is ok") becomes known about self. This is how a well-formedness proof
// that needs a lemma (R1 here) is kept out of the exec code.
proof fn r5_fill_ok(a: &Scale, b: &Scale, i: int, x: u8)
    requires
        a.ok(),
        0 <= i < 4,
        a.w@[i] == 0,
        b.w@ == a.w@.update(i, x),
        b.sum == a.sum + x,
    ensures
        b.ok(),
{
    r1_total_update(a.w@, i, x);
}

impl Scale {
    fn r5_fill(&mut self, i: usize, x: u8)
        requires
            old(self).ok(),
            i < 4,
            old(self).w[i as int] == 0,
            old(self).sum < 1000,
        ensures
            final(self).ok(),
    {
        self.w.set(i, x);
        self.sum = self.sum + x as u64;
        proof { r5_fill_ok(old(self), self, i as int, x); }  // ◀ R5
        // ? proof { r5_fill_ok(self, self, i as int, x); }
    }
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 + R4 + R5: put weight x into bin i of shelf p of the rack, keeping ok(). One bin
// changes, from w to x, and the load changes by - w + x.
//   the lemma: given a's ok() and a b that differs by that one bin and that load change, b is ok().
//     With R1 broadcast it needs no other line (R2).
//   the body: the bounds on both shelves (R3) so `+ x` cannot overflow; R1 called directly at
//     x = 0, which says the shelf's total is at least w, so load >= w and `- w` cannot underflow;
//     the nested set (R4); the lemma with old(self) and self (R5). The body has no broadcast use,
//     so the lemma's fact at x is not known there: the last call is what proves ok().
proof fn w1_rack_step(a: &Rack, b: &Rack, p: int, i: int, x: u8)
    requires
        a.ok(),
        0 <= p < 2,
        0 <= i < 4,
        b.shelves.len() == 2,
        b.shelves[p]@ == a.shelves[p]@.update(i, x),
        b.shelves[1 - p]@ == a.shelves[1 - p]@,
        b.load + a.shelves[p]@[i] == a.load + x,
    ensures
        b.ok(),
{
    broadcast use r1_total_update;  // ◀ W1
}

impl Rack {
    fn w1_restock(&mut self, p: usize, i: usize, x: u8)
        requires
            old(self).ok(),
            p < 2,
            i < 4,
        ensures
            final(self).ok(),
            final(self).shelves[p as int]@ == old(self).shelves[p as int]@.update(i as int, x),
    {
        let w = self.shelves[p][i];
        proof {
            r3_total_bound(self.shelves[0]@);  // ◀ W1
            r3_total_bound(self.shelves[1]@);  // ◀ W1
            r1_total_update(self.shelves[p as int]@, i as int, 0);  // ◀ W1
        }
        self.shelves[p].set(i, x);
        self.load = self.load - w as u32 + x as u32;
        proof { w1_rack_step(old(self), self, p as int, i as int, x); }  // ◀ W1
    }
}

} // verus!
