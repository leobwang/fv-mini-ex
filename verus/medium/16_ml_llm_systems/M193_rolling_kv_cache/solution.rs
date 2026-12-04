// M193 | Rolling-buffer KV cache | 10-15 min | Ghost<Seq> history field, &mut self with well_formed, Vec::set, % by a variable, assert forall with a guarded lemma call, vstd div_mod lemma, nonlinear_arith
// GOAL
//   Sliding-window attention (Mistral) lets the query at token position q attend only the key
//   positions k with attends(q, k, W): k <= q and q - k < W, for a window of W positions (E127).
//   So the KV cache (the attention keys and values of past tokens) only needs the last W
//   positions: Mistral's rolling buffer cache has W slots and stores position p in slot p % W,
//   overwriting position p - W, which has just left the window. Here a slot holds one u32 that
//   stands for position p's keys and values.
//   RollingCache: slots is the buffer (W = slots.len()), n counts the tokens appended so far
//   (positions 0..n-1), and the ghost seen is their whole history: seen[p] is what position p
//   stored. well_formed (given) says W >= 1, seen has n entries, and every position p that the
//   newest query (position n - 1) attends sits in its slot: slots[p % W] == seen[p].
//   1. get(p) reads a position the newest query may attend (so p < n) and returns seen[p].
//   2. window_slots_differ: two positions q < p less than w apart use different slots,
//      p % w != q % w. This is why a write never destroys a live entry.
//   3. append(tok) writes the next position n and keeps well_formed: the window moves by one.
//   Model: one sequence's rolling buffer, one thread. W is the buffer's runtime length (Mistral
//   7B uses W = 4096), so every fact about `%` by W is nonlinear arithmetic.
//
// GUIDE
//   Entries R1–R6 and the worked combination W1: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two functions and the lemma below each have a SKELETON: the order in which those entries
//   are used.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;

verus! {

// BEGIN SPEC
spec fn attends(q: int, k: int, w: int) -> bool {
    k <= q && q - k < w
}

struct RollingCache {
    slots: Vec<u32>,
    n: u64,
    seen: Ghost<Seq<u32>>,
}

impl RollingCache {
    spec fn well_formed(&self) -> bool {
        &&& self.slots.len() >= 1
        &&& self.seen@.len() == self.n
        &&& forall|p: int| 0 <= p && attends(self.n - 1, p, self.slots.len() as int)
                ==> self.slots[p % (self.slots.len() as int)] == self.seen@[p]
    }
}
// END SPEC

impl RollingCache {
    /* SKELETON · get
      1. Take the buffer length as a u64, w = self.slots.len() as u64, and return the slot of p:
         slots[(p % w) as usize]. That is all: exec `%` on unsigned integers is the spec `%`, the
         value is < w, so the cast back to usize is exact and the index is in range. The goal
         r == seen[p] fires the forall in well_formed at p (its trigger is seen[p]), and the
         `requires` attends(n - 1, p, W) is exactly that forall's test at p.                  R1
      Checkpoints. With `self.slots[p as usize % self.slots.len()]` (the cast first):
      "postcondition not satisfied" on r == self.seen@[p as int], since `p as usize` may lose
      bits (usize can have 32). With `self.slots[p as usize]`: the same, plus "precondition not
      satisfied" on the read.
    */
// BEGIN SPEC
    fn get(&self, p: u64) -> (r: u32)
        requires
            self.well_formed(),
            attends(self.n - 1, p as int, self.slots.len() as int),
        ensures
            r == self.seen@[p as int],
// END SPEC
    {
        let w = self.slots.len() as u64;
        self.slots[(p % w) as usize]
    }
}

/* SKELETON · window_slots_differ
  1. Link each position to its quotient and remainder by w: the vstd lemma, once for p and once
     for q.                                                                                   R2
  2. Split: if p % w == q % w { … }. The else branch is the ensures itself; the then branch must
     be impossible.
  3. In the then branch, step 1 writes p - q as a difference of two multiples of w (w times
     each quotient; the equal remainders cancel), and the requires put p - q strictly between
     0 and w, where no such difference lies. One nonlinear assert concludes that the two
     quotients are equal; its `requires` are those two facts, which you write out with p, q, w
     and the quotients. Then p == q follows linearly from step 1, against q < p, so the
     branch is impossible and the ensures holds. R3 shows the idea on d * c.                   R3
  Checkpoints. Without one of the two lemma calls: "requires not satisfied" on the assert's
  difference equation (without both, "postcondition not satisfied" is listed before it).
  Without the `if` (the assert on its own): "requires not satisfied" on it too. Without the
  assert: "postcondition not satisfied". With `p - q < w` instead of `0 < p - q < w` in its
  requires: "assertion failed".
*/
// BEGIN SPEC
proof fn window_slots_differ(p: int, q: int, w: int)
    requires
        w >= 1,
        0 <= q < p,
        p - q < w,
    ensures
        p % w != q % w,
// END SPEC
{
    lemma_fundamental_div_mod(p, w);
    lemma_fundamental_div_mod(q, w);
    if p % w == q % w {
        // WHY: the difference equation holds only in this branch (equal remainders), and
        // nonlinear_arith sees only its own requires.
        assert(p / w == q / w) by (nonlinear_arith)
            requires p - q == w * (p / w) - w * (q / w), 0 < p - q < w;
    }
}

impl RollingCache {
    /* SKELETON · append
      1. Write tok into the slot of the new position, the OLD n: w = self.slots.len() as u64,
         i = (self.n % w) as usize, then self.slots.set(i, tok). Afterwards only slot i
         changed.                                                                         R1, R5
      2. Advance: self.n = self.n + 1 (n < u64::MAX is required, so no overflow), and push tok
         onto the ghost history, self.seen = Ghost(…).                                         R4
      3. Re-prove well_formed's third line for the new state: one `assert forall … implies …`
         over p, whose text is that line with self now the new state. Two kinds of p are in the
         new window. The new position, p == old(self).n, sits in slot i, which holds tok ==
         seen[p]. An older p < old(self).n was in the old window, and its slot is not i: that
         is window_slots_differ at the old n and p. Call it only for those p, under an `if`
         inside the block.                                                                R6, W1
      Checkpoints. Without step 3: "postcondition not satisfied" on final(self).well_formed(),
      with ✘ on well_formed() and on its forall's `….slots.view().index(p % …) == ….seen.index(p)`
      (the tree writes final(self) as mut_ref_future(old(self))). With the call outside the
      `if`: "precondition not satisfied" on the call, at the lemma's `0 <= q < p` (the lemma's
      q is the forall's p, which at the new position equals old n, the lemma's p, so q < p fails).
      Without the call: "assertion failed" on the assert forall. With steps 1 and 2 swapped (the
      slot of the new n): "assertion failed" on the assert forall.
    */
// BEGIN SPEC
    fn append(&mut self, tok: u32)
        requires
            old(self).well_formed(),
            old(self).n < u64::MAX,
        ensures
            final(self).well_formed(),
            final(self).slots.len() == old(self).slots.len(),
            final(self).n == old(self).n + 1,
            final(self).seen@ == old(self).seen@.push(tok),
// END SPEC
    {
        let w = self.slots.len() as u64;
        // WHY: the slot of the new position, the old n; computing it after n += 1 is off by one.
        let i = (self.n % w) as usize;
        self.slots.set(i, tok);
        self.n = self.n + 1;
        self.seen = Ghost(self.seen@.push(tok));
        assert forall|p: int| 0 <= p && attends(self.n - 1, p, self.slots.len() as int)
            implies self.slots[p % (self.slots.len() as int)] == self.seen@[p] by {
            // WHY: the lemma needs q < p, so the new position (p == old n) stays outside the if.
            if p < old(self).n {
                window_slots_differ(old(self).n as int, p, self.slots.len() as int);
            }
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. get is R1 as it stands. window_slots_differ is R2 followed by R3 on the difference p - q.
    append writes, advances, then re-proves the window as W1 does, with the lemma in R6's place.
H2. window_slots_differ: lemma_fundamental_div_mod on p and on q (R2); under
    `if p % w == q % w`, one nonlinear assert (R3) that p / w == q / w, from p - q written with
    the two quotients and 0 < p - q < w. append: set slot n % W while n is still the old n (R5),
    then n += 1 and the ghost push (R4); then `assert forall|p: int| <well_formed's third line>
    implies … by { if p < old(self).n { window_slots_differ(…); } }` (R6, W1).
H3. get:    let w = self.slots.len() as u64; self.slots[(p % w) as usize]
    window_slots_differ, after the two lemma calls, under `if p % w == q % w`:
      assert(p / w == q / w) by (nonlinear_arith)
          requires p - q == w * (p / w) - w * (q / w), 0 < p - q < w;
    append, after set, n += 1 and self.seen = Ghost(self.seen@.push(tok)):
      assert forall|p: int| 0 <= p && attends(self.n - 1, p, self.slots.len() as int)
          implies self.slots[p % (self.slots.len() as int)] == self.seen@[p] by {
          if p < old(self).n { window_slots_differ(old(self).n as int, p, self.slots.len() as int); }
      }
*/
