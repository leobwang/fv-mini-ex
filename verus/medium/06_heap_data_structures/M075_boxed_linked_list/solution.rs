// M075 | Boxed linked list | 10-15 min | enum with Box, recursive view, recursive exec fn, cursor loop
// GOAL
//   A cons list with a Seq view. Implement nth (recursively) and to_vec (with a loop that walks
//   a `&List` cursor down the list).
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two functions below have a SKELETON each: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · nth
  1. Between `// END SPEC` and the body's `{`, add `decreases self,`: recursive exec code needs it,
     and every recursive call must be on a part of self (here tail).                          R2
  2. `match self` binds references: x: &u64 (`*x` copies the value out), tail: &Box<List>.     R1
       Nil arm: impossible, since i < self.to_seq().len() and Nil's view is empty.
         Say so with unreached().                                                             R1
       Cons arm: index 0 is *x; otherwise the recursive call tail.nth(i - 1). Its requires for
         tail and its ensures (the induction hypothesis) need no extra line: to_seq unfolds one
         level by itself, and `i - 1` is safe in the branch where i != 0.                     R2
  Checkpoints. Without `decreases self,`: "recursive function must have a decreases clause",
  before verification starts. With `0` instead of unreached() in the Nil arm it still verifies:
  the arm is impossible, and unreached() says so and makes Verus check it.
*/
// BEGIN SPEC
enum List {
    Nil,
    Cons(u64, Box<List>),
}

impl List {
    spec fn to_seq(&self) -> Seq<u64>
        decreases self,
    {
        match self {
            List::Nil => seq![],
            List::Cons(x, tail) => seq![*x] + tail.to_seq(),
        }
    }

    fn nth(&self, i: usize) -> (r: u64)
        requires i < self.to_seq().len(),
        ensures r == self.to_seq()[i as int],
// END SPEC
        decreases self,
    {
        match self {
            List::Nil => unreached(),
            List::Cons(x, tail) => {
                if i == 0 {
                    *x
                } else {
                    tail.nth(i - 1)
                }
            },
        }
    }

    /* SKELETON · to_vec
      1. A new Vec v, and a cursor `let mut cur: &List = self;`.                               R3
      2. One `loop` with an invariant, an ensures and `decreases cur.to_seq().len()`:
           invariant: what v holds, followed by what is left at cur, is the whole list
             (the shape of W2's "seen + left == whole", with `+` on sequences (Seq
             concatenation) in place of `+` on numbers)                                       R3
           ensures: the postcondition itself, proved at the break                              R4
      3. Body: `match cur`. Nil: break. Cons(x, tail): push *x, then `cur = tail;`.            R3
      4. After the loop only its invariant and its ensures are known (R4): return v.
      Checkpoints. Without the loop's ensures: "postcondition not satisfied" on
      `ensures v@ == self.to_seq()`. Without the invariant: "loop invariant not satisfied" at the
      break, on the loop's ensures. Without the `decreases`: "loop must have a decreases clause".
      No assert is needed: Verus regroups `+` on sequences with push, and drops `+` with an
      empty Seq, by itself.
    */
    // BEGIN SPEC
    fn to_vec(&self) -> (v: Vec<u64>)
        ensures v@ == self.to_seq(),
    // END SPEC
    {
        let mut v: Vec<u64> = Vec::new();
        let mut cur: &List = self;
        loop
            invariant v@ + cur.to_seq() == self.to_seq(),
            ensures v@ == self.to_seq(),
            decreases cur.to_seq().len(),
        {
            match cur {
                List::Nil => {
                    break;
                },
                List::Cons(x, tail) => {
                    v.push(*x);
                    cur = tail;
                },
            }
        }
        v
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. nth: match on self (R1). On Cons, index 0 is the head; otherwise recurse into the tail with
    i - 1 (R2, W1). The Nil arm cannot happen because i < len. to_vec: walk a cursor down the
    list (R3) as W2 does, pushing each value instead of adding it.
H2. nth: a recursive exec fn needs `decreases self,` (R2) and the impossible arm gets
    unreached() (R1). to_vec: `loop` + `break` with `decreases cur.to_seq().len()`; keep the
    invariant "what I pushed, followed by what is left, is the whole list" (R3). After a `loop`,
    only its invariant and its ensures are known (R4), so give it an ensures.
H3. nth needs `decreases self,` and `List::Nil => unreached(),`.
    to_vec:  invariant v@ + cur.to_seq() == self.to_seq(),  ensures v@ == self.to_seq(),
    The Cons arm pushes *x and moves cur to tail; no assert is needed.
*/
