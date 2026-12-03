/* Guide for M075 (Boxed linked list).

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
  - From a terminal: `tools/check-file verus/medium/06_heap_data_structures/M075_boxed_linked_list/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M075` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Seq view of a list, no
indexing, no Vec built from a list).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, u32/u64, Vec and v@,
spec fn, proof fn, recursive spec fns with decreases), Rust enums and `match`.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Chain of u8 digits: End, or a digit followed by the rest of the chain in a Box. In spec code a
// Box is invisible: `rest.size()` works on a `Box<Chain>` (and on a `&Box<Chain>`) directly.
// size() counts the links, total() adds the digits, small() says every digit is below 10. Each
// unfolds one level by itself: for a Link, the verifier knows size() == 1 + rest.size().
enum Chain {
    End,
    Link(u8, Box<Chain>),
}

impl Chain {
    spec fn size(&self) -> nat
        decreases self,
    {
        match self {
            Chain::End => 0,
            Chain::Link(_, rest) => 1 + rest.size(),
        }
    }

    spec fn total(&self) -> nat
        decreases self,
    {
        match self {
            Chain::End => 0,
            Chain::Link(d, rest) => *d as nat + rest.total(),
        }
    }

    spec fn small(&self) -> bool
        decreases self,
    {
        match self {
            Chain::End => true,
            Chain::Link(d, rest) => *d < 10 && rest.small(),
        }
    }

    // last_digit() is the digit in the final link (0 for End).
    spec fn last_digit(&self) -> u8
        decreases self,
    {
        match self {
            Chain::End => 0,
            Chain::Link(d, rest) => if rest.size() == 0 { *d } else { rest.last_digit() },
        }
    }

// ==== Part R ==================================================================================

    // R1 · `match self { … }` on a `&self` binds references (`d: &u8`, `rest: &Box<Chain>`; `*d`
    // copies the digit out), and in each arm the verifier knows which variant self is. An arm that
    // the `requires` rule out gets `unreached()`, which adds the GOAL `false` there: provable only
    // because the arm's CONTEXT is contradictory (here size() > 0, but End has size 0).
    fn r1_first(&self) -> (r: u8)
        requires
            self.size() > 0,  // ◀ R1
        ensures
            r <= self.total(),
    {
        match self {
            Chain::End => {
                // ? assert(false);
                unreached()
            },
            Chain::Link(d, _) => *d,
        }
    }

    // R2 · a recursive exec fn needs `decreases self` (without it Verus rejects the function before
    // verifying: "recursive function must have a decreases clause"); each call must be on a part of
    // self, such as `rest`. A recursive call changes the CONTEXT like any call: its `ensures` for
    // rest become known (the induction hypothesis), and its `requires` for rest become a GOAL. Here
    // the bound on total() passes down to rest, and keeps `*d as u64 + t` from overflowing.
    fn r2_total(&self) -> (s: u64)
        requires
            self.total() <= 1000,  // ◀ R2
        ensures
            s == self.total(),
        decreases self,
    {
        match self {
            Chain::End => 0,
            Chain::Link(d, rest) => {
                let t = rest.r2_total();
                // ? assert(t == rest.total());
                // ? let again = self.r2_total();
                *d as u64 + t
            },
        }
    }

    // R3 · a cursor `let mut cur: &Chain = self;` walks the chain in a loop: `cur = rest;` moves it
    // one link on (a `&Box<Chain>` turns into a `&Chain` by itself). The loop's CONTEXT knows nothing
    // about cur except the invariant, so the invariant ties cur to self: "the answer for self is
    // the part already seen combined with the answer for cur". The measure `decreases cur.size()`
    // shrinks because rest is smaller than cur. (The loop's `ensures` is R4.)
    fn r3_all_small(&self) -> (b: bool)
        ensures
            b == self.small(),
    {
        let mut cur: &Chain = self;
        loop
            invariant
                self.small() == cur.small(),  // ◀ R3
            ensures
                cur.small(),
            decreases cur.size(),
        {
            match cur {
                Chain::End => break,
                Chain::Link(d, rest) => {
                    if *d >= 10 {
                        return false;
                    }
                    cur = rest;
                    // ? cur = self;
                },
            }
        }
        true
    }

    // R4 · `loop { … break; … }` with `ensures E` changes the CONTEXT after the loop: there only
    // the loop's `invariant` and its `ensures` are known. E is proved at every `break` (in the End
    // arm, where cur is End) and is known afterwards. Without E the verifier no longer knows that
    // the cursor reached the end.
    fn r4_size(&self) -> (n: u64)
        requires
            self.size() <= 1000,
        ensures
            n == self.size(),
    {
        let mut n: u64 = 0;
        let mut cur: &Chain = self;
        loop
            invariant
                n + cur.size() == self.size(),
                self.size() <= 1000,
            ensures
                cur.size() == 0,  // ◀ R4
            decreases cur.size(),
        {
            match cur {
                Chain::End => {
                    // ? assert(cur.size() == 0);
                    break;
                },
                Chain::Link(_, rest) => {
                    n = n + 1;
                    cur = rest;
                },
            }
        }
        // ? assert(n + cur.size() == self.size());
        n
    }

// ==== Part W ==================================================================================

    // W1 · R1 + R2: the digit in the final link. A recursive fn with `decreases self` (R2); its End
    // arm is ruled out by the `requires` (R1). Inside the Link arm, `match &**rest` looks at the
    // next link: when it is End, d is the last digit; otherwise recurse, and the recursive call's
    // `requires` holds because rest is a Link.
    fn w1_last(&self) -> (r: u8)
        requires
            self.size() > 0,  // ◀ W1
        ensures
            r == self.last_digit(),
        decreases self,
    {
        match self {
            Chain::End => unreached(),
            Chain::Link(d, rest) => match &**rest {
                Chain::End => *d,
                Chain::Link(_, _) => rest.w1_last(),
            },
        }
    }

    // W2 · R3 + R4: add up the digits with a cursor and a u64 running total t.
    //   invariant: what t holds plus what is left at cur is the whole total (R3), and the bound
    //     restated from `requires` (a loop does not see the function's `requires`), so `t + d`
    //     cannot overflow: t + d <= self.total() <= 1_000_000;
    //   ensures: at the break nothing is left at cur (R4); after the loop t is the whole total.
    fn w2_total_loop(&self) -> (t: u64)
        requires
            self.total() <= 1_000_000,
        ensures
            t == self.total(),
    {
        let mut t: u64 = 0;
        let mut cur: &Chain = self;
        loop
            invariant
                t + cur.total() == self.total(),  // ◀ W2
                self.total() <= 1_000_000,  // ◀ W2
            ensures
                cur.total() == 0,  // ◀ W2
            decreases cur.size(),
        {
            match cur {
                Chain::End => break,
                Chain::Link(d, rest) => {
                    t = t + *d as u64;
                    cur = rest;
                },
            }
        }
        t
    }
}

} // verus!
