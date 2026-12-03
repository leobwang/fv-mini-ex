// M061 | Counter trait | 10-15 min | trait, spec fn in trait, method contracts, generic client
// GOAL
//   A trait describes counters by an abstract spec value. Implement it for two concrete
//   representations (Split's value is hi * 2^32 + lo), then write a generic client that only
//   knows the trait's contracts.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two impls and the function below each have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
trait Counter {
    spec fn value(&self) -> nat;

    fn get(&self) -> (r: u64)
        requires self.value() <= u64::MAX,
        ensures r == self.value();

    fn inc(&mut self)
        requires self.value() < 1000,
        ensures final(self).value() == old(self).value() + 1;
}

struct Simple {
    n: u64,
}

struct Split {
    hi: u32,
    lo: u32,
}
// END SPEC

/* SKELETON · Simple::get and Simple::inc
  Each fn in an impl has the trait's contract: the trait's requires are known at its start and
  the trait's ensures are its goal, with self.value() meaning this impl's value, self.n as nat.
  Write only the bodies; the contract is not repeated.                                         R1
  1. get: return the field that holds the value.                                                R1
  2. inc: add one to that field. The overflow check on `+ 1` is met by the trait's requires
     value < 1000, which the impl inherits (with value unfolded: n < 1000).                    R2
  Checkpoints. Without the assignment in inc, or with get returning 0: "postcondition not
  satisfied", pointing at that fn's `ensures` in the trait.
*/
impl Counter for Simple {
    // BEGIN SPEC
    spec fn value(&self) -> nat {
        self.n as nat
    }
    // END SPEC

    fn get(&self) -> (r: u64) {
        self.n
    }

    fn inc(&mut self) {
        self.n = self.n + 1;
    }
}

/* SKELETON · Split::get and Split::inc
  1. get: hi * 2^32 + lo, computed in u64. Widen each field to u64 before the arithmetic: on u32,
     hi * 2^32 does not fit (the literal 0x1_0000_0000 is not even a u32).                     R3
     The u64 result fits exactly: (2^32 - 1) * 2^32 + (2^32 - 1) == 2^64 - 1.
  2. inc: the goal is the trait's ensures with Split's value (R1). Add one to lo; if lo is
     u32::MAX, carry instead: lo becomes 0 and hi goes up by one (W1 is the same shape, a
     borrow). The inherited requires value < 1000 (R2) gives hi == 0 and lo < 1000, so no `+ 1`
     here can overflow.                                                                         W1
  Checkpoints. Without the `lo + 1` branch: "postcondition not satisfied", pointing at inc's
  `ensures` in the trait. Without widening, `(self.hi * 65536 * 65536 + self.lo) as u64`:
  "possible arithmetic underflow/overflow". The carry branch alone can be dropped and the
  solution still verifies: value < 1000 means it is never taken.
*/
impl Counter for Split {
    // BEGIN SPEC
    spec fn value(&self) -> nat {
        (self.hi as nat) * 0x1_0000_0000 + self.lo as nat
    }
    // END SPEC

    fn get(&self) -> (r: u64) {
        (self.hi as u64) * 0x1_0000_0000 + self.lo as u64
    }

    fn inc(&mut self) {
        if self.lo == u32::MAX {
            // WHY: value < 1000 forces hi == 0, so hi + 1 cannot overflow.
            self.lo = 0;
            self.hi = self.hi + 1;
        } else {
            self.lo = self.lo + 1;
        }
    }
}

/* SKELETON · inc_twice
  C is any type that implements Counter: c.value() has no known body here. Only the trait's
  contracts are known.                                                                           R4
  1. Call c.inc() twice. At each call the trait's requires (value < 1000, at c's current value)
     is a goal; afterwards its ensures is known, with old = c before that call and final = c
     after it.                                                                                   R4
  2. The second call's requires comes from the first call's ensures and value < 999.           W2
  Checkpoints. With only one call: "postcondition not satisfied" on the ensures of inc_twice.
*/
// BEGIN SPEC
fn inc_twice<C: Counter>(c: &mut C)
    requires c.value() < 999,
    ensures final(c).value() == old(c).value() + 2,
// END SPEC
{
    c.inc();
    c.inc();
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Each impl fn inherits the trait's requires and ensures (R1, R2): write only bodies, in exec
    arithmetic. inc_twice sees nothing of Simple or Split, only the trait's contracts (R4).
H2. Simple: return / bump n (value < 1000 rules out overflow, R2). Split::get: widen hi and lo to
    u64 before multiplying (R3). Split::inc: bump lo, with a carry when lo is u32::MAX, like W1's
    borrow; value < 1000 forces hi == 0. inc_twice: the first call's ensures gives the second
    call's requires (W2).
H3. Split::get:  (self.hi as u64) * 0x1_0000_0000 + self.lo as u64
    Split::inc:  if self.lo == u32::MAX { self.lo = 0; self.hi = self.hi + 1; } else { … }
*/
