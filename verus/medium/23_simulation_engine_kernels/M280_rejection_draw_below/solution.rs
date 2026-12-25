// M280 | Unbiased bounded draw by rejection | 15-20 min | wrapping_sub, % by a variable (vstd div_mod lemmas), exists witness at an early return, forall over a loop's past, state as an iterate
// GOAL
//   A simulation needs random numbers below a bound n (which of n particles decays?), but its
//   generator returns 32-bit numbers. The remainder raw % n is biased when n does not divide 2^32.
//   Seen with 3 bits instead of 32: the 8 raw values 0..7 modulo n = 3 give 0, 1, 2, 0, 1, 2, 0, 1,
//   so 2 comes up less often. The cure is to reject the first 8 % 3 = 2 raw values: 2..7 are 6 values,
//   and each remainder comes up twice. With 32 bits: a raw value below threshold(n) = 2^32 % n is
//   rejected and the next one is drawn; the first one accepted gives raw % n. This is OpenBSD's
//   arc4random_uniform. Here the generator is xorshift32: the state is one u32, xs is one step, the
//   new state is also the number drawn, and stream(seed, k) is the state after k steps. So the k-th
//   raw value drawn from state seed is stream(seed, k), counting from k = 1.
//   (a) rejection_threshold(n) returns 2^32 % n. 2^32 does not fit in a u32, and types wider than
//       32 bits are banned: a 32-bit remainder is all that this needs.
//   (b) draw_below(n, max_tries) draws at most max_tries raw values. Some(x): x is the first accepted
//       one modulo n, and the state is that raw value. None: all max_tries values were rejected, and
//       the state is the last of them (unchanged when max_tries is 0). The budget max_tries makes the
//       loop end; without it, only luck does.
//   (c) accept_zone_whole_cycles(n): the number of accepted raw values, 2^32 - threshold(n), is a
//       multiple of n. They are consecutive, so each remainder 0..n-1 occurs equally often among them.
//       That is the counting behind "unbiased"; probability itself is not modeled.
//   The check does not see whether the generator is uniform: from state 0, xs gives only 0, so for
//   n = 3 every draw is rejected and the result is None.
//
// BANNED: u64, u128, usize, i64, i128, isize
//
// GUIDE
//   Entries R1–R7 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The functions and the lemma below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_multiples_basic, lemma_mod_sub_multiples_vanish};

verus! {

// BEGIN SPEC
// one xorshift32 step
spec fn xs(x: u32) -> u32 {
    let a = x ^ (x << 13);
    let b = a ^ (a >> 17);
    b ^ (b << 5)
}

// the state after k steps from seed
spec fn stream(seed: u32, k: nat) -> u32
    decreases k,
{
    if k == 0 { seed } else { xs(stream(seed, (k - 1) as nat)) }
}

// the step in exec code (given: nothing to do here)
fn next(x: u32) -> (r: u32)
    ensures
        r == xs(x),
{
    let a = x ^ (x << 13);
    let b = a ^ (a >> 17);
    b ^ (b << 5)
}

// raw values below this are rejected: 2^32 % n
spec fn threshold(n: u32) -> int {
    0x1_0000_0000int % (n as int)
}

// the first k raw values drawn from state seed are all rejected
spec fn all_rejected(seed: u32, n: u32, k: int) -> bool {
    forall|j: nat| 1 <= j <= k ==> #[trigger] stream(seed, j) < threshold(n)
}

// the k-th raw value drawn from state seed is the first one accepted
spec fn first_accepted(seed: u32, n: u32, k: nat) -> bool {
    &&& 1 <= k
    &&& all_rejected(seed, n, k - 1)
    &&& stream(seed, k) >= threshold(n)
}

struct Rng {
    state: u32,
}
// END SPEC

/* SKELETON · rejection_threshold
  1. A u32 with the same remainder modulo n as 2^32: the number 2^32 - n. Wrapping subtraction
     computes it from u32 values.                                                               R1
  2. Its remainder modulo n is the result. Before that line, tell the verifier in a proof block
     why taking n away from 2^32 leaves the remainder unchanged.                                R2
  Checkpoints (try them on a copy, with `tools/check-file <copy>`).
  - Without the lemma call of step 2: "postcondition not satisfied" on `t == threshold(n)`.
  - With `-` in place of the wrapping subtraction: "possible arithmetic underflow/overflow".
*/
// BEGIN SPEC
fn rejection_threshold(n: u32) -> (t: u32)
    requires
        n >= 1,
    ensures
        t == threshold(n),
// END SPEC
{
    proof { lemma_mod_sub_multiples_vanish(0x1_0000_0000, n as int); }
    0u32.wrapping_sub(n) % n
}

impl Rng {

/* SKELETON · draw_below
  1. Compute the threshold once, before the loop, with rejection_threshold.
  2. One loop, for i in 0..max_tries: one pass draws one raw value.
  3. Invariants. The loop forgets the `requires` and what you computed before it, so restate:
       n >= 1                             `% n` needs it
       what the threshold variable is     the comparison in the body needs it
     and say where the loop stands after i draws:
       the state                          an iterate of the step                                R3
       all draws so far were rejected     one of the frozen predicates says this                R4
  4. In the body: step the state, then compare it with the threshold.
  5. Accepted: return its remainder. The postcondition is an `exists`: just before the return, name
     the draw that was accepted, with a frozen predicate. In pass i it is not number i.         R5
  6. After the loop return None. The invariants at i = max_tries say what is needed.            W1
  Checkpoints (try them on a copy, with `tools/check-file <copy>`).
  - Without `n >= 1`: "possible division by zero" on the `%`.
  - Without the invariant about the threshold variable: "invariant not satisfied at end of loop body"
    on the invariant about the rejected draws, and "assertion failed" at step 5, with ✘ on the
    comparison with the threshold.
  - Without the invariant about the state: "assertion failed" at step 5 and "postcondition not
    satisfied" at both returns.
  - Without the invariant about the rejected draws: "assertion failed" at step 5, with ✘ on
    all_rejected, and "postcondition not satisfied" at the final None.
  - Without the assert of step 5: "postcondition not satisfied" at the `return`, with ✘ on
    the `exists`.
  - With number i in that assert: "assertion failed", with ✘ on `1 <= i` (false in the first pass)
    and on the comparison with the threshold (draw i was rejected in the pass before).
  - With `>` in place of `>=`: "invariant not satisfied at end of loop body" on the invariant
    about the rejected draws.
*/
// BEGIN SPEC
fn draw_below(&mut self, n: u32, max_tries: u32) -> (r: Option<u32>)
    requires
        n >= 1,
    ensures
        match r {
            Some(x) => exists|k: nat|
                {
                    &&& k <= max_tries
                    &&& #[trigger] first_accepted(old(self).state, n, k)
                    &&& final(self).state == stream(old(self).state, k)
                    &&& x == stream(old(self).state, k) % n
                },
            None => {
                &&& all_rejected(old(self).state, n, max_tries as int)
                &&& final(self).state == stream(old(self).state, max_tries as nat)
            },
        },
// END SPEC
{
    let t = rejection_threshold(n);
    for i in 0..max_tries
        invariant
            n >= 1,
            t == threshold(n),
            self.state == stream(old(self).state, i as nat),
            all_rejected(old(self).state, n, i as int),
    {
        self.state = next(self.state);
        if self.state >= t {
            // WHY: pass i makes draw number i + 1; the verifier does not look for the witness itself.
            assert(first_accepted(old(self).state, n, (i + 1) as nat));
            return Some(self.state % n);
        }
    }
    None
}

} // impl Rng

/* SKELETON · accept_zone_whole_cycles
  1. Name the quotient of 2^32 by n, and get the equation 2^32 = n * quotient + remainder from a
     lemma. The remainder is threshold(n).                                                      R6
  2. Assert what follows: 2^32 - threshold(n) is the quotient times n.                          R6
  3. A multiple of n has remainder 0 modulo n: use it for that quotient.                        R7
  Checkpoints (try them on a copy, with `tools/check-file <copy>`).
  - Without the lemma of step 1: "assertion failed" at step 2.
  - Without step 3: "postcondition not satisfied".
  - Without the assert of step 2 the lemma may pass, or fail with "postcondition not satisfied":
    whether the verifier finds that equation by itself depends on how the rest is written.
*/
// BEGIN SPEC
proof fn accept_zone_whole_cycles(n: u32)
    requires
        n >= 1,
    ensures
        (0x1_0000_0000 - threshold(n)) % (n as int) == 0,
// END SPEC
{
    let q = 0x1_0000_0000int / (n as int);
    lemma_fundamental_div_mod(0x1_0000_0000, n as int);
    assert(0x1_0000_0000 - threshold(n) == q * n);
    lemma_mod_multiples_basic(q, n as int);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (a) 0 - n, wrapped to 32 bits, is 2^32 - n (R1); a remainder does not change when the divisor
    is subtracted once (R2). (b) is W1 with a different result: not the number of the draw but the
    value, so the number must be supplied as a witness (R5). (c) is R6, then R7.
H2. (a) One lemma call, with 2^32 as the number, then one line of code. (b) After i draws the state
    is stream(old(self).state, i as nat) and all_rejected holds for i draws. The value drawn in pass
    i is draw number i + 1. If it is accepted, first_accepted holds for i + 1: assert exactly that.
    (c) Both lemmas are about the quotient q = 2^32 / n: the first gives 2^32 - threshold(n) == q * n,
    the second says that q * n has remainder 0.
H3. (a) The lemma is lemma_mod_sub_multiples_vanish(0x1_0000_0000, n as int). The line of code is R1's
        operation on 0 and n, and then % n.
    (b) invariant n >= 1, t == threshold(n), self.state == stream(old(self).state, i as nat),
            all_rejected(old(self).state, n, i as int),
        in the body, once self.state >= t:
            assert(first_accepted(old(self).state, n, (i + 1) as nat));
    (c) The equation in the middle: assert(0x1_0000_0000 - threshold(n) == q * n);
        R6's lemma goes before it, R7's lemma after it.
*/
