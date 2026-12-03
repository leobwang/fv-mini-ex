// E052 | Calc chain | 1-2 min | calc!, vstd pow2, lemma_pow2_adds
// GOAL
//   Prove pow2(a + b + c) == pow2(a) * pow2(b) * pow2(c) for a, b, c: nat, where pow2(e) is 2^e
//   (vstd::arithmetic::power2). The body holds a calc! chain with empty justification blocks
//   { }: fill each block with one call of lemma_pow2_adds(e1, e2), which ensures
//   pow2(e1 + e2) == pow2(e1) * pow2(e2).
//
// GUIDE
//   Entry R1 (the one new construct) and W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::calc_macro::calc;
use vstd::arithmetic::power2::{pow2, lemma_pow2_adds};

verus! {

/* SKELETON · pow2_three
  1. The calc! chain below has two steps, each with its own block { }. A block proves its own
     step only, so each block gets one lemma call.                                             R1
  2. Step 1, pow2(a + b + c) == pow2(a + b) * pow2(c): which split e1 + e2 of the exponent
     a + b + c does it use? Call lemma_pow2_adds at that split in its block.                    R1
  3. Step 2, pow2(a + b) * pow2(c) == pow2(a) * pow2(b) * pow2(c): the same for a + b.         R1
  Checkpoints. Without step 1's call: "assertion failed" on the calc!, and the note under it
  shows the step, pow2(clip(nat, clip(nat, a + b) + c)) == clip(nat, pow2(clip(nat, a + b)) *
  pow2(c)). Without step 2's call: the same error, with step 2 in the note.
*/
// BEGIN SPEC
proof fn pow2_three(a: nat, b: nat, c: nat)
    ensures pow2(a + b + c) == pow2(a) * pow2(b) * pow2(c),
// END SPEC
{
    calc! {
        (==)
        pow2(a + b + c); { lemma_pow2_adds(a + b, c); }
        pow2(a + b) * pow2(c); { lemma_pow2_adds(a, b); }
        pow2(a) * pow2(b) * pow2(c);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A calc! block proves one step of the chain, and only with what is written inside it (R1).
H2. Step 1 splits the exponent a + b + c as (a + b) + c; step 2 splits a + b as a + b. The
    lemma's two arguments are the two parts of the split (R1).
H3. calc! { (==) pow2(a + b + c); { lemma_pow2_adds(a + b, c); } pow2(a + b) * pow2(c); { … }
    pow2(a) * pow2(b) * pow2(c); }
*/
