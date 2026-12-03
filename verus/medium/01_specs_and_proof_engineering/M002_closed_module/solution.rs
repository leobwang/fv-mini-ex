// M002 | Closed spec behind a module | 5-10 min | mod, pub closed spec fn, exported lemmas, as int
// GOAL
//   Prove even(2k) for every nat k (lemma_even_double) and even(2a + 4b) for all nats a, b
//   (lemma_even_combo). Module `parity` exports a closed predicate `even` plus three lemmas.
//   Outside the module the body of `even` is invisible (and cannot be revealed), so reason with
//   the lemmas only.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each lemma below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · lemma_even_double
  1. Split on k: k == 0 is the base case, k > 0 the step. The split also lets the recursive
     call terminate (`decreases k` is already in the spec).                                    R4
  2. Base: outside `parity` nothing says even(0) except an exported lemma. Call it.            R1
  3. Step: the induction hypothesis is a call of lemma_even_double itself at k - 1. `k - 1` on
     nats is an int, so the argument needs a cast back to nat.                                 R4, R3
  4. Then one exported lemma takes even(2 * (k - 1)) to even(2 * k): the one whose requires you
     now know (2 * (k - 1) + 2 is 2 * k by arithmetic).                                        R2
  Checkpoints. Without the base call: "postcondition not satisfied" on the ensures. Without the
  recursive call: "precondition not satisfied" on the step lemma's `requires even(n)`. Without
  the step lemma: "postcondition not satisfied". Without the case split (all three calls made
  for every k): two errors, "could not prove termination" on the recursive call and
  "precondition not satisfied" on the step lemma's `requires even(n)` (at k == 0 nothing is
  known about the cast `(k - 1) as nat`).
*/
// BEGIN SPEC
mod parity {
    use vstd::prelude::*;

    pub closed spec fn even(n: int) -> bool {
        n % 2 == 0
    }

    pub proof fn lemma_even_zero()
        ensures even(0),
    {
    }

    pub proof fn lemma_even_add2(n: int)
        requires even(n),
        ensures even(n + 2),
    {
    }

    pub proof fn lemma_even_add(a: int, b: int)
        requires even(a), even(b),
        ensures even(a + b),
    {
    }
}

use parity::*;

proof fn lemma_even_double(k: nat)
    ensures even(2 * k as int),
    decreases k,
// END SPEC
{
    if k == 0 {
        lemma_even_zero();
    } else {
        lemma_even_double((k - 1) as nat);
        lemma_even_add2(2 * (k - 1));
    }
}

/* SKELETON · lemma_even_combo
  1. Write 2a + 4b as a sum of two terms, each of the form 2 * m with m a nat.
  2. Get even(...) of each term from lemma_even_double, called like an exported lemma.          R2
  3. Combine the two facts with the two-premise exported lemma. Its parameters are int, so a
     nat argument needs `as int`.                                                              R2, R3
  Checkpoints. Without either lemma_even_double call: "precondition not satisfied" on the
  combining lemma's `requires even(a), even(b)`. Without the combining call: "postcondition
  not satisfied" on the ensures.
*/
// BEGIN SPEC
proof fn lemma_even_combo(a: nat, b: nat)
    ensures even((2 * a + 4 * b) as int),
// END SPEC
{
    lemma_even_double(a);
    lemma_even_double(2 * b);
    lemma_even_add(2 * a as int, 2 * (2 * b) as int);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Without the body, `even(4)` is as mysterious as `f(4)` for a function f you know nothing
    about: only the exported lemmas tell you anything (R1). A call adds its ensures once you have its requires (R2).
H2. lemma_even_double: induction on k (R4). Base: lemma_even_zero (R1). Step: the hypothesis at
    k - 1, then lemma_even_add2 (R2); W1 has the same shape on multiples of 3.
    lemma_even_combo: 2a + 4b = 2*a + 2*(2b); two doubles, combined with lemma_even_add, with the
    nat arguments cast by `as int` (R3), as in W2.
H3. step: lemma_even_double((k - 1) as nat); lemma_even_add2(2 * (k - 1));
    combo: lemma_even_double(a); lemma_even_double(2 * b);
           lemma_even_add(2 * a as int, 2 * (2 * b) as int);
*/
