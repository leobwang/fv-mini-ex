// M006 | Even/odd mutual recursion | 10-15 min | mutually recursive spec fns, induction, simultaneous induction, loop invariant over a recursive predicate
// GOAL
//   is_even and is_odd are defined in terms of each other. Prove that exactly one of them holds at
//   every n, and how is_even and is_odd of a + b follow from is_even(a) and is_even(b). Then
//   implement is_even as an exec check, for instance with a loop. % is banned: everything is proved
//   from the two definitions, not by a detour through n % 2.
// BANNED: %, rlimit
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two lemmas and the function below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · lemma_even_xor_odd
  1. Make the lemma recursive: `decreases n,` after the ensures (below END SPEC, before `{`).   R1
  2. Case n == 0: the fact follows from the definitions; nothing to write.
  3. Case n > 0: one recursive call on n - 1, written `(n - 1) as nat` and guarded by
     `if n > 0`. Its ensures at n - 1 is the induction hypothesis.                             R1
     is_even(n) unfolds to is_odd(n - 1) and is_odd(n) to is_even(n - 1) (R2), so the fact at n
     is the fact at n - 1 with its two sides swapped.                                          W1
  Checkpoints. Without the recursive call: "postcondition not satisfied" on the ensures. Without
  `decreases n`: "recursive function must have a decreases clause". With the call not guarded by
  `if n > 0`: "could not prove termination" on the call.
*/
// BEGIN SPEC
spec fn is_even(n: nat) -> bool
    decreases n,
{
    if n == 0 { true } else { is_odd((n - 1) as nat) }
}

spec fn is_odd(n: nat) -> bool
    decreases n,
{
    if n == 0 { false } else { is_even((n - 1) as nat) }
}

proof fn lemma_even_xor_odd(n: nat)
    ensures
        is_even(n) != is_odd(n),
// END SPEC
    decreases n,
{
    if n > 0 {
        lemma_even_xor_odd((n - 1) as nat);
    }
}

/* SKELETON · lemma_parity_add
  1. Induction on b, with a fixed: `decreases b,`, and for b > 0 one recursive call at
     (a, b - 1).                                                                               R1 W2
     is_even(a + b) unfolds to is_odd(a + b - 1) and is_odd(a + b) to is_even(a + b - 1) (R2):
     each clause at b needs the OTHER clause at b - 1. The lemma states both, so the one call
     supplies both (R3).
  2. Still in the case b > 0: the right-hand sides speak of is_even(b), which unfolds to
     is_odd(b - 1), while the induction hypothesis speaks of is_even(b - 1). The first lemma,
     called at b - 1, links the two.                                                           W2
  3. Case b == 0: the is_even clause follows from the definitions. The is_odd clause asks for
     is_odd(a) == !is_even(a): the first lemma's fact, at a.
  Checkpoints. Without the recursive call, or without the call of the first lemma at b - 1:
  "postcondition not satisfied" on both ensures clauses. Without the step 3 call:
  "postcondition not satisfied" on the is_odd clause only. Without `decreases b`: "recursive
  function must have a decreases clause".
*/
// BEGIN SPEC
proof fn lemma_parity_add(a: nat, b: nat)
    ensures
        is_even(a + b) == (is_even(a) == is_even(b)),
        is_odd(a + b) == (is_even(a) != is_even(b)),
// END SPEC
    decreases b,
{
    if b > 0 {
        lemma_parity_add(a, (b - 1) as nat);
        lemma_even_xor_odd((b - 1) as nat);
    } else {
        lemma_even_xor_odd(a);
    }
}

/* SKELETON · check_even
  1. A while loop that counts i from 0 up to n and keeps a bool that flips on every pass. Its
     invariant says the bool is is_even of the counter (R5), plus `i <= n`; `decreases n - i`.
  2. Keeping the invariant: after the pass it must hold at i + 1, and is_even(i + 1) unfolds to
     is_odd(i) (R2), which the invariant does not mention. Call lemma_even_xor_odd at `i as nat`
     in a `proof { }` block inside the loop body (R4).
  3. After the loop i == n, so the bool is the answer.
  Checkpoints. Without the step 2 call: "invariant not satisfied at end of loop body" on the
  bool's invariant. Without `i <= n`: "postcondition not satisfied" on the ensures of check_even.
  Without `decreases`: "loop must have a decreases clause".
*/
// BEGIN SPEC
fn check_even(n: u64) -> (b: bool)
    ensures b == is_even(n as nat),
// END SPEC
{
    let mut flag = true;
    let mut i: u64 = 0;
    while i < n
        invariant
            i <= n,
            flag == is_even(i as nat),
        decreases n - i,
    {
        proof { lemma_even_xor_odd(i as nat); }
        flag = !flag;
        i = i + 1;
    }
    flag
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Induction on n for the first lemma, on b (with a fixed) for the second (R1). Each function
    unfolds once per use (R2): is_even(n) becomes is_odd(n - 1), so every fact at n is a fact
    about the other function at n - 1.
H2. lemma_even_xor_odd needs only its own hypothesis at n - 1 (W1). lemma_parity_add states both
    clauses so one recursive call supplies both (R3), and calls lemma_even_xor_odd wherever an
    is_odd must be traded for !is_even (W2): at b - 1, and at a when b == 0. check_even keeps a bool
    equal to is_even of the loop counter (R5), calling the first lemma on each pass (R4).
H3. lemma_even_xor_odd:  decreases n,  then  if n > 0 { lemma_even_xor_odd((n - 1) as nat); }
    lemma_parity_add:  decreases b,  then for b > 0 the two calls
        lemma_parity_add(a, (b - 1) as nat);  lemma_even_xor_odd((b - 1) as nat);
    and for b == 0 one call of lemma_even_xor_odd.
    check_even:  invariant  i <= n, flag == is_even(i as nat),  and in the loop body, before the
    flip,  proof { lemma_even_xor_odd(i as nat); }
*/
