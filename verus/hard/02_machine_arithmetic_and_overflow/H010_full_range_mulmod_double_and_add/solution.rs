// H010 | Modular multiplication for any 64-bit modulus without wider types | 30-60 min | overflow-safe modular addition, lemma_fundamental_div_mod_converse, lemma_small_mod, mod noop lemmas, nonlinear_arith case split, halving-counter loop, additive congruence invariant, milestones
// GOAL
//   For a modulus m: u64 with m > 0 (any value up to u64::MAX = 2^64 - 1) and any a, b: u64,
//   compute (a * b) mod m using u64 arithmetic only. Deterministic Miller–Rabin (a primality
//   test built from modular products (a * b) mod n) needs exactly this for 64-bit n on a machine
//   without a 128-bit multiply. Spec `%` is over unbounded int: for m > 0,
//   x % m is the remainder of x by m, in [0, m). First add_mod returns (x + y) mod m for
//   x, y < m. When m > 2^63, x + y itself can exceed u64::MAX, so the code must tell whether
//   x + y >= m without computing x + y. Then mul_mod uses double-and-add (Russian peasant
//   multiplication, reduced mod m): it walks over the bits of b from the lowest, keeping a
//   running result r and a doubled term x, both below m, and adds only with add_mod. No step may
//   overflow u64. Only double-and-add is accepted: its loop runs at most 64 times, once per bit
//   of b. Adding a to r b times also verifies (a spec says nothing about running time, so the
//   checker cannot tell), but it takes up to 2^64 passes and does not solve the problem.
//   Banned: u128 and i128 in any spelling (a suffixed literal such as 0u128 too), which would
//   turn this into one widening multiply, and the `nonlinear` attribute, which turns on
//   nonlinear reasoning for a whole function.
// BANNED: u128, i128, nonlinear
//
// GUIDE
//   Entries R1–R6 and worked combinations W1–W3, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   add_mod and mul_mod each have a SKELETON: the order in which those entries are used. The
//   two MILESTONE lemmas are steps 1-2 of mul_mod's.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;
use vstd::arithmetic::div_mod::lemma_small_mod;
use vstd::arithmetic::div_mod::lemma_add_mod_noop;
use vstd::arithmetic::div_mod::lemma_mul_mod_noop_left;

verus! {

/* SKELETON · add_mod
  x + y can exceed u64::MAX when m > 2^63, yet whether x + y >= m can be told without it.
  1. Test x >= m - y, never x + y >= m. m - y cannot underflow, since y < m.                  R1
  2. x >= m - y (the sum wraps past m): return x - (m - y), which is x + y - m, in [0, m).
     Verus does not know that this is (x + y) % m: name it with
     lemma_fundamental_div_mod_converse, quotient 1 and that value as the remainder.          R2
  3. Otherwise x + y < m fits in u64: return it, after lemma_small_mod on x + y and m.        R3
  Checkpoints. Without the R2 step, or without the R3 step: "postcondition not satisfied" on
  r == (x + y) % (m as int). Fix the clause under "failed this postcondition"; the tree under it
  only repeats that clause. The naive test x + y >= m, the naive body (x + y) % m, or
  x + y - m in the wrap branch: "possible arithmetic underflow/overflow" on x + y.
*/
// BEGIN SPEC
fn add_mod(x: u64, y: u64, m: u64) -> (r: u64)
    requires
        x < m,
        y < m,
    ensures
        r == (x + y) % (m as int),
// END SPEC
{
    if x >= m - y {  // WHY: x + y >= m overflows when m > 2^63; m - y cannot underflow
        let r = x - (m - y);
        proof {
            lemma_fundamental_div_mod_converse(x + y, m as int, 1, r as int);
        }
        r
    } else {
        proof {
            lemma_small_mod((x + y) as nat, m as nat);
        }
        x + y
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_halve(x: int, k: int)
    ensures
        k % 2 == 0 ==> x * k == (2 * x) * (k / 2),
        k % 2 == 1 ==> x * k == (2 * x) * (k / 2) + x,
{
    if k % 2 == 1 {
        assert(x * k == (2 * x) * (k / 2) + x) by (nonlinear_arith)
            requires k == 2 * (k / 2) + 1;
    } else {
        assert(x * k == (2 * x) * (k / 2)) by (nonlinear_arith)
            requires k == 2 * (k / 2);
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_absorb(r: int, x: int, k: int, m: int)
    requires
        m > 0,
    ensures
        (r % m + (x % m) * k) % m == (r + x * k) % m,
{
    lemma_mul_mod_noop_left(x, k, m);
    lemma_add_mod_noop(r % m, (x % m) * k, m);
    lemma_add_mod_noop(r, x * k, m);
    lemma_small_mod((r % m) as nat, m as nat);  // WHY: even (r % m) % m == r % m needs a lemma
}

/* SKELETON · mul_mod
  Double-and-add. Let k be what is left of b. One pass trades k for k / 2, since
  x * k == (2 * x) * (k / 2), plus x when k is odd. So doubling x, halving k and adding x to r
  on odd k keeps r + x * k unchanged, and reducing r and x mod m keeps it unchanged mod m.
  The two milestones above are the facts one pass needs; prove them first.
  1. lemma_halve: split on k % 2. Each branch is one nonlinear step whose `requires` is that
     branch's division equation:                                                              R6
       if k % 2 == 1:  assert(x * k == (2 * x) * (k / 2) + x) by (nonlinear_arith)
                           requires k == 2 * (k / 2) + 1;
       otherwise:      assert(x * k == (2 * x) * (k / 2)) by (nonlinear_arith)
                           requires k == 2 * (k / 2);
  2. lemma_absorb: reduce the left factor of the product (R5), compare the two sums term by
     term (R4, two calls), and say that r % m is already reduced (R3).                  R5 R4 R3
  3. mul_mod: u64 locals x = a % m, k = b, r = 0, and `while k > 0` with `decreases k`.       W3
     Invariants, by role:
       r < m and x < m      so that add_mod may be called on (r, x) and on (x, x)
       the congruence       r + x * k, taken mod m, stays equal to a * b taken mod m.
                            Write `% (m as int)`: after an int, `% m` is a type error.
     The `requires` m > 0 is not known inside the loop, but x < m with x: u64 gives it, so
     it needs no invariant of its own.
  4. Before the loop: lemma_absorb with r = 0, x = a, k = b gives the congruence on entry
     (0 % m == 0 is known by itself).                                                         R5
  5. In the body: lemma_halve on (x, k) first. Then in each branch of k % 2 one lemma_absorb
     call whose left side is the next pass's r + x * k (with r and x reduced) and whose right
     side is, by lemma_halve, the current r + x * k: its arguments are (r + x, 2 * x, k / 2, m)
     on odd k and (r, 2 * x, k / 2, m) on even k, cast to int. On odd k, r = add_mod(r, x, m).
     On even k, r stays: lemma_small_mod says r % m == r.                                     R3
     Then x = add_mod(x, x, m), never (x + x) % m, and k = k / 2.                             R1
  6. After the loop, k == 0: lemma_small_mod on r turns the congruence into the ensures.      R3
  Checkpoints. Without the lemma_absorb call before the loop: "invariant not satisfied before
  loop" on the congruence. Without the lemma_halve call, either lemma_absorb call in the body,
  or the even branch's lemma_small_mod: "invariant not satisfied at end of loop body" on the
  congruence. Without the last lemma_small_mod: "postcondition not satisfied" on
  r == (a * b) % (m as int); fix the clause under "failed this postcondition". Without the
  invariant x < m: "precondition not satisfied" on the add_mod calls, with x < m ✘ in the tree;
  without r < m, the same on add_mod(r, x, m) and on the lemma_small_mod calls. `% m` in the
  invariant: error[E0308] "mismatched types", expected `int`, found `u64`. x = (x + x) % m:
  "possible arithmetic underflow/overflow" on x + x. The naive body (a * b) % m: "possible
  arithmetic underflow/overflow" on a * b. In lemma_halve, without one branch's step:
  "postcondition not satisfied" on that branch's clause, the one under "failed this
  postcondition" (the tree marks the other clause ✔). In lemma_absorb, without any one of the
  four calls: "postcondition not satisfied" on its one ensures clause, under "failed this
  postcondition".
*/
// BEGIN SPEC
fn mul_mod(a: u64, b: u64, m: u64) -> (r: u64)
    requires
        m > 0,
    ensures
        r == (a * b) % (m as int),
// END SPEC
{
    let mut x = a % m;
    let mut k = b;
    let mut r: u64 = 0;
    proof {
        lemma_absorb(0, a as int, b as int, m as int);
    }
    while k > 0
        invariant
            r < m,
            x < m,
            (r + x * k) % (m as int) == (a * b) % (m as int),  // WHY: `% m` here is a type error
        decreases k,
    {
        proof {
            lemma_halve(x as int, k as int);
        }
        if k % 2 == 1 {
            proof {
                lemma_absorb(r + x, 2 * x, (k / 2) as int, m as int);
            }
            r = add_mod(r, x, m);
        } else {
            proof {
                lemma_absorb(r as int, 2 * x, (k / 2) as int, m as int);
                lemma_small_mod(r as nat, m as nat);
            }
        }
        x = add_mod(x, x, m);  // WHY: (x + x) % m overflows when m > 2^63
        k = k / 2;
    }
    proof {
        lemma_small_mod(r as nat, m as nat);
    }
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. add_mod has two cases: x + y reaches m or not, told apart without computing x + y (R1).
    Each case returns a value below m, and a vstd lemma names it as the remainder (R2 for the
    wrap, R3 otherwise; W1 does the same for subtraction). mul_mod is W3's loop with every
    addition done by add_mod and the invariant taken mod m.
H2. Prove the milestones first. lemma_halve: one nonlinear step per branch of k % 2, each with
    that branch's division equation as its `requires` (R6, as in W3). lemma_absorb: four lemma
    calls, as in W2: lemma_mul_mod_noop_left once (R5), lemma_add_mod_noop on the reduced sum and
    on the plain sum (R4), lemma_small_mod on r % m (R3). In mul_mod the invariants are r < m,
    x < m and the congruence; each pass calls lemma_halve, then lemma_absorb with the values the
    next pass will see before they are reduced.
H3. add_mod: if x >= m - y, return r = x - (m - y) after
      proof { lemma_fundamental_div_mod_converse(x + y, m as int, 1, r as int); }
    else return x + y after proof { lemma_small_mod((x + y) as nat, m as nat); }.
    lemma_absorb: lemma_mul_mod_noop_left(x, k, m); lemma_add_mod_noop(r % m, (x % m) * k, m);
      lemma_add_mod_noop(r, x * k, m); lemma_small_mod((r % m) as nat, m as nat);
    mul_mod: the invariant is
      r < m, x < m, (r + x * k) % (m as int) == (a * b) % (m as int),
    entered with lemma_absorb(0, a as int, b as int, m as int). In the body, after
    lemma_halve(x as int, k as int):
      odd k:  lemma_absorb(r + x, 2 * x, (k / 2) as int, m as int); then r = add_mod(r, x, m);
      even k: lemma_absorb(r as int, 2 * x, (k / 2) as int, m as int);
              lemma_small_mod(r as nat, m as nat);
    then x = add_mod(x, x, m); k = k / 2; and lemma_small_mod(r as nat, m as nat) after the loop.
*/
