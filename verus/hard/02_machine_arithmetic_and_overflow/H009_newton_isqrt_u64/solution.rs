// H009 | Newton integer square root for every u64 | 1-1.5 h | Newton step, recursive spec with fuel, induction on fuel, nonlinear_arith, ghost fuel in a loop, descending loop with return, overflow budget, milestones
// GOAL
//   Return floor(sqrt(n)) for every n: u64, the r with r*r <= n < (r+1)*(r+1) over unbounded
//   int (below, x^2 is x*x; in Rust code `^` is XOR), by Newton's method for square roots on
//   integers (Heron's method). From a guess r > 0 the next guess is
//   newton_step(n, r) = floor((r + floor(n / r)) / 2). newton_iter(n, r, fuel) takes steps
//   from r while a step makes the guess smaller, at most fuel steps, and returns the last
//   guess. First prove lemma_newton_converges: from any guess r > 0 at or above
//   floor(sqrt(n)), i.e. n < (r+1)^2, with fuel >= r, the iteration ends exactly at
//   floor(sqrt(n)). Then isqrt_newton returns floor(sqrt(n)), and for n > 0 it returns
//   exactly newton_iter(n, 2^32, 2^32), Newton's iteration from the start 2^32 = 0x1_0000_0000:
//   the exec loop takes Newton's steps. No exec step may overflow u64, for any n up to
//   u64::MAX. Banned: u128 and i128 (a wider type removes the overflow budget, which is part
//   of the lesson) and the `nonlinear` attribute, which turns on nonlinear reasoning for a
//   whole function.
// BANNED: u128, i128, nonlinear
//
// GUIDE
//   Entries R1–R6 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used. The
//   MILESTONE lemmas at the end are the facts the SKELETONs call; prove them first.

use vstd::prelude::*;

verus! {

/* SKELETON · lemma_newton_converges
  0. First the milestones at the end of the file. Each is one assert of its own ensures
     by (nonlinear_arith), with the lemma's own requires as the list: nonlinear_arith unfolds
     newton_step and reasons about n / r by itself.                                           R1
       lemma_newton_upper: with s = newton_step(n, r), (s + 1)^2 > n: a step never lands
         below floor(sqrt(n)), from any r > 0.
       lemma_stop: a step that does not go down, newton_step(n, r) >= r, means r * r <= n.
       lemma_quot_bound: n < (r + 1)^2 gives n / r <= r + 2 (used by isqrt_newton).
     Checkpoints. A milestone with an empty body: "postcondition not satisfied". Its assert
     with no requires list: "assertion failed".
  Now the lemma, by induction on fuel. Write s = newton_step(n, r).
  1. Below END SPEC, before the body: decreases fuel,                                         R3
  2. let s = newton_step(n, r); then if s >= r: newton_iter(n, r, fuel) is r (one unfolding,
     by itself), the second ensures is the requires, and lemma_stop(n, r) gives the first.
  3. Otherwise s < r, and newton_iter(n, r, fuel) is newton_iter(n, s, fuel - 1) (one
     unfolding, by itself: fuel >= r > 0). Call lemma_newton_upper(n, r): (s + 1)^2 > n.
  4. The next call needs s > 0. State it exactly as                                           R2
       assert(s > 0) by (nonlinear_arith) requires (s + 1) * (s + 1) > n, n > 0, s >= 0;
     s >= 0 is known here (n / r >= 0), but the block sees only its list.
  5. The induction hypothesis: lemma_newton_converges(n, s, (fuel - 1) as nat); its
     requires fuel - 1 >= s holds because s < r <= fuel.                                   R3 W1
  Checkpoints. Without step 1: "recursive function must have a decreases clause". Without
  the lemma_stop call: "postcondition not satisfied" on the first ensures. Without the
  lemma_newton_upper call: "requires not satisfied" on (s + 1) * (s + 1) > n in step 4, and
  "precondition not satisfied" on the call of step 5 (its n < (r + 1) * (r + 1)).
  Without step 4: "precondition not satisfied" on the call of step 5 (its r > 0). With
  s >= 0 dropped from step 4's list: "assertion failed" on step 4 (s = -3 gives
  (s + 1)^2 = 4 > n = 1). Without step 5: "postcondition not satisfied" on both ensures.
  For any postcondition error, fix the clause under "failed this postcondition", not every
  ✘ in the tree.
*/
// BEGIN SPEC
spec fn newton_step(n: int, r: int) -> int {
    (r + n / r) / 2
}

spec fn newton_iter(n: int, r: int, fuel: nat) -> int
    decreases fuel,
{
    if fuel == 0 || newton_step(n, r) >= r {
        r
    } else {
        newton_iter(n, newton_step(n, r), (fuel - 1) as nat)
    }
}

proof fn lemma_newton_converges(n: int, r: int, fuel: nat)
    requires
        n > 0,
        r > 0,
        n < (r + 1) * (r + 1),
        fuel >= r,
    ensures
        newton_iter(n, r, fuel) * newton_iter(n, r, fuel) <= n,
        n < (newton_iter(n, r, fuel) + 1) * (newton_iter(n, r, fuel) + 1),
// END SPEC
    decreases fuel,
{
    let s = newton_step(n, r);
    if s >= r {
        lemma_stop(n, r);
    } else {
        lemma_newton_upper(n, r);
        // WHY: s >= 0 is known outside, but nonlinear_arith sees only its list
        assert(s > 0) by (nonlinear_arith)
            requires (s + 1) * (s + 1) > n, n > 0, s >= 0;
        lemma_newton_converges(n, s, (fuel - 1) as nat);
    }
}

/* SKELETON · isqrt_newton
  Start above the root at r = 2^32 = 0x1_0000_0000, since (2^32 + 1)^2 > 2^64 > n. Each pass
  computes s = (r + n / r) / 2 (the exec form of newton_step), returns r when s >= r, and
  otherwise moves to r = s. A ghost fuel counts the steps newton_iter still has.
  1. n == 0: return 0 first. Otherwise the guesses walk down to r = 1, then s = 0, and the
     next n / r divides by zero.                                                              R5
  2. let mut r: u64 = 0x1_0000_0000; let ghost mut fuel: nat = 0x1_0000_0000; then `loop`
     with these invariants and measure:                                                       R5 R6
       n > 0                         restated: inside a loop the code before it is forgotten
       0 < r <= 0x1_0000_0000        r > 0 for n / r; the upper bound is the overflow budget
       n < (r + 1) * (r + 1)         r stays at or above the root (the second ensures)
       r <= fuel                     the fuel never runs out while r can still go down
       newton_iter(n as int, r as int, fuel) == newton_iter(n as int, 0x1_0000_0000, 0x1_0000_0000)
                                     the iteration from here ends where the whole one ends
       decreases r                   every pass that goes round again sets r = s < r
  3. Before computing s: lemma_quot_bound(n as int, r as int) (milestone) gives
     n / r <= r + 2, so r + n / r <= 2^33 + 2 cannot overflow.                                R4
  4. if s >= r: lemma_stop(n as int, r as int) gives r * r <= n; return r. Verus sees by
     itself that the exec s equals newton_step(n as int, r as int), and newton_iter unfolds
     to r there.                                                                            R4 W2
  5. Otherwise, in one proof block before r = s: lemma_newton_upper(n as int, r as int) keeps
     n < (r + 1)^2. Then s > 0, for the invariant 0 < r, stated exactly as                    R2
       assert(s > 0) by (nonlinear_arith) requires (s + 1) * (s + 1) > n, n > 0;
     (s is a u64 here, so its sign need not be listed). The finished solution also verifies
     without this step, but not while lemma_newton_upper's body is still empty: then
     "invariant not satisfied at end of loop body" on 0 < r <= 0x1_0000_0000. Keep it.
     Last, fuel = (fuel - 1) as nat; keeps the two fuel invariants.                           R6
  Checkpoints. Without step 1: "invariant not satisfied before loop" on n > 0. Without the
  bound r <= 0x1_0000_0000, or without the call of step 3: "possible arithmetic
  underflow/overflow" on `let s = (r + n / r) / 2;`. Without n < (r + 1) * (r + 1):
  "postcondition not satisfied" on n < (r + 1) * (r + 1) at the return, and "precondition
  not satisfied" on the lemma_quot_bound call. Without the call of step 4: "postcondition
  not satisfied" on r * r <= n at the return. Without the lemma_newton_upper call:
  "requires not satisfied" on (s + 1) * (s + 1) > n in step 5's list, and "invariant not
  satisfied at end of loop body" on n < (r + 1) * (r + 1). With n > 0 dropped from the
  invariant: "requires not satisfied" on n > 0 in step 5's list. Without
  `fuel = (fuel - 1) as nat;`, or without the invariant r <= fuel: "invariant not
  satisfied at end of loop body" on the newton_iter invariant. Without the newton_iter
  invariant: "postcondition not satisfied" on the third ensures. The textbook start r = n
  (with 0 < r, r <= n): "possible arithmetic underflow/overflow" on r + n / r (at
  n = u64::MAX, n + n / n is 2^64), and "invariant not satisfied before loop" on r <= fuel
  and on n < (r + 1) * (r + 1). The textbook stop test `r * r <= n` in exec code:
  "possible arithmetic underflow/overflow" on r * r (2^32 squared is 2^64). For a
  postcondition error, fix the clause under "failed this postcondition", not every ✘.
*/
// BEGIN SPEC
fn isqrt_newton(n: u64) -> (r: u64)
    ensures
        r * r <= n,
        n < (r + 1) * (r + 1),
        n > 0 ==> r == newton_iter(n as int, 0x1_0000_0000, 0x1_0000_0000),
// END SPEC
{
    if n == 0 {
        return 0;
    }
    let mut r: u64 = 0x1_0000_0000;  // WHY: starting at r = n overflows r + n / r at u64::MAX
    let ghost mut fuel: nat = 0x1_0000_0000;
    loop
        invariant
            n > 0,
            0 < r <= 0x1_0000_0000,
            n < (r + 1) * (r + 1),
            r <= fuel,
            newton_iter(n as int, r as int, fuel) == newton_iter(
                n as int,
                0x1_0000_0000,
                0x1_0000_0000,
            ),
        decreases r,
    {
        proof {
            lemma_quot_bound(n as int, r as int);
        }
        let s = (r + n / r) / 2;
        if s >= r {
            proof {
                lemma_stop(n as int, r as int);
            }
            return r;
        }
        proof {
            lemma_newton_upper(n as int, r as int);
            // WHY: found alone only in some files (not while lemma_newton_upper is empty)
            assert(s > 0) by (nonlinear_arith)
                requires (s + 1) * (s + 1) > n, n > 0;
            fuel = (fuel - 1) as nat;
        }
        r = s;
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_newton_upper(n: int, r: int)
    requires
        n >= 0,
        r > 0,
    ensures
        (newton_step(n, r) + 1) * (newton_step(n, r) + 1) > n,
{
    assert((newton_step(n, r) + 1) * (newton_step(n, r) + 1) > n) by (nonlinear_arith)
        requires n >= 0, r > 0;
}

// MILESTONE (optional: change or delete)
proof fn lemma_stop(n: int, r: int)
    requires
        n >= 0,
        r > 0,
        newton_step(n, r) >= r,
    ensures
        r * r <= n,
{
    assert(r * r <= n) by (nonlinear_arith)
        requires n >= 0, r > 0, newton_step(n, r) >= r;
}

// MILESTONE (optional: change or delete)
proof fn lemma_quot_bound(n: int, r: int)
    requires
        n >= 0,
        r > 0,
        (r + 1) * (r + 1) > n,
    ensures
        n / r <= r + 2,
{
    assert(n / r <= r + 2) by (nonlinear_arith)
        requires n >= 0, r > 0, (r + 1) * (r + 1) > n;
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The nonlinear facts about one Newton step are each one nonlinear_arith assert (R1): a step
    stays at or above floor(sqrt(n)), a step that does not go down means r * r <= n, and n / r
    is at most r + 2. The rest is bookkeeping: an induction on fuel for the lemma (R3), and a
    ghost fuel in the exec loop that keeps step with newton_iter (R6).
H2. lemma_newton_converges: decreases fuel; if the step does not go down, the stop milestone;
    otherwise the upper milestone, s > 0 (R2: list s >= 0), and the lemma itself on s with
    fuel - 1 (W1 has the same shape). isqrt_newton: return 0 for n == 0; start r and fuel at
    2^32; keep 0 < r <= 2^32, n < (r+1)^2, r <= fuel and the newton_iter equation; before
    s, the quotient bound (R4); at s >= r, lemma_stop and return (W2); otherwise the upper
    milestone, s > 0 (R2) and fuel - 1, then r = s.
H3. lemma_newton_converges's body:
      let s = newton_step(n, r);
      if s >= r { lemma_stop(n, r); } else {
          lemma_newton_upper(n, r);
          assert(s > 0) by (nonlinear_arith) requires (s + 1) * (s + 1) > n, n > 0, s >= 0;
          lemma_newton_converges(n, s, (fuel - 1) as nat); }
    isqrt_newton's loop body:
      proof { lemma_quot_bound(n as int, r as int); }
      let s = (r + n / r) / 2;
      if s >= r { proof { lemma_stop(n as int, r as int); } return r; }
      proof { lemma_newton_upper(n as int, r as int);
              assert(s > 0) by (nonlinear_arith) requires (s + 1) * (s + 1) > n, n > 0;
              fuel = (fuel - 1) as nat; }
      r = s;
*/
