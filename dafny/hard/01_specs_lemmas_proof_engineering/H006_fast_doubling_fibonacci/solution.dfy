// H006 | Fast-doubling Fibonacci: isolating nonlinear steps | 45-90 min | out of resource, variables-only helper lemma, {:isolate_assertions}, lemma at chosen arguments, recursion on n / 2, milestones
// GOAL
//   Fib(n) is the n-th Fibonacci number: Fib(0) = 0, Fib(1) = 1, and Fib(n) = Fib(n - 2) + Fib(n - 1)
//   for n >= 2. FastFib(n) returns the pair a = Fib(n), b = Fib(n + 1) by fast doubling: from
//   x = Fib(k) and y = Fib(k + 1), with k = n / 2 (rounded down), it gets Fib(2k) = x * (2y - x)
//   and Fib(2k + 1) = x * x + y * y, so it calls itself about log2(n) times. Its code is frozen;
//   the gap is for proof statements (lemma calls, assertions). First prove FibAdd, the addition
//   law Fib(m + n + 1) = Fib(m + 1) * Fib(n + 1) + Fib(m) * Fib(n); the two doubling formulas
//   are instances of it. Expect "Verification out of resource" on your first FibAdd, as in M008:
//   the fix is again a helper lemma over plain int variables, here for a regrouping. FibAdd is
//   {:induction false}: Dafny's automatic induction is off, so each induction hypothesis is a
//   recursive call you write. Banned: `return`, because in the gap it would skip the frozen
//   computation below it; and the attributes `resource_limit` and `rlimit`, because they raise
//   the verifier's budget so that the naive FibAdd proof passes without the helper.
// BANNED: return, resource_limit, rlimit
//
// GUIDE
//   Entries R1–R4 (one per construct) and W1 (R1 inside an induction), each an experiment
//   (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method and the lemma below each have a SKELETON: the order in which those entries are used.

/* SKELETON · FastFib
  Do this part last: it needs FibAdd and the two milestones at the end of the file.
  1. After the recursive call the verifier knows its ensures at k = n / 2: x == Fib(k) and
     y == Fib(k + 1). It also knows n == 2 * k + n % 2 by itself.                            R4
  2. It does not know how Fib(2k) and Fib(2k + 1) relate to x and y. Those are the doubling
     formulas, the milestones DoubleEven and DoubleOdd (each an instance of FibAdd at
     arguments you choose). In the gap, call both at n / 2. The odd case's b is
     Fib(2k) + Fib(2k + 1) = Fib(2k + 2): Fib unfolds that by itself.                     R3, R4
  3. Nothing else. `x * (2 * y - x)` goes into a nat, and its check passes once it is known to
     equal a Fib value.
  Checkpoints. Empty gap: "a postcondition could not be proved on this return path", on the
  ensures. Only one of the two calls: "Verification out of resource (FastFib)", at the name
  FastFib in the signature: a missing fact can look like running out of resources too.
*/

// BEGIN SPEC
method FastFib(n: nat) returns (a: nat, b: nat)
  ensures a == Fib(n) && b == Fib(n + 1)
  decreases n
{
  if n == 0 {
    return 0, 1;
  }
  var x, y := FastFib(n / 2);
// END SPEC
  DoubleOdd(n / 2);    // WHY: x and y are Fib(k) and Fib(k + 1); these relate them to Fib(2k), Fib(2k + 1)
  DoubleEven(n / 2);
// BEGIN SPEC
  if n % 2 == 0 {
    a, b := x * (2 * y - x), x * x + y * y;
  } else {
    a, b := x * x + y * y, x * (2 * y - x) + (x * x + y * y);
  }
}

// The spec function. (It shares FastFib's last spec region, so nothing can be added after
// FastFib's closing brace.)
function Fib(n: nat): nat { if n < 2 then n else Fib(n - 2) + Fib(n - 1) }
// END SPEC

/* SKELETON · FibAdd
  1. Induction on n that follows Fib's recursion. For n >= 2, Fib(m + n + 1) unfolds to
     Fib(m + n - 1) + Fib(m + n), so the hypothesis is needed at BOTH n - 1 and n - 2: two
     recursive calls, under n >= 2 so that n - 2 is a nat. n = 0 and n = 1 need no code: Fib
     unfolds there by itself.                                                                 W1
  2. Read the error: "Verification out of resource (FibAdd)". Every fact is known now; what is
     left is algebra. Name A = Fib(m + 1), B = Fib(m), p = Fib(n), q = Fib(n - 1) and
     r = Fib(n - 2). The two hypotheses are Fib(m + n) == A*p + B*q and
     Fib(m + n - 1) == A*q + B*r, Fib unfolds to p == q + r, and the goal regroups their sum
     into A*(p + q) + B*p. The verifier tries that regrouping on products of function values
     while it also unfolds Fib, and gives up.                                                R1
  3. (Optional, to see it yourself.) In a copy of the file, add {:isolate_assertions} to
     FibAdd and write the step as asserts after the two calls: one that distributes
     Fib(m + 1) over Fib(n + 1) = Fib(n) + Fib(n - 1), one that distributes Fib(m) over
     Fib(n) = Fib(n - 1) + Fib(n - 2). Verified with tools/guide_sync.py --verify <copy>.dfy,
     the out-of-resource errors point at those two asserts: they are the costly steps.        R2
  4. The fix: a helper lemma over plain int variables (no Fib in it), whose requires are the
     facts of step 2 and whose ensures is the regrouped sum. Its body is empty: over plain
     variables the algebra is instant. Call it in FibAdd at the Fib values, after the two
     hypothesis calls.                                                                    R1, W1
  Checkpoints. Empty body: "a postcondition could not be proved on this return path", on the
  ensures. The two hypothesis calls without the helper (with or without asserts that unfold
  Fib): "Verification out of resource (FibAdd)", at the name FibAdd in the signature. The
  helper call without the hypothesis at n - 1: "a precondition for this call could not be
  proved", at the helper call. The calls under n >= 1 instead of n >= 2: "value does not satisfy
  the subset constraints of 'nat'", at FibAdd(m, n - 2).
*/

// BEGIN SPEC
lemma {:induction false} FibAdd(m: nat, n: nat)
  ensures Fib(m + n + 1) == Fib(m + 1) * Fib(n + 1) + Fib(m) * Fib(n)
{
// END SPEC
  if n >= 2 {
    FibAdd(m, n - 1);
    FibAdd(m, n - 2);
    // WHY: the regrouping on Fib values runs out of resources inline; over plain ints it is instant
    Regroup(Fib(m + 1), Fib(m), Fib(n), Fib(n - 1), Fib(n - 2), Fib(m + n), Fib(m + n - 1));
  }
}

// The algebra of FibAdd's step, with no Fib in it: X and Y are the two hypotheses' left sides.
lemma Regroup(A: int, B: int, p: int, q: int, r: int, X: int, Y: int)
  requires X == A * p + B * q && Y == A * q + B * r && p == q + r
  ensures X + Y == A * (p + q) + B * p
{
}

// MILESTONE (optional: change or delete)
// The odd doubling formula: Fib(2k + 1) from Fib(k) and Fib(k + 1).
lemma DoubleOdd(k: nat)
  ensures Fib(2 * k + 1) == Fib(k + 1) * Fib(k + 1) + Fib(k) * Fib(k)
{
  FibAdd(k, k);
}

// MILESTONE (optional: change or delete)
// The even doubling formula, in the shape FastFib computes it.
lemma DoubleEven(k: nat)
  ensures Fib(2 * k) == Fib(k) * (2 * Fib(k + 1) - Fib(k))
{
  if k > 0 {
    FibAdd(k - 1, k);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. FibAdd: follow Fib's own recursion (two hypothesis calls, W1). When the verifier runs out of
    resources, ask which step is algebra on products, and give that step to a lemma that has no
    Fib in it (R1). Doubling: which m and n turn FibAdd into Fib(2k + 1)? Into Fib(2k)? (R3)
    FastFib: what do the two formulas say about x and y (R4)?
H2. FibAdd, n >= 2: FibAdd(m, n - 1); FibAdd(m, n - 2); then a helper over ints with requires
    X == A*p + B*q, Y == A*q + B*r, p == q + r, called with X = Fib(m + n),
    Y = Fib(m + n - 1). DoubleOdd is FibAdd at (k, k). DoubleEven is FibAdd at (k - 1, k) for
    k > 0 (k = 0 needs nothing), together with Fib(k + 1) == Fib(k) + Fib(k - 1). FastFib:
    DoubleOdd(n / 2); DoubleEven(n / 2); in the gap.
H3. lemma Regroup(A: int, B: int, p: int, q: int, r: int, X: int, Y: int)
      requires X == A * p + B * q && Y == A * q + B * r && p == q + r
      ensures X + Y == A * (p + q) + B * p
    {}
    In FibAdd, for n >= 2:  FibAdd(m, n - 1); FibAdd(m, n - 2);
      Regroup(Fib(m + 1), Fib(m), Fib(n), Fib(n - 1), Fib(n - 2), Fib(m + n), Fib(m + n - 1));
*/
