// H004 | Pascal's triangle: generalize before you induct | 40-75 min | generalizing a lemma, two-argument induction, {:induction false}, nat subtraction edges, milestones
// GOAL
//   C(n, k) is the binomial coefficient "n choose k", given by Pascal's rule: C(n, 0) = 1,
//   C(0, k) = 0 for k > 0, and otherwise C(n, k) = C(n - 1, k - 1) + C(n - 1, k). S(n, m) is the
//   partial row sum C(n, 0) + … + C(n, m - 1) (recursive on m), and Pow2(n) = 2^n. Prove RowSum,
//   S(n, n + 1) == Pow2(n) (row n sums to 2^n), and Sym, C(n, k) == C(n, n - k) for k <= n.
//   Induction on n alone does not prove RowSum: S unfolds along m, never from row n to row n - 1,
//   so first prove a fact about S(n, m) for EVERY m and then use it at m = n. Both lemmas are
//   {:induction false}: Dafny's automatic induction is off, so every induction hypothesis is a
//   recursive call you write (with it on, Dafny would supply RowSum's hypothesis by itself). The
//   milestones below suggest one decomposition; change or delete them freely.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two lemmas below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
function C(n: nat, k: nat): nat
{
  if k == 0 then 1 else if n == 0 then 0 else C(n - 1, k - 1) + C(n - 1, k)
}

function S(n: nat, m: nat): nat
{
  if m == 0 then 0 else S(n, m - 1) + C(n, m - 1)
}

function Pow2(n: nat): nat { if n == 0 then 1 else 2 * Pow2(n - 1) }
// END SPEC

/* SKELETON · RowSum
  The work is shared with the milestones at the end of the file: RowSum calls SumPascal and
  CZero. W1 is RowSum's shape on other objects.
  1. Induction on n, the hypothesis as a call: for n > 0, RowSum(n - 1) gives
     S(n - 1, n) == Pow2(n - 1). (n == 0 needs nothing: S(0, 1) unfolds to C(0, 0) = 1.)    R1
  2. That hypothesis does not reach S(n, n + 1) by itself: Dafny unfolds S along its second
     argument only, and nothing links row n to row n - 1. Such a link must hold for every
     prefix length m, not only for m = n + 1, so that it can be proved by induction on m:
     Pascal's rule summed over the first m + 1 entries. That is the milestone SumPascal.     R2
  3. SumPascal by induction on m, the hypothesis SumPascal(n, m - 1) as a call. At Dafny 4.11
     that call alone closes the step. To see why, or if it does not, write the step as a calc
     chain: unfold S(n + 1, m + 1), apply the hypothesis at m - 1 (the hint of that step),
     unfold C(n + 1, m), then unfold S twice and regroup.                                    R3, W1
  4. Back in RowSum: SumPascal at (n - 1, n) turns S(n, n + 1) into S(n - 1, n) + S(n - 1, n + 1),
     and S(n - 1, n + 1) is S(n - 1, n) + C(n - 1, n). That last entry is 0 because n > n - 1:
     a fact with its own induction (the milestone CZero, two hypothesis calls as in R4),
     called at (n - 1, n).                                                                W1, R4
  Checkpoints. Empty body, or without any one of RowSum(n - 1), SumPascal(n - 1, n) and
  CZero(n - 1, n): "a postcondition could not be proved on this return path", on RowSum's
  ensures. The three calls without the n > 0 guard: "value does not satisfy the subset
  constraints of 'nat'", at RowSum(n - 1). SumPascal's calc without its hint: "the calculation
  step between the previous line and this line could not be proved", at the line after the hint.
*/

// BEGIN SPEC
lemma {:induction false} RowSum(n: nat)
  ensures S(n, n + 1) == Pow2(n)
// END SPEC
{
  if n > 0 {
    RowSum(n - 1);
    SumPascal(n - 1, n);   // WHY: S(n, n + 1) == S(n - 1, n) + S(n - 1, n + 1)
    CZero(n - 1, n);       // WHY: S(n - 1, n + 1) == S(n - 1, n) + 0
  }
}

/* SKELETON · Sym
  W2 is Sym's shape on other objects.
  1. Induction on n that follows C's recursion: C(n, k) unfolds to C(n - 1, k - 1) +
     C(n - 1, k), and C(n, n - k) to C(n - 1, n - k - 1) + C(n - 1, n - k). Two hypothesis
     calls, one per recursive call: Sym(n - 1, k - 1) pairs C(n - 1, k - 1) with C(n - 1, n - k),
     and Sym(n - 1, k) pairs C(n - 1, k) with C(n - 1, n - 1 - k).                          R4
  2. Each call must meet Sym's requires at its own arguments: k - 1 must be a nat (k > 0), and
     k <= n - 1 (k < n). So the two calls go in the case 0 < k < n.                         R5
  3. The edges k == 0 and k == n are one case: both sides are C(n, 0) and C(n, n) there. C(n, 0)
     unfolds to 1 by itself; C(n, n) == 1 is the milestone CDiag (induction on n, with CZero
     for the entry C(n - 1, n)).                                                           W2
  Checkpoints. Empty body, without the CDiag call in the edge case, or without either
  hypothesis call: "a postcondition could not be proved on this return path", on Sym's ensures.
  Only k == 0 as the edge case (so the calls also run at k == n): "a precondition for this call
  could not be proved", at Sym(n - 1, k).
*/

// BEGIN SPEC
lemma {:induction false} Sym(n: nat, k: nat)
  requires k <= n
  ensures C(n, k) == C(n, n - k)
// END SPEC
{
  if k == 0 || k == n {
    CDiag(n);              // WHY: both sides are C(n, 0) and C(n, n); the calls below need 0 < k < n
  } else {
    Sym(n - 1, k - 1);
    Sym(n - 1, k);
  }
}

// MILESTONE (optional: change or delete)
// Past the end of row n every entry is 0. (Without {:induction false}, Dafny proves this one by
// itself.)
lemma {:induction false} CZero(n: nat, k: nat)
  requires k > n
  ensures C(n, k) == 0
{
  if n > 0 {
    CZero(n - 1, k - 1);
    CZero(n - 1, k);
  }
}

// MILESTONE (optional: change or delete)
// The last entry of row n is 1.
lemma {:induction false} CDiag(n: nat)
  ensures C(n, n) == 1
{
  if n > 0 {
    CDiag(n - 1);
    CZero(n - 1, n);
  }
}

// MILESTONE (optional: change or delete)
// Pascal's rule summed over the first m + 1 entries of row n + 1, for EVERY m.
lemma {:induction false} SumPascal(n: nat, m: nat)
  ensures S(n + 1, m + 1) == S(n, m) + S(n, m + 1)
{
  if m > 0 {
    calc {
      S(n + 1, m + 1);
    ==
      S(n + 1, m) + C(n + 1, m);
    == { SumPascal(n, m - 1); }
      S(n, m - 1) + S(n, m) + C(n + 1, m);
    ==
      S(n, m - 1) + S(n, m) + C(n, m - 1) + C(n, m);
    ==
      S(n, m) + S(n, m + 1);
    }
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. RowSum: the hypothesis S(n - 1, n) == Pow2(n - 1) is about row n - 1; what links row n to
    row n - 1, at every prefix length (R2, W1)? Sym: follow C's own recursion (R4) and keep each
    call's requires true (R5).
H2. SumPascal by induction on m, its step the hypothesis at m - 1 (as a call, or as a calc hint: R3, W1).
    CZero by induction on n with both of C's recursive calls (R4); CDiag from CDiag(n - 1) and
    CZero. RowSum from its hypothesis, SumPascal and CZero. Sym: an edge case k == 0 || k == n
    that calls CDiag, and two hypothesis calls otherwise (W2).
H3. RowSum, for n > 0:  RowSum(n - 1); SumPascal(n - 1, n); CZero(n - 1, n);
    SumPascal, for m > 0: S(n + 1, m + 1) == S(n + 1, m) + C(n + 1, m)
                            == { SumPascal(n, m - 1); } S(n, m - 1) + S(n, m) + C(n + 1, m)
                            == … == S(n, m) + S(n, m + 1)   (unfold C(n + 1, m), then S twice)
    Sym:  if k == 0 || k == n { CDiag(n); } else { Sym(n - 1, k - 1); Sym(n - 1, k); }
*/
