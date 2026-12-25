// E010 | Array sum | 2-3 min | reads, function over array
// GOAL
//   SumUpTo reads the array but has no reads clause yet: add it (one line between the two
//   spec regions). Then implement ArraySum with a loop. SumUpTo is a ghost function:
//   the ensures and the invariants may use it, the code may not.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · SumUpTo
  1. SumUpTo reads the elements of a (the a[n - 1] in its body), and a function may read only the
     heap objects its reads clause lists. Write that clause on the line between the two spec
     regions (clauses may come in any order).                                              R1
  Checkpoints. Without the line: "insufficient reads clause to read array element" at a[n - 1].
  With ArraySum solved but still no line: that error, plus "this invariant could not be proved to
  be maintained by the loop" on ArraySum's invariant about s.
*/

// BEGIN SPEC
ghost function SumUpTo(a: array<int>, n: int): int
  requires 0 <= n <= a.Length
// END SPEC
  reads a
  /* SKELETON · ArraySum (its spec region starts below, after the rest of SumUpTo)
    1. Start s at 0 and an index i at 0; one loop: while i < a.Length.                      R2
    2. Two invariants:
         the bound: 0 <= i <= a.Length, a.Length included (SumUpTo's requires at i)         R2
         the running total: s is SumUpTo of the part already scanned, s == SumUpTo(a, …)    R2
    3. In the body: add a[i] to s, then advance i. SumUpTo(a, i + 1) unfolds to
       SumUpTo(a, i) + a[i] by itself (the R2 probe on Evens), so no extra step is needed.   R2
    4. After the loop, the bound and the negated guard give i == a.Length, so the total
       invariant is the ensures.                                                            R2
    Checkpoints. Without the bound invariant: "a postcondition could not be proved on this
    return path" on the ensures, and "function precondition could not be proved" on the total
    invariant. Without the total invariant: only the postcondition error.
  */
// BEGIN SPEC
  decreases n
{
  if n == 0 then 0 else SumUpTo(a, n - 1) + a[n - 1]
}

method ArraySum(a: array<int>) returns (s: int)
  ensures s == SumUpTo(a, a.Length)
// END SPEC
{
  s := 0;
  var i := 0;
  while i < a.Length
    invariant 0 <= i <= a.Length
    invariant s == SumUpTo(a, i)
  {
    s := s + a[i];
    i := i + 1;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The error "insufficient reads clause" points at a[n - 1]: which heap object does SumUpTo read
    (R1)? Then ArraySum is a loop with a running total, like R2_loop with SumUpTo for Evens.
H2. One reads line naming the array (R1). A while loop from i = 0 to a.Length adding a[i] to s,
    with R2's two invariants: a bound on i, and s equal to SumUpTo on the scanned part.
H3. reads a      invariant 0 <= i <= a.Length   invariant s == SumUpTo(a, i)
*/
