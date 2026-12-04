/* Guide for H034 (Sieve of Eratosthenes).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/05_number_theory_and_arithmetic/H034_sieve_of_eratosthenes/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H034` runs every experiment and
    prints what it says.
  - `tools/check-file` accepts only files inside a problem folder. To verify a scratch copy
    anywhere else with the checker's learner flags:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 2 <path>`.
Part R: one entry per construct the exercise needs, on the guide's own objects: a function that
adds 1 from position j on, a counter that adds 2 per step, and facts about remainders and
products. No sieve, no marks, no primes.
Part W: R1 lifted to every position with a forall statement, on the same function.
Assumed: Dafny basics (lemmas, `requires`/`ensures`, `if`, `assert`, `exists`, sequences), and
M060's toolkit: a lemma call at chosen arguments.
*/
module H034Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Bump(s, j) adds 1 to s[j], s[j + 1], ..., one position per call. `s[j := v]` is s with
  // position j replaced by v. Like the exercise's frozen functions it is compiled, recurses on a
  // growing index, and states its length in its ensures.
  function Bump(s: seq<int>, j: nat): (r: seq<int>)
    ensures |r| == |s|
    decreases |s| - j
  {
    if j >= |s| then s else Bump(s[j := s[j] + 1], j + 1)
  }

  // Twice(c, i, n) adds 2 to the accumulator c once for each i up to n, then returns it. Its
  // recursive call changes c and i together: a tail recursion.
  function Twice(c: int, i: nat, n: nat): int
    decreases n - i
  {
    if i >= n then c else Twice(c + 2, i + 1, n)
  }

  // MulLe, DivModUnique and ModAddMul: the same text as the exercise's GIVEN copies.
  lemma MulLe(a: int, b: int, c: int)
    requires a <= b && c >= 0
    ensures a * c <= b * c
  {
  }

  lemma DivModUnique(x: int, m: int, q: int, r: int)
    requires m > 0 && 0 <= r < m && x == q * m + r
    ensures x / m == q && x % m == r
  {
    if q > x / m {
      MulLe(x / m + 1, q, m);
    } else if q < x / m {
      MulLe(q + 1, x / m, m);
    }
  }

  lemma ModAddMul(a: int, k: int, m: int)
    requires m > 0
    ensures (a + k * m) % m == a % m
  {
    DivModUnique(a + k * m, m, a / m + k, a % m);
  }

  // ==== Part R ===============================================================================

  // R1 · a lemma that follows a recursive function changes the GOAL LIST: with
  // {:induction false}, the recursive call at the function's own recursive arguments (and the
  // same k) is the induction hypothesis, and `decreases |s| - j` (the function's own measure)
  // is what makes that call legal. The verifier unfolds Bump(s, j) one level by itself.
  lemma {:induction false} R1_follow(s: seq<int>, j: nat, k: nat)
    requires k < |s|
    ensures Bump(s, j)[k] == (if k >= j then s[k] + 1 else s[k])
    decreases |s| - j                               // ◀ R1
  {
    if j < |s| {
      // ? assert |s[j := s[j] + 1]| == |s|;
      // ? assert s[j := s[j] + 1][j] == s[j] + 1;
      // ? assert k != j ==> s[j := s[j] + 1][k] == s[k];
      // ? assert Bump(s, j) == Bump(s[j := s[j] + 1], j + 1);
      R1_follow(s[j := s[j] + 1], j + 1, k);       // ◀ R1
    }
  }

  // R2 · `ModAddMul(x, 4, m);` changes the CONTEXT to (x + 4 * m) % m == x % m. Here the goal
  // speaks of x + c with c == 4 * m: the verifier sees that the two sums are equal (the probe),
  // but it never picks the multiple. Without the call it runs out of resource.
  lemma R2_shift(x: int, c: int, m: int)
    requires m > 0 && c == 4 * m
    ensures (x + c) % m == x % m
  {
    // ? assert x + c == x + 4 * m;
    ModAddMul(x, 4, m);                             // ◀ R2
  }

  // R3 · generalizing a tail recursion changes the GOAL LIST. Twice(0, 0, n) calls Twice(2, 1, n),
  // so a lemma about the start values alone has no induction hypothesis to use. The lemma is
  // stated for EVERY state the recursion reaches, with a requires that holds at all of them (the
  // invariant c == 2 * i), and follows the recursion as in R1. The start is then one call.
  lemma {:induction false} R3_from(c: int, i: nat, n: nat)
    requires i <= n && c == 2 * i                   // ◀ R3
    ensures Twice(c, i, n) == 2 * n
    decreases n - i
  {
    if i < n {
      // ? assert c + 2 == 2 * (i + 1);
      R3_from(c + 2, i + 1, n);                     // ◀ R3
    }
  }

  lemma R3_start(n: nat)
    ensures Twice(0, 0, n) == 2 * n
  {
    R3_from(0, 0, n);                               // ◀ R3
  }

  // R4 · `DivModUnique(x, m, q, 0);` changes the CONTEXT to x % m == 0, once x == q * m is
  // proved at the call (its requires). The verifier checks that equation for a q you give,
  // here with y == (y / m) * m known (the probe), but never invents q.
  lemma R4_zero_rem(x: int, y: int, m: int)
    requires m > 0 && y % m == 0 && x == y * y
    ensures x % m == 0
  {
    // ? assert y == (y / m) * m;
    DivModUnique(x, m, (y / m) * y, 0);             // ◀ R4
  }

  // R5 · `i :| P(i);` changes the CONTEXT: it gives i a value with P(i). The verifier must know
  // that one exists. A negated forall is such an exists, and here it is known only inside the
  // `if` (the second probe); before the `if` the same line is rejected (the first probe). A
  // lemma call needs that named value as an argument. (`var d :| P(d);` declares and names at
  // once; here i is declared first, so that without the step it keeps the value 0, and nothing
  // says s[0] % m == 0.)
  lemma R5_pick(s: seq<int>, m: int)
    requires m > 0
    ensures !(forall t :: 0 <= t < |s| ==> s[t] % m != 0) ==>
              exists t :: 0 <= t < |s| && (s[t] + 4 * m) % m == 0
  {
    var i := 0;
    // ? i :| 0 <= i < |s| && s[i] % m == 0;
    if !(forall t :: 0 <= t < |s| ==> s[t] % m != 0) {
      // ? assert exists t :: 0 <= t < |s| && s[t] % m == 0;
      i :| 0 <= i < |s| && s[i] % m == 0;           // ◀ R5
      ModAddMul(s[i], 4, m);
      assert (s[i] + 4 * m) % m == 0;
    }
  }

  // R6 · a MulLe call inside the impossible case of a forall statement changes the CONTEXT:
  // e >= a and f >= b would make e * f at least a * b, which is more than n. That is a
  // nonlinear fact; one MulLe call in the `if` on that case makes it known, and the case closes.
  lemma R6_rule_out(n: int, a: int, b: int)
    requires a > 0 && b > 0 && n < a * b
    ensures forall e, f :: f >= b && e * f <= n ==> e < a
  {
    forall e, f | f >= b && e * f <= n ensures e < a {
      if e >= a { MulLe(a, e, b); }                 // ◀ R6
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + a forall statement: R1 is about ONE position k. A forall statement over every k,
  // calling R1 at k, lifts it to all positions at once. Before the statement not even one
  // position is known (the probe).
  lemma W1_all(s: seq<int>)
    requires forall k :: 0 <= k < |s| ==> s[k] >= 0
    ensures forall k :: 0 <= k < |s| ==> Bump(s, 0)[k] > 0
  {
    // ? assert |s| > 0 ==> Bump(s, 0)[0] > 0;
    forall k | 0 <= k < |s| ensures Bump(s, 0)[k] > 0 {
      R1_follow(s, 0, k);                           // ◀ W1
    }
  }
}
