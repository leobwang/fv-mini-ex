/* Guide for M063 (Modular inverse).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/05_number_theory_and_arithmetic/M063_modular_inverse/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M063` runs every experiment and
    prints what it says.
  - `tools/check-file` accepts only files inside a problem folder. To verify a scratch copy
    anywhere else with the checker's learner flags:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 2 <path>`.
Part R: one entry per construct the exercise needs, on the guide's own objects: an interval
around a number, halving, shifting by multiples of m, and the remainder of n (not of a product).
No inverses and no gcd. Part W: W1 chains R1, R2, R6 and R3 (with R4 and R5 in a helper) the way
the SKELETON does, on shifts a + k * m instead of products, with one helper lemma per case.
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `if`, `assert`, `exists`), and
M060's toolkit: a lemma call at chosen arguments, the decomposition `assert`.
*/
module M063Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Maybe<T>: the guide's stand-in for the exercise's Option<T>. A value is Nothing or Just(v);
  // r.Just? says which, and r.get is v (allowed only where r.Just? is known).
  datatype Maybe<T> = Nothing | Just(get: T)

  // Around(n, w) returns an interval [lo, hi] of width at most 2 * w that contains n. Its body
  // is one line, but callers see only the contract.
  method Around(n: int, w: int) returns (lo: int, hi: int)
    requires w >= 0
    ensures lo <= n <= hi && hi - lo <= 2 * w
  {
    lo, hi := n - w, n + w;
  }

  // Divides, DividesLinear and ModAddMul (with the two lemmas its proof calls): the same text as
  // the exercise's GIVEN copies.
  ghost predicate Divides(d: int, n: int) { exists k :: n == d * k }

  lemma DividesLinear(d: int, a: int, b: int, x: int, y: int)
    requires Divides(d, a) && Divides(d, b)
    ensures Divides(d, a * x + b * y)
  {
    var i :| a == d * i;
    var j :| b == d * j;
    assert a * x + b * y == d * (i * x + j * y);
  }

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

  // R1 · a method call `var lo, hi := Around(n, 3);` changes the CONTEXT: Around's ensures, at
  // the arguments and about the results, becomes known. Around's requires at the arguments is a
  // goal first. The body is NOT visible to the caller: here lo == n - 3 is true, but unknown.
  // (Only methods may call methods; a lemma cannot.)
  method R1_call(n: int)
  {
    var lo, hi := Around(n, 3);
    // ? assert lo <= n <= hi;
    // ? assert hi - lo <= 6;
    // ? assert lo == n - 3;
    // ? var a, b := Around(n, -1);
  }

  // R2 · `r := Just(e)` / `r := Nothing` against the ensures `r.Just? ==> P(r.get)` and
  // `r.Nothing? ==> Q` changes the GOAL LIST: on a path that assigns Just(e), the first ensures
  // becomes the goal P(e) and the second holds trivially; on a path that assigns Nothing, the
  // other way round.
  method R2_option(n: nat) returns (r: Maybe<nat>)
    ensures r.Just? ==> 2 * r.get == n
    ensures r.Nothing? ==> n % 2 == 1
  {
    if n % 2 == 0 {
      r := Just(n / 2);
      // ? assert r.get == n / 2;
      // ? assert !r.Nothing?;
    } else {
      r := Nothing;
      // ? r := Just(n);
    }
  }

  // R3 · a forall statement `forall k: int ensures P(k) { L(k); }` changes the CONTEXT: after it,
  // `forall k :: P(k)` is known. Its body is proved once, for an arbitrary k, so a lemma about
  // ONE k is lifted to all of them. Before the statement the verifier cannot prove even one
  // instance: the first probe runs out of resource (it gives up; it does not say "false").
  lemma R3_forall(a: int, m: int)
    requires m > 0
    ensures forall k: int :: (a + k * m) % m == a % m
  {
    // ? assert (a + 3 * m) % m == a % m;
    forall k: int ensures (a + k * m) % m == a % m {
      ModAddMul(a, k, m);                   // ◀ R3
    }
    // ? assert (a + 5 * m) % m == a % m;
  }

  // R4 · `DividesLinear(d, n, m, 1, -(n / m));` changes the CONTEXT: n % m is n - (n / m) * m (R1
  // of M060), a combination n * 1 + m * (-(n / m)) of n and m, so a common divisor of n and m
  // divides it. The verifier checks that the combination equals n % m (the probe), but it never
  // invents the coefficients: without the call, the `exists` inside Divides has no witness.
  lemma R4_remainder_combination(d: int, n: int, m: int)
    requires m > 0 && Divides(d, n) && Divides(d, m)
    ensures Divides(d, n % m)
  {
    // ? assert n * 1 + m * (-(n / m)) == n % m;
    DividesLinear(d, n, m, 1, -(n / m));   // ◀ R4
  }

  // R5 · `requires d >= 2 && Divides(d, e)` changes the CONTEXT: the verifier rules out e == 1
  // and e == -1 by itself (d * k == 1 has no integer solution k when d >= 2). Other values are
  // not ruled out: d might be 3.
  lemma R5_no_unit_multiple(d: int, e: int)
    requires d >= 2 && Divides(d, e)
  {
    // ? assert e != 1;
    // ? assert e != -1;
    // ? assert e != 3;
  }

  // R6 · normalizing with a toolkit call: `ModAddMul(x % m + y, x / m, m);` changes the CONTEXT
  // to (x % m + y + (x / m) * m) % m == (x % m + y) % m. The verifier sees by itself that
  // x % m + y + (x / m) * m is x + y (R1 of M060, the second probe), so x may be replaced by
  // x % m inside the sum. What it never does is pick the multiple: that is the call's argument.
  lemma R6_normalize(x: int, y: int, m: int)
    requires m > 0
    ensures (x % m + y) % m == (x + y) % m
  {
    // ? assert 0 <= x % m < m;
    // ? assert x % m + y + (x / m) * m == x + y;
    ModAddMul(x % m + y, x / m, m);        // ◀ R6
  }

  // ==== Part W ===============================================================================

  // Pick(a, m) returns some common divisor d >= 1 of a and m (any one, not the greatest) and a
  // shift t that brings a to a multiple of m when d == 1. Its body is two lines, but callers see
  // only the contract.
  method Pick(a: nat, m: nat) returns (d: nat, t: int)
    requires m > 0
    ensures d >= 1 && Divides(d, a) && Divides(d, m)
    ensures d == 1 ==> (a + t) % m == 0
  {
    d, t := 1, -(a as int);
    assert a == 1 * a;
    assert m == 1 * m;
  }

  // W1 · R1 + R2 + R6 + R3 (with R4 and R5 in a helper): call a method, branch on its result, and
  // close each branch with ONE helper call. The d == 1 branch returns the shift normalized into
  // 0 .. m - 1 (R6's lemma is its helper); the d >= 2 branch proves a forall goal with a forall
  // statement whose body calls a one-k helper, W1_at, which holds R4's kind of call and ends
  // with R5.
  lemma W1_at(a: int, m: int, d: int, k: int)
    requires m >= 2 && d >= 2 && Divides(d, a) && Divides(d, m)
    ensures (a + k * m) % m != 1
  {
    ModAddMul(a, k, m);                    // ◀ W1
    DividesLinear(d, a, m, 1, -(a / m));   // ◀ W1
  }

  method W1_shift(a: nat, m: nat) returns (r: Maybe<nat>)
    requires m >= 2
    ensures r.Just? ==> r.get < m && (a + r.get) % m == 0
    ensures r.Nothing? ==> forall k: int :: (a + k * m) % m != 1
  {
    var d, t := Pick(a, m);
    if d == 1 {
      // ? assert (a + t) % m == 0;
      R6_normalize(t, a, m);               // ◀ W1
      r := Just(t % m);
    } else {
      // ? assert d >= 2;
      forall k: int ensures (a + k * m) % m != 1 {
        W1_at(a, m, d, k);                 // ◀ W1
      }
      r := Nothing;
    }
  }
}
