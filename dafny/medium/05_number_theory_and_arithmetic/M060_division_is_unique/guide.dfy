/* Guide for M060 (Euclidean division is unique (mod toolkit)).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/05_number_theory_and_arithmetic/M060_division_is_unique/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M060` runs every experiment and
    prints what it says.
  - `tools/check-file` accepts only files inside a problem folder. To verify a scratch copy
    anywhere else with the checker's learner flags:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <path>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on facts that are not the exercise's (no uniqueness, no `%` of a sum).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, `if`, `assert`, `exists`).
*/
module M060Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // MulLe: multiplying by a number c >= 0 keeps the order. It is NONLINEAR (a product of two
  // variables), the kind of fact the verifier often cannot find inside a bigger proof. Stated on
  // bare variables, in a lemma of its own, it is proved with an empty body.
  lemma MulLe(a: int, b: int, c: int)
    requires a <= b && c >= 0
    ensures a * c <= b * c
  {
  }

  // ==== Part R ===============================================================================

  // R1 · `x / m` and `x % m` with `m > 0` change the CONTEXT. Dafny's division is Euclidean: the
  // verifier knows x == (x / m) * m + x % m and 0 <= x % m < m (also for negative x). It does NOT
  // know the converse: that any other q, r with x == q * m + r and 0 <= r < m must be x / m and
  // x % m. Nor that adding m keeps the remainder. Those probes fail (out of resource, or an
  // assertion that might not hold).
  lemma R1_div_mod(x: int, q: int, r: int, m: int)
    requires m > 0
    requires x == q * m + r
    requires 0 <= r < m
  {
    // ? assert x == (x / m) * m + x % m;
    // ? assert 0 <= x % m < m;
    // ? assert x / m == q;
    // ? assert x % m == r;
    // ? assert (x + m) % m == x % m;
  }

  // R2 · a lemma call `L(e1, e2, e3);` changes the CONTEXT: L's ensures, at the arguments you
  // chose, becomes known; L's requires at those arguments becomes a goal first. So a nonlinear fact
  // proved once on bare variables (MulLe) is used by calling it at the terms you need. Here
  // MulLe(1, m, x / m) gives 1 * (x / m) <= m * (x / m), and R1 does the rest. The same fact as an
  // inline assert runs out of resource.
  lemma R2_helper_call(x: int, m: int)
    requires m > 0 && x >= 0
    ensures x / m <= x
  {
    // ? assert 1 * (x / m) <= m * (x / m);
    // ? MulLe(m, 1, x / m);
    MulLe(1, m, x / m);          // ◀ R2
  }

  // R3 · `if c { … }` changes the GOAL LIST: the goal is proved once with c known (inside the
  // branch) and once with !c known (the path that skips it). A helper whose requires holds only
  // when c holds must be called inside the branch. A branch whose facts contradict each other
  // proves its goal outright: after the call below, even `assert false` verifies there.
  lemma R3_case_split(x: int, y: int, m: int)
    requires m > 0 && x <= y
    ensures x / m <= y / m
  {
    // ? MulLe(y / m + 1, x / m, m);
    if x / m > y / m {
      MulLe(y / m + 1, x / m, m);   // ◀ R3
      // ? assert false;
    }
  }

  // R4 · a decomposition `assert e == t + k * m;` changes the CONTEXT. The verifier does not
  // multiply out products of sums by itself when it would have to invent the regrouping. You write
  // the regrouped form; the verifier checks the algebra of that one line (R1 gives
  // x == (x / m) * m + x % m) and then knows the equation. Here it also supplies the witness
  // k == (x / m) * y for the `exists`.
  lemma R4_decompose(x: int, y: int, m: int)
    requires m > 0
    ensures exists k :: x * y == (x % m) * y + k * m
  {
    assert x * y == (x % m) * y + ((x / m) * y) * m;   // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3: the quotient is never farther from 0 than x. One case per sign of x, each with
  // its own MulLe call, because each call's requires holds only in its branch: x / m >= 0 when
  // x >= 0, and -(x / m) - 1 >= 0 when x < 0.
  lemma W1_quotient_toward_zero(x: int, m: int)
    requires m > 0
    ensures if x >= 0 then x / m <= x else x <= x / m
  {
    if x >= 0 {
      MulLe(1, m, x / m);              // ◀ W1
    } else {
      MulLe(1, m, -(x / m) - 1);       // ◀ W1
    }
  }

  // W2 · R4 + R2: call a lemma at a decomposed term, then connect it to the goal's term. R3's lemma
  // is called at r * y and r * y + (q * y) * m, so its ensures is about those two terms. The goal
  // is about x * y. The decomposition (R4) says the two are equal; without it the verifier would
  // have to find that regrouping itself, and runs out of resource.
  lemma W2_decompose_then_call(x: int, y: int, m: int)
    requires m > 0 && x >= 0 && y >= 0
    ensures ((x % m) * y) / m <= (x * y) / m
  {
    var q, r := x / m, x % m;
    assert x * y == r * y + (q * y) * m;               // ◀ W2
    R3_case_split(r * y, r * y + (q * y) * m, m);      // ◀ W2
  }
}
