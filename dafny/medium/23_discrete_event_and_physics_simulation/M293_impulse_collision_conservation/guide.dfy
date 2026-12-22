/* Guide for M293 (A collision impulse conserves momentum and never creates energy).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/23_discrete_event_and_physics_simulation/M293_impulse_collision_conservation/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M293` runs every experiment and
    prints what it says (it needs all four files of the folder: if you moved solution.dfy away to
    avoid spoilers, put it back first).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (square sheets of paper).
Assumed: Dafny basics (functions, lemmas, methods, `requires`/`ensures`, `if`, `assert`).
*/
module M293Guide {

  // ---- given: the same two lemmas as in the exercise ---------------------------------------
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

  // ---- the guide's own objects -------------------------------------------------------------
  // Share(x, g, h): the part g/h of a length x, rounded down; 0 if x is not positive.
  ghost function Share(x: int, g: int, h: int): int
    requires h > 0
  {
    if x <= 0 then 0 else (g * x) / h
  }

  // Area(k, x): the total area of k square sheets of side x.
  ghost function Area(k: int, x: int): int { k * x * x }

  // ==== Part R ===============================================================================

  // R1 · a fact about a quotient, as a lemma on a few plain variables, changes the GOAL: the
  // verifier has only these variables to look at. For g <= h, the part g/h of x is at most x.
  // Dafny knows n == h * j + n % h for the quotient j == n / h, and 0 <= n % h < h. What it does
  // not find is the product of the comparison g <= h with x: MulLe says g * x <= h * x. So
  // h * j <= n <= h * x, and cancelling h gives j <= x: if j were at least x + 1, then h * j would
  // be at least h * (x + 1) (MulLe again). The verifier can find either the first assert or the
  // last line by itself, but not both; written out, the proof does not depend on that.
  lemma R1_share_small(x: int, g: int, h: int)
    requires x > 0 && 0 <= g <= h && h > 0
    ensures 0 <= (g * x) / h <= x
  {
    var n := g * x;
    var j := n / h;
    assert n == h * j + n % h;
    MulLe(g, h, x);                                  // ◀ R1
    // ? assert h * j <= h * x;
    if j > x { MulLe(x + 1, j, h); }
  }

  // R2 · a parameter in place of a complicated term changes the GOAL. Cutting a strip of width j
  // off square sheets of side x makes the area no larger, for ANY j from 0 to 2 * x: the area
  // changes by k * j * (j - 2 * x). (For j > x the "side" x - j is negative; its square still
  // counts.) Where j comes from is irrelevant, so R2_any_strip does not say it, and an empty body
  // proves it. R2_two_strips cuts two strips, so its j is a sum of two rounded quotients. The two
  // R1 calls bound j; the last call passes it. Without that call the verifier has the quotients,
  // their definitions and the squares in one goal, and gives up.
  lemma R2_any_strip(k: int, x: int, j: int)
    requires k >= 0 && 0 <= j <= 2 * x
    ensures Area(k, x - j) <= Area(k, x)
  {
  }

  lemma R2_two_strips(k: int, x: int, g: int, h: int, f: int, e: int)
    requires k >= 0 && x > 0 && 0 <= g <= h && h > 0 && 0 <= f <= e && e > 0
    ensures Area(k, x - Share(x, g, h) - Share(x, f, e)) <= Area(k, x)
  {
    R1_share_small(x, g, h);
    R1_share_small(x, f, e);
    // ? assert 0 <= Share(x, g, h) + Share(x, f, e) <= 2 * x;
    R2_any_strip(k, x, Share(x, g, h) + Share(x, f, e));   // ◀ R2
  }

  // R3 · an exact division changes the CONTEXT. The verifier does not cancel a variable divisor by
  // itself. Name the divisor m, state the numerator as (quotient) * m, and call DivModUnique with
  // remainder 0: its ensures is the value of the quotient.
  lemma R3_exact(x: int, a: int, b: int)
    requires a > 0 && b > 0
    ensures (a * (b * x)) / (b * a) == x
  {
    var m := b * a;
    assert a * (b * x) == x * m;
    // ? assert (x * m) / m == x;
    DivModUnique(x * m, m, x, 0);                    // ◀ R3
  }

  // R4 · a lemma call inside `if c { … }` changes the CONTEXT: c is known at the call, so a
  // requires that holds only in this case can be proved. After the block the verifier knows
  // c ==> (the ensures), which is the shape of the goal. For m == 0 there is nothing to say, and
  // the call would not even be allowed.
  lemma R4_only_if(x: int, m: int)
    requires m >= 0
    ensures m > 0 ==> (1 * (m * x)) / (m * 1) == x
  {
    // ? R3_exact(x, 1, m);
    if m > 0 {
      R3_exact(x, 1, m);                             // ◀ R4
    }
  }

  // R5 · a lemma with out-parameters changes the GOAL. "There are numbers with this property" is
  // stated by returning them: the ensures speak about the numbers you assign, and the verifier
  // only evaluates. Each ensures is a goal of its own, so a wrong guess says which one it breaks.
  // Here: halving two numbers separately, rounding down, can lose something. The first line is
  // such a wrong guess.
  lemma R5_witness() returns (a: int, b: int)
    ensures a > 0 && b > 0
    ensures (a + b) / 2 > a / 2 + b / 2
  {
    a, b := 1, 2;
    a, b := 1, 3;                                    // ◀ R5
    // ? assert (a + b) / 2 == 2 && a / 2 + b / 2 == 1;
    // ? a, b := 0, 1;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 under a condition: the sheets have side a - b, which may be negative. Then Share
  // is 0 and there is nothing to do. Otherwise the first call bounds the quotient, and its ensures
  // are what the second call requires. (The second call may turn out not to be needed: here the
  // verifier sometimes finds R2's fact by itself. Keep it, so the proof does not depend on that.)
  lemma W1_cut(k: int, a: int, b: int, g: int, h: int)
    requires k >= 0 && 0 <= g <= h && h > 0
    ensures Area(k, a - b - Share(a - b, g, h)) <= Area(k, a - b)
  {
    var x := a - b;
    // ? R1_share_small(x, g, h);
    if x > 0 {
      R1_share_small(x, g, h);                       // ◀ W1
      R2_any_strip(k, x, Share(x, g, h));
    }
  }

  // W2 · R4 + W1 in a method. Share is ghost: code may not call it, so the code repeats its
  // formula, with the same case split. The verifier unfolds Share and sees the same number. The
  // area clause comes from W1's lemma, the exact clause (all of x is cut off) from R3's, called
  // only when g == h and x > 0.
  method W2_cut(k: int, a: int, b: int, g: int, h: int) returns (y: int)
    requires k >= 0 && 0 <= g <= h && h > 0
    ensures y == a - b - Share(a - b, g, h)
    ensures Area(k, y) <= Area(k, a - b)
    ensures g == h && a > b ==> y == 0
  {
    var x := a - b;
    var j := 0;
    if x > 0 { j := (g * x) / h; }                   // ◀ W2
    y := x - j;
    // ? assert j == Share(x, g, h);
    W1_cut(k, a, b, g, h);                           // ◀ W2
    if g == h && x > 0 {
      R3_exact(x, 1, h);                             // ◀ W2
    }
  }
}
