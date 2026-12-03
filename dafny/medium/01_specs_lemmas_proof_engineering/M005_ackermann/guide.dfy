/* Guide for M005 (Ackermann).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/01_specs_lemmas_proof_engineering/M005_ackermann/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M005` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Ack, no Drain loop).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, `if`, `while` loops).
*/
module M005Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Twice(n) = 2 * n, written recursively: each step adds 2.
  function Twice(n: nat): nat { if n == 0 then 0 else Twice(n - 1) + 2 }

  // Pow2(n) = 2^n.
  function Pow2(n: nat): nat { if n == 0 then 1 else 2 * Pow2(n - 1) }

  // Doublings(n): start at 1 and apply Twice n times. Its recursive case applies Twice to the
  // previous VALUE, Twice(Doublings(n - 1)), not to n - 1.
  function Doublings(n: nat): nat { if n == 0 then 1 else Twice(Doublings(n - 1)) }

  // ==== Part R ===============================================================================

  // R1 · a recursive lemma call `L(n - 1);` changes the CONTEXT: L's ensures at n - 1 become known,
  // which is the induction hypothesis. The verifier unfolds Twice(n) one level by itself
  // (Twice(n) == Twice(n - 1) + 2), but it knows nothing about Twice(n - 1) until the call.
  // The call terminates because n - 1 < n (a lemma's default decreases is its parameters).
  // `{:induction false}` turns off Dafny's automatic induction; without it Dafny would prove this
  // lemma with an empty body, and the step would teach nothing (see the two probes below).
  lemma {:induction false} R1_TwiceIs(n: nat)
    ensures Twice(n) == 2 * n
  {
    if n > 0 {
      // ? assert Twice(n) == Twice(n - 1) + 2;
      // ? assert Twice(n - 1) == 2 * (n - 1);
      R1_TwiceIs(n - 1);        // ◀ R1
      // ? assert Twice(n) == 2 * n;
    }
  }

  // ? lemma R1_Auto(n: nat) ensures Twice(n) == 2 * n { }
  // ? lemma {:induction false} R1_NoAuto(n: nat) ensures Twice(n) == 2 * n { }

  // R2 · a lemma call at a COMPUTED argument, `L(F(x));`, changes the CONTEXT: a lemma is a fact
  // about every value, so it can be called at any expression, including a function's result. Here
  // Twice(Twice(n)) needs the closed form of Twice twice: at n, and at the value Twice(n).
  lemma R2_Nested(n: nat)
    ensures Twice(Twice(n)) == 4 * n
  {
    R1_TwiceIs(n);              // ◀ R2
    // ? assert Twice(Twice(n)) == 2 * Twice(n);
    R1_TwiceIs(Twice(n));       // ◀ R2
  }

  // R3 · `decreases a, b` on a function changes the GOAL LIST: every recursive call must make the
  // pair (a, b) smaller LEXICOGRAPHICALLY: a shrinks (b may then be anything, even larger), or a
  // stays the same and b shrinks. Without a clause, Dafny uses the parameters in the order they are
  // written, here (c, r); that order fails, because the call Laps(4, r - 1) raises c.
  function R3_Laps(c: nat, r: nat): nat
    decreases r, c              // ◀ R3
  {
    if r == 0 then 0
    else if c == 0 then R3_Laps(4, r - 1)
    else 1 + R3_Laps(c - 1, r)
  }

  // R4 · `decreases a, b` on a loop changes the GOAL LIST: every pass of the body must make the
  // pair smaller lexicographically, with each component bounded below. Without a clause Dafny
  // guesses a measure from the guard only (here `r > 0` gives `r`), and a pass that only lowers c
  // does not lower r.
  method R4_Rows(rows: nat, cols: nat)
  {
    var r, c := rows, cols;
    while r > 0
      decreases r, c            // ◀ R4
    {
      if c > 0 {
        c := c - 1;
      } else {
        r, c := r - 1, cols;
      }
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: Doublings(n) == Pow2(n). Unfolded once, Doublings(n) is Twice(Doublings(n - 1)).
  //   the induction hypothesis gives the inner value: Doublings(n - 1) == Pow2(n - 1)   (R1);
  //   the closed form of Twice at that VALUE gives the outer step                      (R2).
  lemma {:induction false} W1_DoublingsIs(n: nat)
    ensures Doublings(n) == Pow2(n)
  {
    if n > 0 {
      W1_DoublingsIs(n - 1);                 // ◀ W1
      R1_TwiceIs(Doublings(n - 1));          // ◀ W1
    }
  }

  // W2 · R3 + R4: a clock counting down hours, minutes and seconds. When the seconds run out, a
  // minute is taken and the seconds reset to 59; when the minutes run out too, an hour is taken and
  // both reset. The triple (h, m, s) decreases lexicographically.
  method W2_Clock(h0: nat, m0: nat, s0: nat)
  {
    var h, m, s := h0, m0, s0;
    while h > 0 || m > 0 || s > 0
      decreases h, m, s                      // ◀ W2
    {
      if s > 0 {
        s := s - 1;
      } else if m > 0 {
        m, s := m - 1, 59;
      } else {
        h, m, s := h - 1, 59, 59;
      }
    }
  }
}
