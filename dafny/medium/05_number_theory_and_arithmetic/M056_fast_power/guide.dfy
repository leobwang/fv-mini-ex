/* Guide for M056 (Fast exponentiation).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/05_number_theory_and_arithmetic/M056_fast_power/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M056` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no powers, no squaring).
Assumed: Dafny basics (functions, methods, lemmas, `requires`/`ensures`, `while` loops, `nat`).
*/
module M056Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Mul(a, k) = a + a + ... + a (k times), i.e. a * k by repeated addition. Like the exercise's
  // spec function, it recurses one step back: Mul(a, k) is defined from Mul(a, k - 1). Unlike
  // the exercise's spec function, Mul is not ghost, so R3 and W1 may call it in code.
  function Mul(a: int, k: nat): int { if k == 0 then 0 else a + Mul(a, k - 1) }

  // ==== Part R ===============================================================================

  // R1 · an ACCUMULATOR invariant on a count-down loop changes the GOAL LIST. The loop keeps
  // "what is done + what remains == the answer": s is what is done, Mul(a, m) is what remains.
  // At the start nothing is done (s = 0, m = k); after the loop the guard is false, so m == 0,
  // nothing remains, and s is the answer. One pass moves one term from "remains" to "done", and
  // the verifier unfolds Mul(a, m) one level by itself to see that.
  method R1_countdown(a: int, k: nat) returns (s: int)
    ensures s == Mul(a, k)
  {
    s := 0;
    var m := k;
    while m > 0
      invariant s + Mul(a, m) == Mul(a, k)   // ◀ R1
    {
      // ? assert Mul(a, m) == a + Mul(a, m - 1);
      s := s + a;
      m := m - 1;
    }
    // ? assert m == 0;
  }

  // R2 · a helper LEMMA proved by induction changes the CONTEXT of its callers: a fact about all
  // j and k that no single unfolding gives. Its body proves the case j from the case j - 1 by
  // calling itself (the induction hypothesis). Dafny often finds such an induction by itself;
  // `{:induction false}` turns that off here, so you can see what the recursive call does.
  lemma {:induction false} R2_MulAdd(a: int, j: nat, k: nat)
    ensures Mul(a, j + k) == Mul(a, j) + Mul(a, k)
  {
    if j > 0 {
      // ? assert Mul(a, j - 1 + k) == Mul(a, j - 1) + Mul(a, k);
      R2_MulAdd(a, j - 1, k);   // ◀ R2
    }
  }

  // R3 · a PARITY case split `if n % 2 == 0 { … } else { … }` changes the CONTEXT of each branch:
  // in the even branch n == n / 2 + n / 2 is known, in the odd branch n == n / 2 + n / 2 + 1. So
  // a lemma about n / 2 (R2), called inside a branch, says something about n itself. The call
  // adds its `ensures` at the values the arguments have AT THE CALL.
  method R3_split(a: int, n: nat) returns (s: int)
    ensures s == Mul(a, n)
  {
    if n % 2 == 0 {
      // ? assert n == n / 2 + n / 2;
      // ? assert Mul(a, n) == Mul(a, n / 2) + Mul(a, n / 2);
      R2_MulAdd(a, n / 2, n / 2);           // ◀ R3
      s := Mul(a, n / 2) + Mul(a, n / 2);
    } else {
      // ? assert n == n / 2 + n / 2 + 1;
      R2_MulAdd(a, n / 2, n / 2 + 1);       // ◀ R3
      s := Mul(a, n / 2) + Mul(a, n / 2 + 1);
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3 + R2: Mul(a, k) by a count-down loop that, for even m, moves HALF of what
  // remains into s at once.
  //   invariant: done + remaining == answer (R1);
  //   even m: call the lemma at m / 2 (computed from the current m) before m := m / 2 (R3, R2);
  //   odd m: move one a into s; m > 0 is known from the guard, so m - 1 is a nat.
  method W1_halves(a: int, k: nat) returns (s: int)
    ensures s == Mul(a, k)
  {
    s := 0;
    var m := k;
    while m > 0
      invariant s + Mul(a, m) == Mul(a, k)          // ◀ W1
    {
      if m % 2 == 0 {
        R2_MulAdd(a, m / 2, m / 2);                 // ◀ W1
        s := s + Mul(a, m / 2);
        m := m / 2;
        // ? assert Mul(a, m) == Mul(a, m / 2) + Mul(a, m / 2);
      } else {
        s := s + a;
        m := m - 1;
      }
    }
  }
}
