/* Guide for E018 (Product of powers).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E018_product_of_powers/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E018` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no powers of two).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, recursive functions, `if`, integer arithmetic).
*/
module E018Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Dbl(n) = 2 + 2 + ... + 2 (n times), defined by recursion on n.
  function Dbl(n: nat): nat { if n == 0 then 0 else Dbl(n - 1) + 2 }

  // A lemma already proved, like Pow2Add in the exercise. Its body is empty: Dafny's automatic
  // induction proves it. The probe in its header turns automatic induction off, and the empty body
  // no longer verifies.
  lemma
    // ? {:induction false}
    DblIs(n: nat)
    ensures Dbl(n) == 2 * n
  {}

  // ==== Part R ===============================================================================

  // R1 · a lemma call `L(x);` changes the CONTEXT: L's ensures, with its parameter replaced by the
  // argument x, becomes known after the call, at that argument only. The argument may be any
  // expression (here 2 * k). The entries below all carry `{:induction false}`, like ThreePowers in
  // the exercise, so that only the facts you supply are available.
  lemma {:induction false} R1_call(k: nat)
    ensures Dbl(2 * k) == 4 * k
  {
    // ? assert Dbl(2 * k) == 4 * k;
    DblIs(2 * k);   // ◀ R1
    // ? assert Dbl(k) == 2 * k;
  }

  // R2 · `calc { e0; == { L(x); } e1; == { L(y); } e2; }` changes the GOAL: the equation e0 == e2
  // becomes a chain of steps, each proved on its own. A hint `{ L(x); }` written between two lines
  // adds L's ensures at x for that one step only. After the calc the verifier knows e0 == e2, but
  // not the hints' facts. Without `{:induction false}` here, automatic induction proves R2_calc
  // even with the first hint removed, and the step would teach nothing.
  lemma {:induction false} R2_calc(x: nat, y: nat)
    ensures Dbl(x) + Dbl(y) == 2 * (x + y)
  {
    calc {
      Dbl(x) + Dbl(y);
      == { DblIs(x); }   // ◀ R2
      2 * x + Dbl(y);
      == { DblIs(y); }   // ◀ R2
      2 * x + 2 * y;
      == 2 * (x + y);
    }
    // ? assert Dbl(x) == 2 * x;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: a calc whose first hint calls the lemma at a compound argument (k + 1): the fact
  // it adds is about the term Dbl(k + 1), exactly as written in the line above it. The last step
  // has no hint: it is plain arithmetic.
  lemma {:induction false} W1_neighbours(k: nat)
    ensures Dbl(k + 1) + Dbl(k) == 4 * k + 2
  {
    calc {
      Dbl(k + 1) + Dbl(k);
      == { DblIs(k + 1); }      // ◀ W1
      2 * (k + 1) + Dbl(k);
      == { DblIs(k); }          // ◀ W1
      2 * (k + 1) + 2 * k;
      == 4 * k + 2;
    }
  }
}
