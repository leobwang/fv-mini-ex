/* Guide for E024 (All powers positive).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E024_forall_statement/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E024` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no powers of two).
Assumed: Dafny basics (functions, lemmas, `ensures`, sequences, `forall` expressions, lemma calls).
*/
module E024Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Odd(n) = the n-th odd number 1, 3, 5, ..., written as a recursion that adds 2 per step.
  function Odd(n: nat): int { if n == 0 then 1 else Odd(n - 1) + 2 }

  // One instance: Odd(n) is odd, for the n you pass. Dafny proves it by automatic induction on the
  // parameter n, so the body is empty. A caller gets the fact at ONE n per call.
  lemma OddIsOdd(n: nat)
    ensures Odd(n) % 2 == 1
  {
  }

  // ==== Part R ===============================================================================

  // R1 · `forall n: nat ensures Q(n) { L(n); }` (a forall STATEMENT) changes the CONTEXT: it proves
  // Q(n) for an arbitrary n, by running its body for that n (here a call of the one-instance lemma
  // L at n), and afterwards `forall n: nat :: Q(n)` is known. A plain call L(n) cannot do this:
  // outside the statement there is no n to call it at. A lemma with no parameter gets no automatic
  // induction, so its `forall` postcondition is not proved by itself.
  lemma R1_all()
    ensures forall n: nat :: Odd(n) % 2 == 1
  {
    // ? assert forall n: nat :: Odd(n) % 2 == 1;
    forall n: nat ensures Odd(n) % 2 == 1 { OddIsOdd(n); }   // ◀ R1
  }

  // R2 · a forall statement with a RANGE, `forall k | 0 <= k < |t| ensures Q(t[k]) { L(t[k]); }`,
  // changes the CONTEXT the same way, for the k in the range. Inside the body the verifier knows
  // the range, so `t[k]` is a legal index there; afterwards
  // `forall k :: 0 <= k < |t| ==> Q(t[k])` is known. The body must prove the `ensures`: an empty
  // body gives "possible violation of postcondition of forall statement".
  lemma R2_range(t: seq<nat>)
    ensures forall k :: 0 <= k < |t| ==> Odd(t[k]) % 2 == 1
  {
    // ? forall k: int ensures Odd(t[k]) % 2 == 1 { OddIsOdd(t[k]); }
    forall k | 0 <= k < |t| ensures Odd(t[k]) % 2 == 1 {
      // ? assert 0 <= k < |t|;
      // ? assert Odd(t[k]) % 2 == 1;
      OddIsOdd(t[k]);           // ◀ R2
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 inside `assert forall … by`: `assert forall n: nat :: Q(n) by { forall n: nat { L(n); } }`.
  //   The by-block holds the forall statement of R1; its `ensures` may be left out when the body is
  //   one lemma call (Dafny takes the lemma's `ensures`). The universal fact is then known for the
  //   rest of the lemma, and the verifier instantiates it at every t[k] by itself.
  lemma W1_next_even(t: seq<nat>)
    ensures forall k :: 0 <= k < |t| ==> (Odd(t[k]) + 1) % 2 == 0
  {
    assert forall n: nat :: Odd(n) % 2 == 1 by {
      forall n: nat { OddIsOdd(n); }      // ◀ W1
    }
    // ? assert |t| > 0 ==> Odd(t[0]) % 2 == 1;
  }
}
