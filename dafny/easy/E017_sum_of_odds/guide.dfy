/* Guide for E017 (Sum of odd numbers).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E017_sum_of_odds/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E017` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: none; the exercise uses R1 and R2 directly.
Assumed: Dafny basics (functions, `if … then … else`, `nat`, `ensures`, `assert`).
*/
module E017Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Pow2(n) = 2^n. Geo(n) = 1 + 2 + 4 + ... + 2^(n-1), the first n powers of two (it equals
  // 2^n - 1). Both are defined from their value at n - 1.
  function Pow2(n: nat): nat { if n == 0 then 1 else 2 * Pow2(n - 1) }

  function Geo(n: nat): nat { if n == 0 then 0 else Geo(n - 1) + Pow2(n - 1) }

  // ==== Part R ===============================================================================

  // R1 · a lemma call `L(e);` changes the CONTEXT: L's ensures, with its parameter replaced by e,
  // become known after the call, at that argument e and no other. Pow2Pos has an empty body:
  // Dafny's automatic induction proves it. `{:induction false}` turns that off (the probe in
  // Pow2Pos's header shows the empty body then fails). R1_call carries it too, so that automatic
  // induction on k cannot stand in for the call.
  lemma
    // ? {:induction false}
    Pow2Pos(n: nat)
    ensures Pow2(n) >= 1
  {}

  lemma {:induction false} R1_call(k: nat)
    ensures Pow2(k + 1) >= 2
  {
    // ? assert Pow2(k + 1) == 2 * Pow2(k);
    // ? assert Pow2(k) >= 1;
    Pow2Pos(k);              // ◀ R1
    // ? assert Pow2(2 * k) >= 1;
  }

  // R2 · a lemma that calls itself on n - 1 changes the CONTEXT: inside `if n > 0`, the call
  // `R2_geo(n - 1);` makes the lemma's own ensures at n - 1 known (the induction hypothesis). The
  // verifier checks that the recursion terminates: a `decreases e` clause names a value that must
  // get smaller at each recursive call; with none written, for a lemma on n: nat Dafny picks n
  // itself. Here n - 1 < n, so the recursion is a proof by induction; n = 0 is the base case and
  // needs nothing. One unfolding of Geo and Pow2 (from n to n - 1) is known without any step.
  lemma {:induction false} R2_geo(n: nat)
    ensures Geo(n) + 1 == Pow2(n)
  {
    if n > 0 {
      // ? assert Geo(n) == Geo(n - 1) + Pow2(n - 1);
      // ? assert Geo(n - 1) + 1 == Pow2(n - 1);
      // ? R2_geo(n);
      R2_geo(n - 1);         // ◀ R2
    }
  }
}
