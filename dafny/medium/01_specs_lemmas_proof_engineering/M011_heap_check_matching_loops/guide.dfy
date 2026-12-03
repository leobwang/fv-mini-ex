/* Guide for M011 (Heap check: matching loops).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/01_specs_lemmas_proof_engineering/M011_heap_check_matching_loops/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M011` runs every experiment and prints what it says.
    To try a variant without touching the exercise (a SKELETON checkpoint, say), copy problem.dfy
    or guide.dfy anywhere and run `tools/guide_sync.py --verify <copy>.dfy`: it verifies that one
    file as it stands. (tools/check-file accepts only the four files of a problem folder.)
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no heap, no (k - 1) / 2).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `for` loops with invariants, arrays,
sequences, `a[..]`), triggers and forall statements (M010).
*/
module M011Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // UpHalf(s): from index 2 on, no element is smaller than the element at (k + 1) / 2, its index
  // halved and rounded up. Following k -> (k + 1) / 2 from any k >= 2 ends at 1 (9 -> 5 -> 3 -> 2
  // -> 1), so s[1] is the smallest of s[1..]. The quantifier mentions s[k] and s[(k + 1) / 2];
  // its trigger is chosen explicitly (R1).
  ghost predicate UpHalf(s: seq<int>)
  {
    forall k {:trigger s[k]} :: 1 < k < |s| ==> s[(k + 1) / 2] <= s[k]
  }

  // ==== Part R ===============================================================================

  // R1 · a MATCHING LOOP and an explicit `{:trigger}`. With trigger s[k], the instance at k := t
  // is added when a term s[t] occurs, and that instance itself contains the term s[(t + 1) / 2],
  // which matches the trigger again: one instance breeds the next. Dafny sees this and warns
  // ("Triggers were added to this quantifier that may introduce matching loops"; an error here,
  // first probe). Writing `{:trigger s[k]}` yourself silences the warning but keeps the loop:
  // it says "I know, and I accept it". The loop changes the CONTEXT: from one mention of s[9] the
  // verifier chains 9 -> 5 -> 3 -> 2 -> 1 by itself (second probe). For an index j it knows
  // nothing about, the chain has no end it can see, and it gives up (third probe): that needs
  // induction (R3).
  // ? ghost predicate R1_NoTrigger(s: seq<int>) { forall k :: 1 < k < |s| ==> s[(k + 1) / 2] <= s[k] }
  lemma R1_Chain(s: seq<int>, j: int)
    requires UpHalf(s) && |s| > 9 && 1 < j < |s|
  {
    // ? assert s[1] <= s[9];
    // ? assert s[1] <= s[j];
  }

  // R2 · a loop that CHECKS a quantified property and returns early changes the GOAL LIST. The
  // postcondition `ok <==> forall k :: …` gives one goal per return: at `return false` the
  // property must fail (the element that failed the test is the counterexample, and the test
  // already mentions it, so its instance fires); at the final `return true` the property must
  // hold, and only the invariant "every index scanned so far passes" carries that out of the loop.
  method R2_NoZero(a: array<int>) returns (ok: bool)
    ensures ok <==> forall k :: 0 <= k < a.Length ==> a[k] != 0
  {
    for i := 0 to a.Length
      invariant forall k :: 0 <= k < i ==> a[k] != 0   // ◀ R2
    {
      if a[i] == 0 {
        // ? assert !(forall k :: 0 <= k < a.Length ==> a[k] != 0);
        return false;
      }
    }
    // ? assert forall k :: 0 <= k < a.Length ==> a[k] != 0;
    return true;
  }

  // R3 · a lemma that calls itself at a COMPUTED smaller index, `L(s, (k + 1) / 2);`, changes the
  // CONTEXT: L's ensures at that index become known (the induction hypothesis). The recursion is
  // not k - 1, but Dafny's default measure (the arguments, here k) still works: (k + 1) / 2 < k
  // whenever k > 1, which the `if` guarantees. The guard must stop where the index stops
  // shrinking: at k = 1, (k + 1) / 2 is 1 again (last probe, a termination error).
  lemma R3_Down(s: seq<int>, k: int)
    requires UpHalf(s) && 1 <= k < |s|
    ensures s[1] <= s[k]
  {
    if k > 1 {
      // ? assert s[(k + 1) / 2] <= s[k];
      // ? assert s[1] <= s[(k + 1) / 2];
      R3_Down(s, (k + 1) / 2);   // ◀ R3
    }
  }

  // ? lemma R3_Stuck(s: seq<int>, k: int) requires UpHalf(s) && 1 <= k < |s| ensures s[1] <= s[k] { if k > 0 { R3_Stuck(s, (k + 1) / 2); } }

  // R4 · a forall statement whose block calls a lemma, `forall k | R(k) ensures Q(k) { L(k); }`,
  // changes the GOAL: Q(k) is proved for one arbitrary k in the range, using L at that k, and then
  // `forall k :: R(k) ==> Q(k)` is known. Without the call the block is empty, and the matching
  // loop of R1 keeps unrolling the chain from the arbitrary k until the verifier runs out of
  // resources: that is what a matching loop costs.
  lemma R4_All(s: seq<int>)
    requires UpHalf(s) && |s| > 1
    ensures forall k {:trigger s[k]} :: 1 <= k < |s| ==> s[1] <= s[k]
  {
    forall k | 1 <= k < |s|
      ensures s[1] <= s[k]
    {
      R3_Down(s, k);   // ◀ R4
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: check whether an array, read as the sequence a[..], satisfies UpHalf.
  //   one loop over every index, returning false at the first index that fails the test   (R2);
  //   invariant: every index scanned so far passes, UpHalf's body with |s| replaced by i  (R2);
  //   the invariant mentions a[k] and a[(k + 1) / 2]: give it the trigger yourself,
  //   or Dafny warns about the matching loop (the probe adds the same invariant without it) (R1).
  method W1_Check(a: array<int>) returns (ok: bool)
    ensures ok <==> UpHalf(a[..])
  {
    for i := 0 to a.Length
      invariant forall k {:trigger a[k]} :: 1 < k < i ==> a[(k + 1) / 2] <= a[k]   // ◀ W1
      // ? invariant forall k :: 1 < k < i ==> a[(k + 1) / 2] <= a[k]
    {
      if i > 1 && a[(i + 1) / 2] > a[i] {
        return false;
      }
    }
    return true;
  }
}
