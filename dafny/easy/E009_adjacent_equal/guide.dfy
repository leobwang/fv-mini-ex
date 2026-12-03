/* Guide for E009 (Adjacent equal pair).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E009_adjacent_equal/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E009` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no neighbouring pairs).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops with invariants, `if`, arrays,
sequences, `forall`).
*/
module E009Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Sq(x) = x * x, a function the verifier unfolds only at the arguments it is shown.
  function Sq(x: int): int { x * x }

  // ==== Part R ===============================================================================

  // R1 · a bounded existential `exists k :: lo <= k < hi && P(k)` as a goal. The verifier proves it
  // by finding a WITNESS: one value of k for which the body holds. It tries only the terms already
  // in the CONTEXT, so the step that proves an `exists` names the witness (here by mentioning
  // Sq(7)). The range is joined with && : "some k in range with P(k)". With ==> the body is true
  // for every k OUT of range, so the `exists` says nothing (Dafny warns about `exists k :: A ==> B`,
  // and the checker treats warnings as errors; the probe below silences it with parentheses).
  lemma R1_witness()
    ensures exists k :: 0 <= k < 10 && Sq(k) == 49
  {
    // ? assert exists k :: 0 <= k < 10 && Sq(k) == 49;
    assert Sq(7) == 49;          // ◀ R1
    // ? assert exists k :: (0 <= k < 0 ==> Sq(k) == 50);
  }

  // R2 · a negated existential as a goal: `!(exists k :: R(k) && P(k))` is the same as
  // `forall k :: R(k) ==> !P(k)`, where R(k) is the range condition, here 0 <= k < |s|, and P(k) is
  // "s[k] is even". Negating flips the quantifier and turns && into ==>. So the way to know "there
  // is none" is a forall: "every k in range fails P". The verifier makes the flip by itself; what it
  // needs is the forall in its CONTEXT. The second probe negates the wrong form, with ==> (its
  // parentheses silence the `exists x :: A ==> B` warning, as in R1).
  lemma R2_none(s: seq<int>)
    requires forall k :: 0 <= k < |s| ==> s[k] % 2 == 1          // ◀ R2
    ensures !(exists k :: 0 <= k < |s| && s[k] % 2 == 0)
  {
    // ? assert forall k :: 0 <= k < |s| ==> s[k] % 2 != 0;
    // ? assert !(exists k :: (0 <= k < |s| ==> s[k] % 2 == 0));
  }

  // R3 · `return e;` inside a loop leaves the METHOD at once: it assigns the out-parameter, and the
  // `ensures` are proved right there, from what is known at that point (the invariants and guard
  // from the top of the pass, plus the `if` condition). The invariant is not checked at a return,
  // so a pass that returns need not maintain it.
  method R3_return(n: nat) returns (r: nat)
    ensures r == if n < 10 then n else 10
  {
    var i := 0;
    while i < n
      invariant i <= n && i <= 10
    {
      if i == 10 {
        // ? assert i < n;
        return 10;               // ◀ R3
      }
      i := i + 1;
    }
    // ? assert i == n;
    return i;
  }

  // R4 · the range invariant. The verifier may infer a lower bound for a counter that starts at 0,
  // but nothing bounds it from above unless an invariant does, and every a[e] in an invariant or in
  // the body must be provably in range: 0 <= e < a.Length. So write both sides. The guard is just a boolean: `while i + 1 < a.Length` makes
  // a[i + 1] readable in the body.
  method R4_range(a: array<int>) returns (m: int)
    requires a.Length > 0
    ensures m == a[a.Length - 1]
  {
    var i := 0;
    m := a[0];
    while i + 1 < a.Length
      invariant 0 <= i < a.Length    // ◀ R4
      invariant m == a[i]
    {
      // ? assert i + 1 < a.Length;
      i := i + 1;
      m := a[i];
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3 + R4: does key occur in a?
  //   invariants: i in range (R4), and "key is not among the elements already scanned" as a forall (R2);
  //   body: return true at a hit, the current i is the witness (R1, R3);
  //   after the loop: the forall covers the whole array, which is "there is none" (R2).
  method W1_contains(a: array<int>, key: int) returns (b: bool)
    ensures b <==> exists k :: 0 <= k < a.Length && a[k] == key
  {
    var i := 0;
    while i < a.Length
      invariant 0 <= i <= a.Length                       // ◀ W1
      invariant forall k :: 0 <= k < i ==> a[k] != key   // ◀ W1
    {
      if a[i] == key {
        // ? assert exists k :: 0 <= k < a.Length && a[k] == key;
        return true;                                     // ◀ W1
      }
      i := i + 1;
    }
    // ? assert forall k :: 0 <= k < a.Length ==> a[k] != key;
    return false;
  }
}
