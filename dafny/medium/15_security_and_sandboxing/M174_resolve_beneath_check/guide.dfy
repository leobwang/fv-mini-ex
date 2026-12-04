/* Guide for M174 (RESOLVE_BENEATH checker).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/15_security_and_sandboxing/M174_resolve_beneath_check/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M174` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no paths, no Segs).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, sequences and
slices, ghost functions, lemmas), M016's snoc helper lemma (R1 and R2 repeat it on Total),
M020's running sum over prefixes, and M172's left-fold loop.
*/
module M174Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Total(s) = s[0] + s[1] + … + s[|s| - 1], defined from the FRONT: the first number plus the
  // total of the rest s[1..]. (M020's Sum peeled off the LAST element instead.) So Total of a
  // sequence with one more number at the END does not unfold to anything the verifier can use
  // without help: that is what R1 and R2 supply.
  ghost function Total(s: seq<int>): int
    decreases |s|
  {
    if |s| == 0 then 0 else s[0] + Total(s[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · `assert (s + [x])[1..] == s[1..] + [x];` changes the CONTEXT. Total(s + [x]) unfolds
  // by itself to (s + [x])[0] + Total((s + [x])[1..]), and the first element is known to be s[0].
  // But the rest is a slice of a concatenation, and the verifier does not see that it is the
  // sequence s[1..] + [x]: the assert makes it compare the two element by element. After it,
  // Total of the rest is Total(s[1..] + [x]), a term of the same shape on a shorter s (R2).
  lemma R1_rest(s: seq<int>, x: int)
    requires |s| > 0
    ensures Total((s + [x])[1..]) == Total(s[1..] + [x])
  {
    // ? assert Total(s + [x]) == s[0] + Total((s + [x])[1..]);
    // ? assert (s + [x])[0] == s[0];
    // ? assert |(s + [x])[1..]| == |s[1..] + [x]|;
    assert (s + [x])[1..] == s[1..] + [x];   // ◀ R1
  }

  // R2 · an induction lemma: a call of the lemma itself on a shorter sequence changes the
  // CONTEXT. `R2_snoc(s[1..], x);` adds the lemma's ensures at s[1..] (the induction hypothesis);
  // `decreases |s|` proves the call is on something smaller. With R1's step the two halves meet:
  // Total(s + [x]) == s[0] + Total(s[1..] + [x]) == s[0] + Total(s[1..]) + x == Total(s) + x.
  // `{:induction false}` turns off Dafny's own induction, so the call is a step you can toggle.
  lemma {:induction false} R2_snoc(s: seq<int>, x: int)
    ensures Total(s + [x]) == Total(s) + x
    decreases |s|
  {
    if |s| > 0 {
      assert (s + [x])[1..] == s[1..] + [x];   // ◀ R2
      // ? assert Total(s[1..] + [x]) == Total(s[1..]) + x;
      R2_snoc(s[1..], x);                      // ◀ R2
      // ? assert Total(s + [x]) == Total(s) + x;
    }
  }

  // R3 · a running value of a front-recursive function, `invariant t == Total(s[..i])`, changes
  // the GOAL LIST: one pass must turn Total(s[..i]) into Total(s[..i + 1]). Write the longer
  // prefix as the shorter one with ONE element added at the end (an extensionality assert), then
  // call the R2 lemma on it: the verifier then knows Total(s[..i + 1]) == Total(s[..i]) + s[i].
  // After the loop, the invariant at i = |s| talks about s[..|s|], which the verifier does not
  // identify with s by itself.
  method R3_running(s: seq<int>) returns (t: int)
    ensures t == Total(s)
  {
    t := 0;
    for i := 0 to |s|
      invariant t == Total(s[..i])
    {
      // ? assert Total(s[..i + 1]) == Total(s[..i]) + s[i];
      assert s[..i + 1] == s[..i] + [s[i]];   // ◀ R3
      R2_snoc(s[..i], s[i]);                  // ◀ R3
      t := t + s[i];
    }
    // ? assert t == Total(s[..|s|]);
    assert s[..|s|] == s;                     // ◀ R3
  }

  // R4 · `return false;` inside a loop, against an `ok <==> forall …` postcondition, changes the
  // GOAL LIST. A `<==>` is two goals. On the early return, ok is false, so the goal is that the
  // forall FAILS: the verifier needs one bad index, and it finds k = i because the term s[i] is
  // right there in the test. On the normal exit, ok is true, so the goal is the forall itself,
  // which only an invariant "everything read so far is good" can carry out of the loop.
  method R4_all_small(s: seq<int>, cap: int) returns (ok: bool)
    ensures ok <==> forall k :: 0 <= k < |s| ==> s[k] <= cap
  {
    for i := 0 to |s|
      invariant forall k :: 0 <= k < i ==> s[k] <= cap   // ◀ R4
    {
      if s[i] > cap {
        // ? assert !(forall k :: 0 <= k < |s| ==> s[k] <= cap);
        return false;
      }
    }
    ok := true;
  }

  // ==== Part W ===============================================================================

  // W1 · R4 over prefixes, with a running value: does the running sum of s stay at most cap at
  // EVERY prefix, the empty one included? One pass, with the running sum t. Unlike Total, Sum
  // (below) peels off the LAST element, as M020's Sum did, so no snoc lemma is needed.
  //   invariant: t is the sum of the part read;
  //   invariant: every prefix read so far, k = 0 … i, is at most cap (R4, over prefixes);
  //   in the body: one take-of-take assert so that Sum unfolds on the new prefix, update t,
  //   then return false at once if the new prefix is over cap;
  //   after the loop: the prefix invariant at i = |s| is the postcondition as written.
  ghost function Sum(s: seq<int>): int
    decreases |s|
  {
    if |s| == 0 then 0 else Sum(s[..|s| - 1]) + s[|s| - 1]
  }

  method W1_never_over(s: seq<int>, cap: int) returns (ok: bool)
    requires cap >= 0
    ensures ok <==> forall k :: 0 <= k <= |s| ==> Sum(s[..k]) <= cap
  {
    var t := 0;
    for i := 0 to |s|
      invariant t == Sum(s[..i])                                 // ◀ W1
      invariant forall k :: 0 <= k <= i ==> Sum(s[..k]) <= cap   // ◀ W1
    {
      // ? assert Sum(s[..i + 1]) == Sum(s[..i]) + s[i];
      assert s[..i + 1][..i] == s[..i];                          // ◀ W1
      t := t + s[i];
      if t > cap { return false; }
    }
    ok := true;
  }
}
