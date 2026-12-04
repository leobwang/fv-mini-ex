/* Guide for H052 (Horspool string search).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` (or `// ◀ Wk`) is the step that entry teaches. Comment it out
    (Cmd+/): the error that the step fixes appears. Uncomment it: the error goes away.
    cheatsheet.md lists, for every step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/07_strings_parsing_encodings/H052_horspool_search/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H052` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects. Part W: W1
combines R1, R3 and R4 on those objects.
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `while` loops, sequences and slices,
maps), and an induction lemma with `{:induction false}` (M080).
*/
module H052Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // RunEnd(s, i): the end of the run of equal characters that starts at i, that is the first
  // position after i whose character differs from s[i], or |s| if there is none. It recurses UP
  // on i, so its measure is |s| - i. Its ensures (proved by Dafny from the definition) gives
  // the bounds, so a recursion that jumps to RunEnd(s, i) terminates.
  ghost function RunEnd(s: string, i: int): int
    requires 0 <= i < |s|
    ensures i < RunEnd(s, i) <= |s|
    decreases |s| - i
  {
    if i + 1 < |s| && s[i + 1] == s[i] then RunEnd(s, i + 1) else i + 1
  }

  // Occ(s, c, k): how many times c occurs in s[..k]. It recurses DOWN on the index k.
  ghost function Occ(s: string, c: char, k: int): int
    requires 0 <= k <= |s|
    decreases k
  {
    if k == 0 then 0 else Occ(s, c, k - 1) + (if s[k - 1] == c then 1 else 0)
  }

  // FirstFrom(s, x, i): scanning from i one position at a time, the first position holding x,
  // or -1 once the scan runs past the end.
  ghost function FirstFrom(s: string, x: char, i: int): int
    requires 0 <= i
    decreases |s| - i
  {
    if i >= |s| then -1 else if s[i] == x then i else FirstFrom(s, x, i + 1)
  }

  // FindRun(s, x, i): the same search, but a position that does not hold x makes it jump over
  // the whole run that starts there.
  ghost function FindRun(s: string, x: char, i: int): int
    requires 0 <= i
    decreases |s| - i
  {
    if i >= |s| then -1 else if s[i] == x then i else FindRun(s, x, RunEnd(s, i))
  }

  // ==== Part R ===============================================================================

  // R1 · an induction lemma on an integer index changes the CONTEXT. The lemma follows its
  // function's recursion: the same guard, and the call at the same argument (here i + 1). The
  // call adds the lemma's ensures there (the induction hypothesis); `{:induction false}` makes
  // that call the only source of it. The lemma's measure must go down at the call: i goes UP, so
  // the default measure (the parameters) fails and `decreases |s| - i` is needed.
  lemma {:induction false} R1_RunEndOk(s: string, i: int)
    requires 0 <= i < |s|
    ensures forall k :: i <= k < RunEnd(s, i) ==> s[k] == s[i]
    decreases |s| - i            // ◀ R1
  {
    // ? R1_RunEndOk(s, i + 1);
    if i + 1 < |s| && s[i + 1] == s[i] {
      R1_RunEndOk(s, i + 1);     // ◀ R1
    }
  }

  // R2 · a map built by a loop changes the GOAL LIST: the invariant describes every key AND every
  // non-key, both relative to the part scanned so far (j). `m[x := v]` makes x a key with value
  // v and leaves every other key as it was; a later write for the same key wins. Occ(s, d, j + 1)
  // unfolds one level by itself, so the body needs no step. The bound on j keeps Occ(s, d, j)
  // well-formed.
  method R2_counts(s: string) returns (m: map<char, int>)
    ensures forall d :: d in m ==> m[d] == Occ(s, d, |s|)
    ensures forall d :: d !in m ==> Occ(s, d, |s|) == 0
  {
    m := map[];
    var j := 0;
    while j < |s|
      invariant 0 <= j <= |s|                                  // ◀ R2
      invariant forall d :: d in m ==> m[d] == Occ(s, d, j)    // ◀ R2
      invariant forall d :: d !in m ==> Occ(s, d, j) == 0      // ◀ R2
    {
      var before := if s[j] in m then m[s[j]] else 0;
      m := m[s[j] := before + 1];
      // ? assert m[s[j]] == Occ(s, s[j], j + 1);
      j := j + 1;
    }
  }

  // R3 · a lemma proved by one lemma call changes the CONTEXT: the callee's ensures, including
  // a `forall`, become known, and the verifier combines them with the goal's own terms. Here
  // "every k in the run has s[k] == s[i]" and s[i] != x give "every k in the run has s[k] != x"
  // with no forall statement and no case split.
  lemma {:induction false} R3_SkipRun(s: string, i: int, x: char)
    requires 0 <= i < |s| && s[i] != x
    ensures forall k :: i <= k < RunEnd(s, i) ==> s[k] != x
  {
    // ? assert s[RunEnd(s, i) - 1] != x;
    R1_RunEndOk(s, i);           // ◀ R3
  }

  // R4 · a generalized induction changes the CONTEXT at the recursive call. A statement about
  // the search from 0 cannot call itself: the call from i + 1 is about a different start. So
  // the lemma is stated for any start i, with a requires that carries what the positions
  // before i already gave ("no x before i"). Each call passes that fact on, one position
  // longer; at the start i == 0 it is trivial, so the statement from 0 is one call.
  lemma {:induction false} R4_FirstFromOk(s: string, x: char, i: int)
    requires 0 <= i <= |s|
    requires forall k :: 0 <= k < i ==> s[k] != x       // ◀ R4
    ensures FirstFrom(s, x, i) == -1 ==> forall k :: 0 <= k < |s| ==> s[k] != x
    ensures FirstFrom(s, x, i) != -1 ==>
              0 <= FirstFrom(s, x, i) < |s| && s[FirstFrom(s, x, i)] == x &&
              forall k :: 0 <= k < FirstFrom(s, x, i) ==> s[k] != x
    decreases |s| - i
  {
    if i < |s| && s[i] != x {
      R4_FirstFromOk(s, x, i + 1);
    }
  }

  lemma {:induction false} R4_First(s: string, x: char)
    ensures FirstFrom(s, x, 0) == -1 ==> forall k :: 0 <= k < |s| ==> s[k] != x
    ensures FirstFrom(s, x, 0) != -1 ==>
              0 <= FirstFrom(s, x, 0) < |s| && s[FirstFrom(s, x, 0)] == x &&
              forall k :: 0 <= k < FirstFrom(s, x, 0) ==> s[k] != x
  {
    // ? assert forall k :: 0 <= k < 0 ==> s[k] != x;
    R4_FirstFromOk(s, x, 0);     // ◀ R4
  }

  // R5 · a loop that follows a recursive function changes the GOAL LIST: one invariant, "the
  // answer from i is the answer from 0", replaces any description of what was scanned. Each
  // pass moves i to where the function's own recursion goes, and the function unfolds one level
  // by itself, so the invariant is kept with no step. At a return, the function at i gives
  // the answer. Dafny infers 0 <= i from the guessed measure |s| - i, so no bound is needed.
  method R5_first(s: string, x: char) returns (r: int)
    ensures r == FirstFrom(s, x, 0)
  {
    var i := 0;
    while i < |s|
      invariant FirstFrom(s, x, i) == FirstFrom(s, x, 0)   // ◀ R5
    {
      // ? assert FirstFrom(s, x, i) == (if s[i] == x then i else FirstFrom(s, x, i + 1));
      if s[i] == x {
        return i;
      }
      i := i + 1;
    }
    return -1;
  }

  // ==== Part W ===============================================================================

  // W1 · R4 with a jump (R1's upward measure, R3's call). FindRun jumps over a run, so the
  // "nothing before i" fact must grow by a whole run at once: R3_SkipRun supplies the skipped
  // positions, and the recursive call's requires needs them.
  lemma {:induction false} W1_FindRunOk(s: string, x: char, i: int)
    requires 0 <= i <= |s|
    requires forall k :: 0 <= k < i ==> s[k] != x
    ensures FindRun(s, x, i) == -1 ==> forall k :: 0 <= k < |s| ==> s[k] != x
    ensures FindRun(s, x, i) != -1 ==>
              0 <= FindRun(s, x, i) < |s| && s[FindRun(s, x, i)] == x &&
              forall k :: 0 <= k < FindRun(s, x, i) ==> s[k] != x
    decreases |s| - i
  {
    if i < |s| && s[i] != x {
      R3_SkipRun(s, i, x);                // ◀ W1
      W1_FindRunOk(s, x, RunEnd(s, i));   // ◀ W1
    }
  }
}
