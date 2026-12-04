/* Guide for H052 (Horspool string search).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/07_strings_parsing_encodings/H052_horspool_search/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H052` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects. R4 already
combines R1 and R3, and R5 combines R2 with a second loop, so there is no Part W.
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `while` loops, sequences and slices,
maps), and an induction lemma with `{:induction false}` (M080).
*/
module H052Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // RunEnd(s, i): the end of the run of equal characters that starts at i, that is the first
  // position after i whose character differs from s[i], or |s| if there is none. It recurses UP
  // on i, so its measure is |s| - i. It is compiled: R4's code calls it.
  function RunEnd(s: string, i: int): int
    requires 0 <= i < |s|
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

  // ==== Part R ===============================================================================

  // R1 · an induction lemma on an integer index changes the CONTEXT. The lemma follows its
  // function's recursion: the same guard, and the call at the same argument (here i + 1). The
  // call adds the lemma's ensures there (the induction hypothesis); `{:induction false}` makes
  // that call the only source of it. The lemma's measure must go down at the call: i goes UP, so
  // the default measure (the parameters) fails and `decreases |s| - i` is needed.
  lemma {:induction false} R1_RunEndOk(s: string, i: int)
    requires 0 <= i < |s|
    ensures i < RunEnd(s, i) <= |s|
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
  lemma R3_SkipRun(s: string, i: int, x: char)
    requires 0 <= i < |s| && s[i] != x
    ensures i < RunEnd(s, i) <= |s|
    ensures forall k :: i <= k < RunEnd(s, i) ==> s[k] != x
  {
    // ? assert i < RunEnd(s, i);
    R1_RunEndOk(s, i);           // ◀ R3
  }

  // R4 · a loop that jumps changes the GOAL LIST. Its guard i < |s| makes Dafny guess the
  // measure |s| - i, so every pass must move i forward: the jump lemma's `i < RunEnd(s, i)`. The
  // invariant "nothing found before i" survives the jump because the lemma's range fact covers
  // every skipped position. An early `return` ends the loop; the invariant is not checked there.
  method R4_find(s: string, x: char) returns (r: int)
    ensures r == -1 ==> forall k :: 0 <= k < |s| ==> s[k] != x
    ensures r != -1 ==> 0 <= r < |s| && s[r] == x && forall k :: 0 <= k < r ==> s[k] != x
  {
    var i := 0;
    while i < |s|
      invariant i <= |s|                               // ◀ R4
      invariant forall k :: 0 <= k < i ==> s[k] != x   // ◀ R4
    {
      // ? assert 0 <= i;
      if s[i] == x {
        return i;
      }
      R3_SkipRun(s, i, x);       // ◀ R4
      i := RunEnd(s, i);
    }
    return -1;
  }

  // R5 · a second loop that does not assign a variable changes nothing about it: every fact the
  // first loop's invariants gave about m (and j) at its exit is still known inside and after the
  // second loop, with no invariant restating it.
  method R5_two_loops(s: string) returns (m: map<char, int>, n: int)
    ensures forall q :: 0 <= q < |s| ==> s[q] in m
    ensures n == |s|
  {
    m := map[];
    var j := 0;
    while j < |s|
      invariant j <= |s|                                  // ◀ R5
      invariant forall q :: 0 <= q < j ==> s[q] in m      // ◀ R5
    {
      m := m[s[j] := j];
      j := j + 1;
    }
    n := 0;
    while n < |s|
      invariant n <= |s|
    {
      // ? assert s[n] in m;
      n := n + 1;
    }
  }
}
