/* Guide for H053 (KMP prefix function).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/07_strings_parsing_encodings/H053_kmp_prefix_function/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H053` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (no borders, no
prefix function). There is no Part W: R2 already combines R1 with nested loops, and the exercise's
own combination is its SKELETON.
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `for`/`while` loops, arrays,
sequences and slices), M020 (array-filling invariants) and M090 (borders, Extend, a prefix of a
prefix `s[..j][..k] == s[..k]`, the downward search).
*/
module H053Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Spaces(w): how many characters of w are ' ' (M090's guide object). It peels off the LAST
  // character, so Spaces(w[..i + 1]) unfolds to Spaces(w[..i]) only after a slice step.
  ghost function Spaces(w: string): nat {
    if |w| == 0 then 0 else Spaces(w[..|w| - 1]) + (if w[|w| - 1] == ' ' then 1 else 0)
  }
  // Sq(t, k): t starts with a square, a block of k characters written twice in a row ("abab..."
  // with k = 2) (M090's guide object). SqCut: cutting t after the square does not change it.
  ghost predicate Sq(t: string, k: nat) {
    2 * k <= |t| && t[..k] == t[k..2 * k]
  }
  lemma SqCut(s: string, j: nat, k: nat)
    requires 2 * k <= j <= |s|
    ensures Sq(s[..j], k) <==> Sq(s, k)
  {
    assert s[..j][..k] == s[..k];
  }
  // NoSq(t, lo): no size k with lo < k < |t| gives a square at the start of t.
  ghost predicate NoSq(t: string, lo: nat) {
    forall k :: lo < k < |t| ==> !Sq(t, k)
  }

  // ==== Part R ===============================================================================

  // R1 · a HOOK: a lemma called by code you may not change. You choose its contract, and each
  // half changes something different. Its `requires` changes the CONTEXT inside the lemma (what
  // the proof may use) and adds a GOAL at the call (the caller must know it there, usually from
  // its invariants). Its `ensures` changes the CONTEXT after the call: the caller learns it, and
  // nothing else about what the lemma proved. R1_count is the frozen caller here.
  lemma R1_Step(s: string, i: nat, c: nat)
    requires i < |s|
    requires c == Spaces(s[..i])                                          // ◀ R1
    ensures c + (if s[i] == ' ' then 1 else 0) == Spaces(s[..i + 1])      // ◀ R1
  {
    assert s[..i + 1][..i] == s[..i];
  }

  method R1_count(s: string, n: nat) returns (c: nat)
    requires n <= |s|
    ensures c == Spaces(s[..n])
  {
    c := 0;
    for i := 0 to n
      invariant c == Spaces(s[..i])
    {
      // ? assert c + (if s[i] == ' ' then 1 else 0) == Spaces(s[..i + 1]);
      R1_Step(s, i, c);
      if s[i] == ' ' { c := c + 1; }
    }
  }

  // R2 · a CALL inside an inner loop changes the CONTEXT of that loop: Dafny then treats the
  // loop as one that may write the heap, and forgets every cell of every array the method
  // allocated, here b, although nothing in the loop writes b. The outer loop's facts about b are
  // gone after the inner loop, and the miss is reported on the outer invariant. Two fixes: the
  // inner loop restates the outer invariant (R2_restate), or it declares that it writes nothing
  // with `modifies {}` (R2_frame). Without the call, the inner loop keeps b by itself.
  method R2_restate(s: string) returns (b: array<nat>)
    ensures b.Length == |s|
    ensures forall k :: 0 <= k < |s| ==> b[k] == Spaces(s[..k])
  {
    b := new nat[|s|];
    for i := 0 to |s|
      invariant forall k :: 0 <= k < i ==> b[k] == Spaces(s[..k])
    {
      var c := 0;
      for j := 0 to i
        invariant c == Spaces(s[..j])
        invariant forall k :: 0 <= k < i ==> b[k] == Spaces(s[..k])       // ◀ R2
      {
        R1_Step(s, j, c);
        if s[j] == ' ' { c := c + 1; }
      }
      b[i] := c;
    }
  }

  method R2_frame(s: string) returns (b: array<nat>)
    ensures b.Length == |s|
    ensures forall k :: 0 <= k < |s| ==> b[k] == Spaces(s[..k])
  {
    b := new nat[|s|];
    for i := 0 to |s|
      invariant forall k :: 0 <= k < i ==> b[k] == Spaces(s[..k])
    {
      var c := 0;
      for j := 0 to i
        invariant c == Spaces(s[..j])
        modifies {}                                                        // ◀ R2
      {
        R1_Step(s, j, c);
        if s[j] == ' ' { c := c + 1; }
      }
      b[i] := c;
    }
  }

  // R3 · a downward search that tests only CANDIDATES changes the GOAL LIST. Here the candidates
  // are the even positions, and the search jumps from one to the next lower one (j := j - 2). The
  // invariant says "every candidate above j has failed": it restricts M090's "nothing above
  // works" to candidates. It is kept because the candidate j failed the guard, and the
  // positions jumped over are not candidates. Written for every position, it is false.
  method R3_even(t: string, x: char) returns (j: int)
    requires |t| % 2 == 1
    ensures -2 <= j < |t| && j % 2 == 0
    ensures j >= 0 ==> t[j] == x
    ensures forall k :: j < k < |t| && k % 2 == 0 ==> t[k] != x
  {
    j := |t| - 1;
    while j >= 0 && t[j] != x
      invariant -2 <= j < |t| && j % 2 == 0
      invariant forall k :: j < k < |t| && k % 2 == 0 ==> t[k] != x      // ◀ R3
      // ? invariant forall k :: j < k < |t| && k >= 0 ==> t[k] != x
    {
      j := j - 2;
    }
  }

  // R4 · a forall statement `forall k | R(k) ensures Q(k) { … }` changes the CONTEXT: its body
  // proves Q for one arbitrary k (here with one lemma call per k), and afterwards
  // forall k :: R(k) ==> Q(k) is known. That is how a lemma rules out a whole range of sizes.
  // Name the slice first: a quantifier over Sq(s[..n + 1], k) gets no trigger by itself, because
  // Dafny's automatic trigger selection skips terms that contain arithmetic such as n + 1, and
  // its warning fails the file. (A {:trigger} you write yourself may contain the arithmetic.)
  lemma R4_none(s: string, n: nat, lo: nat)
    requires n < |s|
    requires NoSq(s, lo)
    ensures NoSq(s[..n + 1], lo)
  {
    ghost var t := s[..n + 1];
    // ? forall k | lo < k < n + 1 ensures !Sq(s[..n + 1], k) { if 2 * k <= n + 1 { SqCut(s, n + 1, k); } }
    forall k | lo < k < |t|
      ensures !Sq(t, k)
    {
      if 2 * k <= n + 1 { SqCut(s, n + 1, k); }                            // ◀ R4
    }
  }
}
