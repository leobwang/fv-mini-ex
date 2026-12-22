/* Guide for M288 (One BPE merge pass).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/07_strings_parsing_encodings/M288_bpe_merge_pass/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M288` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's.
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops, arrays, sequences and slices).
*/
module M288Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Evens(s) = the even elements of s, in order. It peels the FIRST element.
  ghost function Evens(s: seq<int>): seq<int> {
    if |s| == 0 then [] else (if s[0] % 2 == 0 then [s[0]] else []) + Evens(s[1..])
  }

  // PairSums(s) = s[0] + s[1], s[2] + s[3], …: it uses up TWO elements at a time (a last single
  // element is dropped).
  ghost function PairSums(s: seq<int>): seq<int> {
    if |s| >= 2 then [s[0] + s[1]] + PairSums(s[2..]) else []
  }

  // Rev(s) = s backwards, peeling the LAST element. Flip(s) = s backwards, peeling the FIRST.
  ghost function Rev(s: seq<int>): seq<int> {
    if |s| == 0 then [] else [s[|s| - 1]] + Rev(s[..|s| - 1])
  }
  ghost function Flip(s: seq<int>): seq<int> {
    if |s| == 0 then [] else Flip(s[1..]) + [s[0]]
  }

  // Halves(s) = every element divided by 2. It may be applied only to lists of even numbers.
  ghost predicate AllEven(s: seq<int>) { forall k :: 0 <= k < |s| ==> s[k] % 2 == 0 }
  ghost function Halves(s: seq<int>): seq<int>
    requires AllEven(s)
  {
    if |s| == 0 then [] else Halves(s[..|s| - 1]) + [s[|s| - 1] / 2]
  }

  // ==== Part R ===============================================================================

  // R1 · a remaining-work invariant `out + F(s[i..]) == F(s)` changes the GOAL LIST. It says: what
  // is written, followed by what F still has to produce from position i on, is the whole answer.
  // F peels the front, so one pass unfolds F(s[i..]) once, and no assert is needed. The slice
  // s[i..] needs i <= |s|, so the bound is an invariant too, written first.
  // The first probe uses the slice before the bound is known. The second is the other form, "out is
  // F of the scanned part": growing s[..i] at the back does not match an F that peels the front.
  method R1_remaining(s: seq<int>) returns (out: seq<int>)
    ensures out == Evens(s)
  {
    out := [];
    var i := 0;
    while i < |s|
      // ? invariant |s[i..]| <= |s|
      invariant i <= |s|
      invariant out + Evens(s[i..]) == Evens(s)   // ◀ R1
      // ? invariant out == Evens(s[..i])
    {
      if s[i] % 2 == 0 { out := out + [s[i]]; }
      i := i + 1;
    }
    // ? assert Evens(s[i..]) == [];
  }

  // R2 · `i := i + 2` under a remaining-work invariant changes the GOAL: after the step the
  // invariant is about s[i + 2..], which is what a function that uses up two elements recurses on.
  // The guard says that two elements are left. The second probe steps by 1 instead: `continue`
  // goes straight to the next pass, so the step below it is skipped.
  method R2_by_two(s: seq<int>) returns (out: seq<int>)
    ensures out == PairSums(s)
  {
    out := [];
    var i := 0;
    while i + 1 < |s|
      invariant i <= |s|
      invariant out + PairSums(s[i..]) == PairSums(s)
    {
      // ? assert i + 2 <= |s|;
      out := out + [s[i] + s[i + 1]];
      // ? i := i + 1; continue;
      i := i + 2;   // ◀ R2
    }
  }

  // Why "remaining work" and not "the scanned part": cutting a list between the two elements of a
  // pair changes the answer.
  lemma R2_cut() {
    // ? assert PairSums([1, 2]) == [3];
    // ? assert PairSums([1, 2][..1]) + PairSums([1, 2][1..]) == [3];
    // ? assert PairSums([1, 2][..1]) + PairSums([1, 2][1..]) == [];
  }

  // R3 · `A && B` changes the CONTEXT: A is known while B is checked, never the other way round.
  // So the test that position i + 1 exists stands to the left of the read s[i + 1].
  method R3_guard(s: seq<int>, i: nat) returns (same: bool)
    requires i < |s|
  {
    // ? same := s[i] == s[i + 1] && i + 1 < |s|;
    same :=
      i + 1 < |s| &&           // ◀ R3
      s[i] == s[i + 1];
  }

  // R4 · a function with `requires`, used in a lemma's statement, changes the GOAL LIST: each
  // application must have its requires known. Halves(u + v) and Halves(v) stand in the ensures, so
  // the lemma asks for AllEven of both lists.
  lemma R4_requires(u: seq<int>, v: seq<int>)
    requires AllEven(u) && AllEven(v)   // ◀ R4
    ensures |u| == 0 ==> Halves(u + v) == Halves(v)
  {
    // ? assert AllEven(u + v);
    if |u| == 0 { assert u + v == v; }
  }

  // R5 · an append lemma, by induction on the list at the BACK. Rev peels the last element, and the
  // last element of u + v is v's, so the recursive call keeps u and shortens v. The two asserts are
  // extensionality steps (they compare the lists element by element), one per case.
  lemma {:induction false} R5_append(u: seq<int>, v: seq<int>)
    ensures Rev(u + v) == Rev(v) + Rev(u)
  {
    if |v| == 0 {
      assert u + v == u;                                  // ◀ R5
    } else {
      // ? assert Rev(u + v[..|v| - 1]) == Rev(v[..|v| - 1]) + Rev(u);
      R5_append(u, v[..|v| - 1]);                         // ◀ R5
      assert (u + v)[..|u + v| - 1] == u + v[..|v| - 1];  // ◀ R5
    }
  }

  // R6 · using an append lemma on a list that is not written as a sum. The call changes the
  // CONTEXT: it gives Rev of the text `[s[0], s[1]] + t`. The assert says that this text is s.
  lemma R6_split(s: seq<int>, t: seq<int>)
    requires |s| >= 2 && t == s[2..]
    ensures Rev(s) == Rev(t) + Rev([s[0], s[1]])
  {
    R5_append([s[0], s[1]], t);           // ◀ R6
    // ? assert Rev([s[0], s[1]] + t) == Rev(t) + Rev([s[0], s[1]]);
    // ? assert Rev(s) == Rev(t) + Rev([s[0], s[1]]);
    assert s == [s[0], s[1]] + t;         // ◀ R6
  }

  // R7 · an induction that follows a function's own recursion. The body has the function's cases,
  // and in each case the recursive call is on the list the function recurses on. The call changes
  // the CONTEXT: the lemma's ensures holds of that shorter list.
  lemma {:induction false} R7_cases(s: seq<int>)
    ensures |PairSums(s)| == |s| / 2
  {
    if |s| >= 2 {
      // ? assert |PairSums(s)| == 1 + |PairSums(s[2..])|;
      // ? assert |PairSums(s[2..])| == |s[2..]| / 2;
      R7_cases(s[2..]);                   // ◀ R7
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R5 + R6 + R7: two functions that work at opposite ends of the list agree. Flip peels the
  // front, so the induction follows Flip (R7); Rev peels the back, so its value on
  // [s[0]] + s[1..] comes from the append lemma (R5, R6).
  lemma {:induction false} W1_two_ends(s: seq<int>)
    ensures Flip(s) == Rev(s)
  {
    if |s| > 0 {
      W1_two_ends(s[1..]);                // ◀ W1
      // ? assert Flip(s) == Rev(s[1..]) + [s[0]];
      // ? assert Rev(s) == Rev(s[1..]) + [s[0]];
      R5_append([s[0]], s[1..]);          // ◀ W1
      assert s == [s[0]] + s[1..];        // ◀ W1
    }
  }
}
