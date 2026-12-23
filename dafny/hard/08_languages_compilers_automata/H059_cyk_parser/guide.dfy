/* Guide for H059 (CYK parser).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/08_languages_compilers_automata/H059_cyk_parser/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H059` runs every experiment and prints what it says.
    To try a SKELETON checkpoint, copy your problem.dfy (or solution.dfy), edit the copy and run
    `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no grammar, no rules, no
nonterminals: boolean values of bracketed words, and letter counts).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `for` loops with invariants,
sequences and slices, sets), 2-D arrays `array2` and nested table loops (E094, H042), filling a
table by the length of a piece (H043), ghost predicates that `reads` an array.
*/
module H059Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A word over the letters 't' and 'f' is read as a chain of truth values joined by
  // implication, without brackets: "tft" is t => f => t. Val(x, s) says that SOME full
  // bracketing of s has the value x. A one-letter word has the value of its letter; a longer
  // word is split at some k into s[..k] and s[k..], each bracketed, then joined with Imp.
  // Implication is not associative ("ftf": (f => t) => f is false, f => (t => f) is true), so
  // one word can have both values. Val is ghost: its exists ranges over all splits AND all
  // values a, b, the same shape as an exists over rules.
  function Imp(a: bool, b: bool): bool { a ==> b }

  ghost predicate Val(x: bool, s: seq<char>)
    decreases |s|
  {
    if |s| == 1 then x == (s[0] == 't')
    else |s| >= 2 && exists k, a, b :: 1 <= k < |s| && x == Imp(a, b) && Val(a, s[..k]) && Val(b, s[k..])
  }

  // ==== Part R ===============================================================================

  // R1 · `set x {:trigger T(x)} | P(x)` (a set comprehension with an explicit trigger) changes
  // the CONTEXT: a value y is in the set exactly when P(y) holds, and the verifier uses that
  // fact at the terms that match T. Here the only candidate, Val(x, s[i..i + n]), contains the
  // arithmetic i + n, and Dafny never picks a term with + in it by itself (Val(x, s) or
  // Val(x, s[i..j]) would do). Without {:trigger} it warns "Could not find a trigger for this
  // quantifier" (an error under the checker). Vals(s, i, n) is the set of values of the piece
  // s[i..i + n]. The bool type is finite, so the set is too.
  ghost function Vals(s: seq<char>, i: nat, n: nat): set<bool>
    requires i + n <= |s|
  {
    set x: bool {:trigger Val(x, s[i..i + n])} | Val(x, s[i..i + n])
  }

  lemma R1_vals(s: seq<char>, i: nat, n: nat, x: bool)
    requires i + n <= |s|
  {
    // ? assert Val(x, s[i..i + n]) ==> x in Vals(s, i, n);
    // ? assert x in Vals(s, i, n) ==> Val(x, s[i..i + n]);
    // ? assert i < |s| ==> Vals(s, i, 1) == {s[i] == 't'};
  }

  // R2 · `var k, a, b :| P(k, a, b);` (assign such that) changes the CONTEXT: when
  // `exists k, a, b :: P(k, a, b)` is known, it names one witness, and P holds of it. Here Val
  // unfolds by itself (|s| >= 2) to its exists; the names k, a, b let the proof call the
  // lemma again on the pieces. The lemma carries {:induction false} (Dafny would otherwise do
  // this induction by itself), so the recursive call is the step. Claim: a word of only 't'
  // has only the value true. Only the right piece is needed: Imp(a, true) is true.
  lemma {:induction false} R2_allT(x: bool, s: seq<char>)
    requires Val(x, s)
    requires forall j :: 0 <= j < |s| ==> s[j] == 't'
    ensures x
    decreases |s|
  {
    if |s| >= 2 {
      // ? assert exists k, a, b :: 1 <= k < |s| && x == Imp(a, b) && Val(a, s[..k]) && Val(b, s[k..]);
      var k, a, b :| 1 <= k < |s| && x == Imp(a, b) && Val(a, s[..k]) && Val(b, s[k..]);
      R2_allT(b, s[k..]);   // ◀ R2
    }
  }

  // R3 · a lemma call that equates slices of a slice changes the CONTEXT. Unfolding a
  // predicate on the piece p == s[i..i + n] talks about p[..k] and p[k..]; the cells of a table
  // talk about s[i..i + k] and s[i + k..i + n]. They are equal, but the verifier does not see
  // it by itself. Pieces states both equations; its empty body verifies (a sequence equation
  // as a GOAL is proved element by element), and calling it puts them into the context.
  lemma Pieces(s: seq<char>, i: nat, n: nat, k: nat)
    requires k <= n && i + n <= |s|
    ensures s[i..i + n][..k] == s[i..i + k] && s[i..i + n][k..] == s[i + k..i + n]
  {
  }

  lemma R3_left(s: seq<char>, i: nat, n: nat, k: nat, x: bool)
    requires 1 <= k < n && i + n <= |s|
    requires Val(x, s[i..i + n][..k])
    ensures Val(x, s[i..i + k])
  {
    // ? assert Val(x, s[i..i + k]);
    Pieces(s, i, n, k);   // ◀ R3
  }

  // R4 · proving `y in set p, q | R(p, q) :: F(p, q)` changes the GOAL into: find p, q with
  // R(p, q) and y == F(p, q). The verifier tries only terms already in the proof as the
  // witness: here a and b, through the term Imp(a, b). Each condition must then be known AT
  // the witness. a in L follows from L == Vals(s, 0, 1) and the value of s[0], but only after
  // the set equality is used at a, which the assert does.
  lemma R4_member(L: set<bool>, R: set<bool>, s: seq<char>, a: bool, b: bool)
    requires |s| == 2 && L == Vals(s, 0, 1) && R == Vals(s, 1, 1)
    requires a == (s[0] == 't') && b == (s[1] == 't')
    ensures Imp(a, b) in set p, q | p in L && q in R :: Imp(p, q)
  {
    assert a in L && b in R;   // ◀ R4
  }

  // R5 · `forall x | x in A ensures x in B { L(x); }` changes the CONTEXT: it proves the
  // membership for an arbitrary x of A (the body may call a lemma at x), and afterwards
  // A <= B is known. A set equality A == B is two of these, one per direction (W1). Here the
  // body is an induction (R2), which the verifier does not do by itself.
  lemma R5_sub(s: seq<char>, i: nat, n: nat)
    requires 1 <= n && i + n <= |s|
    requires forall j :: i <= j < i + n ==> s[j] == 't'
    ensures Vals(s, i, n) <= {true}
  {
    forall x | x in Vals(s, i, n) ensures x {
      R2_allT(x, s[i..i + n]);   // ◀ R5
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 + R4 + R5: one cell from shorter cells. V is a table given as a function:
  // V(j, l) holds the values of the piece (j, l) for every piece inside (i, i + n) that is
  // shorter than n. Then the values of (i, i + n) are exactly the Imp(p, q) with p from a left
  // cell V(i, k) and q from the right cell V(i + k, n - k), over all splits k. Two directions
  // (R5): from Vals, pick the witness (R2), move the slices (R3) and state the memberships
  // (R4); into Vals, pick the split from the comprehension (R2) and move the slices (R3).
  lemma W1_split(s: seq<char>, i: nat, n: nat, V: (nat, nat) -> set<bool>)
    requires 2 <= n && i + n <= |s|
    requires forall j, l :: 1 <= l < n && i <= j && j + l <= i + n ==> V(j, l) == Vals(s, j, l)
    ensures Vals(s, i, n) == set k, p, q | 1 <= k < n && p in V(i, k) && q in V(i + k, n - k) :: Imp(p, q)
  {
    forall x | x in Vals(s, i, n) ensures x in set k, p, q | 1 <= k < n && p in V(i, k) && q in V(i + k, n - k) :: Imp(p, q) {
      var k, a, b :| 1 <= k < n && x == Imp(a, b) && Val(a, s[i..i + n][..k]) && Val(b, s[i..i + n][k..]);
      Pieces(s, i, n, k);                            // ◀ W1
      assert a in V(i, k) && b in V(i + k, n - k);   // ◀ W1
    }
    forall x | x in set k, p, q | 1 <= k < n && p in V(i, k) && q in V(i + k, n - k) :: Imp(p, q) ensures x in Vals(s, i, n) {
      var m, p, q :| 1 <= m < n && p in V(i, m) && q in V(i + m, n - m) && x == Imp(p, q);
      Pieces(s, i, n, m);                            // ◀ W1
    }
  }

  // W2 · R3 + a table filled by length (H043), with one predicate as its invariant. CountT(t)
  // is the number of 't' letters in t; it peels off the last letter. The table C has |s| rows
  // and |s| + 1 columns, and C[j, l] holds CountT(s[j..j + l]) for the piece of length l that
  // starts at j. Ready(s, C, n, i): the dimensions, then every piece shorter than n, and every
  // piece of length n starting before i, is in. Outer loop over the length n, inner loop over
  // the start i. The cell (i, n) needs (i, n - 1): one R3-style slice step to unfold CountT.
  // At the end, the piece (0, |s|) is s[0..|s|], not s: one more extensionality step.
  ghost function CountT(t: seq<char>): nat {
    if |t| == 0 then 0 else CountT(t[..|t| - 1]) + (if t[|t| - 1] == 't' then 1 else 0)
  }

  ghost predicate Ready(s: seq<char>, C: array2<nat>, n: nat, i: nat)
    reads C
  {
    C.Length0 == |s| && C.Length1 == |s| + 1 &&
    forall j, l :: 0 <= j && 1 <= l && j + l <= |s| && (l < n || (l == n && j < i)) ==> C[j, l] == CountT(s[j..j + l])
  }

  method W2_table(s: seq<char>) returns (c: nat)
    requires |s| >= 1
    ensures c == CountT(s)
  {
    var m := |s|;
    var C := new nat[m, m + 1];
    for n := 1 to m + 1
      invariant Ready(s, C, n, 0)                  // ◀ W2
    {
      for i := 0 to m - n + 1
        invariant Ready(s, C, n, i)                // ◀ W2
      {
        assert s[i..i + n][..n - 1] == s[i..i + n - 1];   // ◀ W2
        C[i, n] := (if n == 1 then 0 else C[i, n - 1]) + (if s[i + n - 1] == 't' then 1 else 0);
      }
    }
    c := C[0, m];
    assert s[0..m] == s;                           // ◀ W2
  }
}
