/* Guide for H047 (Balanced parentheses: counter = grammar).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/07_strings_parsing_encodings/H047_dyck_counter_equals_grammar/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H047` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects. Several entries
already combine earlier ones (R2 uses R1, R3 uses R2, R6 uses R1), so there is no Part W.
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `for` and `while` loops with
invariants, sequences and slices; a `string` is a `seq<char>`), and M020's unfolding step
`assert s[..k + 1][..k] == s[..k];`.
*/
module H047Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Spaces(s) = how many characters of s are ' '. Like the exercise's Depth, it peels off the
  // LAST character: Spaces(s) is defined from Spaces(s[..|s| - 1]).
  ghost function Spaces(s: string): nat
    decreases |s|
  {
    if |s| == 0 then 0 else Spaces(s[..|s| - 1]) + (if s[|s| - 1] == ' ' then 1 else 0)
  }

  // Tree(s): s writes a binary tree in prefix (Polish) notation. "." is a leaf; '*' followed by
  // two trees is a node. So ".", "*..", "**...", "*.*.." are trees; "*.", "..", "" are not.
  // Like the exercise's Dyck, it is a grammar with an `exists` over the split point i: where the
  // left subtree s[1..i] ends and the right one s[i..] starts.
  ghost predicate Tree(s: string)
    decreases |s|
  {
    s == "." || (|s| > 0 && s[0] == '*' && exists i :: 1 < i < |s| && Tree(s[1..i]) && Tree(s[i..]))
  }

  // ==== Part R ===============================================================================

  // R1 · induction on the SECOND string of a + b, peeling its last character, changes the
  // CONTEXT. Spaces peels the last character, so Spaces(a + b) unfolds only once the verifier
  // knows what a + b is without its last character: `a + b[..|b| - 1]`. The assert makes it compare
  // the two sequences element by element; then the call on b[..|b| - 1] is the induction
  // hypothesis. The base case needs `a + b == a` when b is empty, also an extensionality step.
  lemma {:induction false} R1_mono(a: string, b: string)
    ensures Spaces(a) <= Spaces(a + b)
  {
    if |b| == 0 {
      assert a + b == a;                                    // ◀ R1
    } else {
      // ? assert Spaces(a + b) == Spaces(a + b[..|b| - 1]) + (if b[|b| - 1] == ' ' then 1 else 0);
      assert (a + b)[..|a + b| - 1] == a + b[..|b| - 1];    // ◀ R1
      R1_mono(a, b[..|b| - 1]);                             // ◀ R1
    }
  }

  // R2 · `assert s[..k] == s[..j] + s[j..k];` (cutting a prefix in two) changes the CONTEXT: the
  // verifier now sees the prefix s[..k] as a concatenation, so a lemma about a + b (R1) applies
  // to it. It does not cut sequences by itself.
  lemma R2_cut(s: string, j: int, k: int)
    requires 0 <= j <= k <= |s|
    ensures Spaces(s[..j]) <= Spaces(s[..k])
  {
    // ? assert s[j..][..k - j] == s[j..k];
    assert s[..k] == s[..j] + s[j..k];    // ◀ R2
    R1_mono(s[..j], s[j..k]);             // ◀ R2
  }

  // R3 · `forall k | R(k) ensures Q(k) { … }` (a forall statement) changes the CONTEXT: its body
  // proves Q(k) for one arbitrary k (it may call a lemma at k), and afterwards
  // `forall k :: R(k) ==> Q(k)` is known. This is how a fact about EVERY prefix is proved.
  lemma R3_every(s: string, j: int)
    requires 0 <= j <= |s|
    ensures forall k :: j <= k <= |s| ==> Spaces(s[..j]) <= Spaces(s[..k])
  {
    forall k | j <= k <= |s| ensures Spaces(s[..j]) <= Spaces(s[..k]) {
      R2_cut(s, j, k);                    // ◀ R3
    }
  }

  // R4 · a `while` loop inside a lemma (a ghost loop) changes the GOAL LIST like any loop, and
  // can search for a witness: here the first prefix s[..i + 1] that holds at least n spaces,
  // returned as the out-parameter i. The guard reads s[..i + 1], so the loop keeps the bound
  // i < |s| as an invariant. Keeping it is the subtle part: a pass could reach i + 1 == |s|, and
  // that case is ruled out because the whole string holds n spaces (the requires). But the
  // requires is about Spaces(s), the guard about Spaces(s[..|s|]): the verifier connects the two
  // only after the extensionality step `assert s[..|s|] == s;`.
  lemma R4_first(s: string, n: nat) returns (i: nat)
    requires 0 < n <= Spaces(s)
    ensures i < |s| && Spaces(s[..i + 1]) >= n
  {
    // ? assert Spaces(s[..|s|]) >= n;
    assert s[..|s|] == s;                        // ◀ R4
    i := 0;
    while Spaces(s[..i + 1]) < n
      invariant i < |s|
      decreases |s| - i
    {
      i := i + 1;
    }
  }

  // R5 · `var i :| P(i);` then calls on the parts s[1..i] and s[i..] change the CONTEXT. A known
  // `exists i :: P(i)` (here from unfolding Tree(s)) gives a name i with P(i), and nothing else
  // about it. The calls are the induction hypothesis at two strings that are shorter than s but
  // are not s[1..]: a STRONG induction. Dafny accepts their termination with no decreases
  // clause, as slices of s.
  lemma {:induction false} R5_odd(s: string)
    requires Tree(s)
    ensures |s| % 2 == 1
  {
    if s != "." {
      var i :| 1 < i < |s| && Tree(s[1..i]) && Tree(s[i..]);
      // ? assert Tree(s[1..i]) && Tree(s[i..]);
      // ? R5_odd(s[1..]);
      R5_odd(s[1..i]);                           // ◀ R5
      R5_odd(s[i..]);                            // ◀ R5
    }
  }

  // R6 · in a loop whose code is fixed, the INVARIANTS are the whole proof: they change the GOAL
  // LIST. A `return` inside the loop has every ensures as a goal, proved from the invariants and
  // the facts of this pass (here the space just read, R1 and a cut). The return after the loop
  // is proved from the invariants at i == |s| alone, about s[..|s|]: as in R4, s[..|s|] is not s
  // to the verifier, and no line after the loop is yours to write `assert s[..|s|] == s;` on.
  // An invariant can carry that fact: it does not mention i, so it holds on entry (where it is
  // proved like the assert) and every pass keeps it.
  method R6_has_space(s: string) returns (found: bool)
    ensures found <==> Spaces(s) > 0
  {
    for i := 0 to |s|
      invariant s[..|s|] == s                    // ◀ R6
      invariant Spaces(s[..i]) == 0              // ◀ R6
    {
      assert s[..i + 1][..i] == s[..i];
      if s[i] == ' ' {
        // ? assert Spaces(s[..i + 1]) > 0;
        R1_mono(s[..i + 1], s[i + 1..]);         // ◀ R6
        assert s == s[..i + 1] + s[i + 1..];     // ◀ R6
        return true;
      }
    }
    // ? assert Spaces(s[..|s|]) == 0;
    return false;
  }
}
