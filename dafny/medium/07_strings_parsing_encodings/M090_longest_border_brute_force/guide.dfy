/* Guide for M090 (Borders of a string).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/07_strings_parsing_encodings/M090_longest_border_brute_force/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M090` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: none. Each half of the exercise is itself the combination (Extend uses R1 and R2,
LongestBorder uses R3 turned around and R1's empty-slice probe); a worked combination would be
one of them renamed.
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `while` loops, sequences and slices;
a `string` is a `seq<char>`).
*/
module M090Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Sq(t, k): t starts with a square, a block of k characters written twice in a row
  // ("abab..." with k = 2). It compares a prefix of t with the slice right after it.
  ghost predicate Sq(t: string, k: nat) {
    2 * k <= |t| && t[..k] == t[k..2 * k]
  }
  // Spaces(w): how many characters of w are ' '. Like most recursive spec functions on
  // sequences it peels off the LAST character: Spaces(w) is defined from Spaces(w[..|w| - 1]).
  ghost function Spaces(w: string): nat {
    if |w| == 0 then 0 else Spaces(w[..|w| - 1]) + (if w[|w| - 1] == ' ' then 1 else 0)
  }

  // ==== Part R ===============================================================================

  // R1 · `assert s[..j][..k] == s[..k];` (a prefix of a prefix) changes the CONTEXT. Sq(s[..j], k)
  // unfolds to an equation about slices OF s[..j]; the verifier does not rewrite s[..j][..k] into
  // s[..k] by itself. The assert makes it compare the two element by element (extensionality),
  // and afterwards the equation is about slices of s. Slices of length 0 need no step: any two
  // empty slices are equal.
  lemma R1_prefix_of_prefix(s: string, j: nat, k: nat)
    requires 2 * k <= j <= |s|
    ensures Sq(s[..j], k) <==> Sq(s, k)
  {
    // ? assert s[..0] == s[|s|..];
    // ? assert Sq(s[..j], k) ==> Sq(s, k);
    assert s[..j][..k] == s[..k];        // ◀ R1
  }

  // R2 · `assert s[a..b + 1][..b - a] == s[a..b];` (a slice without its last character) changes
  // the CONTEXT. Spaces(s[a..b + 1]) unfolds one level to Spaces(s[a..b + 1][..b - a]) plus the
  // last character's share, but the verifier does not see that the shorter slice is s[a..b]. The
  // assert names it. The same move relates any statement about n + 1 characters to one about n.
  lemma R2_drop_last(s: string, a: nat, b: nat)
    requires a <= b < |s|
    ensures Spaces(s[a..b + 1]) == Spaces(s[a..b]) + (if s[b] == ' ' then 1 else 0)
  {
    // ? assert s[a..b + 1][b - a] == s[b];
    // ? assert Spaces(s[a..b + 1]) == Spaces(s[a..b + 1][..b - a]) + (if s[b] == ' ' then 1 else 0);
    assert s[a..b + 1][..b - a] == s[a..b];   // ◀ R2
  }

  // R3 · a search with `invariant forall j :: 0 <= j < i ==> !P(j)` ("nothing passed so far
  // works") changes the GOAL LIST. This one runs upward and stops at the FIRST candidate that
  // works: the invariant holds at the start (nothing passed yet), and a pass keeps it because the
  // guard has just said P(i) fails. After the loop the negated guard says why it stopped: the
  // sentinel |s| (no candidate worked) or P(i). An upward counter needs its upper bound written as
  // an invariant: without `i <= |s|`, the s[j] in the R3 invariant is "index out of range" and
  // `ensures i <= |s|` fails.
  method R3_first(s: string, c: char) returns (i: nat)
    ensures i <= |s|
    ensures i < |s| ==> s[i] == c
    ensures forall j :: 0 <= j < i ==> s[j] != c
  {
    i := 0;
    while i < |s| && s[i] != c
      invariant i <= |s|
      invariant forall j :: 0 <= j < i ==> s[j] != c   // ◀ R3
    {
      // ? assert s[i] != c;
      i := i + 1;
    }
    // ? assert i == |s| || s[i] == c;
  }
}
