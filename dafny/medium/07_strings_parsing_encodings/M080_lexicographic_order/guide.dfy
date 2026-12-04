/* Guide for M080 (Lexicographic order on strings).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/07_strings_parsing_encodings/M080_lexicographic_order/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M080` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no order on strings).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `while` loops, sequences and slices;
a `string` is a `seq<char>`).
*/
module M080Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Three recursive ghost predicates on strings. Each looks at the first character(s) and then,
  // in some cases, at the rest from index 1 on (s[1..]), as the exercise's Lt does.
  // Dom(s, t): s and t have the same length and s[k] >= t[k] at every position k (chars compare
  // by their codes).
  ghost predicate Dom(s: string, t: string) {
    |s| == |t| && (|s| == 0 || (s[0] >= t[0] && Dom(s[1..], t[1..])))
  }
  // Pre(p, s): p is a prefix of s, written as a recursion (the guide's own version of `p <= s`).
  ghost predicate Pre(p: string, s: string) {
    |p| == 0 || (|s| > 0 && p[0] == s[0] && Pre(p[1..], s[1..]))
  }
  // Num(s): after any leading spaces, s has a digit.
  ghost predicate Num(s: string) {
    |s| > 0 && (if s[0] == ' ' then Num(s[1..]) else '0' <= s[0] <= '9')
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive predicate's body changes the CONTEXT: wherever Dom(s, t) appears, the
  // verifier may replace it by its body, one level (sometimes two) deep. So every case that the
  // first characters decide is known with no help. A fact that needs the body unfolded all the way
  // down, for every length, is not: that needs an induction (R2).
  lemma R1_unfold(s: string, t: string)
    requires |s| > 0 && |t| > 0
  {
    // ? assert s[0] < t[0] ==> !Dom(s, t);
    // ? assert |s| == |t| && s[0] >= t[0] ==> (Dom(s, t) <==> Dom(s[1..], t[1..]));
    // ? assert Dom(s, s);
  }

  // R2 · `{:induction false}` plus a call of the lemma on the tail, `L(s[1..]);`, changes the
  // CONTEXT: the lemma's own ensures at s[1..] becomes known (the induction hypothesis). With
  // `{:induction false}` Dafny does not add that call by itself. The `if` keeps the call where
  // s[1..] exists; the case |s| == 0 is R1's unfolding.
  lemma {:induction false} R2_refl(s: string)
    ensures Dom(s, s)
  {
    if |s| > 0 {
      // ? assert Dom(s[1..], s[1..]);
      R2_refl(s[1..]);          // ◀ R2
    }
  }

  // R3 · `invariant i <= |s|` changes the GOAL LIST (one more fact to keep, then known after the
  // loop). A guard `i < |s| && s[i] == ' '` stops when i reaches |s| OR at the first non-space;
  // && is checked left to right, so s[i] is read only when i < |s|. After the loop the verifier
  // knows the invariants and the negated guard, and nothing else.
  method R3_bound(s: string) returns (i: nat)
    ensures i <= |s|
  {
    i := 0;
    while i < |s| && s[i] == ' '
      invariant i <= |s|        // ◀ R3
    {
      i := i + 1;
    }
    // ? assert i == |s| || s[i] != ' ';
    // ? var c := s[i];
  }

  // R4 · `invariant s[..n] == t[..n]` (a common prefix) changes the GOAL LIST: it holds at n = 0
  // (two empty slices), and one pass of a loop that steps only past equal characters keeps it.
  // After the loop, with n == |s| == |t|, the verifier turns it into s == t by itself.
  method R4_common(s: string, t: string) returns (n: nat)
    ensures n <= |s| && n <= |t| && s[..n] == t[..n]
  {
    n := 0;
    while n < |s| && n < |t| && s[n] == t[n]
      invariant n <= |s| && n <= |t|
      invariant s[..n] == t[..n]    // ◀ R4
    {
      n := n + 1;
    }
    // ? assert n == |s| && n == |t| ==> s == t;
    // ? assert n < |s| && n < |t| ==> s[n] != t[n];
  }

  // R5 · `invariant P(s) <==> P(s[i..])` changes the GOAL LIST. It says: the question about the
  // whole string has the same answer as the question about the part not yet passed. It holds at
  // i = 0 (s[0..] is s), and one pass keeps it when P unfolds one level at s[i..] and the step
  // past s[i] is one P skips over (R1). After the loop, one more unfolding at s[i..] answers it.
  method R5_suffix(s: string) returns (b: bool)
    ensures b <==> Num(s)
  {
    var i := 0;
    while i < |s| && s[i] == ' '
      invariant i <= |s|
      invariant Num(s) <==> Num(s[i..])   // ◀ R5
    {
      // ? assert Num(s[i..]) <==> Num(s[i + 1..]);
      i := i + 1;
    }
    b := i < |s| && '0' <= s[i] <= '9';
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 on three strings: Pre is transitive. The induction steps through all three
  // strings at once. The first characters are R1's business (a[0] == b[0] == c[0] unfolds by
  // itself); the tails need the induction hypothesis, called on a[1..], b[1..], c[1..]. Its
  // requires hold there: Pre(a, b) unfolds to Pre(a[1..], b[1..]).
  lemma {:induction false} W1_trans(a: string, b: string, c: string)
    requires Pre(a, b) && Pre(b, c)
    ensures Pre(a, c)
  {
    if |a| > 0 {
      // ? assert a[0] == c[0];
      // ? assert Pre(a[1..], b[1..]) && Pre(b[1..], c[1..]);
      // ? assert Pre(a[1..], c[1..]);
      W1_trans(a[1..], b[1..], c[1..]);    // ◀ W1
    }
  }

  // W2 · R3 + R4 + R5 on two strings: decide Pre(p, s) with one loop over the common prefix.
  //   bound (R3); common prefix (R4); the whole pair answers as the suffixes do (R5).
  //   After the loop: i == |p| means p was passed completely; otherwise the suffixes from i
  //   start with different characters, or s is used up, and Pre unfolds to false there.
  method W2_is_prefix(p: string, s: string) returns (b: bool)
    ensures b <==> Pre(p, s)
    ensures b ==> |p| <= |s| && s[..|p|] == p
  {
    var i := 0;
    while i < |p| && i < |s| && p[i] == s[i]
      invariant i <= |p| && i <= |s|
      invariant p[..i] == s[..i]                      // ◀ W2
      invariant Pre(p, s) <==> Pre(p[i..], s[i..])    // ◀ W2
    {
      i := i + 1;
    }
    b := i == |p|;
  }
}
