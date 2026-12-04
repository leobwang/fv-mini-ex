/* Guide for H048 (Precedence parser and minimal-parenthesis printer).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). Some probes are a
    broken alternative instead, and show the error it gives.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/07_strings_parsing_encodings/H048_precedence_parser_round_trip/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H048` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no expressions, no parser).
  The exercise is R3–R6 combined on three grammar levels; W1 is the last step only.
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes and `match`, sequences,
slices and concatenation; a `string` is a `seq<char>`; `p <= s` says p is a prefix of s).
*/
module H048Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Rope: a binary tree with one character at each leaf. Outer and Inner print it at two levels,
  // and call each other on the SAME rope: Outer of a leaf is Inner of that leaf, Inner of a Cat
  // is Outer of that Cat in angle brackets. So their measure is the rope, then a rank that says,
  // for each constructor, which of the two goes first (RankO and RankI). Chrs counts the leaves.
  datatype Rope = Chr(c: char) | Cat(a: Rope, b: Rope)

  function RankO(r: Rope): nat { match r case Chr(_) => 1 case Cat(_, _) => 0 }
  function RankI(r: Rope): nat { match r case Chr(_) => 0 case Cat(_, _) => 1 }

  function Outer(r: Rope): string
    decreases r, RankO(r)
  {
    match r
    case Cat(a, b) => Outer(a) + Inner(b)
    case _ => Inner(r)
  }

  function Inner(r: Rope): string
    decreases r, RankI(r)
  {
    match r
    case Chr(c) => [c]
    case _ => "<" + Outer(r) + ">"
  }

  function Chrs(r: Rope): nat {
    match r
    case Chr(_) => 1
    case Cat(a, b) => Chrs(a) + Chrs(b)
  }

  // Dots(n): n dots, built from the LEFT (Dots(n - 1), then one more dot).
  function Dots(n: nat): string {
    if n == 0 then "" else Dots(n - 1) + "."
  }

  // Tally(k, s): a scanning loop written as a tail function. k dots were counted already; while
  // s starts with '.', count one more and go on with the rest. It returns the count and the
  // text it did not consume.
  function Tally(k: nat, s: string): (nat, string)
    decreases |s|
  {
    if "." <= s then Tally(k + 1, s[1..]) else (k, s)
  }

  // ==== Part R ===============================================================================

  // R1 · `assert u == v;` between two groupings of one string changes the CONTEXT: a fact about
  // F(v) then applies to F(u). Dots(n) + rest unfolds to (Dots(n - 1) + ".") + rest, grouped
  // from the left; a fact about Dots(n - 1) followed by something needs Dots(n - 1) + (…). The
  // verifier proves such an equation element by element, but only when it is asked for.
  lemma R1_assoc(n: nat, rest: string)
    requires n > 0
    ensures Tally(0, Dots(n) + rest) == Tally(0, Dots(n - 1) + ("." + rest))
  {
    // ? assert |Dots(n) + rest| == |Dots(n - 1) + ("." + rest)|;
    // ? assert Dots(n) + rest == Dots(n - 1) + "." + rest;
    assert Dots(n) + rest == Dots(n - 1) + ("." + rest);   // ◀ R1
  }

  // The same for a slice: Tally drops the first character of "." + x + rest, which is grouped
  // as ("." + x) + rest. That x + rest is what is left needs the equation too.
  lemma R1_slice(k: nat, x: string, rest: string)
    ensures Tally(k, "." + x + rest) == Tally(k + 1, x + rest)
  {
    // ? assert "." <= "." + x + rest;
    assert ("." + x + rest)[1..] == x + rest;   // ◀ R1
  }

  // R2 · `assert s + "" == s;` changes the CONTEXT: a fact stated for s followed by a rest, used
  // at the empty rest, speaks of s + "", and the verifier does not rewrite that to s by itself.
  lemma R2_empty(s: string)
    requires Tally(0, s + "") == (3, "")
    ensures Tally(0, s) == (3, "")
  {
    // ? assert |s + ""| == |s|;
    assert s + "" == s;   // ◀ R2
  }

  // R3 · `decreases r, Rank(r)` on lemmas that call each other changes the GOAL LIST. A lemma
  // that follows a function's recursion makes the same calls, so it needs the same measure: the
  // rope, then the rank. A call on a part of r (a, b) lowers the first component; a call on r
  // itself must lower the rank. Without a decreases clause the measure is (r), and a call on r
  // itself does not lower it. One lemma of the pair without it: its partner's call into it fails.
  lemma {:induction false} R3_outer(r: Rope)
    ensures |Outer(r)| >= Chrs(r)
    decreases r, RankO(r)     // ◀ R3
  {
    match r
    case Cat(a, b) =>
      R3_outer(a);
      R3_inner(b);
    case _ =>
      R3_inner(r);
  }

  lemma {:induction false} R3_inner(r: Rope)
    ensures |Inner(r)| >= Chrs(r)
    decreases r, RankI(r)     // ◀ R3
  {
    match r
    case Chr(_) =>
    case _ =>
      R3_outer(r);
  }

  // R4 · a conclusion that ends in the tail function changes the GOAL: "after Dots(n), Tally goes
  // on as if the n dots had just been counted". The plain answer (k + n, rest) is FALSE when rest
  // starts with '.', since Tally then counts on (the probe). And the induction needs the
  // hypothesis at the rest "." + rest, which does start with '.': only the tail form survives
  // it. The step is that hypothesis; the line before it is R1's regrouping, and the base case
  // is R2's kind of equation ("" + rest).
  lemma {:induction false} R4_tally(k: nat, n: nat, rest: string)
    ensures Tally(k, Dots(n) + rest) == Tally(k + n, rest)
    // ? ensures Tally(k, Dots(n) + rest) == (k + n, rest)
  {
    if n == 0 {
      assert Dots(n) + rest == rest;
    } else {
      assert Dots(n) + rest == Dots(n - 1) + ("." + rest);
      R4_tally(k, n - 1, "." + rest);   // ◀ R4
    }
  }

  // R5 · `requires !("." <= rest)` changes the CONTEXT: the tail function stops at once on rest,
  // so R4's tail form becomes the plain answer. Every caller now has to show its rest does not
  // start with '.' (R6).
  lemma R5_stop(k: nat, n: nat, rest: string)
    requires !("." <= rest)      // ◀ R5
    ensures Tally(k, Dots(n) + rest) == (k + n, rest)
  {
    R4_tally(k, n, rest);
    // ? assert Tally(k + n, rest) == (k + n, rest);
  }

  // R6 · `assert ("," + x)[0] == ',';` changes the CONTEXT: the first character of a
  // concatenation becomes a known term, and with it "," + x is not something that starts with
  // '.'. Without it R5's requires is not known at the call.
  lemma R6_first(n: nat, x: string)
    ensures Tally(0, Dots(n) + ("," + x)) == (n, "," + x)
  {
    // ? assert !("." <= "," + x);
    assert ("," + x)[0] == ',';     // ◀ R6
    R5_stop(0, n, "," + x);
  }

  // ==== Part W ===============================================================================

  // W1 · R5 + R2: the whole string is n dots. Use R5 at the empty rest (the empty string does
  // not start with '.', with no step), then R2's equation turns Dots(n) + "" into Dots(n).
  lemma W1_all(n: nat)
    ensures Tally(0, Dots(n)) == (n, "")
  {
    R5_stop(0, n, "");                // ◀ W1
    // ? assert Tally(0, Dots(n) + "") == (n, "");
    assert Dots(n) + "" == Dots(n);   // ◀ W1
  }
}
