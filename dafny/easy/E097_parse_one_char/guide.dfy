/* Guide for E097 (Parse one character).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E097_parse_one_char/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E097` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (a parser for 'a' or 'b').
Assumed: Dafny basics (functions with `requires`/`ensures`, `if-then-else` expressions, sequences
and slices `s[i..]`), and E028's Option: a datatype with `None | Some(value: T)`, `o.Some?`,
`o.value`.
*/
module E097Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Maybe<T>: the guide's stand-in for the exercise's Option<T>. A value is Nothing or Just(v);
  // r.Just? says which, and r.get is v (allowed only where r.Just? is known).
  datatype Maybe<T> = Nothing | Just(get: T)

  // IsDigit(ch): ch is one of the characters '0' .. '9' (chars compare by their code).
  predicate IsDigit(ch: char) { '0' <= ch <= '9' }

  // ==== Part R ===============================================================================

  // R1 · a pair inside a Maybe changes nothing for the verifier, only the syntax. The type is
  // Maybe<(char, string)>; a value is built with DOUBLE parentheses, Just((x, rest)): the outer
  // pair is Just's argument list, the inner pair is the tuple. r.get.0 and r.get.1 read the two
  // components, and like r.get they need r.Just? to be known.
  // R1_Split(s) = the first character of s and the rest, s nonempty.
  function R1_Split(s: string): Maybe<(char, string)>
    requires |s| > 0
  {
    // ? assert Just((s[0], s[1..])).get.1 == s[1..];
    Just((s[0], s[1..]))
  }

  lemma R1_read(r: Maybe<(char, string)>)
    requires r.Just? ==> r.get.0 == 'a'
  {
    // ? assert r.get.0 == 'a';
    // ? if r.Just? { assert r.get.0 == 'a'; }
  }

  // R2 · `if |s| == 0 then Nothing else` before reading s[0] changes the GOAL LIST: s[0] adds the
  // goal 0 < |s|, and the branch makes |s| > 0 known in everything after `else`. An empty input is
  // the first way a parser can fail: there is nothing to read.
  // R2_Any(s) = parse any one character.
  function R2_Any(s: string): Maybe<(char, string)>
    ensures R2_Any(s).Just? ==> s == [R2_Any(s).get.0] + R2_Any(s).get.1
    ensures R2_Any(s).Nothing? ==> s == ""
  {
    if |s| == 0 then Nothing else         // ◀ R2
    Just((s[0], s[1..]))
  }

  // R3 · the parser contract changes the GOAL: `Just? ==> s == [value] + rest` says the parser
  // consumed exactly the characters of its value and hands back the REST, everything after them.
  // So the rest is s[1..] after one character, and |rest| < |s| follows (later parsers use that
  // for termination). The verifier proves such a sequence equation element by element, with no
  // step. A parser that accepts only some characters TESTS s[0] before it consumes it: a second
  // `if … then Nothing else` line.
  // R3_Digit(s) = parse one digit.
  function R3_Digit(s: string): Maybe<(char, string)>
    ensures R3_Digit(s).Just? ==> IsDigit(R3_Digit(s).get.0) && s == [R3_Digit(s).get.0] + R3_Digit(s).get.1
  {
    if |s| == 0 then Nothing else
    if !IsDigit(s[0]) then Nothing else    // ◀ R3
    // ? assert s == [s[0]] + s[1..];
    // ? assert s == [s[0]] + s;
    // ? assert |s[1..]| < |s|;
    Just((s[0], s[1..]))
  }

  // R4 · the prefix operator `p <= s` (s starts with p) changes the CONTEXT: for a one-character
  // p = [x] the verifier reads `[x] <= s` as `|s| > 0 && s[0] == x`, in both directions, with no
  // step; "x" is the same string as ['x']. A failure clause `ensures P(s).Nothing? ==> !([x] <= s)`
  // is therefore a PROMISE: Nothing only when s does not start with x. The proof of !([x] <= s)
  // needs exactly the index fact that rules it out, here the `requires`.
  lemma R4_not_prefix(s: string)
    requires |s| > 0 ==> s[0] != 'x'       // ◀ R4
    ensures !("x" <= s)
  {
    // ? assert "x" == ['x'];
    // ? assert "x" <= "xyz";
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3 + R4: parse an 'a' or a 'b'. One guard line per way to fail (empty input),
  // one line per accepted character, Nothing last. The Nothing clause is the promise of R4 for
  // both characters, so leaving out an accepted character breaks it: on "b…" the parser would say
  // Nothing although the input starts with "b".
  function W1_AorB(s: string): Maybe<(char, string)>
    ensures W1_AorB(s).Just? ==> (W1_AorB(s).get.0 == 'a' || W1_AorB(s).get.0 == 'b') && s == [W1_AorB(s).get.0] + W1_AorB(s).get.1
    ensures W1_AorB(s).Nothing? ==> !("a" <= s) && !("b" <= s)
  {
    if |s| == 0 then Nothing else                       // ◀ W1
    if s[0] == 'a' then Just(('a', s[1..])) else
    if s[0] == 'b' then Just(('b', s[1..])) else        // ◀ W1
    Nothing
  }
}
