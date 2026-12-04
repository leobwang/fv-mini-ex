/* Guide for M088 (Quoted string literals).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/07_strings_parsing_encodings/M088_quoted_string_literal/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M088` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no quotes, no escapes).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, sequences, slices and
concatenation; a `string` is a `seq<char>`), and E097's prefix parsers (Maybe of a pair, the rest).
*/
module M088Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Maybe<T>: the guide's stand-in for the exercise's Option<T> (Nothing, or Just(v) with r.get == v).
  datatype Maybe<T> = Nothing | Just(get: T)

  // IsDigit(ch): ch is one of the characters '0' .. '9'.
  predicate IsDigit(ch: char) { '0' <= ch <= '9' }

  // Tally(n): the number n written in unary, n bars: Tally(3) == "|||". A printer.
  function Tally(n: nat): string
  {
    if n == 0 then "" else "|" + Tally(n - 1)
  }

  // ReadTally(t): the matching prefix parser. It reads bars up to and including a terminating '.',
  // and returns Just((the number of bars, the rest after the '.')), or Nothing. One character per
  // call: a bar is read by calling ReadTally on the input after it and adding 1 to the count it
  // returns. `case Just((k, r))` takes the pair apart (double parentheses, as in `Just((k, r))`).
  function ReadTally(t: string): Maybe<(nat, string)>
  {
    if |t| == 0 then Nothing
    else if t[0] == '.' then Just((0, t[1..]))
    else if t[0] != '|' then Nothing
    else match ReadTally(t[1..])
      case Nothing => Nothing
      case Just((k, r)) => Just((k + 1, r))
  }

  // ==== Part R ===============================================================================

  // R1 · a token of two characters changes the GOAL LIST: reading t[1] adds the goal 1 < |t|, and
  // a test on the first character (here IsDigit(t[0])) says nothing about the length. A parser
  // that has seen the first character of a two-character token needs its own bound test before
  // it reads the second; when the input ends there, the token is incomplete and the answer is
  // Nothing. R1_TwoDigits(t) reads exactly two digits.
  function R1_TwoDigits(t: string): Maybe<(string, string)>
  {
    if |t| == 0 || !IsDigit(t[0]) then Nothing
    else if |t| < 2 then Nothing           // ◀ R1
    else if !IsDigit(t[1]) then Nothing
    else Just((t[..2], t[2..]))
  }

  // R2 · a parser defined by `match` on its own recursive result changes the CONTEXT like any
  // recursive function body: on literal input it is evaluated, and on symbolic input it unfolds
  // one level, so a fact about ReadTally(t) follows from one about ReadTally(t[1..]). A fact about
  // printed input of every length (Tally(k) for an unknown k) needs an induction (R4).
  lemma R2_unfold(t: string, k: nat, r: string)
  {
    // ? assert ReadTally("||.x") == Just((2, "x"));
    // ? assert |t| > 0 && t[0] == '|' && ReadTally(t[1..]) == Just((k, r)) ==> ReadTally(t) == Just((k + 1, r));
    // ? assert ReadTally(Tally(k) + ".").Just?;
  }

  // R3 · `assert big == token + (smaller input);` changes the CONTEXT. The input here is built as
  // Tally(n) + "." + rest, which Dafny reads as (Tally(n) + ".") + rest. ReadTally looks at its
  // first character and calls itself on everything after it; neither is visible in that shape.
  // Writing the input as the first token, then the smaller input in parentheses, lets the
  // unfolding (R2) find the token and the smaller input, which is where the induction hypothesis
  // is about. The `requires` below plays the induction hypothesis, so this entry is the step alone.
  lemma R3_regroup(n: nat, rest: string)
    requires n > 0
    requires ReadTally(Tally(n - 1) + "." + rest) == Just((n - 1, rest))
    ensures ReadTally(Tally(n) + "." + rest) == Just((n, rest))
  {
    // ? assert ReadTally(Tally(n) + "." + rest) == Just((n, rest));
    assert Tally(n) + "." + rest == "|" + (Tally(n - 1) + "." + rest);   // ◀ R3
  }

  // R4 · `{:induction false}` and the call `L(n - 1, rest);` change the CONTEXT: the lemma's own
  // ensures at the smaller value, with the SAME rest, becomes known (the induction hypothesis).
  // The lemma is stated for every rest, not only for "": that is what makes it usable wherever the
  // printed value is followed by more input (W1). Without the attribute Dafny adds such calls by
  // itself; with it, the call below is required.
  lemma {:induction false} R4_complete(n: nat, rest: string)
    ensures ReadTally(Tally(n) + "." + rest) == Just((n, rest))
  {
    if n > 0 {
      R4_complete(n - 1, rest);   // ◀ R4
      R3_regroup(n, rest);
    }
  }

  // R5 · `assert [s[0]] + s[1..] == s;` changes the CONTEXT. Dafny proves an equation between
  // sequences element by element, but only when that equation is itself a goal or a fact. Inside
  // a constructor or a tuple (Just((…, r)) == Just((s, r))) the two sequences are compared as
  // opaque values, and the element-by-element proof is never tried. Asserting the bare equation
  // first makes it a known fact.
  lemma R5_cons(s: string, r: string)
    requires |s| > 0
    ensures Just(([s[0]] + s[1..], r)) == Just((s, r))
  {
    // ? assert ([s[0]] + s[1..], r) == (s, r);
    assert [s[0]] + s[1..] == s;   // ◀ R5
  }

  // R6 · soundness by induction on the INPUT changes the CONTEXT. "Whatever the parser accepts
  // was printed": the lemma follows the parser's own cases. Its requires (the parser said Just)
  // unfolds one level, so it rules out the Nothing cases by itself; the case that ends the input
  // needs nothing; the case that recursed on t[1..] needs the induction hypothesis there.
  lemma {:induction false} R6_sound(t: string)
    requires ReadTally(t).Just?
    ensures t == Tally(ReadTally(t).get.0) + "." + ReadTally(t).get.1
  {
    // ? assert t[0] == '.' || t[0] == '|';
    if t[0] == '|' {
      R6_sound(t[1..]);   // ◀ R6
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R4 with a rest that is itself printed: two tallies in a row. Reading the first
  // leaves the second as its rest. R4's lemma is stated for every rest, so it applies with
  // rest := Tally(b) + "." + rest; the input then has to be regrouped (R3) to show that rest.
  lemma W1_two(a: nat, b: nat, rest: string)
    ensures ReadTally(Tally(a) + "." + Tally(b) + "." + rest) == Just((a, Tally(b) + "." + rest))
  {
    R4_complete(a, Tally(b) + "." + rest);   // ◀ W1
    assert Tally(a) + "." + Tally(b) + "." + rest == Tally(a) + "." + (Tally(b) + "." + rest);   // ◀ W1
  }
}
