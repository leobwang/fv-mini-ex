/* Guide for M085 (Hex encoding round trip).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/07_strings_parsing_encodings/M085_hex_round_trip/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M085` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no hex, no bytes).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, sequences and slices; a `string`
is a `seq<char>`), and `{:induction false}` with a recursive call as the induction hypothesis (M080).
*/
module M085Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Maybe<T>: the guide's stand-in for the exercise's Option<T>. A value is Nothing or Just(v);
  // r.Just? says which, and r.get is v (allowed only where r.Just? is known).
  datatype Maybe<T> = Nothing | Just(get: T)

  // Up(c): the upper-case letter of a lower-case letter c. The codes of 'a' .. 'z' are 97 .. 122,
  // those of 'A' .. 'Z' are 65 .. 90, so Up subtracts 32 from the code.
  function Up(c: char): char
    requires 'a' <= c <= 'z'
  {
    (c as int - 32) as char
  }

  // hour: a newtype, the ints 0 .. 23 (as the exercise's byte is the ints 0 .. 255).
  newtype hour = x: int | 0 <= x < 24

  // Pairs(s): s read two characters at a time, each pair two equal characters ("aabb" is two
  // pairs). Just(the number of pairs), or Nothing when s has an odd length or a pair of two
  // different characters.
  function Pairs(s: string): Maybe<nat>
  {
    if |s| == 0 then Just(0) else
    if |s| < 2 then Nothing else          // ◀ R3
    if s[0] != s[1] then Nothing else
    match Pairs(s[2..])
      case Nothing => Nothing
      case Just(n) => Just(n + 1)
  }

  // Swap2(s): swap the characters of each pair ("abcde" becomes "badce"; a last odd character
  // stays).
  function Swap2(s: string): string
  {
    if |s| < 2 then s else [s[1], s[0]] + Swap2(s[2..])
  }

  // ==== Part R ===============================================================================

  // R1 · `c as int` and `n as char` change the GOAL. `c as int` is the character's code and adds
  // no goal; `n as char` adds the goal that n is a valid character code. The verifier knows the
  // codes of literals ('a' as int == 97) and that the two conversions undo each other, so a
  // function that inverts another by code arithmetic proves "inverse" with no step.
  // R1_Low(c) = the lower-case letter of an upper-case letter c, the inverse of Up.
  function R1_Low(c: char): char
    requires 'A' <= c <= 'Z'
    ensures 'a' <= R1_Low(c) <= 'z' && Up(R1_Low(c)) == c
  {
    // ? assert 'a' as int - 'A' as int == 32;
    // ? assert (c as int) as char == c;
    // ? var bad := (c as int - 100) as char;
    (c as int
      + ('a' as int - 'A' as int)     // ◀ R1
    ) as char
  }

  // R2 · `e as T` into a newtype changes the GOAL: e must satisfy T's constraint, here
  // 0 <= e < 24. There is no wrap-around. The fact comes from what is known at that point: a
  // `requires`, the test of an enclosing `if`, or the `ensures` of a function called inside e.
  // Compute in int, and convert once, at the end.
  function R2_Clock(h: int, pm: bool): hour
    requires 0 <= h < 12
  {
    // ? var bad := (h + 13) as hour;
    // ? assert h + 12 < 24;
    (if pm then h + 12 else h) as hour
  }

  // R3 · a function that reads two characters per step changes the GOAL LIST: s[1] and s[2..]
  // add the goal |s| >= 2, so a test that fails first on a shorter string must come before
  // them (Pairs' second line). The recursive call is on s[2..], a slice of s, so Dafny accepts
  // its termination by itself. `match F(s[2..]) { case Nothing => … case Just(n) => … }` names
  // the value inside the Just; reading `.get` without a test is an error. Where the tests are
  // known, the verifier unfolds the function, match included, by itself.
  lemma R3_unfold(s: string)
    requires |s| >= 2 && s[0] == s[1] && Pairs(s[2..]) == Just(4)
  {
    // ? assert Pairs(s) == Just(5);
    // ? assert |s[2..]| < |s|;
    // ? var n := Pairs(s[1..]).get;
  }

  // R4 · `assert u == v;` on two sequences changes the CONTEXT: the verifier compares them element
  // by element (extensionality), and afterwards u == v is known. It does that by itself only when
  // the sequence equation is the goal. Inside a constructor, Just(u) == Just(v), it does not:
  // that needs the assert on u and v first.
  lemma R4_wrap(s: seq<int>)
    requires |s| > 0
    ensures Just([s[0]] + s[1..]) == Just(s)
  {
    // ? assert Just([s[0]] + s[1..]).get == s;
    assert [s[0]] + s[1..] == s;      // ◀ R4
  }

  // R5 · an induction two characters per step changes the CONTEXT: the call L(s[2..]); under
  // `if |s| >= 2` adds the lemma's ensures at s[2..]. The function's unfolding writes the slice
  // of the concatenation itself, so no cancel step (E098) is needed to see that Swap2(s) minus
  // its first two characters is Swap2(s[2..]).
  lemma {:induction false} R5_swap(s: string)
    ensures Swap2(Swap2(s)) == s
  {
    if |s| >= 2 {
      // ? assert Swap2(s)[2..] == Swap2(s[2..]);
      // ? assert Swap2(Swap2(s[2..])) == s[2..];
      R5_swap(s[2..]);                // ◀ R5
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R5: an induction that follows the function it is about. Pairs(s) == Just(n)
  // unfolds to: s has two equal characters in front, and Pairs(s[2..]) == Just(n - 1). So the
  // induction steps s by two characters and n by one, at the same time: both arguments shrink,
  // at different rates. The call's requires then holds by unfolding (the probe).
  lemma {:induction false} W1_len(s: string, n: nat)
    requires Pairs(s) == Just(n)
    ensures |s| == 2 * n
  {
    if |s| >= 2 {
      // ? assert n >= 1 && Pairs(s[2..]) == Just(n - 1);
      // ? W1_len(s[1..], n - 1);
      W1_len(s[2..], n - 1);          // ◀ W1
    }
  }
}
