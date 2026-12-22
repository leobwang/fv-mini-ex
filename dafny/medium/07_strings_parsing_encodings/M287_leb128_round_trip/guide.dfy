/* Guide for M287 (LEB128 varint round trip).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/07_strings_parsing_encodings/M287_leb128_round_trip/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M287` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no bytes, no encoder).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, sequences and slices), and
`{:induction false}` with a recursive call as the induction hypothesis (M080).
*/
module M287Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Maybe<T>: the guide's stand-in for the exercise's Option<T>. A value is Nothing or Just(v);
  // r.Just? says which, and r.get is v (allowed only where r.Just? is known).
  datatype Maybe<T> = Nothing | Just(get: T)

  // score: a newtype, the ints 0 .. 1000000 (as the exercise's u64 is the ints 0 .. 2^64 - 1).
  newtype score = x: int | 0 <= x <= 1_000_000

  // Bill(s): s is a list of prices closed by a 0; whatever follows the first 0 is not read.
  // Just((t, k)): t is the sum of the prices, k the number of entries read, the 0 included.
  // Nothing: there is no 0. So Bill([5, 7, 0, 9]) == Just((12, 3)).
  function Bill(s: seq<int>): Maybe<(int, nat)>
  {
    if |s| == 0 then Nothing else           // ◀ R1
    if s[0] == 0 then Just((0, 1)) else
    match Bill(s[1..])
      case Nothing => Nothing
      case Just((t, k)) => Just((t + s[0], k + 1))
  }

  // DigitSum(x): the sum of the decimal digits of x.
  function DigitSum(x: nat): nat
  {
    if x < 10 then x else x % 10 + DigitSum(x / 10)
  }

  // ==== Part R ===============================================================================

  // R1 · `match F(s[1..]) { case Nothing => … case Just((t, k)) => … }` changes the CONTEXT: in
  // the second case the recursive answer is Just((t, k)), with both parts of the pair named. A
  // pair inside a constructor has its own parentheses, Just((t, k)). Bill's first line is the test
  // that must come before s[0]. Where the tests are known, Bill unfolds by itself, match included.
  // Reading `.get` with no test is an error (the last probe).
  lemma R1_unfold(s: seq<int>, u: seq<int>)
    requires |s| > 0 && s[0] == 5 && Bill(s[1..]) == Just((7, 2))
  {
    // ? assert Bill(s) == Just((12, 3));
    // ? var p := Bill(u).get;
  }

  // R2 · `e as T` into a newtype changes the GOAL: e must satisfy T's constraint, here
  // 0 <= e <= 1000000. There is no wrap-around, and arithmetic on two scores has the same goal, so
  // a sum that may be too big is computed in int, tested, and only then converted.
  function R2_Add(a: score, b: score): Maybe<score>
  {
    // ? var bad := a + b;
    var t := a as int + b as int;
    // ? assert t >= 0;
    if t > 1_000_000 then Nothing else      // ◀ R2
    assert t <= 1_000_000;                  // the goal of `t as score`, written out
    Just(t as score)
  }

  // R3 · `/` and `%` by a literal change the CONTEXT: x == 10 * y + d with 0 <= d < 10 (a number
  // with its last digit d split off) gives x / 10 == y and x % 10 == d with no step. The bound on
  // d matters. And x has a second digit (x >= 10) only if y is not 0.
  lemma R3_split(y: nat, d: nat, e: nat)
    requires d < 10 && e <= 10
  {
    // ? assert (y * 10 + d) / 10 == y;
    // ? assert (y * 10 + d) % 10 == d;
    // ? assert (y * 10 + e) / 10 == y;
    // ? assert y > 0 ==> y * 10 + d >= 10;
    // ? assert y * 10 + d >= 10;
  }

  // R4 · `assert (s + t)[1..] == s[1..] + t;` changes the CONTEXT: the verifier compares the two
  // sequences element by element (extensionality), and afterwards a function of one is the same
  // function of the other. Bill(s + t) recurses on (s + t)[1..]; what is known is about
  // s[1..] + t. Without the assert the verifier does not see that they are equal.
  lemma R4_append(s: seq<int>, t: seq<int>)
    requires |s| > 0 && s[0] == 5
    requires Bill(s[1..] + t) == Just((7, 2))
    ensures Bill(s + t) == Just((12, 3))
  {
    // ? assert (s + t)[0] == 5;
    assert (s + t)[1..] == s[1..] + t;      // ◀ R4
  }

  // R5 · a recursive lemma call at `x / 10` changes the CONTEXT: the lemma's ensures is known at
  // x / 10. It also adds a termination goal, x / 10 smaller than x, which holds under x >= 10. For
  // x of a newtype, x / 10 is again a score, and (x / 10) as nat is known to be x as nat / 10.
  lemma {:induction false} R5_digits(x: score)
    ensures DigitSum(x as nat) <= x as nat
  {
    if x >= 10 {
      // ? assert (x / 10) as nat == x as nat / 10;
      // ? assert DigitSum(x as nat / 10) <= x as nat / 10;
      R5_digits(x / 10);                    // ◀ R5
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R4 + R5: what follows the closing 0 does not matter. Induction on s with t unchanged: the
  // call gives the fact about s[1..] + t, the assert carries it over to (s + t)[1..].
  lemma {:induction false} W1_ignore(s: seq<int>, t: seq<int>)
    requires Bill(s).Just?
    ensures Bill(s + t) == Bill(s)
  {
    if s[0] != 0 {
      W1_ignore(s[1..], t);                 // ◀ W1
      assert (s + t)[1..] == s[1..] + t;    // ◀ W1
    }
  }

  // W2 · R1 + R5: an induction that follows the function it is about. Bill(s) == Just((t, n))
  // with s[0] != 0 unfolds to: Bill(s[1..]) is Just of the same pair without the first price. The
  // call must be made at exactly that pair, computed back from t and n.
  lemma {:induction false} W2_closed(s: seq<int>, t: int, n: nat)
    requires Bill(s) == Just((t, n))
    ensures 1 <= n <= |s| && s[n - 1] == 0
  {
    if s[0] != 0 {
      // ? assert Bill(s[1..]) == Just((t - s[0], n - 1));
      // ? W2_closed(s[1..], t, n - 1);
      W2_closed(s[1..], t - s[0], n - 1);   // ◀ W2
    }
  }
}
