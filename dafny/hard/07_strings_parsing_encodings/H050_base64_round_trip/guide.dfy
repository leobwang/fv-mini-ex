/* Guide for H050 (Base64 with padding).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/07_strings_parsing_encodings/H050_base64_round_trip/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H050` runs every experiment and
    prints what it says. To try a SKELETON checkpoint, copy your problem.dfy (or solution.dfy), edit
    the copy and run `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no bytes, no symbols).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, sequences and slices; a `string`
is a `seq<char>`), `/` and `%` on int, and `{:induction false}` with a recursive call as the
induction hypothesis (M080, M085).
*/
module H050Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Maybe<T>: the guide's stand-in for the exercise's Option<T>. A value is Nothing or Just(v);
  // r.Just? says which, and r.get is v (allowed only where r.Just? is known).
  datatype Maybe<T> = Nothing | Just(get: T)

  // A clock time: Secs(h, m, s) is the number of seconds in h hours, m minutes and s seconds,
  // and Hms(t) splits a number of seconds back into [hours, minutes, seconds]: the digits of t
  // in the mixed base 3600 / 60 (as the exercise splits n into base-64 digits).
  function Secs(h: int, m: int, s: int): int { h * 3600 + m * 60 + s }

  function Hms(t: int): seq<int> { [t / 3600, t / 60 % 60, t % 60] }

  // Q60 and Q3600, quotient lemmas with a literal divisor, like the exercise's Q64 .. Q262144:
  // if n is q times 60 plus a remainder r below 60, then n / 60 == q and n % 60 == r. Dafny
  // proves them with an empty body.
  lemma Q60(n: int, q: int, r: int)
    requires n == q * 60 + r && 0 <= r < 60
    ensures n / 60 == q && n % 60 == r
  {
  }

  lemma Q3600(n: int, q: int, r: int)
    requires n == q * 3600 + r && 0 <= r < 3600
    ensures n / 3600 == q && n % 3600 == r
  {
  }

  // HmsDigits: the arithmetic of Hms(Secs(h, m, s)) on bare ints, one Q call per quotient.
  lemma HmsDigits(h: int, m: int, s: int)
    requires 0 <= m < 60 && 0 <= s < 60
    ensures Secs(h, m, s) / 3600 == h && Secs(h, m, s) / 60 % 60 == m && Secs(h, m, s) % 60 == s
  {
    Q3600(Secs(h, m, s), h, m * 60 + s);
    Q60(Secs(h, m, s), h * 60 + m, s);
    Q60(h * 60 + m, h, m);
  }

  // Two(v): the two decimal digits of v < 60 as characters (7 gives "07"). Show(t): the time t
  // (less than a day) as "hh:mm:ss".
  function Two(v: int): string
    requires 0 <= v < 60
  {
    [('0' as int + v / 10) as char, ('0' as int + v % 10) as char]
  }

  function Show(t: int): string
    requires 0 <= t < 86400
  {
    Two(t / 3600) + ":" + Two(t / 60 % 60) + ":" + Two(t % 60)
  }

  // Dup(s): every element of s twice ([1, 2] gives [1, 1, 2, 2]). Undup(t) reads t two
  // elements at a time: Just(s) when t is Dup(s), Nothing when t has an odd length or a pair of
  // two different elements.
  function Dup(s: seq<int>): seq<int>
  {
    if |s| == 0 then [] else [s[0], s[0]] + Dup(s[1..])
  }

  function Undup(t: seq<int>): Maybe<seq<int>>
  {
    if |t| == 0 then Just([])
    else if |t| < 2 || t[0] != t[1] then Nothing
    else match Undup(t[2..])
      case Nothing => Nothing
      case Just(r) => Just([t[0]] + r)
  }

  // ==== Part R ===============================================================================

  // R1 · a quotient lemma call `Q3600(n, q, r);` changes the CONTEXT: n / 3600 == q and
  // n % 3600 == r become known. Its requires is the goal n == q * 3600 + r && 0 <= r < 3600,
  // linear arithmetic the verifier checks by itself. The verifier never picks q for a quotient
  // buried in a bigger goal: here Hms unfolds to three quotients of one sum, and without the
  // call it runs out of resource. Write q and r from the parts of n (h, and m * 60 + s), not as
  // n / 3600.
  lemma R1_quotient(h: int, m: int, s: int)
    requires 0 <= m < 60 && 0 <= s < 60
    ensures Hms(Secs(h, m, s)) == [h, m, s]
  {
    // ? Q3600(Secs(h, m, s), h + 1, m * 60 + s);
    // ? assert Secs(h, m, s) / 3600 == h;
    Q3600(Secs(h, m, s), h, m * 60 + s);   // ◀ R1
  }

  // R2 · a lemma on bare ints, called at the terms, changes the CONTEXT: only its ensures
  // arrive, and the arithmetic inside it was proved once, away from any function. Show unfolds
  // into six character conversions around the quotients, and R1's single call is no longer
  // enough (it is still here): the verifier runs out of resource. One call to the bare-int
  // lemma HmsDigits supplies every quotient at once.
  lemma R2_bare(h: int, m: int, s: int)
    requires 0 <= h < 24 && 0 <= m < 60 && 0 <= s < 60
    ensures Show(Secs(h, m, s)) == Two(h) + ":" + Two(m) + ":" + Two(s)
  {
    Q3600(Secs(h, m, s), h, m * 60 + s);
    HmsDigits(h, m, s);                    // ◀ R2
  }

  // R3 · `assert u == v;` on two sequences changes the CONTEXT: the verifier compares them element
  // by element (extensionality), and afterwards u == v is known. It does that by itself only when
  // the sequence equation is the goal. Inside a constructor, Just(u) == Just(v), it does not:
  // that needs the assert on u and v first.
  lemma R3_wrap(s: seq<int>)
    requires |s| >= 3
    ensures Just([s[0], s[1], s[2]] + s[3..]) == Just(s)
  {
    // ? assert ([s[0], s[1], s[2]] + s[3..])[3..] == s[3..];
    assert [s[0], s[1], s[2]] + s[3..] == s;   // ◀ R3
  }

  // R4 · in a lemma with {:induction false}, the call L(s[1..]); under `if |s| > 0` changes the
  // CONTEXT: L's ensures at s[1..] becomes known, the induction hypothesis. Dup(s) unfolds one
  // step by itself, so the hypothesis is the only thing missing.
  lemma {:induction false} R4_len(s: seq<int>)
    ensures |Dup(s)| == 2 * |s|
  {
    if |s| > 0 {
      // ? assert |Dup(s[1..])| == 2 * |s[1..]|;
      R4_len(s[1..]);                      // ◀ R4
    }
  }

  // R5 · the induction hypothesis of a "decoded, so it re-encodes" lemma changes the CONTEXT,
  // as R4, but its second argument must be named: the elements the rest decodes to. The
  // requires Undup(t) == Just(s) unfolds by itself, so Undup(t[2..]) is known to be a Just, and
  // Undup(t[2..]).get is allowed and names them. (s[1..] names the same list.) Reading .get
  // where Just? is not known is an error.
  lemma {:induction false} R5_sound(t: seq<int>, s: seq<int>)
    requires Undup(t) == Just(s)
    ensures Dup(s) == t
  {
    if |t| > 0 {
      // ? assert Undup(t[2..]).Just?;
      // ? R5_sound(t[2..], s[1..]);
      // ? var r := Undup(t[1..]).get;
      R5_sound(t[2..], Undup(t[2..]).get);   // ◀ R5
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R4 + R3: "encode, then decode, gives Just of the input". The induction hypothesis on
  // s[1..] (R4) gives Undup(Dup(s[1..])) == Just(s[1..]); Undup's unfolding then builds
  // Just([s[0]] + s[1..]), and R3's step turns that into Just(s).
  lemma {:induction false} W1_complete(s: seq<int>)
    ensures Undup(Dup(s)) == Just(s)
  {
    if |s| > 0 {
      W1_complete(s[1..]);                 // ◀ W1
      assert [s[0]] + s[1..] == s;         // ◀ W1
    }
  }
}
