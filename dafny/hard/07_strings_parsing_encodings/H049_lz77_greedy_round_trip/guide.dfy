/* Guide for H049 (LZ77: decompress inverts compress).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/07_strings_parsing_encodings/H049_lz77_greedy_round_trip/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H049` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (no tokens, no
copies, no compressor). There is no Part W: R3 already combines R2's induction with the slice
steps, R4 feeds a lemma into a quantifier, and putting R1–R4 together is the exercise.
Assumed: Dafny basics (lemmas, `requires`/`ensures`, sequences, slices and concatenation; a
`string` is a `seq<char>`), induction with `{:induction false}` (M080, M087), E098's Cancel step.
*/
module H049Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // AllSame(s, c) (E096's placeholder): every character of s is c, tested from the front.
  ghost predicate AllSame(s: string, c: char) {
    |s| == 0 || (s[0] == c && AllSame(s[1..], c))
  }
  // SameAt: AllSame, read at one position k. It is proved by induction on k (the call on the
  // tail s[1..] at k - 1); R4 uses it.
  lemma {:induction false} SameAt(s: string, c: char, k: nat)
    requires AllSame(s, c) && k < |s|
    ensures s[k] == c
  {
    if k > 0 {
      SameAt(s[1..], c, k - 1);
    }
  }
  // Tally(s, d): a PAIR, (how many of the first d characters are 'a', how many are not), built by
  // recursion on the count d: Tally(s, d) is computed from Tally(s, d - 1) and the character
  // s[d - 1].
  function Tally(s: string, d: nat): (nat, nat)
    requires d <= |s|
  {
    if d == 0 then (0, 0)
    else
      var (a, b) := Tally(s, d - 1);
      if s[d - 1] == 'a' then (a + 1, b) else (a, b + 1)
  }
  // Maybe (E097's placeholder for an Option type): Nothing, or Just a value.
  datatype Maybe<T> = Nothing | Just(get: T)
  // Acc(s, i, out): an accumulator. It walks UP from position i to |s| and appends s[i], s[i + 1],
  // … to the end of out, one character per step, so out grows while i grows. At the end it
  // returns Just(out).
  function Acc(s: string, i: nat, out: string): Maybe<string>
    requires i <= |s|
    decreases |s| - i
  {
    if i == |s| then Just(out) else Acc(s, i + 1, out + [s[i]])
  }

  // ==== Part R ===============================================================================

  // R1 · a let-pattern in an ensures, `ensures var (a, b) := F(x); P(a, b)`, and the recursive
  // call on the count, `L(s, d - 1);`, change the CONTEXT. The pattern names the two parts of
  // the pair; it means P(F(x).0, F(x).1). Under {:induction false} the call adds the ensures at
  // d - 1 (the induction hypothesis), and Tally(s, d) unfolds one level by itself to the pair
  // built from Tally(s, d - 1). The same pattern works as a statement in a lemma body (second
  // probe): `var (a, b) := Tally(s, d - 1);` names the parts for the lines after it.
  lemma {:induction false} R1_tally(s: string, d: nat)
    requires d <= |s|
    ensures var (a, b) := Tally(s, d); a + b == d
  {
    // ? assert Tally(s, d).0 + Tally(s, d).1 == d;
    if d > 0 {
      R1_tally(s, d - 1);         // ◀ R1
      // ? var (a, b) := Tally(s, d - 1); assert a + b == d - 1;
    }
  }

  // R2 · induction UPWARD on a position: `decreases |s| - i` and the call `L(s, i + 1, …);`
  // change the GOAL LIST and the CONTEXT. Dafny's default measure is the parameters in order,
  // and i goes up, so it rejects the call (termination). `decreases |s| - i` says what goes
  // down: the distance to the end. The call then adds the ensures at i + 1, with whatever
  // arguments the function itself passes there (here out + [s[i]]). A call at i itself does
  // not go down, even with the clause (probe).
  lemma {:induction false} R2_up(s: string, i: nat, out: string)
    requires i <= |s|
    ensures Acc(s, i, out).Just? && |Acc(s, i, out).get| == |out| + |s| - i
    decreases |s| - i             // ◀ R2
  {
    // ? R2_up(s, i, out);
    if i < |s| {
      R2_up(s, i + 1, out + [s[i]]);   // ◀ R2
    }
  }

  // R3 · `assert s[..i] + [s[i]] == s[..i + 1];` and `assert s[..i] == s;` change the CONTEXT.
  // When the accumulator starts as the prefix already read, s[..i], one step appends s[i]. The
  // induction hypothesis is about s[..i + 1], a different term: the first assert compares the
  // two sequences element by element (extensionality), so the call's ensures applies. At the
  // end (i == |s|) the result is s[..i], and the goal is about s: the second assert. Without
  // it the verifier knows Acc(s, i, s[..i]) == s[..i] (probe) but does not connect it to s.
  lemma {:induction false} R3_prefix(s: string, i: nat)
    requires i <= |s|
    ensures Acc(s, i, s[..i]) == Just(s)
    decreases |s| - i
  {
    if i < |s| {
      assert s[..i] + [s[i]] == s[..i + 1];   // ◀ R3
      R3_prefix(s, i + 1);
    } else {
      // ? assert Acc(s, i, s[..i]) == Just(s[..i]);
      assert s[..i] == s;                     // ◀ R3
    }
  }

  // R4 · a forall statement, `forall p | R(p) ensures Q(p) { L(…p…); }`, changes the CONTEXT:
  // it proves Q(p) for an arbitrary p in range, here by one lemma call whose arguments are
  // computed from p (an offset p - lo into the slice s[lo..]), and then
  // `forall p :: R(p) ==> Q(p)` is known. That is how a quantified requires of the next call is
  // established, or a quantified ensures as here. No lemma call in the body (second probe): the
  // statement's own ensures fails.
  lemma {:induction false} R4_forall(s: string, lo: nat, c: char)
    requires lo <= |s| && AllSame(s[lo..], c)
    ensures forall p :: lo <= p < |s| ==> s[p] == c
  {
    // ? assert forall p :: lo <= p < |s| ==> s[p] == c;
    // ? forall p | lo <= p < |s| ensures s[p] == c { }
    forall p | lo <= p < |s| ensures s[p] == c { SameAt(s[lo..], c, p - lo); }   // ◀ R4
  }
}
