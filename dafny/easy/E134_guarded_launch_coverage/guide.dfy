/* Guide for E134 (A guarded launch covers exactly 0..N).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E134_guarded_launch_coverage/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E134` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (even numbers, not threads).
Assumed: E016 (asserting a witness), E024 (forall statements), E058 (set comprehensions with two
bound variables) and Dafny basics (lemmas, `requires`/`ensures`, `/` and `%`).
*/
module E134Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A clock. HOUR = 60 minutes per hour. Mins(h, m) is the minute of the day at h:m, counted from
  // midnight (2:05 is minute 125). Day() is the set of every minute of a day, built from the pairs
  // (h, m) with 0 <= h < 24 and 0 <= m < HOUR. Twice(j) = 2 * j, and Evens(n) is the set of the
  // first n even numbers 0, 2, ..., 2n - 2 (used in W1). The terms of the comprehensions are named
  // functions, not inline arithmetic: `set h, m | … :: h * HOUR + m` gives "Could not find a
  // trigger", which the checker counts as an error.
  const HOUR: int := 60

  function Mins(h: int, m: int): int { h * HOUR + m }

  function Day(): set<int> {
    set h, m | 0 <= h < 24 && 0 <= m < HOUR :: Mins(h, m)
  }

  function Twice(j: int): int { 2 * j }

  function Evens(n: int): set<int> {
    set j | 0 <= j < n :: Twice(j)
  }

  // ==== Part R ===============================================================================

  // R1 · `assert Mins(2, 5) == 125;` (naming a witness pair) changes the CONTEXT. A value v is in
  // `set h, m | R(h, m) :: Mins(h, m)` exactly when v == Mins(h, m) for some pair (h, m) with
  // R(h, m). The verifier never searches for that pair, not even for numbers: it tries only terms
  // Mins(a, b) already in the proof. The assert puts the term in, and membership follows. It
  // helps for that one value only: the probe asks about 126, whose pair (2, 6) is never named.
  lemma R1_member()
    ensures 125 in Day()
  {
    // ? assert 126 in Day();
    assert Mins(2, 5) == 125;   // ◀ R1
  }

  // R2 · `/` and `%` by a constant give the witness for a symbolic k, and change the CONTEXT with no
  // step: for 0 <= k, the verifier knows 0 <= k % HOUR < HOUR, k == k / HOUR * HOUR + k % HOUR, and
  // a bound on k / HOUR from a bound on k. What it still lacks is the term: the pair
  // (k / HOUR, k % HOUR) is the witness only once Mins of it is mentioned.
  lemma R2_split(k: int)
    requires 0 <= k < 24 * HOUR
    ensures k in Day()
  {
    // ? assert k in Day();
    // ? assert 0 <= k % HOUR < HOUR && 0 <= k / HOUR < 24;
    // ? assert k == k / HOUR * HOUR + k % HOUR;
    assert Mins(k / HOUR, k % HOUR) == k;   // ◀ R2
  }

  // R3 · `forall k | R(k) ensures k in S { … }` (a forall statement around the R2 step) changes the
  // CONTEXT: it proves `k in S` for an arbitrary k in the range, and afterwards
  // `forall k :: R(k) ==> k in S` is known. Of a `<==>` about membership, this is the direction that
  // needs a witness. The other direction, `v in S ==> …`, needs no step: membership HANDS the
  // verifier a pair (h, m) with v == Mins(h, m), and the bounds on v follow from the bounds on h, m.
  lemma R3_whole_day()
    ensures forall v :: v in Day() <==> 0 <= v < 24 * HOUR
  {
    // ? assert forall v :: v in Day() ==> 0 <= v < 24 * HOUR;
    forall k | 0 <= k < 24 * HOUR ensures k in Day() { assert Mins(k / HOUR, k % HOUR) == k; }   // ◀ R3
  }

  // R4 · ceiling division `(n + HOUR - 1) / HOUR` changes nothing you must prove: it is the number of
  // hours that n minutes start, a partial last hour included, and the verifier knows by itself that
  // every minute k < n lies in one of them (k / HOUR is below it). Floor division n / HOUR drops the
  // partial last hour, and then that bound is false (k = 60, n = 61). No step: probes only.
  lemma R4_ceil(k: int, n: int)
    requires 0 <= k < n
    ensures k / HOUR < (n + HOUR - 1) / HOUR
  {
    // ? assert k / HOUR < n / HOUR;
    // ? assert n <= (n + HOUR - 1) / HOUR * HOUR;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3 on Evens(n): the even numbers below 2n are exactly the members.
  //   the `<==` direction: a forall statement over the even v below 2n (R3);
  //   its body: the witness j = v / 2, named through the term Twice(v / 2) (R1, R2);
  //   the `==>` direction: no step, membership supplies j.
  lemma W1_evens(n: int)
    requires n >= 0
    ensures forall v :: v in Evens(n) <==> 0 <= v < 2 * n && v % 2 == 0
  {
    forall v | 0 <= v < 2 * n && v % 2 == 0
      ensures v in Evens(n)
    {
      // ? assert v / 2 < n;
      assert Twice(v / 2) == v;   // ◀ W1
    }
  }
}
