/* Guide for M182 (Oblivious table lookup).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/15_security_and_sandboxing/M182_oblivious_table_lookup/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M182` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a sensor bank, not a memory).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, sequences and
slices, ghost functions, classes with fields and `modifies`).
*/
module M182Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A Sensor is a bank of channels with fixed readings. Poll(c) returns channel c's reading and
  // records c in a ghost log of polled channels, the only way the log grows. Like the exercise's
  // memory, the readings are visible to specs through the ghost function Readings() and to code
  // only through Poll, and the log through the ghost function Polls(). Count() is compiled.
  class Sensor {
    const readings: seq<int>
    ghost var polls: seq<int>

    constructor (r: seq<int>)
      ensures Readings() == r && Polls() == []
    {
      readings := r;
      polls := [];
    }

    ghost function Readings(): seq<int> { readings }
    function Count(): nat { |readings| }
    ghost function Polls(): seq<int> reads this { polls }

    method Poll(c: nat) returns (r: int)
      requires c < Count()
      modifies this
      ensures r == Readings()[c]
      ensures Polls() == old(Polls()) + [c]
    {
      r := readings[c];
      polls := polls + [c];
    }
  }

  // From(m, n) = [m, m + 1, ..., m + n - 1], built by a sequence comprehension.
  ghost function From(m: nat, n: nat): seq<int>
  {
    seq(n, j requires 0 <= j < n => m + j)
  }

  // ==== Part R ===============================================================================

  // R1 · a call `a := s.Poll(c);` to a method with `modifies this` changes the CONTEXT: its
  // ensures become known, with `old` meaning just before the call, and every other fact about
  // s's mutable fields is forgotten. Readings() depends only on a `const` field, so what was known
  // about it before the call is still known after it. `old(e)` in the method itself means e at
  // the method's start, so the log can be described from there.
  method R1_poll(s: Sensor)
    requires s.Count() > 1
    modifies s
  {
    var a := s.Poll(0);
    // ? assert a == s.Readings()[0];
    var b := s.Poll(1);
    // ? assert s.Polls() == old(s.Polls()) + [0, 1];
    // ? assert a == s.Readings()[0] && b == s.Readings()[1];
    // ? assert s.Polls() == [0, 1];
  }

  // R2 · a log invariant `invariant s.Polls() == old(s.Polls()) + From(0, i)` changes the GOAL LIST.
  // A loop whose body calls a `modifies s` method forgets everything about s's ghost log at the
  // loop head, so the log needs its own invariant: "the log is what it was at the start, plus
  // the entries of the passes done so far". The `old(...)` matters: the log need not be empty
  // when the method starts. One pass appends one entry, and the verifier extends the
  // comprehension From(0, i) to From(0, i + 1) by itself.
  method R2_log(s: Sensor, n: nat)
    requires n <= s.Count()
    modifies s
    ensures s.Polls() == old(s.Polls()) + From(0, n)
  {
    for i := 0 to n
      invariant s.Polls() == old(s.Polls()) + From(0, i)   // ◀ R2
      // ? invariant s.Polls() == From(0, i)
    {
      var x := s.Poll(i);
    }
  }

  // R3 · a value-capture invariant `invariant i > k ==> r == s[k]` changes the GOAL LIST. The loop
  // visits every index and keeps the one at k. Before the pass at k, r is still the start value,
  // so "r == s[k]" alone is false on entry; the implication says it holds from the pass after k
  // on, and at i = |s| > k it is the postcondition.
  method R3_capture(s: seq<int>, k: nat) returns (r: int)
    requires k < |s|
    ensures r == s[k]
  {
    r := 0;
    for i := 0 to |s|
      invariant i > k ==> r == s[k]   // ◀ R3
      // ? invariant r == s[k]
    {
      if i == k { r := s[i]; }
    }
  }

  // R4 · an "iff" accumulator `invariant eq <==> forall j :: 0 <= j < i ==> s[j] == t[m + j]`
  // changes the GOAL LIST. A flag updated by `eq := eq && test;` on every pass is true exactly
  // when every test so far passed. Both directions are needed: the postcondition is an `<==>`,
  // and "eq ==> …" alone also allows a flag that is always false. State it pointwise, one
  // element pair per index: a postcondition that compares slices (s == t[m..m + |s|]) then
  // follows element by element with no step. Here nothing is logged, so leaving the loop at the
  // first mismatch (the probe) is still correct: the flag is already false.
  method R4_window(s: seq<int>, t: seq<int>, m: nat) returns (eq: bool)
    requires m + |s| <= |t|
    ensures eq <==> s == t[m..m + |s|]
  {
    eq := true;
    for i := 0 to |s|
      invariant eq <==> forall j :: 0 <= j < i ==> s[j] == t[m + j]   // ◀ R4
    {
      eq := eq && s[i] == t[m + i];
      // ? if !eq { break; }
    }
  }

  // Find(s, k, i): search s for k from index i on and stop at the first hit. It returns whether k
  // was found and the log of the indices looked at.
  ghost function Find(s: seq<int>, k: int, i: nat): (bool, seq<nat>)
    requires i <= |s|
    decreases |s| - i
  {
    if i == |s| then (false, [])
    else if s[i] == k then (true, [i])
    else var (found, log) := Find(s, k, i + 1); (found, [i] + log)
  }

  // R5 · witnesses `t := [0, 7];` in a lemma with `returns` change the GOAL. "There are inputs
  // with …" is a lemma that returns the inputs; its ensures say what they must satisfy. Once the
  // out-parameters are concrete sequences, the goals are about concrete values, and the verifier
  // evaluates the recursive function on them by itself. Without the step, s and t are equal, so
  // no log can differ. The last probe makes the answers differ instead.
  lemma R5_witnesses() returns (s: seq<int>, t: seq<int>)
    ensures |s| == |t|
    ensures Find(s, 7, 0).0 == Find(t, 7, 0).0
    ensures Find(s, 7, 0).1 != Find(t, 7, 0).1
  {
    s, t := [7, 0], [7, 0];
    t := [0, 7];   // ◀ R5
    // ? assert Find(s, 7, 0).1 == [0];
    // ? assert Find(t, 7, 0).1 == [0, 1];
    // ? t := [0, 0];
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: return the reading of channel k while polling channels 0 .. n - 1 in
  // order, so the log does not depend on k.
  //   invariant: the log is the start log plus the channels polled so far (R2);
  //   invariant: once the pass at k is done, r holds its reading (R3);
  //   in the body: poll channel i, keep the result when i == k (R1).
  method W1_read_channel(s: Sensor, k: nat, n: nat) returns (r: int)
    requires k < n <= s.Count()
    modifies s
    ensures r == s.Readings()[k]
    ensures s.Polls() == old(s.Polls()) + From(0, n)
  {
    r := 0;
    for i := 0 to n
      invariant s.Polls() == old(s.Polls()) + From(0, i)   // ◀ W1
      invariant i > k ==> r == s.Readings()[k]          // ◀ W1
    {
      var x := s.Poll(i);
      if i == k { r := x; }
    }
  }

  // W2 · R1 + R2 + R4: do the readings of channels m .. m + n - 1 equal the public pattern t?
  // Poll every one of those channels, mismatch or not, so the log depends on m and n only.
  //   invariant: the log is the start log plus the channels polled so far (R2);
  //   invariant: eq says whether every pair compared so far matched, pointwise (R4);
  //   in the body: poll channel m + i (R1), then fold the test into eq.
  method W2_matches(s: Sensor, t: seq<int>, m: nat, n: nat) returns (eq: bool)
    requires |t| == n && m + n <= s.Count()
    modifies s
    ensures eq <==> t == s.Readings()[m..m + n]
    ensures s.Polls() == old(s.Polls()) + From(m, n)
  {
    eq := true;
    for i := 0 to n
      invariant s.Polls() == old(s.Polls()) + From(m, i)   // ◀ W2
      invariant eq <==> forall j :: 0 <= j < i ==> t[j] == s.Readings()[m + j]   // ◀ W2
    {
      var x := s.Poll(m + i);
      eq := eq && x == t[i];
      // ? if !eq { return; }
    }
  }
}
