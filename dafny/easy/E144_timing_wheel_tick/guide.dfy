/* Guide for E144 (A hashed timing wheel fires exactly the due timers and loses none).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E144_timing_wheel_tick/guide.dfy` verifies the
    file as it stands; `tools/guide_sync.py -v dafny E144` runs every experiment and prints what it
    says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (rubbish bins, no timers).
Assumed: Dafny basics (functions and methods with `requires`/`ensures`, datatypes, sequences, sets).
An update that lists several fields puts the comma FIRST on its last line here, only so that the
line can be commented out; in your own code write it at the end of the line, as usual.
*/
module E144Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A game: points scored, the level reached, lives left.
  datatype Game = Game(points: int, level: int, lives: int)

  // A street with D = 3 rubbish bins, one per collection day in turn: on day d the truck empties
  // bin d % D. bins[k] is the number of bags in bin k, and load is what the truck took last.
  const D: int := 3
  datatype Street = Street(day: int, bins: seq<nat>, load: nat)

  // ==== Part R ===============================================================================

  // R1 · a datatype update `g.(f := e1, h := e2)` changes the CONTEXT: the result has the listed
  // fields set, and every field not listed is known to equal g's. A datatype value never
  // changes: the update is a new value, and `g` inside e1, e2 is still the old one.
  function R1_LevelUp(g: Game): Game
    ensures R1_LevelUp(g).points == g.points + 100
    ensures R1_LevelUp(g).level == g.level + 1
    ensures R1_LevelUp(g).lives == g.lives
  {
    g.(points := g.points + 100
      , level := g.level + 1          // ◀ R1
    )
  }

  // R2 · a sequence update `s[k := v]` changes the CONTEXT: the result has the same length, v at
  // k, and every other element equal to s's. It adds the goal that k is an index of s. As in R1, it
  // is a new sequence: s keeps its value.
  method R2_empty(s: seq<nat>, k: nat) returns (r: seq<nat>)
    requires k < |s|
    ensures |r| == |s| && r[k] == 0
    ensures forall j: nat :: j < |s| && j != k ==> r[j] == s[j]
  {
    r := s;
    r := s[k := 0];                   // ◀ R2
    // ? assert r[k] == s[k];
    // ? r := s[|s| := 0];
  }

  // R3 · `x % 7` with a constant modulus changes the CONTEXT: it is known to lie in 0 .. 6, also
  // for a negative x. Different x can share a remainder (1 and 8), but not when both lie in one
  // window of 7 consecutive integers. So inside the window n + 1 .. n + 7, the remainder of
  // n + 1 belongs to n + 1 alone. Think of days of the week: within the next seven days,
  // "a Tuesday" is one day.
  lemma R3_window(n: int, x: int)
    requires x % 7 == (n + 1) % 7
    requires n < x <= n + 7           // ◀ R3
    ensures x == n + 1
  {
    // ? assert 0 <= x % 7 < 7;
    // ? assert n % 7 != (n + 1) % 7;
    // ? assert (n + 1) % 7 == n % 7 + 1;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: one day on the street. Name the bin of today, day % D (R3: it is an index of
  // bins, because |bins| == D). Then one update sets all three fields (R1): the next day, the load
  // read from the old bins, and the bins with that one emptied (R2).
  function W1_Collect(r: Street): Street
    requires |r.bins| == D
    ensures W1_Collect(r).day == r.day + 1
    ensures W1_Collect(r).load == r.bins[r.day % D]
    ensures |W1_Collect(r).bins| == D
    ensures forall j :: 0 <= j < D ==>
      W1_Collect(r).bins[j] == if j == r.day % D then 0 else r.bins[j]
  {
    var k := r.day % D;
    // ? assert 0 <= k < |r.bins|;
    // ? assert r.day < |r.bins|;
    r.(day := r.day + 1, load := r.bins[k]
      , bins := r.bins[k := 0]        // ◀ W1
    )
  }
}
