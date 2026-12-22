/* Guide for M203 (Consistent hashing: a join moves only the new arc).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see. A step can be a `requires` line: commenting it out removes
    that assumption.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/17_memory_hierarchy/M203_consistent_hash_join_arc/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M203` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a daily timetable).
Assumed: Dafny basics (methods, functions, `requires`/`ensures`, `while` loops with invariants,
sequences and slices, sets).
*/
module M203Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A daily timetable: departures at whole hours of a 24-hour day, which wraps from 23 back to 0.
  // Hour is a subset type: an int in 0..23. Wait(t, d) is how many hours someone who arrives at
  // hour t waits for a departure at hour d, today or, if d has already gone, tomorrow: a clockwise
  // distance on a 24-hour clock, written as a case split (no %). Ascending(s) says the departures
  // in s are strictly increasing.
  const DAY: int := 24
  type Hour = t: int | 0 <= t < DAY

  function Wait(t: Hour, d: Hour): int
  {
    if d >= t then d - t else d - t + DAY
  }

  ghost predicate Ascending(s: seq<Hour>)
  {
    forall p, q :: 0 <= p < q < |s| ==> s[p] < s[q]
  }

  // ==== Part R ===============================================================================

  // R1 · `while i < |s| && s[i] < x` with `invariant 0 <= i <= |s|` changes the GOAL LIST. The
  // guard's left operand makes s[i] safe in the right one (&& reads left to right), and inside the
  // body the whole guard is known. The invariant is three goals: true at the start, kept by one
  // pass, and known after the loop, together with the negated guard: i == |s| || s[i] >= x. The
  // verifier works out i >= 0 for a counter that only grows, but never i <= |s|.
  method R1_scan(s: seq<Hour>, x: Hour) returns (i: int)
    ensures 0 <= i <= |s|
  {
    i := 0;
    while i < |s| && s[i] < x
      invariant 0 <= i <= |s|                     // ◀ R1
    {
      // ? assert s[i] < x;
      i := i + 1;
    }
    // ? assert i == |s| || s[i] >= x;
  }

  // R2 · `invariant forall j :: 0 <= j < i ==> s[j] < x` changes the GOAL LIST: "every element
  // already passed is below x". The guard holds in the body, so one pass keeps it; after the loop
  // it is all the verifier knows about the elements it passed. Its index s[j] is safe only with
  // R1's bound above it (invariants are checked in order, each assuming the ones above it).
  method R2_prefix(s: seq<Hour>, x: Hour) returns (i: int)
    ensures 0 <= i <= |s|
    ensures forall j :: 0 <= j < i ==> s[j] < x
    ensures i < |s| ==> s[i] >= x
  {
    i := 0;
    while i < |s| && s[i] < x
      invariant 0 <= i <= |s|
      invariant forall j :: 0 <= j < i ==> s[j] < x     // ◀ R2
    {
      i := i + 1;
    }
  }

  // R3 · a strictly increasing seq (`requires Ascending(s)`) changes the CONTEXT: a forall over
  // pairs of indices, used at the pairs that occur in the proof. From one element at or past x it
  // gives every later one, with no step. It says nothing about earlier elements: that is R2's
  // invariant, which a sorted seq does not replace.
  lemma R3_later(s: seq<Hour>, i: int, x: Hour)
    requires Ascending(s)                         // ◀ R3
    requires 0 <= i < |s| && s[i] >= x
    ensures forall j :: i < j < |s| ==> s[j] > x
  {
    // ? assert forall j :: 0 <= j < i ==> s[j] < x;
  }

  // R4 · `s[..i] + [x] + s[i..]` (insert x at index i) changes the CONTEXT: its length, its
  // elements at every index, and its set of elements are known with no step. It is strictly
  // increasing when everything before i is below x and everything from i on is above x: the
  // verifier proves that from the two requires lines and Ascending(s), with no step of its own.
  lemma R4_insert(s: seq<Hour>, i: int, x: Hour)
    requires Ascending(s) && 0 <= i <= |s|
    requires forall j :: 0 <= j < i ==> s[j] < x        // ◀ R4
    requires forall j :: i <= j < |s| ==> s[j] > x      // ◀ R4
    ensures Ascending(s[..i] + [x] + s[i..])
    ensures (set y | y in s[..i] + [x] + s[i..]) == (set y | y in s) + {x}
  {
    // ? assert |s[..i] + [x] + s[i..]| == |s| + 1;
    // ? assert (s[..i] + [x] + s[i..])[i] == x;
  }

  // R5 · a clockwise distance in case-split form, `if d >= t then d - t else d - t + DAY`,
  // changes the CONTEXT: each use unfolds to two linear cases, which the verifier decides by itself
  // (on literals, and on symbolic hours). No step: this entry shows what is known for free, and
  // one thing that is not. The distance has a direction: Wait(t, d) is not Wait(d, t) (the failing
  // probe), so "the departure just before t" and "the departure just after t" are different
  // questions. Written with % the distance has the same value (the last probe); this file does not
  // show the cost of % (the cheatsheet's Traps give the measurement on the exercise).
  lemma R5_wait(t: Hour, d: Hour)
  {
    // ? assert Wait(22, 1) == 3;
    // ? assert Wait(5, 5) == 0;
    // ? assert 0 <= Wait(t, d) < DAY;
    // ? assert Wait(t, d) == Wait(d, t);
    // ? assert t != d ==> Wait(t, d) + Wait(d, t) == DAY;
    // ? assert (d - t) % DAY == Wait(t, d);
  }

  // R6 · a wraparound with a default and an override changes the CONTEXT: write the wrapped case
  // first (`a := s[0];`), then overwrite it when the index is in range (`if i < |s| { a := s[i]; }`).
  // After the two lines, each case is known. Reading s[i] with no check is "index out of range"
  // when the scan ran off the end (i == |s|).
  method R6_after(s: seq<Hour>, i: int) returns (a: Hour)
    requires |s| > 0 && 0 <= i <= |s|
    ensures i < |s| ==> a == s[i]
    ensures i == |s| ==> a == s[0]
  {
    a := s[0];
    if i < |s| { a := s[i]; }                     // ◀ R6
    // ? var bad := s[i];
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R4: add a new departure hour x to an ascending timetable. Scan for the first
  // departure past x (x is not a departure, so the scan stops at one above x); R2's invariant is
  // the first requires line of R4, and Ascending(s) with the negated guard gives the second (R3).
  // Then insert with slices: no step after the loop.
  method W1_add(s: seq<Hour>, x: Hour) returns (t: seq<Hour>)
    requires Ascending(s) && x !in s
    ensures Ascending(t)
    ensures (set y | y in t) == (set y | y in s) + {x}
  {
    var i := 0;
    while i < |s| && s[i] < x
      invariant 0 <= i <= |s|
      invariant forall j :: 0 <= j < i ==> s[j] < x     // ◀ W1
    {
      i := i + 1;
    }
    // ? assert i < |s| ==> s[i] > x;
    t := s[..i] + [x] + s[i..];
  }
}
