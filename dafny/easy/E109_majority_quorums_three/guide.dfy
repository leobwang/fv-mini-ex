/* Guide for E109 (Two majorities of three meet).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    whole lemma shows an alternative proof on purpose.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E109_majority_quorums_three/guide.dfy` verifies
    the file as it stands; `tools/guide_sync.py -v dafny E109` runs every experiment and prints
    what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined on seats at a table (no nodes, no quorums).
Assumed: Dafny basics (lemmas with `requires` and `ensures`, `assert`, sets `set<T>` with `in`,
set literals `{a, b}`, union `+`, intersection `*`, subset `<=` and size `|s|`), and subset types
`type T = x: int | P(x)`.
*/
module E109Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Seat = one of the 5 seats at a table, numbered 0 .. 4. A booking is a set of seats.
  type Seat = i: int | 0 <= i < 5

  // CardMono is the guide's given lemma: a subset is no larger than its superset. Read only its
  // requires and ensures; the proof is there so that the lemma is proved, not assumed.
  lemma CardMono<T>(s: set<T>, t: set<T>)
    requires s <= t
    ensures |s| <= |t|
  {
    if s != {} {
      var x :| x in s;
      CardMono(s - {x}, t - {x});
    }
  }

  // ==== Part R ===============================================================================

  // R1 · a lemma call `CardMono(s, t);` changes the CONTEXT: CardMono's requires at (s, t),
  // `s <= t`, becomes a goal at the call, and its ensures, `|s| <= |t|`, becomes known after it.
  // Here the verifier knows that a booking b is a subset of all five seats (every Seat is one of
  // 0 .. 4), and it knows the literal's size, but it never counts: |b| <= 5 needs a step, the call.
  // The arguments in the wrong order make the requires a goal it cannot prove.
  lemma R1_call(b: set<Seat>)
    ensures |b| <= 5
  {
    // ? assert b <= {0, 1, 2, 3, 4};
    // ? assert |{0, 1, 2, 3, 4}| == 5;
    // ? assert |b| <= 5;
    // ? CardMono({0, 1, 2, 3, 4}, b);
    CardMono(b, {0, 1, 2, 3, 4});                   // ◀ R1
  }

  // R2 · sizes of union and intersection. For any two sets the verifier knows, with no step,
  // |a + b| + |a * b| == |a| + |b| (each common element is counted once in the union, once in
  // the intersection). Some size facts that follow from subsets are not known: |a * b| <= |a|
  // needs a step, such as a CardMono call, even though a * b <= a is known.
  lemma R2_sizes(a: set<int>, b: set<int>)
  {
    // ? assert |a + b| + |a * b| == |a| + |b|;
    // ? assert |a + b| <= |a| + |b|;
    // ? assert a * b <= a;
    // ? assert |a * b| <= |a|;
  }

  // R3 · `x :| P(x);` (assign such that) changes the GOAL, then the CONTEXT. First the goal
  // `exists x :: P(x)`: a nonempty set has a member, so `|s| >= 1` gives `exists x :: x in s`.
  // Then x is a name with P(x) known, and nothing else about it. Assigning the out-parameter
  // this way returns a witness. A P that the context does not make satisfiable fails. (This
  // entry has no step: without its one line the out-parameter is never assigned.)
  lemma R3_pick(s: set<int>) returns (x: int)
    requires |s| >= 1
    ensures x in s
  {
    // ? assert exists y :: y in s;
    // ? var z :| z in s && z > 0;
    x :| x in s;
    // ? assert x > 0;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: two bookings overlap in at least |a| + |b| - 5 seats. The union is a set of
  // seats, so CardMono bounds it by 5 (R1); the union/intersection identity (R2) does the rest.
  // Bounding a and b separately says nothing about how they overlap.
  lemma W1_overlap(a: set<Seat>, b: set<Seat>)
    ensures |a * b| >= |a| + |b| - 5
  {
    // ? assert |a + b| <= 5;
    CardMono(a + b, {0, 1, 2, 3, 4});               // ◀ W1
  }
  // ? lemma W1_each(a: set<Seat>, b: set<Seat>) ensures |a * b| >= |a| + |b| - 5 { CardMono(a, {0, 1, 2, 3, 4}); CardMono(b, {0, 1, 2, 3, 4}); }
}
