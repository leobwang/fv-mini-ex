/* Guide for E138 (Block bitmap as a set).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    statement other than `assert` shows a broken alternative on purpose.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E138_bitmap_as_a_set/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E138` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (seats, not blocks).
Assumed: Dafny basics (methods, `requires`/`ensures`, arrays and `a[..]`, sets, `set x | R` from
E013).
*/
module E138Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A row of SEATS = 8 theatre seats, numbered 0 .. 7. A booking chart is a seq<bool> (or an
  // array<bool>) with one entry per seat: entry k is true when seat k is booked. Taken (R1) is
  // the chart's meaning: the set of booked seat numbers.
  const SEATS: nat := 8

  // ==== Part R ===============================================================================

  // R1 · a set comprehension as the meaning of a bool sequence, `set k: nat | k < N && s[k]`,
  // changes the CONTEXT: for every c the verifier knows c in Taken(s) <==> c < SEATS && s[c],
  // with no step. The conjunct k < SEATS bounds k (so the set is finite) and, with the
  // `requires`, keeps s[k] in range. The SIZE |Taken(s)| is not known: nothing ties it to how
  // many entries are true. A `ghost function` may be used in specs, asserts and lemmas only.
  ghost function Taken(s: seq<bool>): set<nat>
    requires |s| == SEATS                  // ◀ R1
  {
    set k: nat | k < SEATS && s[k]
  }

  lemma R1_members(s: seq<bool>)
    requires |s| == SEATS && s[2] && !s[3]
  {
    // ? assert 2 in Taken(s);
    // ? assert 3 !in Taken(s);
    // ? assert 8 !in Taken(s);
    // ? assert |Taken(s)| >= 1;
  }

  // R2 · one write `a[k] := v` in a method with `modifies a` changes the CONTEXT: afterwards
  // a[..] == old(a[..])[k := v], where old(e) is the value of e when the method started. So an
  // ensures can compare the meaning after the call, Taken(a[..]), with the meaning before,
  // Taken(old(a[..])). Writing an array that `modifies` does not list is an error, and a ghost
  // function cannot be called from compiled code: the code changes the chart, never the set.
  method R2_write(a: array<bool>, b: array<bool>, k: nat)
    requires a.Length == SEATS && b.Length == SEATS && k < SEATS
    modifies a
  {
    a[k] := true;
    // ? assert a[..] == old(a[..])[k := true];
    // ? assert a[..] == old(a[..]);
    // ? b[0] := true;
    // ? a[0] := k in Taken(a[..]);
  }

  // R3 · set equations and sizes change the GOAL. An equation between sets, A == B + {x}, is
  // proved member by member with no step. A size is known only through the operators:
  // |A + {x}| == |A| + 1 needs x !in A, and |A - {x}| == |A| - 1 needs x in A.
  lemma R3_add(A: set<nat>, x: nat)
    requires x !in A                       // ◀ R3
    ensures |A + {x}| == |A| + 1
  {
    // ? assert (A + {x}) - {x} == A;
  }

  lemma R3_remove(A: set<nat>, x: nat)
    requires x in A                        // ◀ R3
    ensures |A - {x}| == |A| - 1
  {
    // ? assert (A - {x}) + {x} == A;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: book two neighbouring seats k and k + 1. The chart changes in two
  // entries, its meaning gains two seats, and the booked count goes up by 2 only when both
  // seats were free.
  method W1_bookPair(a: array<bool>, k: nat)
    requires a.Length == SEATS && k + 1 < SEATS
    requires !a[k] && !a[k + 1]            // ◀ W1
    modifies a
    ensures Taken(a[..]) == Taken(old(a[..])) + {k, k + 1}
    ensures |Taken(a[..])| == |Taken(old(a[..]))| + 2
  {
    a[k] := true;
    // ? assert Taken(a[..]) == Taken(old(a[..])) + {k};
    a[k + 1] := true;
  }

  // W2 · R2 + R3 with `-`: move a booking from seat i to seat j. The meaning loses i and gains
  // j; the count stays the same only when j was free.
  method W2_move(a: array<bool>, i: nat, j: nat)
    requires a.Length == SEATS && i < SEATS && j < SEATS && a[i]
    requires !a[j]                         // ◀ W2
    modifies a
    ensures Taken(a[..]) == Taken(old(a[..])) - {i} + {j}
    ensures |Taken(a[..])| == |Taken(old(a[..]))|
  {
    a[i] := false;
    // ? assert Taken(a[..]) == Taken(old(a[..])) - {i};
    a[j] := true;
  }
}
