/* Guide for H121 (Four-bank DRAM controller timing).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see. A step can be a whole one-line forall statement.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/17_memory_hierarchy/H121_dram_four_bank_controller/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H121` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a badge log for three rooms,
windows of 5 cycles).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes, sequences and slices, sets, ghost
predicates and functions, `{:induction false}` with a recursive lemma call) and M205, M206.
*/
module H121Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A badge log for three rooms: Ev(at, room) is a swipe into `room` at cycle `at`.
  type Room = r: int | 0 <= r < 3
  datatype Ev = Ev(at: nat, room: Room)

  // Ats(log, r): the cycles of the swipes into room r, oldest first. It peels off the LAST event.
  ghost function Ats(log: seq<Ev>, r: Room): seq<nat>
    decreases |log|
  {
    if log == [] then []
    else Ats(log[..|log| - 1], r) + (if log[|log| - 1].room == r then [log[|log| - 1].at] else [])
  }

  // Win(s, w): the positions k of s whose entry lies in the window of 5 cycles starting at w.
  ghost function Win(s: seq<nat>, w: int): set<int>
  {
    set k | 0 <= k < |s| && w <= s[k] < w + 5
  }

  // ==== Part R ===============================================================================

  // R1 · `forall r: Room ensures Q(r) { L(r); }` changes the CONTEXT: it proves Q(r) for an
  // arbitrary room r (the body calls a lemma at r), and afterwards `forall r: Room :: Q(r)` is
  // known. The verifier does not call a lemma for every room by itself. The binder's type Room
  // puts 0 <= r < 3 in the body.
  lemma {:induction false} R1_one(log: seq<Ev>, r: Room)
    ensures |Ats(log, r)| <= |log|
    decreases |log|
  {
    if log != [] { R1_one(log[..|log| - 1], r); }
  }

  lemma {:induction false} R1_all(log: seq<Ev>)
    ensures forall r: Room :: |Ats(log, r)| <= |log|
  {
    forall r: Room ensures |Ats(log, r)| <= |log| { R1_one(log, r); }   // ◀ R1
  }

  // R2 · `assert Ats(log2, r) == Ats(log, r);` changes the CONTEXT: it compares two sequences
  // element by element, and afterwards every term built on Ats(log, r) (here the window set
  // Win(Ats(log, r), w) and its size) is the same term for Ats(log2, r). Without it the verifier
  // unfolds Ats(log2, r) one step, to Ats(log, r) + [], but a function applied to that is a
  // different term to it: it does not compare sequences unless asked.
  lemma R2_other(log: seq<Ev>, log2: seq<Ev>, e: Ev, r: Room, w: int)
    requires log2 == log + [e] && e.room != r && |Win(Ats(log, r), w)| <= 2
    ensures |Win(Ats(log2, r), w)| <= 2
  {
    // ? assert log2[..|log2| - 1] == log;
    // ? assert Ats(log2, r) == Ats(log, r) + [];
    assert Ats(log2, r) == Ats(log, r);   // ◀ R2
  }

  // R3 · `var x :| x in A;` then a recursive call on A - {x} changes the CONTEXT: an induction on
  // the size of a set. The call gives the claim for the smaller set A - {x}; one element more on
  // each side gives it for A. `decreases |A|` is the measure, and {:induction false} keeps Dafny
  // from trying its own induction, so the call is needed.
  lemma {:induction false} R3_shift(A: set<int>, B: set<int>)
    requires forall x :: x in A ==> x + 10 in B
    ensures |A| <= |B|
    decreases |A|
  {
    if A != {} {
      var x :| x in A;
      R3_shift(A - {x}, B - {x + 10});    // ◀ R3
    }
  }

  // R4 · a set literal `{a, b, c}` changes the CONTEXT: its size is known as soon as its elements
  // are known to be different, and m - 1 != m is arithmetic the verifier does by itself. For
  // variables it does not know to be different, only an upper bound is known.
  lemma R4_literal(m: int, a: int, b: int)
  {
    // ? assert |{m - 2, m - 1, m}| == 3;
    // ? assert |{a, b}| == 2;
    // ? assert |{a, b}| <= 2;
  }

  // R5 · `assert Win(s, w) == Win(s[..m], w);` changes the CONTEXT: the two set comprehensions
  // are compared element by element (extensionality), so a fact about the prefix's set (from a
  // recursive call) becomes a fact about the whole sequence's set. A size is a fact about the
  // set as one value: knowing that the members agree does not give it.
  lemma R5_prefix(s: seq<nat>, w: int)
    requires s != [] && !(w <= s[|s| - 1] < w + 5)
    ensures |Win(s, w)| == |Win(s[..|s| - 1], w)|
  {
    // ? assert forall k :: k in Win(s, w) ==> k in Win(s[..|s| - 1], w);
    assert Win(s, w) == Win(s[..|s| - 1], w);   // ◀ R5
  }

  // R6 · a size at ONE point refutes a forall. `!(forall w :: |Win(s, w)| <= 2)` needs a window w
  // with three entries. The verifier never picks w by itself; a lemma call that mentions
  // Win(s, s[0]) and gives its size makes that window the witness.
  lemma R6_crowded(s: seq<nat>)
    requires |s| == 3 && s[0] < s[1] < s[2] < s[0] + 5
    ensures !(forall w: int :: |Win(s, w)| <= 2)
  {
    // ? assert |Win(s, s[0])| >= 3;
    R3_shift({-10, -9, -8}, Win(s, s[0]));   // ◀ R6
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: a swipe e leaves every OTHER room's windows as they were. One room is R2; a
  // forall statement over the rooms (R1), restricted to r != e.room, calls it for each.
  lemma W1_others(log: seq<Ev>, log2: seq<Ev>, e: Ev, w: int)
    requires log2 == log + [e]
    requires forall r: Room :: |Win(Ats(log, r), w)| <= 2
    ensures forall r: Room :: r != e.room ==> |Win(Ats(log2, r), w)| <= 2
  {
    forall r: Room | r != e.room ensures |Win(Ats(log2, r), w)| <= 2 { R2_other(log, log2, e, r, w); }   // ◀ W1
  }

  // W2 · R3 + R4 + R5: in an increasing sequence where every entry is at least 5 after the entry
  // three places back, at most three entries lie in any window of 5 cycles. Increase alone allows
  // five (a gap of 1 per step); the index fact is what limits it to three. Recurse from the last
  // entry s[m]: if it is in the window, every hit is among the last three positions (the index
  // fact at m - 3 rules out the rest), and R3's lemma compares the size with a literal set (R4);
  // if it is not, the hits are the prefix's (R5).
  lemma {:induction false} W2_window(s: seq<nat>, w: int)
    requires forall i, j :: 0 <= i < j < |s| ==> s[i] < s[j]
    requires forall i :: 0 <= i && i + 3 < |s| ==> s[i + 3] >= s[i] + 5
    ensures |Win(s, w)| <= 3
    decreases |s|
  {
    if s != [] {
      var m := |s| - 1;
      if w <= s[m] < w + 5 {
        if m >= 3 { assert s[m] >= s[m - 3] + 5; }                     // ◀ W2
        R3_shift(Win(s, w), {m + 8, m + 9, m + 10});                   // ◀ W2
      } else {
        assert Win(s, w) == Win(s[..m], w);                            // ◀ W2
        W2_window(s[..m], w);                                          // ◀ W2
      }
    }
  }
}
