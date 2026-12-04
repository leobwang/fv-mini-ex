/* Guide for H051 (UTF-8 validation by automaton).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/07_strings_parsing_encodings/H051_utf8_dfa_validator/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H051` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no bytes, no UTF-8).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `while` loops, arrays, sequences and
slices, datatypes and `match`).
*/
module H051Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A gate driven by a sequence of ints: 1 opens it, 0 shuts it, any other value jams it, and a
  // jammed gate stays jammed. Push is one step of the machine; Go runs it from the FRONT of the
  // sequence, one element per call, and returns the final state.
  datatype Gate = Shut | Open | Jam

  function Push(g: Gate, x: int): Gate {
    match g
    case Shut => if x == 1 then Open else if x == 0 then Shut else Jam
    case Open => if x == 0 then Shut else if x == 1 then Open else Jam
    case Jam => Jam
  }

  function Go(g: Gate, s: seq<int>): Gate
    decreases |s|
  {
    if |s| == 0 then g else Go(Push(g, s[0]), s[1..])
  }

  // Hops(s): read s as a list of hops. The first element k says "skip k elements, counting this
  // one"; if 1 <= k <= |s|, that is one hop, and the hops of s[k..] follow. Hops counts them until
  // s is used up or a hop does not fit: Hops([2, 9, 1]) == 2 (skip 2 to [1], skip 1 to []). The
  // recursive call is on s[s[0]..], a jump of variable length.
  ghost function Hops(s: seq<int>): nat {
    if |s| > 0 && 1 <= s[0] <= |s| then 1 + Hops(s[s[0]..]) else 0
  }

  // Total(s): the sum of s, also recursive from the front.
  ghost function Total(s: seq<int>): int {
    if |s| == 0 then 0 else s[0] + Total(s[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · an `assert` that names an intermediate term changes the CONTEXT. On a symbolic sequence
  // the verifier unfolds Go about two calls deep from each term that appears in the proof. Four
  // elements deep is too far, but asserting the run after two elements puts a new term in the
  // proof, and the verifier unfolds two more calls from there.
  lemma R1_depth(s: seq<int>)
    requires |s| >= 4
    ensures Go(Shut, s) == Go(Push(Push(Push(Push(Shut, s[0]), s[1]), s[2]), s[3]), s[4..])
  {
    // ? assert Go(Shut, s) == Go(Push(Push(Push(Shut, s[0]), s[1]), s[2]), s[3..]);
    assert Go(Shut, s) == Go(Push(Push(Shut, s[0]), s[1]), s[2..]);   // ◀ R1
  }

  // R2 · `{:induction false}` plus the call `R2_jam(s[1..]);` change the CONTEXT: the call adds
  // the lemma's own ensures at the shorter tail (the induction hypothesis). An absorbing state
  // (one no input leaves) needs this induction: unfolding alone reaches only a few elements.
  lemma {:induction false} R2_jam(s: seq<int>)
    ensures Go(Jam, s) == Jam
  {
    if |s| > 0 {
      R2_jam(s[1..]);   // ◀ R2
    }
  }

  // R3 · a recursive call on a jump of variable length changes the CONTEXT (strong induction).
  // `L(s[k..])` adds L's ensures at s[k..] for any k with 1 <= k <= |s|. No decreases clause is
  // needed: a slice that drops at least one element is smaller under the default measure. Here
  // k = s[0], and the guard supplies 1 <= s[0]. With k == 0 allowed, or with L called on s
  // itself, the call is a termination error.
  lemma {:induction false} R3_hops(s: seq<int>)
    ensures Hops(s) <= |s|
  {
    // ? R3_hops(s);
    // ? if |s| > 0 && 0 <= s[0] <= |s| { R3_hops(s[s[0]..]); }
    if |s| > 0 && 1 <= s[0] <= |s| {
      R3_hops(s[s[0]..]);   // ◀ R3
    }
  }

  // R4 · a suffix-form invariant changes the GOAL LIST. Total recurses from the front, so the
  // fact the loop keeps is about what is LEFT, a[i..]: "what I have plus what is left equals the
  // whole". Each pass moves one element from the left part into acc, which is exactly one unfold
  // of Total(a[i..]). The prefix form acc == Total(a[..i]) would need Total to peel off the LAST
  // element, which it does not.
  method R4_total(a: array<int>) returns (acc: int)
    ensures acc == Total(a[..])
  {
    acc := 0;
    var i := 0;
    while i < a.Length
      invariant 0 <= i <= a.Length
      invariant acc + Total(a[i..]) == Total(a[..])   // ◀ R4
      // ? invariant acc == Total(a[..i])
    {
      // ? assert a[i..][1..] == a[i + 1..];
      acc := acc + a[i];
      i := i + 1;
    }
    // ? assert Total(a[i..]) == 0;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: the gate jams on the fourth element, so the run is Jam whatever follows. The
  // verifier must reach the jam (four calls deep: R1) and then know that Jam stays (R2, called
  // on the tail where the jam starts). A call on a tail up to about two elements earlier works
  // too: the lemma's fact is a Go term, and it unfolds like one.
  lemma W1_late_jam(s: seq<int>)
    requires |s| >= 4 && s[0] == 1 && s[1] == 0 && s[2] == 1 && s[3] == 5
    ensures Go(Shut, s) == Jam
  {
    assert Go(Shut, s) == Go(Push(Push(Shut, s[0]), s[1]), s[2..]);   // ◀ W1
    R2_jam(s[4..]);                                                    // ◀ W1
  }
}
