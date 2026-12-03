/* Guide for E043 (Recursive maximum).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E043_recursive_max/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E043` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no maximum).
Assumed: functions with an `if … then … else …` body, `requires`/`ensures`, recursion on `s[1..]`,
sequences and slices, and a `lemma` (a method that is only proof: its `requires` are its context,
its `ensures` its goals). R4 uses an empty lemma only as a place to state requires and ensures.
*/
module E043Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // None besides the functions each entry declares. They work on sequences of numbers.

  // ==== Part R ===============================================================================

  // R1 · a recursive function F's `ensures` changes the CONTEXT at each recursive call: while it
  // proves F's ensures for s, the verifier knows F's ensures for every recursive call, here at
  // s[1..] (induction, done for you). It never knows them for s itself: that would be circular.
  // So an ensures may lean on another ensures of the same function, through the call. Total(s)
  // adds up a sequence of naturals; the second ensures needs the first one at s[1..].
  function R1_Total(s: seq<nat>): int
    ensures R1_Total(s) >= 0                     // ◀ R1
    ensures R1_Total(s) == 0 ==> forall i :: 0 <= i < |s| ==> s[i] == 0
  {
    if |s| == 0 then 0
    else
      // ? assert R1_Total(s[1..]) >= 0;
      // ? assert R1_Total(s) >= 0;
      s[0] + R1_Total(s[1..])
  }

  // R2 · the base case of a function on a NONEMPTY sequence (`requires |s| > 0`) is the
  // one-element sequence, `if |s| == 1 then … else …`. It changes the CONTEXT of the else branch:
  // there |s| >= 2, so the call on s[1..] meets the requires |s[1..]| > 0, and s[1] exists.
  // Last(s) is the last element.
  function R2_Last(s: seq<int>): int
    requires |s| > 0
    ensures R2_Last(s) == s[|s| - 1]
  {
    if |s| == 1 then s[0] else                   // ◀ R2
    // ? assert |s[1..]| > 0;
    R2_Last(s[1..])
  }

  // R3 · the let expression `var y := e; body` changes the CONTEXT of body: there the name y is
  // known to equal e. It names a value inside an expression (a function body has no statements,
  // so no assignment statement; the `:=` in a let only names a value), so body can use it several
  // times without writing e again. The step below is a use of y, not the let itself: the let gives
  // only y == e, which bounds y below by 0 but not above, so the upper bound must come from the
  // comparison with 100.
  function R3_Clamp(x: int): int
    ensures 0 <= R3_Clamp(x) <= 100
  {
    var y := if x < 0 then 0 else x;
    // ? assert y >= 0;
    // ? assert y <= 100;
    if y > 100 then 100 else                     // ◀ R3
    y
  }

  // R4 · `x in s` (membership) says x is one of the elements of s: s[i] == x for some index i,
  // with no index written. The verifier knows that an element of a slice s[1..] is an element of
  // s, and with a fact about every s[i] it gets the fact for x.
  lemma R4_member(s: seq<int>, x: int)
    requires |s| > 0 && forall i :: 0 <= i < |s| ==> s[i] > 0
    requires x in s[1..]                         // ◀ R4
    ensures x in s
    ensures x > 0
  {
    // ? assert x in s;
    // ? assert x == s[1];
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 + R1: Rises(s) counts the places where s goes up (s[k] < s[k + 1]); a nonempty
  // sequence has fewer rises than elements. Base case: one element, no rise (R2). Otherwise name
  // the rises of the tail with a let (R3); its ensures at s[1..] is known (R1), and gives the
  // bound for s.
  function W1_Rises(s: seq<int>): nat
    requires |s| > 0
    ensures W1_Rises(s) < |s|
  {
    if |s| == 1 then 0 else                      // ◀ W1
    var r := W1_Rises(s[1..]);
    // ? assert r < |s| - 1;
    // ? assert r < |s| - 2;
    if s[0] < s[1] then r + 1 else r
  }
}
