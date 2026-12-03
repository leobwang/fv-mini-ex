/* Guide for E044 (Horner's rule).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E044_horner/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E044` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no polynomials).
Assumed: Dafny basics (methods, `ensures`, `for i := lo to hi` loops with `invariant`, sequences,
recursive functions).
*/
module E044Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // CountEven(s) = how many elements of s are even. Like the exercise's spec function, it peels off
  // the FIRST element: CountEven(s) is defined from CountEven(s[1..]), the rest of s.
  function CountEven(s: seq<int>): nat {
    if |s| == 0 then 0 else (if s[0] % 2 == 0 then 1 else 0) + CountEven(s[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · `for i := hi downto lo` with `invariant J` changes the GOAL LIST. i takes hi - 1, hi - 2,
  // ..., lo: the body never sees i == hi. At the loop head the indices processed so far are
  // i..hi-1: none when i == hi (before the first pass), all of lo..hi-1 when i == lo (at the exit).
  // The verifier knows lo <= i < hi in the body and lo <= i <= hi at the loop head by itself, and
  // proves: J at i = hi, J kept by one pass (from the head's i + 1 down to i), and the code after
  // the loop from J at i = lo. In the body, i has ALREADY been decreased: the head's J speaks about
  // i + 1.
  method R1_downto(n: nat) returns (cnt: nat)
    ensures cnt == n
  {
    cnt := 0;
    for i := n downto 0
      invariant cnt == n - i      // ◀ R1
      // ? invariant cnt == i
      // ? invariant i <= n
    {
      // ? assert 0 <= i < n;
      // ? assert cnt == n - i;
      // ? assert cnt == n - (i + 1);
      cnt := cnt + 1;
    }
  }

  // R2 · the suffix `s[i..]` (the elements of s from index i on) in an invariant changes the GOAL
  // LIST as any invariant does. The verifier knows the facts about suffixes by itself: s[0..] == s,
  // s[|s|..] == [], and for i < |s| the suffix s[i..] starts with s[i] and its rest is s[i + 1..].
  // So a first-element recursive function such as CountEven unfolds on s[i..] with no extra step.
  // Here the invariant says: what is counted so far plus what the suffix still holds is the total.
  method R2_suffix(s: seq<int>) returns (k: nat)
    ensures k == CountEven(s)
  {
    k := 0;
    // ? assert s[0..] == s;
    for i := 0 to |s|
      invariant k + CountEven(s[i..]) == CountEven(s)    // ◀ R2
    {
      // ? assert CountEven(s[i..]) == (if s[i] % 2 == 0 then 1 else 0) + CountEven(s[i + 1..]);
      if s[i] % 2 == 0 { k := k + 1; }
    }
    // ? assert s[|s|..] == [];
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: count the even elements of s from the right. Going down, the part already
  // processed at the loop head is the suffix s[i..], so k can be CountEven of it: true at i = |s|
  // (the empty suffix), kept by one pass (CountEven unfolds on s[i..], R2), and at i = 0 the suffix
  // is all of s.
  method W1_count_from_right(s: seq<int>) returns (k: nat)
    ensures k == CountEven(s)
  {
    k := 0;
    for i := |s| downto 0
      invariant k == CountEven(s[i..])                   // ◀ W1
      // ? invariant k == CountEven(s[..i])
    {
      if s[i] % 2 == 0 { k := k + 1; }
    }
  }
}
