/* Guide for E023 (Generic replace).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E023_generic_replace/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E023` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no replacing).
Assumed: Dafny basics (methods, functions, `requires`/`ensures`, `if`, sequences `seq<T>`, `|s|`,
`s[i]`, `+` on sequences, `x in s` and `x !in s`).
*/
module E023Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // None: every entry defines its own small function or method. In the expression-level entries
  // (R2, W1) each line of an `if … then … else` chain sits on its own line, so that one case can be
  // commented out and the rest still parses.

  // ==== Part R ===============================================================================

  // R1 · a type parameter `<T(==)>` changes the CONTEXT: inside the declaration T is any type, and
  // `(==)` promises that T supports `==` and `!=`, so values of type T can be compared (`if r == x`).
  // Without `(==)` a comparison of two T values is rejected before verification ("== can only be
  // applied to expressions of types that support equality"). In each branch of the comparison the
  // verifier knows its outcome, as for any `if`. A caller instantiates T: the call
  // `var r := R1_pick(1, 2, 3);` has T = int. The step below is the comparison that `(==)` permits;
  // the `(==)` error itself is a resolution error, so it cannot be toggled as an experiment (delete
  // `(==)` from the signature to see it).
  method R1_pick<T(==)>(a: T, b: T, x: T) returns (r: T)
    ensures r == x ==> a == x && b == x
  {
    r := a;
    if r == x { r := b; }      // ◀ R1
    // ? assert r == a || r == b;
    // ? assert r != x;
  }

  // R2 · recursion on a sequence, `if |s| == 0 then … else … s[0] … s[1..]`, changes the CONTEXT:
  // in the else branch the verifier knows |s| != 0, so the head s[0] is in range and the tail s[1..]
  // (all of s but its first element) is well defined, with |s[1..]| == |s| - 1. The recursive call
  // on the tail is shorter, so Dafny proves termination by itself. Without the empty case, s[0] is
  // out of range on the empty sequence.
  function R2_Sum(s: seq<int>): int
  {
    // ? assert |s| > 0;
    if |s| == 0 then 0 else    // ◀ R2
    // ? assert |s[1..]| == |s| - 1;
    // ? assert s == [s[0]] + s[1..];
    s[0] + R2_Sum(s[1..])
  }

  // R3 · `ensures` on a function changes the GOAL LIST: the body must make every ensures true, for
  // every input. While proving them, the verifier knows the ensures of every call in the body,
  // the recursive call on the tail included, so a recursive function's ensures are proved by
  // induction with no extra work. The ensures are also checked in order, each one assuming the
  // ones above it: an ensures that indexes into the result needs a length ensures above it.
  function R3_Rev(s: seq<int>): seq<int>
    ensures |R3_Rev(s)| == |s|                                              // ◀ R3
    ensures forall i :: 0 <= i < |s| ==> R3_Rev(s)[i] == s[|s| - 1 - i]
  {
    if |s| == 0 then [] else
    // ? assert |R3_Rev(s[1..])| == |s| - 1;
    R3_Rev(s[1..]) + [s[0]]
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R1 + R3: remove every copy of x from s, for any type with ==. The empty case (R2);
  // compare the head with x (R1) and drop it when equal; prepend it otherwise, as the one-element
  // sequence [s[0]]. Both ensures come from the recursive call's ensures (R3).
  function W1_Remove<T(==)>(s: seq<T>, x: T): seq<T>
    ensures |W1_Remove(s, x)| <= |s|
    ensures x !in W1_Remove(s, x)
  {
    if |s| == 0 then [] else                           // ◀ W1
    if s[0] == x then W1_Remove(s[1..], x) else        // ◀ W1
    // ? assert s[0] != x;
    [s[0]] + W1_Remove(s[1..], x)
  }
}
