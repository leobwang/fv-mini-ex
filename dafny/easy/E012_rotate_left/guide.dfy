/* Guide for E012 (Rotate left).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E012_rotate_left/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E012` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no rotation).
Assumed: Dafny basics (methods, functions with an expression body as in E003, `requires`/`ensures`).
*/
module E012Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // None besides the functions and methods each entry declares. They work on `seq<int>` values.

  // ==== Part R ===============================================================================

  // R1 · indexing `s[i]` adds a GOAL: 0 <= i < |s| (|s| is the length of s). Wherever `s[i]` is
  // written, in a body or in an `ensures`, the verifier must know the index is in range.
  // `requires P` changes the CONTEXT: P is known in the body and in the `ensures`, so a
  // `requires |s| > 0` is what makes `s[0]` or `s[|s| - 1]` legal there.
  function R1_Last(s: seq<int>): int
    requires |s| > 0                 // ◀ R1
    ensures R1_Last(s) == s[|s| - 1]
  {
    // ? assert |s| - 1 >= 0;
    s[|s| - 1]
  }

  // R2 · the slices `s[k..]` (drop the first k) and `s[..k]` (keep the first k) change the
  // CONTEXT: the verifier knows |s[k..]| == |s| - k and s[k..][i] == s[k + i] by itself, for
  // 0 <= k <= |s|. A slice is a new sequence value; s itself is unchanged (sequences are values).
  method R2_suffix(s: seq<int>, k: nat) returns (t: seq<int>)
    requires k <= |s|
    ensures |t| == |s| - k
    ensures forall i :: 0 <= i < |t| ==> t[i] == s[k + i]
  {
    t := s;
    // ? assert |s[..k]| == k;
    // ? assert s[..k] + s[k..] == s;
    // ? assert s[k..][0] == s[k];
    t := s[k..];                     // ◀ R2
    // ? assert k < |s| ==> t[0] == s[k];
  }

  // R3 · concatenation `s + t` and the one-element sequence `[x]` change the CONTEXT: the verifier
  // knows |s + t| == |s| + |t|, (s + t)[i] == s[i] for i < |s|, and (s + t)[i] == t[i - |s|] for
  // |s| <= i < |s| + |t|; and |[x]| == 1, [x][0] == x. Both sides of `+` must be sequences: to add
  // one element x, write `[x]`, not `x`.
  function R3_Surround(s: seq<int>, x: int): seq<int>
    ensures |R3_Surround(s, x)| == |s| + 2
    ensures R3_Surround(s, x)[0] == x && R3_Surround(s, x)[|s| + 1] == x
    ensures forall i :: 0 <= i < |s| ==> R3_Surround(s, x)[i + 1] == s[i]
  {
    // ? assert |[x] + s| == |s| + 1;
    // ? assert ([x] + s)[0] == x;
    // ? assert ([x] + s)[1] == s[0];
    [x] + s
    + [x]                            // ◀ R3
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: swap the first two elements of s. `[a, b]` is the two-element sequence
  // [a] + [b]. requires |s| >= 2 makes s[0], s[1] and the slice s[2..] legal (R1, R2); the result
  // is a sequence of two followed by the rest (R3), and every ensures follows from R2 and R3.
  function W1_SwapFirstTwo(s: seq<int>): seq<int>
    requires |s| >= 2
    ensures |W1_SwapFirstTwo(s)| == |s|
    ensures W1_SwapFirstTwo(s)[0] == s[1] && W1_SwapFirstTwo(s)[1] == s[0]
    ensures forall i :: 2 <= i < |s| ==> W1_SwapFirstTwo(s)[i] == s[i]
  {
    // ? assert [s[1], s[0]] == [s[1]] + [s[0]];
    [s[1], s[0]]
    + s[2..]                         // ◀ W1
  }
}
