/* Guide for E115 (B+-tree leaf split (copy-up)).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E115_bplus_leaf_split/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E115` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on an object that is not the exercise's (a B-tree node, not a leaf).
Assumed: Dafny basics (functions with `requires`/`ensures`, `if-then-else` expressions,
sequences, `s + t`, `|s|` and `x in s`).
*/
module E115Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Ascending(t): t is in strictly increasing order, stated for EVERY pair of positions p < q
  // (not only neighbours), so any two elements can be compared with no step.
  ghost predicate Ascending(t: seq<int>) { forall p, q :: 0 <= p < q < |t| ==> t[p] < t[q] }

  // Node: the keys of one B-tree node, in order (W1).
  type Node = seq<int>

  // ==== Part R ===============================================================================

  // R1 · a tuple result `(a, b)` and `var (lo, hi) := e; F` change the CONTEXT. A function may
  // return several values as one tuple, built with `(x, y)`; its parts are `p.0`, `p.1`, ….
  // `var (lo, hi) := p;` (in a statement, or in an ensures followed by `;` and a formula) names
  // the parts: afterwards lo == p.0 and hi == p.1 are known. The names follow the ORDER of the
  // parts, not their meaning.
  // R1_MinMax(x, y) = the pair (smaller, larger).
  function R1_MinMax(x: int, y: int): (int, int)
    ensures var (lo, hi) := R1_MinMax(x, y); lo <= hi && (lo == x || lo == y)
  {
    if x <= y then (x, y) else (y, x)
  }

  lemma R1_tuple(x: int, y: int) {
    var p := R1_MinMax(x, y);
    var (lo, hi) := p;
    // ? assert lo == p.0 && hi == p.1;
    // ? assert lo <= hi;
    // ? assert p == (hi, lo);
  }

  // R2 · slices `s[..k]` (the first k elements) and `s[k..]` (the rest) change the GOAL: each adds
  // 0 <= k <= |s| where it is written. They change the CONTEXT too, with no step: the lengths are
  // known, s[..k] + s[k..] == s, and the first element of s[k..] is s[k]. Cutting at k and also
  // dropping s[k] (s[..k] and s[k + 1..]) loses an element: the two parts no longer give s back.
  lemma R2_slices(s: seq<int>, k: int)
    requires 0 <= k < |s|
  {
    // ? assert s[..k] + s[k..] == s;
    // ? assert |s[..k]| == k && |s[k..]| == |s| - k;
    // ? assert s[k..][0] == s[k];
    // ? assert s[..k] + s[k + 1..] == s;
    // ? var t := s[k + 2..];
  }

  // R3 · an all-pairs order fact (`requires Ascending(s)`) changes the CONTEXT: with it, every
  // element of the prefix s[..k] is below s[k], and s[k] is the smallest element of the rest
  // s[k..], both with no step. `x in s[..k]` gives an index j < k with s[j] == x, and the forall
  // compares positions j and k. s[k] is in s[k..] itself, so "<" fails there and "<=" holds.
  lemma R3_below(s: seq<int>, k: int)
    requires 0 <= k < |s|
    requires Ascending(s)            // ◀ R3
    ensures forall x :: x in s[..k] ==> x < s[k]
  {
    // ? assert forall x :: x in s[k..] ==> s[k] <= x;
    // ? assert forall x :: x in s[k..] ==> s[k] < x;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: the B-tree split (push-up). In a B-tree (not a B+-tree) internal nodes
  // hold keys too. A node of 3 sorted keys that must split keeps the outer keys in two nodes and
  // MOVES the middle key m up: it is in neither half. Slices for the halves (R2), one tuple for
  // the result (R1), and the order facts from Ascending (R3).
  function W1_PushUp(s: Node): (Node, int, Node)
    requires |s| == 3
    requires Ascending(s)            // ◀ W1
    ensures var (a, m, b) := W1_PushUp(s);
              a + [m] + b == s && |a| == 1 && |b| == 1
              && (forall x :: x in a ==> x < m) && (forall x :: x in b ==> m < x)
  {
    (s[..1], s[1], s[2..])
  }

  lemma W1_contrast(s: Node)
    requires |s| == 3 && Ascending(s)
  {
    var (a, m, b) := W1_PushUp(s);
    // ? assert a + [m] + b == s;
    // ? assert a + b == s;
    // ? assert m in b;
  }
}
