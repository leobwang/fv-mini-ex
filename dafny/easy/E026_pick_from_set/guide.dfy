/* Guide for E026 (Pick from a set).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E026_pick_from_set/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E026` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (two different elements of a set).
Assumed: Dafny basics (methods, `requires`/`ensures`, arrays), sets with `in`, `-` and `|s|`, and
maps with `k in m` and `m[k]`.
*/
module E026Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // None besides the parameters: maps from int keys to int values, and sets of ints.

  // ==== Part R ===============================================================================

  // R1 · `k :| P(k);` (assign such that) changes the GOAL LIST and the CONTEXT. It adds the goal
  // "some value with P exists" at that line (`exists k :: P(k)`), and afterwards the verifier knows
  // P(k) and NOTHING else about k: not which value it is, not what k held before. The existence
  // proof usually comes from a `requires`: a non-empty map has a key, a non-empty set an element,
  // and `requires exists j :: P(j)` is the existence proof itself. The variable may already exist
  // (an out-parameter) or be new (`var k :| P(k);`).
  method R1_some_key(m: map<int, int>) returns (k: int)
    requires m != map[]
    ensures k in m
  {
    k := 0;
    // ? assert exists z :: z in m;
    // ? assert exists z :: z in m && m[z] > 0;
    k :| k in m;                       // ◀ R1
    // ? assert k in m;
    // ? assert k == 0;
  }

  // R2 · the size of a set difference. `t := s - {y, z};` changes the CONTEXT: the verifier knows
  // what is in t, and it works out |t| from |s| when it knows which removed values were in s and
  // whether they are different. Removing one element that is in s: |s - {y}| == |s| - 1. Two
  // different elements: |s| - 2; if y == z, only one element goes, so `requires y != z` matters.
  method R2_drop_two(s: set<int>, y: int, z: int, w: int) returns (t: set<int>)
    requires y in s && z in s
    requires y != z                    // ◀ R2
    ensures |t| == |s| - 2
  {
    t := s - {y, z};
    // ? assert |s - {y}| == |s| - 1;
    // ? assert |s - {w}| == |s| - 1;
    // ? assert y !in t;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: pick two DIFFERENT elements of a set with at least two elements. The first pick
  // needs s non-empty; the second picks from s - {x}, and its existence proof is that s - {x} is
  // not empty, which follows from the size fact of R2. The verifier does not combine those by
  // itself: the size assert is the step. Written as an explicit `assert`, the existence goal of
  // the second `:|` is visible.
  method W1_two(s: set<int>) returns (x: int, y: int)
    requires |s| >= 2
    ensures x in s && y in s && x != y
  {
    x :| x in s;
    // ? assert s - {x} != {};
    assert |s - {x}| == |s| - 1;       // ◀ W1
    assert s - {x} != {};
    y :| y in s - {x};
  }
}
