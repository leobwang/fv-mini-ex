/* Guide for E093 (A closed set traps every walk).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    piece of code rather than an `assert` shows a broken alternative on purpose.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E093_closed_set_traps_walks/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E093` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (an edge set, no adjacency
lists).
Assumed: Dafny basics (lemmas with `requires` and `ensures`, sequences and slices `s[..k]`), and
induction with `{:induction false}` (E030).
*/
module E093Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Sequences of ints, with properties stated by a `forall` over the positions i, i + 1:
  //   Up(p)          = each element is <= the next one (only NEIGHBOURS are compared);
  //   Linked(E, p)   = each pair of neighbours (p[i], p[i + 1]) is an edge in the edge set E;
  //   Shut(E, S)     = every edge that starts in the set S also ends in S.
  ghost predicate Up(p: seq<int>) {
    forall i :: 0 <= i < |p| - 1 ==> p[i] <= p[i + 1]
  }

  ghost predicate Linked(E: set<(int, int)>, p: seq<int>) {
    forall i :: 0 <= i < |p| - 1 ==> (p[i], p[i + 1]) in E
  }

  ghost predicate Shut(E: set<(int, int)>, S: set<int>) {
    forall a, b :: (a, b) in E && a in S ==> b in S
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive call on the prefix `p[..|p| - 1]` changes the CONTEXT: it is the induction
  // hypothesis for the sequence one element shorter, so the lemma's `ensures` at the prefix
  // becomes known; here p[0] <= p[|p| - 2], the element just before the last. The call needs a
  // guard `if |p| > 1`: for |p| == 1 the prefix is empty and fails the `requires`. With
  // `decreases |p|`, the prefix is smaller because |p[..|p| - 1]| == |p| - 1. `{:induction false}`
  // makes sure the call is yours; Dafny's own induction does not find this proof either (the
  // R1_auto probe).
  lemma {:induction false} R1_first_le_last(p: seq<int>)
    requires |p| >= 1 && Up(p)
    ensures p[0] <= p[|p| - 1]
    decreases |p|
  {
    // ? R1_first_le_last(p[..|p| - 1]);
    if |p| > 1 {
      // ? assert p[0] <= p[|p| - 2];
      // ? R1_first_le_last(p);
      R1_first_le_last(p[..|p| - 1]);                // ◀ R1
      // ? assert p[0] <= p[|p| - 2] <= p[|p| - 1];
    }
  }
  // ? lemma R1_auto(p: seq<int>) requires |p| >= 1 && Up(p) ensures p[0] <= p[|p| - 1] { }

  // R2 · the slice `q := p[..|p| - 1]` changes the CONTEXT with no step: the verifier knows
  // |q| == |p| - 1 and q[k] == p[k] for every k < |q|. So a property defined by a `forall` over
  // positions (Up, Linked, the exercise's IsWalk) holds for the prefix by itself, and the prefix's
  // last element is p[|p| - 2]. That is why R1's call needs nothing before it.
  lemma R2_prefix(p: seq<int>)
    requires |p| >= 2 && Up(p)
  {
    // ? assert |p[..|p| - 1]| == |p| - 1;
    // ? assert Up(p[..|p| - 1]);
    // ? assert p[..|p| - 1][|p| - 2] == p[|p| - 2];
  }

  // R3 · a closure fact `forall a, b :: (a, b) in E && a in S ==> b in S` in the CONTEXT is used by
  // the verifier by itself: once it knows a in S and (a, b) in E, it knows b in S, and it chains a
  // fixed number of such steps. It cannot chain along a sequence of unknown length: that needs
  // the induction of R1.
  lemma R3_closure(E: set<(int, int)>, S: set<int>, a: int, b: int, c: int, p: seq<int>)
    requires Shut(E, S) && a in S && (a, b) in E && (b, c) in E
    requires |p| >= 1 && Linked(E, p) && p[0] in S
  {
    // ? assert b in S;
    // ? assert c in S;
    // ? assert p[|p| - 1] in S;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: a sequence that follows the edges of E and starts in a shut set stays in it.
  // Drop the last element (R1); the prefix still follows E and starts at p[0] (R2), so the call
  // gives p[|p| - 2] in S, and the last edge (p[|p| - 2], p[|p| - 1]) carries it one step (R3).
  lemma {:induction false} W1_stays(E: set<(int, int)>, S: set<int>, p: seq<int>)
    requires Shut(E, S) && |p| >= 1 && Linked(E, p) && p[0] in S
    ensures p[|p| - 1] in S
    decreases |p|
  {
    if |p| > 1 {
      // ? assert p[|p| - 2] in S;
      W1_stays(E, S, p[..|p| - 1]);                  // ◀ W1
      // ? assert (p[|p| - 2], p[|p| - 1]) in E;
    }
  }
}
