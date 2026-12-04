/* Guide for M126 (SIMT reconvergence stack).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/10_computer_architecture/M126_simt_reconvergence_stack/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M126` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (a peg of plates,
a counter stack, plain sets of ints).
Part W: entries combined, on a peg of coloured plates: an invariant generalized from a safety
property that speaks only about the top.
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes, sequences, sequence update
`s[i := v]` and append `s + t`, `forall`, sets).
*/
module M126Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A peg of plates (the Tower of Hanoi rule). s[k] is the width of plate k; s[0] is at the
  // bottom and PTop(s) on top. Put adds a plate no wider than the top one; Take removes the top
  // plate, never the last. PegSafe: the top plate is no wider than any plate below it.
  function PTop(s: seq<int>): int
    requires |s| >= 1
  {
    s[|s| - 1]
  }

  function Put(s: seq<int>, x: int): seq<int>
    requires |s| >= 1 && x <= PTop(s)
  {
    s + [x]
  }

  function Take(s: seq<int>): seq<int>
    requires |s| >= 2
  {
    s[..|s| - 1]
  }

  ghost predicate PegSafe(s: seq<int>)
  {
    && |s| >= 1
    && (forall i :: 0 <= i < |s| - 1 ==> PTop(s) <= s[i])
  }

  // A counter stack: every entry is one more than the entry just below it. Up pushes PTop + 1;
  // Take pops. CSafe: the top is one more than the entry just below it.
  function Up(s: seq<int>): seq<int>
    requires |s| >= 1
  {
    s + [PTop(s) + 1]
  }

  ghost predicate CSafe(s: seq<int>)
  {
    && |s| >= 1
    && (|s| >= 2 ==> PTop(s) == s[|s| - 2] + 1)
  }

  // ==== Part R ===============================================================================

  // R1 · a two-binder forall `forall i, j :: 0 <= i < j < |s| ==> P(s[i], s[j])` changes the
  // CONTEXT: one fact relates EVERY pair, so after Take the new top (the old s[|s| - 2]) is
  // already known to relate to every plate below it. PegSafe alone speaks about the top only:
  // it is true in every reachable state but not inductive, because Take exposes a plate whose
  // relation to the deeper ones was never recorded (R1_Gap). Put keeps PegSafe without help.
  ghost predicate R1_Inv(s: seq<int>)
  {
    && PegSafe(s)
    && (forall i, j :: 0 <= i < j < |s| ==> s[j] <= s[i])    // ◀ R1
  }

  lemma R1_PutKeeps(s: seq<int>, x: int)
    requires R1_Inv(s) && x <= PTop(s)
    ensures R1_Inv(Put(s, x))
  {}

  lemma R1_TakeKeeps(s: seq<int>)
    requires R1_Inv(s) && |s| >= 2
    ensures R1_Inv(Take(s))
  {
    // ? assert PTop(Take(s)) == s[|s| - 2];
  }

  lemma R1_Gap(s: seq<int>)
    requires PegSafe(s) && |s| >= 3
  {
    // ? assert s[|s| - 1] <= s[0];
    // ? assert s[|s| - 2] <= s[0];
  }

  // R2 · an adjacent-pair forall `forall j :: 0 < j < |s| ==> P(s[j - 1], s[j])` changes the
  // CONTEXT: it relates each entry to the one just below it, and to nothing else. When the
  // safety property compares the top with the entry just below it (CSafe), generalize to every
  // ADJACENT pair: a pop leaves adjacent pairs adjacent. Generalizing further, to every pair,
  // states something false: [5] -> Up -> Up reaches [5, 6, 7], where 7 is not 5 + 1 (the
  // R2_TooFar probe). A conjunct that is false in a reachable state can never be inductive.
  ghost predicate R2_Inv(s: seq<int>)
  {
    && CSafe(s)
    && (forall j :: 0 < j < |s| ==> s[j] == s[j - 1] + 1)    // ◀ R2
  }

  ghost predicate AllPairs(s: seq<int>)
  {
    forall i, j :: 0 <= i < j < |s| ==> s[j] == s[i] + 1
  }

  lemma R2_UpKeeps(s: seq<int>)
    requires R2_Inv(s)
    ensures R2_Inv(Up(s))
  {
    // ? assert AllPairs(Up(s));
  }

  lemma R2_TakeKeeps(s: seq<int>)
    requires R2_Inv(s) && |s| >= 2
    ensures R2_Inv(Take(s))
  {}

  lemma R2_TooFar()
  {
    // ? assert AllPairs([5, 6, 7]);
  }

  // R3 · set operators `a * b` (intersection), `a - b` (difference), `a <= b` (subset) and
  // `a * b == {}` (disjoint) change the CONTEXT with no step: the verifier compares sets member
  // by member. "Disjoint or contained", `a * b == {} || b <= a`, rules out exactly a partial
  // overlap. Splitting a set b by a filter t gives two disjoint halves, each inside b.
  lemma R3_Sets(a: set<int>, b: set<int>, t: set<int>)
    requires b <= a
  {
    // ? assert b * t <= a && b - t <= a;
    // ? assert (b * t) * (b - t) == {};
    // ? assert (b * t) + (b - t) == b;
    // ? assert {1, 2} * {2, 3} == {} || {2, 3} <= {1, 2};
  }

  // R4 · `s[|s| - 1 := x] + [y, z]` (replace the top, then push two) changes the CONTEXT: its
  // length, every index and every prefix are known with no step. So a lemma about a step that
  // rewrites the top and pushes entries usually needs no body once the invariant is right.
  lemma R4_ReplacePush(s: seq<int>, x: int, y: int, z: int)
    requires |s| >= 1
  {
    var r := s[|s| - 1 := x] + [y, z];
    // ? assert |r| == |s| + 2;
    // ? assert r[|s| - 1] == x && r[|s|] == y && r[|s| + 1] == z;
    // ? assert forall k :: 0 <= k < |s| - 1 ==> r[k] == s[k];
    // ? assert r[..|r| - 1] == s[|s| - 1 := x] + [y];
  }

  // ==== Part W ===============================================================================

  // W1 · R1–R4 on a peg of coloured plates. CPSafe speaks about the top only: it is no wider
  // than any plate below it (R1's kind of line), its colour differs from the plate just below
  // it (R2's kind), and it is sound, not cracked (a line about the top alone). Put adds a sound,
  // narrower plate of the other colour; Take pops; Shave cuts the top plate down by d and puts a
  // sound plate of the other colour, d narrower again, on it (R4). The invariant states each
  // line for every position it can reach the top from, then the safety lemma recovers CPSafe.
  datatype Plate = Plate(w: int, red: bool, sound: bool)

  function CTop(s: seq<Plate>): Plate
    requires |s| >= 1
  {
    s[|s| - 1]
  }

  function CPut(s: seq<Plate>, p: Plate): seq<Plate>
    requires |s| >= 1 && p.w <= CTop(s).w && p.red != CTop(s).red && p.sound
  {
    s + [p]
  }

  function CTake(s: seq<Plate>): seq<Plate>
    requires |s| >= 2
  {
    s[..|s| - 1]
  }

  function Shave(s: seq<Plate>, d: nat): seq<Plate>
    requires |s| >= 1
  {
    var p := CTop(s);
    s[|s| - 1 := p.(w := p.w - d)] + [Plate(p.w - 2 * d, !p.red, true)]
  }

  ghost predicate CPSafe(s: seq<Plate>)
  {
    && |s| >= 1
    && (forall i :: 0 <= i < |s| - 1 ==> CTop(s).w <= s[i].w)
    && (|s| >= 2 ==> CTop(s).red != s[|s| - 2].red)
    && CTop(s).sound
  }

  ghost predicate W1_Inv(s: seq<Plate>)
  {
    && |s| >= 1
    && (forall i, j :: 0 <= i < j < |s| ==> s[j].w <= s[i].w)    // ◀ W1
    && (forall j :: 0 < j < |s| ==> s[j].red != s[j - 1].red)    // ◀ W1
    && (forall i :: 0 <= i < |s| ==> s[i].sound)                 // ◀ W1
  }

  lemma W1_Safe(s: seq<Plate>)
    requires W1_Inv(s)
    ensures CPSafe(s)
  {}

  lemma W1_Gap(s: seq<Plate>)
    requires CPSafe(s) && |s| >= 2
  {
    // ? assert CTop(CTake(s)).sound;
  }

  lemma W1_PutKeeps(s: seq<Plate>, p: Plate)
    requires W1_Inv(s) && p.w <= CTop(s).w && p.red != CTop(s).red && p.sound
    ensures W1_Inv(CPut(s, p))
  {}

  lemma W1_TakeKeeps(s: seq<Plate>)
    requires W1_Inv(s) && |s| >= 2
    ensures W1_Inv(CTake(s))
  {}

  lemma W1_ShaveKeeps(s: seq<Plate>, d: nat)
    requires W1_Inv(s)
    ensures W1_Inv(Shave(s, d))
  {
    // ? assert forall i, j :: 0 <= i < j < |Shave(s, d)| ==> Shave(s, d)[j].red != Shave(s, d)[i].red;
  }
}
