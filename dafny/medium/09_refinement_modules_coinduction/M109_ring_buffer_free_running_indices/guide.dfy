/* Guide for M109 (Descriptor ring with free-running indices).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/09_refinement_modules_coinduction/M109_ring_buffer_free_running_indices/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M109` runs every experiment and prints what it says.
    To try a design of your own on a scratch copy of a file:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a flight recorder, no queue).
Assumed: E102 (abstract module, refines, bodiless functions, abstraction function) and Dafny
basics (datatypes, sequences, functions, lemmas, `requires`/`ensures`).
*/
module M109Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A stack of at most Depth ints. StackSpec is its interface: Abs(s) is the stack s stands for
  // (bottom first), Inv(s) its invariant, Empty, Push and Peek (the top value) its operations.
  // CellStack refines it with Depth = 3 cells and a counter top of the cells in use. Window and
  // Rot3 are two small functions that build sequences.

  // ==== Part R ===============================================================================

  // R1 · `const Depth: nat` in an abstract module, refined by `const Depth: nat := 3`, changes the
  // CONTEXT. In StackSpec the constant has a type and nothing else: a lemma there that needs a
  // bound on it takes the bound as a requires, and only that bound is known. In CellStack,
  // Depth == 3 is known everywhere, and every inherited lemma is checked again with that value.
  // Without the `:= 3` (the second step) Depth is as unknown in CellStack as in StackSpec.
  abstract module StackSpec {
    const Depth: nat

    type S

    ghost predicate Inv(s: S)

    ghost function Abs(s: S): seq<int>

    function Empty(): S
      ensures Inv(Empty()) && Abs(Empty()) == []

    function Push(s: S, x: int): S
      requires Inv(s) && |Abs(s)| < Depth
      ensures Inv(Push(s, x)) && Abs(Push(s, x)) == Abs(s) + [x]

    function Peek(s: S): int
      requires Inv(s) && |Abs(s)| > 0
      ensures Peek(s) == Abs(s)[|Abs(s)| - 1]

    lemma R1_two_pushes(x: int, y: int)
      requires Depth >= 2                           // ◀ R1
      ensures Peek(Push(Push(Empty(), x), y)) == y
    {
      // ? assert Depth > 2;
    }
  }

  module CellStack refines StackSpec {
    const Depth: nat := 3                           // ◀ R1

    datatype Cells = Cells(cells: seq<int>, top: nat)

    type S = Cells

    // R2 · a data invariant written one conjunct per line, `&& A` `&& B`, changes the GOAL LIST of
    // every operation: each ensures Inv(…) asks for every conjunct, and each requires Inv(…) gives
    // every conjunct to the body. Each conjunct is there because some obligation needs it.
    // Commenting one line out shows which: the errors appear where that fact was used.
    ghost predicate Inv(s: S)
    {
      && |s.cells| == Depth                         // ◀ R2
      && s.top <= Depth                             // ◀ R2
    }

    // R3 · a total abstraction function, `if !Inv(s) then [] else …`, changes the GOAL LIST. Abs
    // has no requires in StackSpec and a refining function cannot add one, so its body is checked
    // on EVERY Cells value, including those that break Inv. The guard gives the real definition
    // the context Inv(s); every other value gets an arbitrary answer, [], that no contract ever
    // sees (each one requires Inv). The lambda's `requires` bounds i, since a lambda body is
    // checked for every int i (R4).
    ghost function Abs(s: S): seq<int>
    {
      if !Inv(s) then [] else                       // ◀ R3
      seq(s.top, i requires 0 <= i < s.top => s.cells[i])
    }

    function Empty(): S { Cells([0, 0, 0], 0) }

    function Push(s: S, x: int): S { Cells(s.cells[s.top := x], s.top + 1) }

    function Peek(s: S): int { s.cells[s.top - 1] }

    lemma R1_value(s: S)
      requires Inv(s)
      ensures |s.cells| == 3
    {
      // ? assert Depth == 3;
    }
  }

  // R4 · `seq(n, i => e)` changes the CONTEXT: the result has length n, and its element i is e at
  // that i, for every i in 0 .. n - 1 (R4_span's two ensures hold with an empty body). The length
  // must be known to be >= 0: Span requires lo <= hi for its length hi - lo, and R4_span's step
  // gives that fact to the calls in its ensures. The lambda body is checked on its own, for EVERY
  // int i, not only for 0 .. n - 1: the probe Prefix shows that c[i] in it is out of range even
  // though n <= |c|. (CellStack bounds i with a lambda requires; the exercise's slot index needs
  // no bound, R5.)
  function Span(lo: int, hi: int): seq<int>
    requires lo <= hi
  {
    seq(hi - lo, i => lo + i)
  }

  // ? function Prefix(c: seq<int>, n: nat): seq<int> requires n <= |c| { seq(n, i => c[i]) }

  lemma R4_span(lo: int, hi: int)
    requires lo <= hi                               // ◀ R4
    ensures |Span(lo, hi)| == hi - lo
    ensures forall k :: 0 <= k < hi - lo ==> Span(lo, hi)[k] == lo + k
  {
    // ? assert Span(2, 5)[1] == 3;
    // ? assert Span(2, 5) == [2, 3, 4];
    // ? assert Span(2, 5)[0] == 0;
  }

  // R5 · a slot index `(k + i) % 3` changes the GOAL: an index modulo a literal is in 0 .. 2 for
  // EVERY int, negative ones too (Dafny's % is Euclidean), so the lambda below needs no requires.
  // Only the length of c must be known. The verifier also knows by itself that two counters
  // less than 3 apart land in different slots, so writing one slot leaves the other.
  function Rot3(c: seq<int>, k: int): seq<int>
    requires |c| == 3                               // ◀ R5
  {
    seq(3, i => c[(k + i) % 3])
  }

  lemma R5_slots(c: seq<int>, a: nat, b: nat)
    requires |c| == 3
    requires a < b < a + 3
    ensures Rot3(c, 1)[2] == c[0]
  {
    // ? assert Rot3(c, -1)[0] == c[2];
    // ? assert a % 3 != b % 3;
    // ? assert c[b % 3 := 7][a % 3] == c[a % 3];
    // ? assert (a + 3) % 3 == a % 3;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3 + R5: a flight recorder keeps the newest Keep readings. RecorderSpec says
  // what it stands for: Abs(r) is the readings held, oldest first, and Record adds x and keeps the
  // newest Keep. Recorder3 stores Keep = 3 cells and ONE free-running counter w (the number of
  // readings ever recorded, never wrapped): reading number n (from 0) sits in cell n % 3, and
  // the readings held are the last Held(w) of them, numbers w - Held(w) up to w - 1. Inv is one
  // fact, the cell count. Abs is guarded by it (R3) and built with seq (R5: no lambda requires).
  // Record writes cell w % 3, which holds the oldest reading once the recorder is full: the
  // probes in W1_full show that the oldest held reading is in that cell, not in cell 0.
  abstract module RecorderSpec {
    const Keep: nat

    type R

    ghost predicate Inv(r: R)

    ghost function Abs(r: R): seq<int>

    ghost function Newest(s: seq<int>): seq<int>
    {
      if |s| <= Keep then s else s[|s| - Keep..]
    }

    function Start(): R
      ensures Inv(Start()) && Abs(Start()) == []

    function Record(r: R, x: int): R
      requires Inv(r)
      ensures Inv(Record(r, x)) && Abs(Record(r, x)) == Newest(Abs(r) + [x])
  }

  module Recorder3 refines RecorderSpec {
    const Keep: nat := 3

    datatype Rec = Rec(cells: seq<int>, w: nat)

    type R = Rec

    function Held(w: nat): nat { if w < Keep then w else Keep }

    ghost predicate Inv(r: R)
    {
      |r.cells| == Keep
    }

    ghost function Abs(r: R): seq<int>
    {
      if !Inv(r) then [] else                       // ◀ W1
      seq(Held(r.w), i => r.cells[(r.w - Held(r.w) + i) % Keep])
    }

    function Start(): R { Rec([0, 0, 0], 0) }

    function Record(r: R, x: int): R { Rec(r.cells[r.w % Keep := x], r.w + 1) }

    lemma W1_full(r: R)
      requires Inv(r) && r.w >= Keep
      ensures |Abs(r)| == 3
    {
      // ? assert Abs(r)[0] == r.cells[r.w % 3];
      // ? assert Abs(r)[2] == r.cells[(r.w - 1) % 3];
      // ? assert Abs(r)[0] == r.cells[0];
    }
  }
}
