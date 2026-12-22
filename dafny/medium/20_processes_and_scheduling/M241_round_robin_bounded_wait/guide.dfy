/* Guide for M241 (Round-robin bounded waiting).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/20_processes_and_scheduling/M241_round_robin_bounded_wait/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M241` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a lift, not a run queue).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes and `match`, sequences
and slices `s[..k]`).
*/
module M241Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Sum(s): the sum of s, peeling off the FIRST element. Fast(s, acc): the same sum the way a loop
  // computes it, with an accumulator: add s[0] to acc, then go on with s[1..].
  function Sum(s: seq<int>): int { if |s| == 0 then 0 else s[0] + Sum(s[1..]) }

  function Fast(s: seq<int>, acc: int): int { if |s| == 0 then acc else Fast(s[1..], acc + s[0]) }

  // A text editor. A key is Type(c) (append character c) or Erase (delete the last character, if
  // there is one). Text(s, ks): the text after the keys ks, starting from s. Erases(ks): how many
  // Erase keys ks has. Both peel off the LAST key, the way a key log grows.
  datatype Key = Type(c: int) | Erase

  function Text(s: seq<int>, ks: seq<Key>): seq<int>
  {
    if |ks| == 0 then s
    else
      var t := Text(s, ks[..|ks| - 1]);
      match ks[|ks| - 1]
      case Type(c) => t + [c]
      case Erase => if |t| == 0 then t else t[..|t| - 1]
  }

  function Erases(ks: seq<Key>): nat
  {
    if |ks| == 0 then 0 else Erases(ks[..|ks| - 1]) + (if ks[|ks| - 1] == Erase then 1 else 0)
  }

  // A lift in a building with no lowest floor (floors are ints). A move is Up or Down.
  // Floor(f, ms): the floor after the moves ms, starting at floor f. Ups(ms), Downs(ms): how many
  // moves go up, down. All three peel off the LAST move.
  datatype Move = Up | Down

  function Floor(f: int, ms: seq<Move>): int
  {
    if |ms| == 0 then f else Floor(f, ms[..|ms| - 1]) + (if ms[|ms| - 1] == Up then 1 else -1)
  }

  function Ups(ms: seq<Move>): nat
  {
    if |ms| == 0 then 0 else Ups(ms[..|ms| - 1]) + (if ms[|ms| - 1] == Up then 1 else 0)
  }

  function Downs(ms: seq<Move>): nat
  {
    if |ms| == 0 then 0 else Downs(ms[..|ms| - 1]) + (if ms[|ms| - 1] == Down then 1 else 0)
  }

  // ==== Part R ===============================================================================

  // R1 · a `requires` that makes the statement's own indexes legal changes the GOAL LIST. Before
  // proving a lemma, Dafny checks that its statement makes sense: every index in a `requires` or
  // `ensures` must be in range, using the `requires` (and the `ensures` above it). Without the
  // bound on j, the statement itself is rejected ("index out of range"), and it is also false.
  lemma R1_twice(s: seq<int>, j: int)
    requires 0 <= j < |s|                       // ◀ R1
    ensures (s + s)[j + |s|] == s[j]
  {
    // ? assert (s + s)[j] == s[j];
  }

  // R2 · two `ensures`, the first guarding the second, change the GOAL LIST. Dafny checks the
  // ensures in order, each with the ones above it known, so a length fact written first makes the
  // index in the next one legal. It is proved too, and automatic induction (R3) then has it for
  // the shorter key log as well. The lemma: typing never moves the characters already there.
  lemma R2_keep(s: seq<int>, ks: seq<Key>, j: int)
    requires Erases(ks) == 0 && 0 <= j < |s|
    ensures j < |Text(s, ks)|                   // ◀ R2
    ensures Text(s, ks)[j] == s[j]
  {
  }

  // R3 · induction on the LAST element changes the CONTEXT. A function that peels off the last
  // element unfolds one level by itself (the probe), but the lemma's statement for the shorter
  // log ks[..|ks| - 1] is a fact only after a call: the induction hypothesis. Dafny makes that
  // call by itself (automatic induction), which is why R2's body is empty. Here it is switched off
  // with {:induction false}, so the call is the step.
  lemma {:induction false} R3_grow(s: seq<int>, ks: seq<Key>)
    requires Erases(ks) == 0
    ensures |Text(s, ks)| == |s| + |ks|
  {
    // ? assert |ks| > 0 ==> |Text(s, ks)| == |Text(s, ks[..|ks| - 1])| + 1;
    if |ks| > 0 { R3_grow(s, ks[..|ks| - 1]); }     // ◀ R3
  }

  // R4 · generalizing, then calling the general lemma, changes the CONTEXT. R4_fast cannot be
  // proved by induction as it stands: Fast(s, 0) goes on as Fast(s[1..], s[0]) (the probe), a
  // run that does not start from 0, and R4_fast at s[1..] says nothing about it. The general
  // R4_acc, for every acc, is inductive: its empty body verifies by automatic induction. The call
  // R4_acc(s, 0) adds its ensures at acc = 0, which is R4_fast's.
  lemma R4_acc(s: seq<int>, acc: int)
    ensures Fast(s, acc) == acc + Sum(s)
  {
  }

  lemma R4_fast(s: seq<int>)
    ensures Fast(s, 0) == Sum(s)
  {
    // ? assert |s| > 0 ==> Fast(s, 0) == Fast(s[1..], s[0]);
    R4_acc(s, 0);                                   // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R4: a lift whose moves balance (as many Ups as Downs) is back where it started.
  // That is not inductive: a balanced log's shorter log is not balanced (the probe), so the
  // statement for it does not apply. The general fact, the floor after ANY log, is inductive;
  // here it is written with {:induction false} and its induction call (R3), and the balanced
  // case is one call of it (R4). Unlike the exercise, nothing is indexed, so no bound is needed.
  lemma {:induction false} W1_floor(f: int, ms: seq<Move>)
    ensures Floor(f, ms) == f + Ups(ms) - Downs(ms)
  {
    if |ms| > 0 { W1_floor(f, ms[..|ms| - 1]); }    // ◀ W1
  }

  lemma W1_back(f: int, ms: seq<Move>)
    requires Ups(ms) == Downs(ms)
    ensures Floor(f, ms) == f
  {
    // ? assert |ms| > 0 ==> Ups(ms[..|ms| - 1]) == Downs(ms[..|ms| - 1]);
    W1_floor(f, ms);                                // ◀ W1
  }
}
