/* Guide for M163 (A two-cycle rules out conflict serializability).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/14_transactions_and_recovery/M163_two_cycle_not_conflict_serializable/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M163` runs every experiment and
    prints what it says. To try a SKELETON checkpoint, copy problem.dfy, edit the copy and run
    `tools/check-file <copy>` on it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (numbers, not operations).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, sequences, tuples, set comprehensions as in
M161).
*/
module M163Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // s and u are sequences of numbers. Vals(s) is the set of values in s, and Lasts(s) the set of
  // their last decimal digits. Steps(s) is the set of pairs (s[i], s[j]) of two DIFFERENT values
  // with i < j: an earlier value, then a later one. Grouped(s) says equal values sit together:
  // no other value sits between two equal ones. Row is a literal sequence. All are ghost.
  ghost function Vals(s: seq<int>): set<int> {
    set a | 0 <= a < |s| :: s[a]
  }

  ghost function Lasts(s: seq<int>): set<int> {
    set a | 0 <= a < |s| :: s[a] % 10
  }

  ghost function Steps(s: seq<int>): set<(int, int)> {
    set i, j | 0 <= i < j < |s| && s[i] != s[j] :: (s[i], s[j])
  }

  ghost predicate Grouped(s: seq<int>) {
    forall i, j, l :: 0 <= i < j < l < |s| && s[i] == s[l] ==> s[j] == s[i]
  }

  const Row: seq<int> := [3, 14, 25]

  // ==== Part R ===============================================================================

  // R1 · `var i, j :| P(i, j);` (assign such that) changes the CONTEXT. A known membership in a set
  // comprehension, `(x, y) in Steps(s)`, says "some positions i < j produce (x, y)" but gives them
  // no names. `:|` names them: its goal is that such i, j exist (here the membership gives it), and
  // afterwards P(i, j) is known and nothing else about i and j. With names, later lines can write
  // terms such as s[i]. Asking for positions that are not known to exist fails ("cannot establish
  // the existence of LHS values that satisfy the such-that predicate"). R1 has no step to toggle:
  // its experiments are the probes. Commenting out the `requires` also works as one: then the
  // `:|` itself fails with that message, since nothing says such positions exist.
  lemma R1_name(s: seq<int>, x: int, y: int)
    requires (x, y) in Steps(s)
  {
    var i, j :| 0 <= i < j < |s| && s[i] != s[j] && (s[i], s[j]) == (x, y);
    // ? assert s[i] == x && s[j] == y;
    // ? assert i + 1 == j;
    // ? var k :| 0 <= k < |s| && s[k] == x + y;
    // ? var m, n :| 0 <= m < n < |s| && (s[m], s[n]) == (y, x);
  }

  // R2 · `assert t in A;` before using a known equality `A == B` changes the CONTEXT. The verifier
  // uses a set equality only at members that are mentioned: `Vals(s) == Vals(u)` says nothing
  // about s[a] until some line writes `s[a] in Vals(s)` (or `in Vals(u)`). After the mention it
  // knows s[a] is in Vals(u), so some position b of u holds it.
  lemma R2_mention(s: seq<int>, u: seq<int>, a: nat)
    requires a < |s|
    requires Vals(s) == Vals(u)
    ensures exists b :: 0 <= b < |u| && u[b] == s[a]
  {
    // ? assert exists b :: 0 <= b < |u| && u[b] == s[a];
    // ? assert s[a] in Vals(u);
    assert s[a] in Vals(s);                                                  // ◀ R2
  }

  // R3 · a goal `!P` changes the GOAL: the verifier proves it by contradiction on its own. It
  // assumes P and looks for a contradiction, using P's quantifier at the terms it already has.
  // Here P is Grouped(s), and the terms are the four positions: x at p and q2, y at q and p2,
  // with p < q and p2 < q2. Either p2 < p (y x y at p2, p, q) or p < p2 (x y x at p, p2, q2)
  // breaks Grouped, and the verifier finds both cases by itself. The step that matters is x != y:
  // without it nothing breaks. `if P { … }` around the proof is allowed but adds nothing.
  lemma R3_refute(s: seq<int>, p: nat, q: nat, p2: nat, q2: nat)
    requires p < q < |s| && p2 < q2 < |s|
    requires s[p] == s[q2] && s[q] == s[p2]
    requires s[p] != s[q]                                                    // ◀ R3
    ensures !Grouped(s)
  {
    // ? assert Grouped(s) ==> false;
    // ? assert false;
    // ? if Grouped(s) { assert false; }
    // ? assert p2 < p ==> !Grouped(s);
  }

  // R4 · `assert Row[1] == 14;` on a literal sequence changes the CONTEXT. A membership in a
  // comprehension over a literal, `14 in Vals(Row)`, is not found by itself: the verifier never
  // invents the position. Naming it (any fact that mentions Row[1]) is enough. Positions not
  // mentioned stay unknown.
  lemma R4_row()
    ensures 14 in Vals(Row)
  {
    // ? assert 14 in Vals(Row);
    assert Row[1] == 14;                                                     // ◀ R4
    // ? assert 3 in Vals(Row);
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: carry a fact across a set equality. From d in Lasts(s), name the position a
  // whose value ends in d (R1); mention s[a] as a member of Vals(s) (R2). The verifier then knows
  // s[a] is in Vals(u), finds a position of u holding it, and so d in Lasts(u).
  lemma W1_transfer(s: seq<int>, u: seq<int>, d: int)
    requires d in Lasts(s)
    requires Vals(s) == Vals(u)
    ensures d in Lasts(u)
  {
    var a :| 0 <= a < |s| && s[a] % 10 == d;
    // ? assert d in Lasts(u);
    assert s[a] in Vals(s);                                                  // ◀ W1
  }

  // W2 · R4 + a lemma call: call W1_transfer on the literal Row. Its `requires` become goals at the
  // call, and `4 in Lasts(Row)` needs the position of 14 mentioned first (R4). A call at a digit
  // whose position is not mentioned (5, from 25 at position 2) fails at its `requires`.
  lemma W2_row(u: seq<int>)
    requires Vals(Row) == Vals(u)
    ensures 4 in Lasts(u)
  {
    assert Row[1] == 14;                                                     // ◀ W2
    // ? W1_transfer(Row, u, 5);
    W1_transfer(Row, u, 4);
  }
}
