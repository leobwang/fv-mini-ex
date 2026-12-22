/* Guide for M281 (Sandpile toppling terminates: a concave potential).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/23_discrete_event_and_physics_simulation/M281_sandpile_toppling_terminates/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M281` runs every experiment and
    prints what it says (it needs all four files of the folder: if you moved solution.dfy away to
    avoid spoilers, put it back first).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (job lists of workers, no grains).
Assumed: Dafny basics (functions, lemmas, methods, `requires`/`ensures`, `while` loops with
invariants, sequences, slices and the update `s[i := x]`).
*/
module M281Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // SqTo(s, k) = the sum of the squares of the first k entries of s. Sq(s) = that of all entries.
  ghost function SqTo(s: seq<int>, k: nat): int
    requires k <= |s|
  {
    if k == 0 then 0 else SqTo(s, k - 1) + s[k - 1] * s[k - 1]
  }

  ghost function Sq(s: seq<int>): int { SqTo(s, |s|) }

  // What one changed entry does to the sum (proved here; R1, R2 and W1 use only SqUpd).
  lemma SqToUpd(s: seq<int>, p: nat, y: int, k: nat)
    requires p < |s| && k <= |s|
    ensures SqTo(s[p := y], k) == SqTo(s, k) + (if p < k then y * y - s[p] * s[p] else 0)
  {
    if k > 0 { SqToUpd(s, p, y, k - 1); }
  }

  lemma SqUpd(s: seq<int>, p: nat, y: int)
    requires p < |s|
    ensures Sq(s[p := y]) == Sq(s) + y * y - s[p] * s[p]
  {
    SqToUpd(s, p, y, |s|);
  }

  // Sweep(s, i): entry i becomes 0, and so does the entry after it, if there is one.
  function Sweep(s: seq<int>, i: int): seq<int>
    requires 0 <= i < |s|
  {
    var t := s[i := 0];
    if i + 1 < |s| then t[i + 1 := 0] else t
  }

  // Cups poured out of a jug, in order. Left(x, L): what is left of x litres after the cups L.
  // Fits(x, L): no cup took more than the jug held at that moment. Both peel off the LAST cup.
  ghost function Left(x: int, L: seq<int>): int
  {
    if L == [] then x else Left(x, L[..|L| - 1]) - L[|L| - 1]
  }

  ghost predicate Fits(x: int, L: seq<int>)
  {
    L == [] || (Fits(x, L[..|L| - 1]) && L[|L| - 1] <= Left(x, L[..|L| - 1]))
  }

  // ==== Part R ===============================================================================

  // R1 · one lemma call per update changes the CONTEXT. Sq is recursive, so the verifier does not
  // see what an update does to it. SqUpd says it for ONE update. For two updates in a row, name
  // the list in the middle and call SqUpd twice, each time on the list that this update starts
  // from. The verifier chains the two equations.
  lemma R1_two(s: seq<int>)
    requires |s| >= 2
    ensures Sq(s[0 := 3][1 := 4]) == Sq(s) - s[0] * s[0] - s[1] * s[1] + 25
  {
    var t := s[0 := 3];
    // ? assert Sq(t) == Sq(s) - s[0] * s[0] + 9;
    SqUpd(s, 0, 3);                                    // ◀ R1
    SqUpd(t, 1, 4);                                    // ◀ R1
  }

  // R2 · a lemma call under an `if` changes the CONTEXT on one branch. Sweep's second update
  // happens only when entry i + 1 exists. The call for it goes under the same condition: without
  // the `if`, its arguments are not valid. On the other path there is no second update, and
  // nothing to say.
  lemma R2_maybe(s: seq<int>, i: int)
    requires 0 <= i < |s|
    ensures Sq(Sweep(s, i)) <= Sq(s)
  {
    var t := s[i := 0];
    SqUpd(s, i, 0);                                    // ◀ R2
    // ? SqUpd(t, i + 1, 0);
    // ? SqUpd(t, i - 1, 0);
    if i + 1 < |s| { SqUpd(t, i + 1, 0); }             // ◀ R2
  }

  // R3 · a general lemma, then a call of it, changes the CONTEXT. Sq(s) is not recursive: it is
  // SqTo(s, k) at the one value k == |s|, so there is nothing to do induction on. A lemma about
  // every k has an induction: k - 1 is smaller, and SqTo unfolds one entry.
  // ({:induction false} turns off Dafny's automatic induction, which would make the call for us.)
  lemma {:induction false} R3_all(s: seq<int>, k: nat)
    requires k <= |s|
    ensures SqTo(s, k) >= 0
  {
    if k > 0 { R3_all(s, k - 1); }                     // ◀ R3
  }

  lemma R3_call(s: seq<int>)
    ensures Sq(s) >= 0
  {
    // ? assert Sq(s) >= 0;
    R3_all(s, |s|);                                    // ◀ R3
  }

  // R4 · `exists` as a condition, then `r :| P(r);` (assign such that). The condition is allowed in
  // compiled code because 0 <= i < |s| bounds i. `r :| P(r);` first is a GOAL: some r has P. The
  // condition supplies it. Then it changes the CONTEXT: P(r) is known, and nothing else about r.
  // When the condition is false, no i satisfies it. The same holds for a `while` condition: its
  // body starts with the `exists`, and after the loop the `exists` is false.
  method R4_find(s: seq<int>, lim: int) returns (r: int)
    ensures r == -1 ==> forall i :: 0 <= i < |s| ==> s[i] <= lim
    ensures r != -1 ==> 0 <= r < |s| && s[r] > lim
  {
    r := -1;
    if exists i :: 0 <= i < |s| && s[i] > lim {
      // ? r :| 0 <= r < |s| && s[r] > lim + 1;
      r :| 0 <= r < |s| && s[r] > lim;                 // ◀ R4
      // ? assert s[r] > lim;
      // ? assert forall i :: 0 <= i < r ==> s[i] <= lim;
    }
  }

  // R5 · `decreases e` on a loop changes the GOAL LIST. No measure can be read off an `exists`
  // condition, so Dafny asks for one. With `decreases Sq(s)` there are two goals per pass: the
  // measure gets smaller, and it was not negative before the pass. The measure may be ghost: it is
  // a potential, a number attached to the state only to prove that the loop stops. Both goals are
  // facts about a recursive function, so each needs a lemma call in the body. Write the clause
  // before the invariants: while a loop has no measure, Dafny does not report missing invariants.
  method R5_drain(s0: seq<int>) returns (s: seq<int>)
    ensures forall i :: 0 <= i < |s| ==> s[i] <= 0
  {
    s := s0;
    while exists i :: 0 <= i < |s| && s[i] > 0
      decreases Sq(s)                                  // ◀ R5
    {
      var i :| 0 <= i < |s| && s[i] > 0;
      SqUpd(s, i, s[i] - 1);                           // ◀ R5
      R3_call(s);                                      // ◀ R5
      s := s[i := s[i] - 1];
    }
  }

  // R6 · a log, and invariants that replay it, change the GOAL LIST. A log L of what the loop did
  // proves that it did only allowed things. The invariants say that replaying L from the start
  // gives the current state, and that every entry was allowed when it was made. Append at the END:
  // Left and Fits peel off the last cup, and (L + [3])[..|L|] == L is known, so they unfold to the
  // state before the pass with no step. A third invariant relates the length of L to the amount
  // used up.
  method R6_pour(x0: nat) returns (x: nat, L: seq<int>)
    ensures x == Left(x0, L)
    ensures Fits(x0, L)
    ensures x < 3 && 3 * |L| <= x0
  {
    x, L := x0, [];
    while x >= 3
      invariant x == Left(x0, L)                       // ◀ R6
      invariant Fits(x0, L)                            // ◀ R6
      invariant x + 3 * |L| == x0                      // ◀ R6
    {
      // ? assert Left(x0, L + [3]) == x - 3;
      // ? assert Left(x0, [3] + L) == x - 3;
      x, L := x - 3, L + [3];
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1: s[i] is the number of jobs of worker i. Worker i has at least 2 more jobs than worker
  // j. Moving one job from i to j lowers the sum of the squares by at least 2: with a and b jobs,
  // the change is (a - 1)² - a² + (b + 1)² - b² = 2 * (b - a) + 2 <= -2. SqUpd gives the two
  // squares, one call per update, and the verifier does the arithmetic.
  lemma W1_move(s: seq<int>, i: int, j: int)
    requires 0 <= i < |s| && 0 <= j < |s| && s[i] >= s[j] + 2
    ensures Sq(s[i := s[i] - 1][j := s[j] + 1]) <= Sq(s) - 2
  {
    var t := s[i := s[i] - 1];
    SqUpd(s, i, s[i] - 1);                             // ◀ W1
    SqUpd(t, j, s[j] + 1);                             // ◀ W1
    // ? assert t[j] == s[j];
  }

  // W2 · R3 + R4 + R5 + R6: move jobs until no worker has 2 more than another, and count the
  // moves. The potential Sq(s) proves that the loop stops. The same drop per pass, kept as an
  // invariant that adds up moves and potential, bounds the number of moves. The last call turns
  // that invariant into the bound: the potential that is left is not negative.
  method W2_level(s0: seq<int>) returns (s: seq<int>, moves: nat)
    ensures forall i, j :: 0 <= i < |s| && 0 <= j < |s| ==> s[i] <= s[j] + 1
    ensures 2 * moves <= Sq(s0)
  {
    s, moves := s0, 0;
    while exists i, j :: 0 <= i < |s| && 0 <= j < |s| && s[i] >= s[j] + 2
      invariant Sq(s) + 2 * moves <= Sq(s0)            // ◀ W2
      decreases Sq(s)                                  // ◀ W2
    {
      var i, j :| 0 <= i < |s| && 0 <= j < |s| && s[i] >= s[j] + 2;
      W1_move(s, i, j);                                // ◀ W2
      R3_all(s, |s|);                                  // ◀ W2
      s, moves := s[i := s[i] - 1][j := s[j] + 1], moves + 1;
    }
    // ? assert 2 * moves <= Sq(s0) - Sq(s);
    // ? assert 2 * moves <= Sq(s0);
    R3_call(s);                                        // ◀ W2
  }
}
