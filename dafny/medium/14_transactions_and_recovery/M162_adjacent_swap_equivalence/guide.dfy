/* Guide for M162 (Swapping non-conflicting neighbours).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/14_transactions_and_recovery/M162_adjacent_swap_equivalence/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M162` runs every experiment and
    prints what it says. To try a SKELETON checkpoint, copy problem.dfy, edit the copy and run
    `tools/check-file <copy>` on it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a counter and bins, not
operations).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, `if`, sequences and slices, maps,
tuples), and a lemma that calls itself on a smaller argument (an induction).
*/
module M162Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A counter starts at y and runs through a sequence s of numbers, front to back, adding each
  // one. Run(y, s) is its value at the end. It is STATE-PASSING: the state y is handed on, so
  // Run(y, s) is Run(y + s[0], s[1..]), the rest of s run from the next state.
  function Run(y: int, s: seq<int>): int
    decreases |s|
  {
    if |s| == 0 then y else Run(y + s[0], s[1..])
  }

  // Marks(y, s): someone looks at the counter at every 0 of s. Marks is the list of values they
  // see, in order. Like Run it is state-passing: what the rest of s shows depends on the state the
  // first element left.
  function Marks(y: int, s: seq<int>): seq<int>
    decreases |s|
  {
    if |s| == 0 then [] else (if s[0] == 0 then [y] else []) + Marks(y + s[0], s[1..])
  }

  // Bins: m maps a bin number to its contents. Put(m, e) stores e.1 in bin e.0, except that
  // e.1 == 0 means "leave the bins alone". Fill(m, s) runs the Puts of s front to back,
  // state-passing like Run, with the bins as the state.
  function Put(m: map<nat, int>, e: (nat, int)): map<nat, int> {
    if e.1 == 0 then m else m[e.0 := e.1]
  }

  function Fill(m: map<nat, int>, s: seq<(nat, int)>): map<nat, int>
    decreases |s|
  {
    if |s| == 0 then m else Fill(Put(m, s[0]), s[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · `decreases |s|` on a state-passing function changes the GOAL LIST. With no decreases,
  // Dafny measures a recursive call by the parameters in order, first parameter first. Here the
  // first one is the state, and the call changes it (to the larger of y and s[0]), so the
  // default measure does not go down. `decreases |s|` measures by the sequence alone, which the
  // call shortens to s[1..]. A lemma that inducts over such a function needs the same clause.
  // Peak(y, s) is the largest of y and the elements of s.
  function R1_Peak(y: int, s: seq<int>): int
    decreases |s|                                                         // ◀ R1
  {
    if |s| == 0 then y else R1_Peak(if s[0] > y then s[0] else y, s[1..])
  }

  // R2 · an append lemma for a state-passing function, by induction on the FIRST part p, changes
  // the CONTEXT of each branch. Three steps:
  //   - p empty: `assert p + q == q;` (the verifier does not simplify [] + q by itself);
  //   - p not empty: `assert (p + q)[1..] == p[1..] + q;` lets Run(y, p + q) unfold one element,
  //     to Run(y + p[0], p[1..] + q);
  //   - the recursive call at the NEXT STATE y + p[0] and the shorter p[1..] is the induction
  //     hypothesis (the call must pass the state that the first element left, not y).
  // {:induction false} keeps Dafny from inducting by itself, so each step shows its error.
  lemma {:induction false} R2_RunAppend(y: int, p: seq<int>, q: seq<int>)
    ensures Run(y, p + q) == Run(Run(y, p), q)
    decreases |p|
  {
    if |p| == 0 {
      assert p + q == q;                                                  // ◀ R2
    } else {
      // ? assert Run(y, p + q) == Run(y + p[0], p[1..] + q);
      assert (p + q)[1..] == p[1..] + q;                                  // ◀ R2
      R2_RunAppend(y + p[0], p[1..], q);                                  // ◀ R2
      // ? assert Run(y, p) == Run(y + p[0], p[1..]);
    }
  }

  // R3 · `assert s == x + (u + r);` (splitting a sequence into named parts) changes the CONTEXT:
  // afterwards s and the concatenation are the same value, so a fact about Run(y, x + (u + r))
  // (from a lemma call) is a fact about Run(y, s). The two-part split s[..i] + s[i..] is known by
  // itself; a split into three parts, with the middle part written out element by element, is not.
  lemma R3_split(y: int, s: seq<int>, i: nat)
    requires i + 1 < |s|
    ensures Run(y, s) == Run(Run(y, s[..i]), [s[i], s[i + 1]] + s[i + 2..])
  {
    // ? assert s == s[..i] + s[i..];
    assert s == s[..i] + ([s[i], s[i + 1]] + s[i + 2..]);                 // ◀ R3
    R2_RunAppend(y, s[..i], [s[i], s[i + 1]] + s[i + 2..]);
  }

  // R4 · `assert m[j := u][k := w] == m[k := w][j := u];` (two map updates at different keys)
  // changes the CONTEXT. The verifier proves the two maps equal key by key once asked, but it
  // does not compare two states by itself: without the assert, Fill run from one state and Fill
  // run from the other are unrelated values. After it, every function of one state is that
  // function of the other.
  lemma R4_commute(m: map<nat, int>, j: nat, u: int, k: nat, w: int, s: seq<(nat, int)>)
    requires j != k
    ensures Fill(m[j := u][k := w], s) == Fill(m[k := w][j := u], s)
  {
    // ? assert m[j := u][k := w][j] == u;
    assert m[j := u][k := w] == m[k := w][j := u];                        // ◀ R4
  }

  // R5 · `forall y ensures Q(y) { … }` (a forall statement) changes the GOAL: to prove an
  // `ensures forall y :: Q(y)`, prove Q(y) for an arbitrary y inside the block, where lemma calls
  // AT y are allowed. The block may hold several calls. Afterwards forall y :: Q(y) is known, and
  // the verifier uses it at any value (the probe after it).
  lemma R5_all(s: seq<int>)
    ensures forall y :: Run(y, s + s) == Run(Run(y, s), s) && Run(y, s + [0]) == Run(y, s)
  {
    forall y ensures Run(y, s + s) == Run(Run(y, s), s) && Run(y, s + [0]) == Run(y, s) {
      R2_RunAppend(y, s, s);                                              // ◀ R5
      R2_RunAppend(y, s, [0]);                                            // ◀ R5
    }
    // ? assert Run(5, s + [0]) == Run(5, s);
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 on an output function: what the whole of p + q shows is what p shows, then what q
  // shows when it starts in the state that p ENDS in, Run(y, p). The same three steps as R2;
  // Marks(y, p) unfolds one element by itself (the probe).
  lemma {:induction false} W1_MarksAppend(y: int, p: seq<int>, q: seq<int>)
    ensures Marks(y, p + q) == Marks(y, p) + Marks(Run(y, p), q)
    decreases |p|
  {
    if |p| == 0 {
      assert p + q == q;                                                  // ◀ W1
    } else {
      assert (p + q)[1..] == p[1..] + q;                                  // ◀ W1
      W1_MarksAppend(y + p[0], p[1..], q);                                // ◀ W1
      // ? assert Marks(y, p) == (if p[0] == 0 then [y] else []) + Marks(y + p[0], p[1..]);
    }
  }

  // W2 · R4 for a step function with an `if`, inside a state-passing run: two neighbouring Puts
  // commute when they do not clash, that is, when they hit different bins or one of them leaves
  // the bins alone. Fill(m, [e1, e2] + r) unfolds the two Puts by itself (the probe); then one
  // assert that the two states are equal, at the level of Put, finishes it: the verifier splits
  // Put's `if` cases by itself. Without the requires the states can differ (both store into the
  // same bin), and the assert fails.
  lemma W2_commute(m: map<nat, int>, e1: (nat, int), e2: (nat, int), r: seq<(nat, int)>)
    requires e1.0 != e2.0 || e1.1 == 0 || e2.1 == 0                      // ◀ W2
    ensures Fill(m, [e1, e2] + r) == Fill(m, [e2, e1] + r)
  {
    // ? assert Fill(m, [e1, e2] + r) == Fill(Put(Put(m, e1), e2), r);
    assert Put(Put(m, e1), e2) == Put(Put(m, e2), e1);                    // ◀ W2
  }
}
