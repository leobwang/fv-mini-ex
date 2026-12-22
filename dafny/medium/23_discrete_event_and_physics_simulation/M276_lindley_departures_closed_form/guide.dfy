/* Guide for M276 (Replaying a single-server queue log: Lindley's recursion in closed form).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/23_discrete_event_and_physics_simulation/M276_lindley_departures_closed_form/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M276` runs every experiment and
    prints what it says (it needs all four files of the folder: if you moved solution.dfy away to
    avoid spoilers, put it back first).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (prices and sums, no jobs).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, `if`, loops with invariants,
sequences).
*/
module M276Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Low(s, k): the lowest of the prices s[0], …, s[k]. It is defined from Low(s, k - 1).
  ghost function Low(s: seq<int>, k: nat): int
    requires k < |s|
  {
    if k == 0 then s[0] else if s[k] < Low(s, k - 1) then s[k] else Low(s, k - 1)
  }

  // Price j was a new low when it came, and it is still the lowest price at k.
  ghost predicate LowSetAt(s: seq<int>, j: nat, k: nat)
    requires j <= k < |s|
  {
    (j == 0 || s[j] < Low(s, j - 1)) && Low(s, k) == s[j]
  }

  // Half(n, h): h is half of n, rounded down.
  ghost predicate Half(n: nat, h: nat) { n == 2 * h || n == 2 * h + 1 }

  function Lower(x: int, y: int): int { if x < y then x else y }

  // Side(x, y, i): side i (0 is x, 1 is y) is the one that Lower returns.
  ghost predicate Side(x: int, y: int, i: nat) { Lower(x, y) == (if i == 0 then x else y) }

  // Alt(s, k): the alternating sum s[k] - s[k-1] + s[k-2] - …, from s[k] down to s[0].
  ghost function Alt(s: seq<int>, k: nat): int
    requires k < |s|
  {
    if k == 0 then s[0] else s[k] - Alt(s, k - 1)
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive lemma call changes the CONTEXT: the lemma's ensures at k - 1, the induction
  // hypothesis, becomes known. The verifier unfolds Low(s, k) one level to Low(s, k - 1), and the
  // hypothesis speaks about exactly that term, for all j <= k - 1 at once. Only j == k is left,
  // and the definition gives it. ({:induction false} turns off Dafny's automatic induction, which
  // would make this call for us.)
  lemma {:induction false} R1_below(s: seq<int>, k: nat)
    requires k < |s|
    ensures forall j: nat :: j <= k ==> Low(s, k) <= s[j]
  {
    // ? assert Low(s, k) <= s[k];
    // ? assert k > 0 ==> Low(s, k) <= s[k - 1];
    if k > 0 { R1_below(s, k - 1); }                   // ◀ R1
  }

  // R2 · `i :| P(i);` (assign such that) turns a known `exists` into a name. It first asks for
  // `exists i :: P(i)` (a GOAL), then adds P(i) to the CONTEXT, and nothing else about i: not
  // which of the possible values it is. `var i: nat :| P(i);` declares i on the spot.
  lemma R2_name(s: seq<int>, v: int) returns (i: nat)
    requires exists j: nat :: j < |s| && s[j] == v
    ensures i < |s| && s[i] == v
  {
    i := 0;
    i :| i < |s| && s[i] == v;                         // ◀ R2
    // ? assert v in s;
    // ? assert i == 0;
  }

  // R3 · `assert P(t);` before an `exists h :: P(h)` goal changes the CONTEXT. The verifier never
  // invents a witness: it tries only the values t for which P(t) already occurs in the proof. When
  // P is a named predicate, the fact inside P is not enough (the first probe is known, and the
  // exists still fails): write the predicate itself, at the witness.
  lemma R3_witness(n: nat)
    ensures exists h: nat :: Half(n, h)
  {
    // ? assert n == 2 * (n / 2) || n == 2 * (n / 2) + 1;
    assert Half(n, n / 2);                             // ◀ R3
  }

  // R4 · `if c { … } else { … }` in a lemma changes the CONTEXT: c is known on one side, !c on the
  // other, so a function defined by if-then-else becomes one of its two arguments. Each side is
  // its own path to the end and proves the ensures by itself, so each side names its own witness.
  lemma R4_split(x: int, y: int)
    ensures exists i: nat :: i <= 1 && Side(x, y, i)
  {
    // ? assert Lower(x, y) == x;
    if x < y {
      // ? assert x == Lower(x, y);
      assert Side(x, y, 0);                            // ◀ R4
    } else {
      assert Side(x, y, 1);                            // ◀ R4
    }
  }

  // R5 · a loop that builds a sequence. `t := t + [v];` appends v; the earlier entries keep their
  // places. The loop forgets everything about t except its invariants (GOAL LIST), so two are
  // needed: how long t is, and that every entry written so far is right. At i == n they are the
  // two ensures.
  method R5_build(n: nat) returns (t: seq<int>)
    ensures |t| == n
    ensures forall j: nat :: j < n ==> t[j] == 3 * j + 1
  {
    t := [];
    for i := 0 to n
      invariant |t| == i                               // ◀ R5
      invariant forall j: nat :: j < i ==> t[j] == 3 * j + 1   // ◀ R5
    {
      t := t + [3 * i + 1];
      // ? assert t[i] == 3 * i + 1;
    }
  }

  // R6 · a running variable that holds a recursive function's previous value. Alt is ghost, so code
  // may not call it; cur is a real variable, and only the invariant says what it means. Before the
  // first pass there is no previous value, and Alt(s, -1) is not even allowed. The guard
  // `k > 0 ==>` makes the invariant say nothing there. It changes the GOAL LIST and the CONTEXT of
  // the body: with k > 0, cur is Alt(s, k - 1), which is what the recursion needs.
  method R6_last(s: seq<int>) returns (cur: int)
    requires |s| > 0
    ensures cur == Alt(s, |s| - 1)
  {
    cur := 0;
    for k := 0 to |s|
      invariant k > 0 ==> cur == Alt(s, k - 1)         // ◀ R6
    {
      // ? assert k == 1 ==> cur == s[0];
      // ? assert cur == 0;
      cur := if k == 0 then s[0] else s[k] - cur;
      // ? assert cur == Alt(s, k);
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3 + R4: some price is the lowest one, and it was a new low when it came.
  // Induction on k. At 0 the witness is price 0. At k > 0 the hypothesis gives a price j that set
  // the low at k - 1. If s[k] is lower still, the low has just been set at k; if not, price j
  // keeps it. Either way the predicate is asserted at k: LowSetAt(s, j, k - 1) is another fact.
  lemma {:induction false} W1_who(s: seq<int>, k: nat)
    requires k < |s|
    ensures exists j: nat :: j <= k && LowSetAt(s, j, k)
  {
    if k == 0 {
      assert LowSetAt(s, 0, 0);                        // ◀ W1
    } else {
      W1_who(s, k - 1);
      var j: nat :| j <= k - 1 && LowSetAt(s, j, k - 1);
      if s[k] < Low(s, k - 1) {
        assert LowSetAt(s, k, k);                      // ◀ W1
      } else {
        // ? assert Low(s, k) == s[j];
        assert LowSetAt(s, j, k);                      // ◀ W1
      }
    }
  }

  // W2 · R5 + R6: all the alternating sums, in one pass. cur carries the previous sum from one pass
  // to the next, and t collects them.
  method W2_all(s: seq<int>) returns (t: seq<int>)
    ensures |t| == |s|
    ensures forall k: nat :: k < |s| ==> t[k] == Alt(s, k)
  {
    t := [];
    var cur := 0;
    for k := 0 to |s|
      invariant |t| == k
      invariant forall j: nat :: j < k ==> t[j] == Alt(s, j)   // ◀ W2
      invariant k > 0 ==> cur == Alt(s, k - 1)         // ◀ W2
    {
      cur := if k == 0 then s[0] else s[k] - cur;
      t := t + [cur];                                  // ◀ W2
    }
  }
}
