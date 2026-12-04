/* Guide for M128 (The channel model decides safety).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/11_distributed_protocols/M128_channel_models_token_passing/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M128` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no tokens, no holders, no
network).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes and datatype update `d.(f := v)`,
sequences and slices `s[1..]`), and M127's proof pattern (split `Next` with `if exists`, name
the step's parameters with `:|`).
*/
module M128Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Pos(s) = how many entries of s are positive, a nat. Sum(s) = the sum of s. Both peel off the
  // FIRST element, like the exercise's CountTrue: Pos(s) is defined from Pos(s[1..]).
  ghost function Pos(s: seq<int>): nat
  {
    if |s| == 0 then 0 else (if s[0] > 0 then 1 else 0) + Pos(s[1..])
  }

  ghost function Sum(s: seq<int>): int
  {
    if |s| == 0 then 0 else s[0] + Sum(s[1..])
  }

  // Appending x adds 1 to Pos exactly when x is positive. Proved here; R4 only calls it.
  lemma PosSnoc(s: seq<int>, x: int)
    ensures Pos(s + [x]) == Pos(s) + (if x > 0 then 1 else 0)
  {
    if |s| > 0 {
      assert (s + [x])[1..] == s[1..] + [x];
      PosSnoc(s[1..], x);
    }
  }

  // A toy machine on a row of two counters, for R5 and W2. Inc(r, r', k) adds 1 to counter k
  // (the step's parameter); Flip swaps the two counters. A run is a seq<Row> that starts at
  // [0, 1] and takes one Step between neighbours. Ordered(r): the counters do not decrease
  // left to right.
  datatype Row = Row(v: seq<int>)

  ghost predicate Inc(r: Row, r': Row, k: int)
  {
    && |r.v| == 2
    && 0 <= k < 2
    && r' == r.(v := r.v[k := r.v[k] + 1])
  }

  ghost predicate Flip(r: Row, r': Row)
  {
    && |r.v| == 2
    && r' == r.(v := [r.v[1], r.v[0]])
  }

  ghost predicate Step(r: Row, r': Row)
  {
    || (exists k: int :: Inc(r, r', k))
    || Flip(r, r')
  }

  ghost predicate IsRun(t: seq<Row>)
  {
    && |t| >= 1
    && t[0] == Row([0, 1])
    && forall n :: 0 <= n < |t| - 1 ==> Step(t[n], t[n + 1])
  }

  ghost predicate Ordered(r: Row)
  {
    forall a, b :: 0 <= a < b < |r.v| ==> r.v[a] <= r.v[b]
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive lemma call `L(s[1..]);` changes the CONTEXT: L's ensures at the tail becomes
  // known, the induction hypothesis. With one unfolding of Pos(s), the goal for s follows from
  // the hypothesis for s[1..]. {:induction false} turns off Dafny's automatic induction, which
  // would otherwise prove this lemma alone and make the step unnecessary.
  lemma {:induction false} R1_induct(s: seq<int>)
    ensures Pos(s) <= |s|
  {
    if |s| > 0 {
      R1_induct(s[1..]);   // ◀ R1
    }
  }

  // R2 · a function on a LITERAL argument changes the CONTEXT: once the term Pos([3, -1, 4])
  // appears, the verifier evaluates it all the way down, as a calculator would. On a variable s
  // it unfolds Pos only a step or two, even when it knows s == [3, -1, 4]. So assert the value
  // on the literal; the fact then carries over to s. (No probe here: any line that mentions the
  // literal term, even after the probe, lets the verifier evaluate it.)
  lemma R2_literal(s: seq<int>)
    requires s == [3, -1, 4]
    ensures Pos(s) == 2
  {
    assert Pos([3, -1, 4]) == 2;   // ◀ R2
  }

  // R3 · multiset (bag) operations change the CONTEXT with no steps. A multiset counts copies:
  // m[x] is the number of copies of x, |m| the total. Adding multiset{x} adds one copy, removing
  // multiset{x} removes one copy (when there is one), and |m| moves by 1. A removed x may still be
  // in m: another copy may remain.
  lemma R3_bag(m: multiset<int>, x: int)
    requires x in m
  {
    // ? assert |m + multiset{x}| == |m| + 1;
    // ? assert |m - multiset{x}| == |m| - 1;
    // ? assert (m - multiset{x})[x] == m[x] - 1;
    // ? assert x !in m - multiset{x};
  }

  // R4 · a lemma call at a chosen value changes the CONTEXT: here PosSnoc(s, x) gives the
  // equation Pos(s + [x]) == Pos(s) + 1. Pos(s) is a nat, so Pos(s) >= 0 is known, and the
  // equation turns into a LOWER bound on the other side. Without the call the verifier has no
  // equation to work with.
  lemma R4_bound(s: seq<int>, x: int)
    requires x > 0
    ensures Pos(s + [x]) >= 1
  {
    // ? assert Pos(s + [x]) >= 1;
    PosSnoc(s, x);   // ◀ R4
  }

  // R5 · `var t := [Row(..), Row(..), …];` plus one assert per step changes the CONTEXT and
  // supplies the witness of an `exists t :: IsRun(t) && …` goal. The verifier tries t, but it
  // does not search for each step's parameter k: assert Inc at its k for each neighbouring pair.
  // Then the forall over n inside IsRun closes on its own.
  lemma R5_run()
    ensures exists t: seq<Row> :: IsRun(t) && t[|t| - 1].v == [1, 2]
  {
    var t := [Row([0, 1]), Row([1, 1]), Row([1, 2])];
    // ? assert IsRun(t);
    assert Inc(t[0], t[1], 0);   // ◀ R5
    assert Inc(t[1], t[2], 1);   // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R1 at a shifted index: adding 1 at index i of s adds 1 to Sum(s). Induction on s
  // through s[1..]: in the tail the same entry is at index i - 1, so that is where the recursive
  // call goes. At i == 0 the head changes and one unfolding of Sum suffices.
  lemma W1_bump(s: seq<int>, i: int)
    requires 0 <= i < |s|
    ensures Sum(s[i := s[i] + 1]) == Sum(s) + 1
  {
    if i > 0 {
      // ? W1_bump(s[1..], i);
      W1_bump(s[1..], i - 1);   // ◀ W1
    }
  }

  // W2 · R5 + a broken forall: a run that ends out of order. The run is [0, 1], [1, 1], [2, 1]:
  // two Inc steps at k = 0 (R5). Not Ordered needs a pair of entries that breaks the forall:
  // assert them, so the verifier has the terms r.v[0] and r.v[1] to try.
  lemma W2_unordered()
    ensures exists t: seq<Row> :: IsRun(t) && !Ordered(t[|t| - 1])
  {
    var t := [Row([0, 1]), Row([1, 1]), Row([2, 1])];
    assert Inc(t[0], t[1], 0);         // ◀ W2
    assert Inc(t[1], t[2], 0);         // ◀ W2
    assert t[2].v[0] > t[2].v[1];      // ◀ W2
  }
}
