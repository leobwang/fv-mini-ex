/* Guide for M168 (First-committer-wins commit).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/14_transactions_and_recovery/M168_first_committer_wins_commit/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M168` runs every experiment and
    prints what it says. To try a SKELETON checkpoint, copy problem.dfy, edit the copy and run
    `tools/check-file <copy>` on it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (numbers, not versions).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops with invariants, sequences
and slices, sets and maps, lemmas).
*/
module M168Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // s is a set of numbers; t maps numbers to sequences of numbers. Rising(u): every element of
  // u is smaller than the next one (a statement about NEIGHBOURS only, like the exercise's
  // Chain). It is compiled, so code could call it too.
  predicate Rising(u: seq<int>) {
    forall i :: 0 < i < |u| ==> u[i - 1] < u[i]
  }

  // ==== Part R ===============================================================================

  // R1 · `var x :| x in rem;` (assign such that) changes the CONTEXT: it adds the goal "rem
  // has an element" (known inside `while rem != {}`); afterwards x in rem is known and NOTHING
  // else about x: which element is picked is up to the verifier. `rem := rem - {x};` makes rem
  // smaller. For the guard `rem != {}` Dafny guesses the measure rem itself (a set shrinks
  // when it loses an element), so no `decreases` is needed while every pass removes x. The
  // guessed measure is also known to be at most its value on entry, and for a set "at most"
  // is "subset of": rem <= s is known at the loop head with no invariant, so x is in s.
  method R1_drain(s: set<int>)
  {
    // ? var y :| y in s;
    var rem := s;
    while rem != {}
    {
      var x :| x in rem;
      // ? assert x in rem;
      // ? assert x in s;
      rem := rem - {x};                                                  // ◀ R1
    }
  }

  // An explicit `decreases |rem|` replaces the guessed measure. It still terminates, but now
  // only |rem| <= |s| is known at the loop head, not rem <= s: x in s needs `invariant rem <= s`.
  method R1_explicit(s: set<int>)
  {
    var rem := s;
    while rem != {}
      decreases |rem|
    {
      // ? assert rem <= s;
      var x :| x in rem;
      rem := rem - {x};
    }
  }

  // R2 · the invariant of a loop over a set changes the GOAL LIST. rem is the part not yet
  // done, so s - rem is the part done, and the invariant says what is known about it:
  // `forall x :: x in s && x !in rem ==> P(x)`. It holds at the start (nothing is done), each
  // pass adds the picked x, and at the end rem is {}, so it covers all of s. An early return
  // needs no invariant: the picked x is a counterexample, and the verifier finds it as the
  // witness of the `exists` (the negated forall) by itself, since x is a term in the proof.
  method R2_allpos(s: set<int>) returns (b: bool)
    ensures b <==> forall x :: x in s ==> x > 0
  {
    var rem := s;
    while rem != {}
      invariant forall x :: x in s && x !in rem ==> x > 0                // ◀ R2
    {
      var x :| x in rem;
      if x <= 0 {
        // ? assert exists y :: y in s && y <= 0;
        return false;
      }
      rem := rem - {x};
    }
    // ? assert rem == {};
    return true;
  }

  // R3 · a recursive lemma call on a shorter sequence changes the CONTEXT: the lemma's ensures
  // at the shorter sequence (the induction hypothesis) becomes known. Rising only compares
  // neighbours, so "the first element is the smallest" needs induction. Recurse on the
  // sequence WITHOUT the element you compare against: here the first, so u[1..]. Then the
  // hypothesis says u[1] is the smallest of the rest, and Rising at 1 links u[0] to u[1].
  // Dafny's automatic induction does not find this proof, so the call is needed.
  lemma R3_first_is_min(u: seq<int>)
    requires Rising(u) && |u| > 0
    ensures forall i :: 0 <= i < |u| ==> u[0] <= u[i]
  {
    if |u| > 1 {
      R3_first_is_min(u[1..]);                                           // ◀ R3
      // ? assert forall i :: 1 <= i < |u| ==> u[1] <= u[i];
    }
  }

  // R4 · `m + map x | x in s :: F(x)` (a map comprehension merged into a map) changes the
  // CONTEXT: the domain of the result is m.Keys + s; on s the value is F(x), elsewhere m's.
  // On a value of x in both, the RIGHT operand of + wins, so the new values go on the right.
  // All three facts are known with no step.
  method R4_merge(m: map<int, int>, s: set<int>) returns (r: map<int, int>)
    ensures r.Keys == m.Keys + s
    ensures forall x :: x in s ==> r[x] == 2 * x
    ensures forall x :: x in m && x !in s ==> r[x] == m[x]
  {
    r := m + map x | x in s :: 2 * x;
    // ? r := (map x | x in s :: 2 * x) + m;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: is every number in every sequence of t at least lo? The sequences t
  // are GHOST (a `ghost` parameter): code may not read them, only pass them to lemmas and
  // specs. Code gets only first, the first element of each sequence. Look at that one number
  // (the smallest, R3), one key at a time (R1), with b tracking the part done (R2). The lemma
  // call is a ghost statement, so it may take t[x]; it turns the test on first[x] into a fact
  // about all of t[x].
  method W1_all_at_least(ghost t: map<int, seq<int>>, first: map<int, int>, lo: int)
    returns (b: bool)
    requires first.Keys == t.Keys
    requires forall x :: x in t ==> Rising(t[x]) && |t[x]| > 0 && first[x] == t[x][0]
    ensures b <==> forall x, i :: x in t && 0 <= i < |t[x]| ==> lo <= t[x][i]
  {
    b := true;
    var rem := first.Keys;
    while rem != {}
      invariant b <==> forall x, i :: x in t && x !in rem && 0 <= i < |t[x]| ==> lo <= t[x][i]
    {
      var x :| x in rem;
      R3_first_is_min(t[x]);                                             // ◀ W1
      b := b && lo <= first[x];
      rem := rem - {x};
    }
  }
}
