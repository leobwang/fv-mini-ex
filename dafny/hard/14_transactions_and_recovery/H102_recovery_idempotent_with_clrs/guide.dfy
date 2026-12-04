/* Guide for H102 (Crash during undo: compensation log records).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/14_transactions_and_recovery/H102_recovery_idempotent_with_clrs/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H102` runs every experiment and
    prints what it says. To try a SKELETON checkpoint, copy problem.dfy, edit the copy and run
    `tools/check-file <copy>` on it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (readings from a sensor).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, recursive functions, sequences and slices,
datatypes, `exists`).
*/
module H102Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // s is a sequence of sensor readings; a negative number means "no reading".
  // Latest(x, s): the last reading in s that is >= 0, or x if there is none. It peels off the
  //   LAST element, as most spec functions on sequences do.
  // Scan(x, s, i): start with x, then go through s[i], s[i + 1], ... left to right, keeping the
  //   latest reading >= 0. It counts UP from i, so its measure is |s| - i.
  // Feed(x, s): the same from the front, peeling off s[0]; its measure is |s|.
  // EndsIn(s, d): some reading in s ends in the digit d (its value % 10 is d).
  // Grown(w, v, u): w is v followed by the first c readings of u, for some c. It is ghost.
  function Latest(x: int, s: seq<int>): int {
    if |s| == 0 then x else if s[|s| - 1] >= 0 then s[|s| - 1] else Latest(x, s[..|s| - 1])
  }

  function Scan(x: int, s: seq<int>, i: nat): int
    requires i <= |s|
    decreases |s| - i
  {
    if i == |s| then x else Scan(if s[i] >= 0 then s[i] else x, s, i + 1)
  }

  function Feed(x: int, s: seq<int>): int
    decreases |s|
  {
    if |s| == 0 then x else Feed(if s[0] >= 0 then s[0] else x, s[1..])
  }

  predicate EndsIn(s: seq<int>, d: int) {
    exists j :: 0 <= j < |s| && s[j] % 10 == d
  }

  ghost predicate Grown(w: seq<int>, v: seq<int>, u: seq<int>) {
    exists c :: 0 <= c <= |u| && w == v + u[..c]
  }

  // ==== Part R ===============================================================================

  // R1 · `decreases e` on a lemma changes the CONTEXT. With an empty body, Dafny proves a lemma
  // by automatic induction: it assumes the lemma's own ensures at every argument that is SMALLER
  // under the lemma's decreases. The default measure is the parameters in order. For a function
  // that counts up (Scan: i to i + 1) or that changes its first argument as it goes (Feed: x to a
  // new x), the call it needs is not smaller by that measure, so the hypothesis is not assumed.
  // Write the function's own measure.
  lemma R1_up(x: int, s: seq<int>, i: nat)
    requires i <= |s|
    ensures x >= 0 ==> Scan(x, s, i) >= 0
    decreases |s| - i                                                     // ◀ R1
  {
  }

  lemma R1_front(x: int, s: seq<int>)
    ensures x >= 0 ==> Feed(x, s) >= 0
    decreases |s|                                                         // ◀ R1
  {
  }

  // R2 · `assert s[..i + 1][..i] == s[..i];` changes the CONTEXT. Latest peels off the last
  // element, so unfolding Latest(x, s[..i + 1]) needs "s[..i + 1] without its last element is
  // s[..i]". The verifier does not see that by itself: the assert makes it compare the two
  // sequences element by element (extensionality), and afterwards Latest(x, s[..i + 1])
  // unfolds to Latest(x, s[..i]) and s[i].
  lemma R2_unfold(x: int, s: seq<int>, i: nat)
    requires i < |s|
    ensures Latest(x, s[..i + 1]) == (if s[i] >= 0 then s[i] else Latest(x, s[..i]))
  {
    assert s[..i + 1][..i] == s[..i];                                     // ◀ R2
  }

  // R3 · `assert s[..k] == s;` (with k == |s|) changes the CONTEXT. The verifier can tell that
  // the two sequences are equal when asked, but a function applied to them, Latest(x, s[..k])
  // and Latest(x, s), is two different terms until the assert. The same step supplies a witness
  // term: Grown's exists needs w == v + u[..c] at some c, and the assert puts u[..|u|] into the
  // proof.
  lemma R3_whole(x: int, s: seq<int>, k: nat)
    requires k == |s|
    ensures Latest(x, s[..k]) == Latest(x, s)
  {
    assert s[..k] == s;                                                   // ◀ R3
  }

  lemma R3_witness(v: seq<int>, u: seq<int>)
    ensures Grown(v + u, v, u)
  {
    // ? assert Grown(v + u, v, u);
    assert u[..|u|] == u;                                                 // ◀ R3
  }

  // R4 · `assert s + u[..c] == (s + u[..c - 1]) + [u[c - 1]];` changes the CONTEXT. A fact about
  // appending ONE element (w + [y]) applies to s + u[..c] only after the regrouping: the
  // verifier does not split u[..c] into u[..c - 1] and u[c - 1] by itself. The end case c == 0
  // has its own step: s + u[..0] is s.
  lemma R4_regroup(x: int, s: seq<int>, u: seq<int>, c: nat)
    requires 0 < c <= |u|
    ensures Latest(x, s + u[..c]) ==
            (if u[c - 1] >= 0 then u[c - 1] else Latest(x, s + u[..c - 1]))
  {
    assert s + u[..c] == (s + u[..c - 1]) + [u[c - 1]];                  // ◀ R4
  }

  lemma R4_none(x: int, s: seq<int>, u: seq<int>)
    ensures Latest(x, s + u[..0]) == Latest(x, s)
  {
    assert s + u[..0] == s;                                               // ◀ R4
  }

  // R5 · `var j :| P(j);` changes the CONTEXT. A known exists (here EndsIn(s, d), from the
  // requires) has no name. `var j :| …` names a witness: afterwards P(j) is known. To prove an
  // exists about a longer sequence s + t, the verifier needs a term at the same position:
  // `assert (s + t)[j] == s[j];` puts (s + t)[j] into the proof, and the exists follows.
  lemma R5_carry(s: seq<int>, t: seq<int>, d: int)
    requires EndsIn(s, d)
    ensures EndsIn(s + t, d)
  {
    // ? assert EndsIn(s + t, d);
    var j :| 0 <= j < |s| && s[j] % 10 == d;
    // ? assert (s + t)[j] % 10 == d;
    assert (s + t)[j] == s[j];                                            // ◀ R5
  }

  // R6 · a witness at the NEW element changes the CONTEXT. The exists for s + [y] holds at
  // position |s|, but the verifier never invents a witness: `assert (s + [y])[|s|] == y;` puts
  // the term into the proof.
  lemma R6_new(s: seq<int>, y: int)
    ensures EndsIn(s + [y], y % 10)
  {
    // ? assert EndsIn(s + [y], y % 10);
    assert (s + [y])[|s|] == y;                                           // ◀ R6
  }

  // R7 · `forall d | R(d) ensures Q(d) { … }` changes the CONTEXT: it proves Q(d) for an
  // arbitrary d with R(d) (the body may call a lemma at d), and afterwards
  // `forall d :: R(d) ==> Q(d)` is known. With one lemma call as its body the ensures may be
  // left out; with more statements it is needed.
  lemma R7_all(s: seq<int>, t: seq<int>)
    ensures forall d :: EndsIn(s, d) ==> EndsIn(s + t, d)
  {
    forall d | EndsIn(s, d)
      ensures EndsIn(s + t, d)
    {
      R5_carry(s, t, d);                                                  // ◀ R7
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: Scan from 0 is Latest. As it stands this is no induction: Scan counts up
  // from i, Latest peels off the end. Generalize to every middle point i, where the value so far
  // is Latest(x, s[..i]); give it Scan's measure (R1), unfold Latest one step (R2) and handle the
  // end i == |s| (R3). Automatic induction does the rest. Then call it at i = 0.
  lemma W1_mid(x: int, s: seq<int>, i: nat)
    requires i <= |s|
    ensures Scan(Latest(x, s[..i]), s, i) == Latest(x, s)
    decreases |s| - i                                                     // ◀ W1
  {
    if i == |s| {
      assert s[..i] == s;                                                 // ◀ W1
    } else {
      assert s[..i + 1][..i] == s[..i];                                   // ◀ W1
    }
  }

  lemma W1_ends(x: int, s: seq<int>)
    ensures Scan(x, s, 0) == Latest(x, s)
  {
    // ? assert Scan(x, s, 0) == Latest(x, s);
    W1_mid(x, s, 0);                                                      // ◀ W1
  }

  // W2 · R5 + R6 + R7: what appending ONE reading y does to EndsIn, for every digit d at once.
  // The forall statement has two statements in its body, so it needs its ensures (R7). The old
  // witnesses carry over (R5), and y itself is the new one (R6).
  lemma W2_snoc(s: seq<int>, y: int)
    ensures forall d :: EndsIn(s + [y], d) <==> EndsIn(s, d) || d == y % 10
  {
    forall d
      ensures EndsIn(s + [y], d) <==> EndsIn(s, d) || d == y % 10
    {
      if EndsIn(s, d) {
        var j :| 0 <= j < |s| && s[j] % 10 == d;
        assert (s + [y])[j] == s[j];                                      // ◀ W2
      }
      assert (s + [y])[|s|] == y;                                         // ◀ W2
    }
  }

  // W3 · R4 + an explicit induction on a counter: appending the first c readings of u, all
  // missing (negative), leaves Latest as it was. The induction hypothesis is the call at c - 1
  // ({:induction false} turns off automatic induction, so the call is the only way to get it);
  // the regrouping step (R4) turns s + u[..c] into a one-element append, which Latest unfolds by
  // itself; the case c == 0 is R4's end case.
  lemma {:induction false} W3_missing(x: int, s: seq<int>, u: seq<int>, c: nat)
    requires c <= |u|
    requires forall k :: 0 <= k < |u| ==> u[k] < 0
    ensures Latest(x, s + u[..c]) == Latest(x, s)
  {
    if c > 0 {
      W3_missing(x, s, u, c - 1);                                         // ◀ W3
      assert s + u[..c] == (s + u[..c - 1]) + [u[c - 1]];                // ◀ W3
    } else {
      assert s + u[..0] == s;                                             // ◀ W3
    }
  }
}
