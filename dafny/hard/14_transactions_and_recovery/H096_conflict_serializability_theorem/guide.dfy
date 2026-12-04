/* Guide for H096 (Acyclic precedence graph implies serializable).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/14_transactions_and_recovery/H096_conflict_serializability_theorem/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H096` runs every experiment and
    prints what it says. To try a SKELETON checkpoint, copy problem.dfy, edit the copy and run
    `tools/check-file <copy>` on it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a counter, watchers and lists
of numbers, not operations).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, `if`, sequences and slices, sets,
tuples), a lemma that calls itself on a smaller argument (an induction), and M162's append lemmas.
*/
module H096Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A counter starts at y and runs through a sequence s of numbers, front to back, adding each
  // one: Run(y, s) is its value at the end. A watcher waits for the number c: Seen(y, s, c) is the
  // list of counter values the watcher sees, one each time c comes up. Both are state-passing,
  // like the exercise's Final and ReadsOf.
  function Run(y: int, s: seq<int>): int
    decreases |s|
  {
    if |s| == 0 then y else Run(y + s[0], s[1..])
  }

  function Seen(y: int, s: seq<int>, c: int): seq<int>
    decreases |s|
  {
    if |s| == 0 then [] else (if s[0] == c then [y] else []) + Seen(y + s[0], s[1..], c)
  }

  // Same(p, q): from EVERY start y the two sequences end at the same value, and every watcher c
  // sees the same values. A relation between sequences that quantifies over every start.
  ghost predicate Same(p: seq<int>, q: seq<int>) {
    forall y :: Run(y, p) == Run(y, q) && forall c :: Seen(y, p, c) == Seen(y, q, c)
  }

  // Given, proved (M162 R2 and W1): an append splits a run at the state the first part ends in.
  lemma {:induction false} RunAppend(y: int, p: seq<int>, q: seq<int>)
    ensures Run(y, p + q) == Run(Run(y, p), q)
    decreases |p|
  {
    if |p| == 0 {
      assert p + q == q;
    } else {
      assert (p + q)[1..] == p[1..] + q;
      RunAppend(y + p[0], p[1..], q);
    }
  }

  lemma {:induction false} SeenAppend(y: int, p: seq<int>, q: seq<int>, c: int)
    ensures Seen(y, p + q, c) == Seen(y, p, c) + Seen(Run(y, p), q, c)
    decreases |p|
  {
    if |p| == 0 {
      assert p + q == q;
    } else {
      assert (p + q)[1..] == p[1..] + q;
      SeenAppend(y + p[0], p[1..], q, c);
    }
  }

  // Keep(s, c): the elements of s other than c, in order. A filter defined from the front.
  function Keep(s: seq<int>, c: int): seq<int>
    decreases |s|
  {
    if |s| == 0 then [] else (if s[0] != c then [s[0]] else []) + Keep(s[1..], c)
  }

  // Falling(s): the pairs (s[i], s[j]) with i < j and s[i] > s[j], a set comprehension over
  // pairs of positions. Up(s): every element is at most every element after it, said one
  // element at a time and by MEMBERSHIP in the tail (no positions), recursively.
  ghost function Falling(s: seq<int>): set<(int, int)> {
    set i, j | 0 <= i < j < |s| && s[i] > s[j] :: (s[i], s[j])
  }

  ghost predicate Up(s: seq<int>)
    decreases |s|
  {
    |s| == 0 || ((forall y :: y in s[1..] ==> s[0] <= y) && Up(s[1..]))
  }

  // ==== Part R ===============================================================================

  // R1 · a nested forall statement changes the GOAL. Same(p + r, q + r) unfolds to
  // forall y :: A(y) && forall c :: B(y, c). Write `forall y ensures A(y) && forall c :: B(y, c)`
  // with a body for one arbitrary y, and inside it `forall c ensures B(y, c)` for one arbitrary
  // c. Lemma calls at y go in the outer body, calls at y and c in the inner one. The requires
  // Same(p, q) is known at that y with no step (the probe).
  lemma R1_suffix(p: seq<int>, q: seq<int>, r: seq<int>)
    requires Same(p, q)
    ensures Same(p + r, q + r)
  {
    forall y ensures Run(y, p + r) == Run(y, q + r) && forall c :: Seen(y, p + r, c) == Seen(y, q + r, c) {
      // ? assert Run(y, p) == Run(y, q);
      RunAppend(y, p, r);                                                   // ◀ R1
      RunAppend(y, q, r);                                                   // ◀ R1
      forall c ensures Seen(y, p + r, c) == Seen(y, q + r, c) {
        SeenAppend(y, p, r, c);                                             // ◀ R1
        SeenAppend(y, q, r, c);                                             // ◀ R1
      }
    }
  }

  // R2 · `assert x + p + r == x + (p + r);` (regrouping a concatenation) changes the CONTEXT.
  // `+` groups to the left, so x + p + r is (x + p) + r, and RunAppend(y, x, p + r) speaks about
  // a different term, x + (p + r). The verifier proves the two sequences equal once asked
  // (element by element), and only then uses one lemma about the other. The same goes for
  // padding with []: `[] + p == p` is provable, but a function of [] + p is not known to be that
  // function of p until the assert (the probes).
  lemma R2_regroup(y: int, x: seq<int>, p: seq<int>, r: seq<int>)
    ensures Run(y, x + p + r) == Run(Run(y, x), p + r)
  {
    assert x + p + r == x + (p + r);                                        // ◀ R2
    RunAppend(y, x, p + r);
    // ? assert Run(y, [] + p) == Run(y, p);
    // ? assert [] + p == p;
  }

  // R3 · facts of a relation that quantifies over every start change the CONTEXT and chain by
  // themselves: from Same(p, q) and Same(r, q), the verifier knows Same(q, p) and Same(p, r)
  // with no step (both unfold to foralls whose instances it combines). Same is not equality.
  lemma R3_chain(p: seq<int>, q: seq<int>, r: seq<int>)
    requires Same(p, q) && Same(r, q)
  {
    // ? assert Same(q, p);
    // ? assert Same(p, r);
    // ? assert p == r;
  }

  // R4 · `assert Keep(s, c) == Keep(s[1..], c);` when the head is dropped changes the CONTEXT.
  // Keep(s, c) unfolds to (if s[0] != c then [s[0]] else []) + Keep(s[1..], c). When s[0] == c
  // that is [] + Keep(s[1..], c), and the verifier does not simplify [] + … by itself (the first
  // probe is known, the equation without [] is not). When the head is kept, nothing is needed:
  // the tail of [s[0]] + … is known (the second probe).
  lemma {:induction false} R4_keep_twice(s: seq<int>, c: int)
    ensures Keep(Keep(s, c), c) == Keep(s, c)
    decreases |s|
  {
    if |s| > 0 {
      R4_keep_twice(s[1..], c);
      if s[0] == c {
        // ? assert Keep(s, c) == [] + Keep(s[1..], c);
        assert Keep(s, c) == Keep(s[1..], c);                              // ◀ R4
      } else {
        // ? assert Keep(s, c)[1..] == Keep(s[1..], c);
      }
    }
  }

  // R5 · a membership lemma proved by AUTOMATIC induction, and its call, change the CONTEXT.
  // R5_KeepIn has an empty body: Dafny inducts on s by itself (no {:induction false}). Its
  // facts are known only where it is called: R5_use (which turns automatic induction off for
  // itself) knows nothing about x until the call.
  lemma R5_KeepIn(s: seq<int>, c: int)
    ensures forall x :: x in Keep(s, c) ==> x in s && x != c
  {
  }

  lemma {:induction false} R5_use(s: seq<int>, c: int, x: int)
    requires x in Keep(s, c)
    ensures x in s && x != c
  {
    // ? assert x != c;
    R5_KeepIn(s, c);                                                        // ◀ R5
  }

  // R6 · `var j :| 0 <= j < |s[1..]| && s[1..][j] == y;` then
  // `assert (s[0], s[j + 1]) in Falling(s);` changes the CONTEXT. `y in s[1..]` says some
  // position holds y; :| names it. Then s[j + 1] is y (the first probe), and the pair at
  // positions 0 and j + 1 is a member of the comprehension. The verifier proves that member
  // when asked (the second probe), but does not ask by itself: here the assert is what
  // contradicts Falling(s) == {}. In the other direction a comprehension over the positions of
  // a tail maps back to the whole sequence by itself (R6_tail's probes).
  lemma R6_witness(s: seq<int>, y: int)
    requires |s| > 0 && y in s[1..] && Falling(s) == {}
    ensures s[0] <= y
  {
    var j :| 0 <= j < |s[1..]| && s[1..][j] == y;
    // ? assert s[j + 1] == y;
    if s[0] > y {
      // ? assert (s[0], y) in Falling(s);
      assert (s[0], s[j + 1]) in Falling(s);                                // ◀ R6
    }
  }

  lemma R6_tail(s: seq<int>)
    requires |s| > 0
  {
    // ? assert Falling(s[1..]) <= Falling(s);
    // ? assert forall y :: y in s[1..] ==> y in s;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 at a MOVED start: Same(p, q) gives Same(x + p, x + q). Run x first; from the state
  // Run(y, x) the two runs agree because Same(p, q) holds from every start, that one included
  // (the probe). RunAppend and SeenAppend cut the runs at x.
  lemma W1_prefix(x: seq<int>, p: seq<int>, q: seq<int>)
    requires Same(p, q)
    ensures Same(x + p, x + q)
  {
    forall y ensures Run(y, x + p) == Run(y, x + q) && forall c :: Seen(y, x + p, c) == Seen(y, x + q, c) {
      RunAppend(y, x, p);                                                   // ◀ W1
      RunAppend(y, x, q);                                                   // ◀ W1
      // ? assert Run(Run(y, x), p) == Run(Run(y, x), q);
      forall c ensures Seen(y, x + p, c) == Seen(y, x + q, c) {
        SeenAppend(y, x, p, c);                                             // ◀ W1
        SeenAppend(y, x, q, c);                                             // ◀ W1
      }
    }
  }

  // W2 · R4 + R5 in an induction: a recursive membership property survives a filter. Up(s)
  // gives Up(Keep(s, c)): the induction hypothesis at s[1..], R5's facts at s[1..] (an element
  // of Keep(s[1..], c) is an element of s[1..]), and R4's step when the head is dropped.
  lemma {:induction false} W2_up_keep(s: seq<int>, c: int)
    requires Up(s)
    ensures Up(Keep(s, c))
    decreases |s|
  {
    if |s| > 0 {
      W2_up_keep(s[1..], c);                                                // ◀ W2
      R5_KeepIn(s[1..], c);                                                 // ◀ W2
      if s[0] == c {
        assert Keep(s, c) == Keep(s[1..], c);                              // ◀ W2
      }
    }
  }

  // W3 · R6 in an induction: from a fact about pairs of positions (no falling pair) to the
  // recursive membership form. A forall statement over the tail's elements, R6 in its body,
  // and the recursive call; the hypothesis at s[1..] holds by itself (R6_tail).
  lemma {:induction false} W3_up(s: seq<int>)
    requires Falling(s) == {}
    ensures Up(s)
    decreases |s|
  {
    if |s| > 0 {
      forall y | y in s[1..] ensures s[0] <= y {
        var j :| 0 <= j < |s[1..]| && s[1..][j] == y;
        if s[0] > y {
          assert (s[0], s[j + 1]) in Falling(s);                            // ◀ W3
        }
      }
      W3_up(s[1..]);                                                        // ◀ W3
    }
  }
}
