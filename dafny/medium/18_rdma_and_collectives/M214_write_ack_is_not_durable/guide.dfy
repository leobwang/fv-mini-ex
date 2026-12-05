/* Guide for M214 (WRITE completion is not durability).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/18_rdma_and_collectives/M214_write_ack_is_not_durable/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M214` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (an arcade cabinet, not a memory).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes and `match`, sequences and slices,
`exists` and `forall`), and M209's `:|` and witness asserts.
*/
module M214Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // An arcade cabinet. Bump(best, x, counted) is the high score after one game scoring x: a
  // counted game that beats best replaces it; an uncounted one changes nothing. HiScore(best, xs,
  // c) folds Bump over the games xs, FIRST game first, with c[i] saying whether game i counts. It
  // peels off the FIRST element and passes the new best on, so the first argument changes at
  // every level: HiScore(b, xs, c) is HiScore(Bump(b, xs[0], c[0]), xs[1..], c[1..]).
  function Bump(best: int, x: int, counted: bool): int
  {
    if counted && x > best then x else best
  }

  function HiScore(best: int, xs: seq<int>, c: seq<bool>): int
    requires |c| == |xs|
    decreases |xs|
  {
    if |xs| == 0 then best else HiScore(Bump(best, xs[0], c[0]), xs[1..], c[1..])
  }

  // AllYes(n): n games, every one counted.
  function AllYes(n: nat): seq<bool> { seq(n, i => true) }

  // Counted(xs, c, i, v): game i scored v and was counted.
  predicate Counted(xs: seq<int>, c: seq<bool>, i: int, v: int)
  {
    0 <= i < |xs| && i < |c| && c[i] && xs[i] == v
  }

  // The cabinet as a state machine. The screen shows the best score so far; saved is the high
  // score in the cabinet's memory; unsaved lists the games played since the last save. Play(x)
  // shows a game at once and queues it; Save folds the queue into saved and empties it.
  datatype Arcade = Arcade(screen: int, saved: int, unsaved: seq<int>)
  datatype GStep = Play(x: int) | Save

  ghost predicate GNextStep(g: Arcade, g': Arcade, st: GStep)
  {
    match st
    case Play(x) => g' == g.(screen := Bump(g.screen, x, true), unsaved := g.unsaved + [x])
    case Save    => g' == Arcade(g.screen, HiScore(g.saved, g.unsaved, AllYes(|g.unsaved|)), [])
  }

  ghost predicate GNext(g: Arcade, g': Arcade)
  {
    exists st :: GNextStep(g, g', st)
  }

  // the screen is what a save would store now
  ghost predicate GInv(g: Arcade)
  {
    g.screen == HiScore(g.saved, g.unsaved, AllYes(|g.unsaved|))
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive call at a CHANGED first argument changes the CONTEXT. HiScore passes the new
  // best on, so the shorter list xs[1..] starts from Bump(b, xs[0], c[0]), not from b. With
  // {:induction false}, the call R1_at_least(Bump(b, xs[0], c[0]), xs[1..], c[1..]) is the
  // induction hypothesis at exactly that start; that is why the lemma is stated for every b. Here:
  // the high score never drops below where it started.
  lemma {:induction false} R1_at_least(b: int, xs: seq<int>, c: seq<bool>)
    requires |c| == |xs|
    ensures b <= HiScore(b, xs, c)
    decreases |xs|
  {
    if |xs| > 0 {
      // ? assert Bump(b, xs[0], c[0]) <= HiScore(Bump(b, xs[0], c[0]), xs[1..], c[1..]);
      R1_at_least(Bump(b, xs[0], c[0]), xs[1..], c[1..]);   // ◀ R1
    }
  }

  // R2 · `assert (xs + [x])[1..] == xs[1..] + [x];` changes the CONTEXT. HiScore(b, xs + [x], ..)
  // unfolds to HiScore(.., (xs + [x])[1..], (c + [k])[1..]), and the verifier does not see by
  // itself that these tails are xs[1..] + [x] and c[1..] + [k]. Each assert makes it compare the
  // two sides element by element; afterwards the unfolded call matches the hypothesis (the R1
  // call). The mask c needs its own assert. Here: one more game at the end of the list is one more
  // Bump at the end.
  lemma {:induction false} R2_snoc(b: int, xs: seq<int>, c: seq<bool>, x: int, k: bool)
    requires |c| == |xs|
    ensures HiScore(b, xs + [x], c + [k]) == Bump(HiScore(b, xs, c), x, k)
    decreases |xs|
  {
    if |xs| > 0 {
      // ? assert (xs + [x])[0] == xs[0];
      assert (xs + [x])[1..] == xs[1..] + [x];   // ◀ R2
      assert (c + [k])[1..] == c[1..] + [k];     // ◀ R2
      R2_snoc(Bump(b, xs[0], c[0]), xs[1..], c[1..], x, k);
    }
  }

  // R3 · `assert AllYes(n + 1) == AllYes(n) + [true];` changes the CONTEXT. Two sequences built
  // differently are different terms to the verifier, even when they are equal: a function applied
  // to one tells it nothing about the other. Asserting the equation (proved element by element,
  // with no help) lets it rewrite one into the other inside HiScore(..).
  lemma R3_rewrite(b: int, xs: seq<int>, x: int)
    ensures HiScore(b, xs + [x], AllYes(|xs| + 1)) == HiScore(b, xs + [x], AllYes(|xs|) + [true])
  {
    // ? assert |AllYes(|xs| + 1)| == |xs| + 1;
    assert AllYes(|xs| + 1) == AllYes(|xs|) + [true];   // ◀ R3
  }

  // R4 · `st :| GNextStep(g, g', st);` then `match st` changes the CONTEXT. GNext(g, g') only
  // says SOME step label works. The such-that names one, and the match splits on it: in the case
  // Play(x) the verifier knows g' is g after Play(x), with x a name you can pass to a lemma. Here
  // st is declared first (as Save) only so the file resolves with the step commented out; in your
  // proof write `var st :| NextStep(s, s', st);`.
  lemma R4_step(g: Arcade, g': Arcade)
    requires GInv(g) && GNext(g, g')
    ensures GInv(g')
  {
    var st := Save;
    st :| GNextStep(g, g', st);                 // ◀ R4
    match st
    case Play(x) =>
      R2_snoc(g.saved, g.unsaved, AllYes(|g.unsaved|), x, true);
      assert AllYes(|g.unsaved| + 1) == AllYes(|g.unsaved|) + [true];
    case Save =>
  }

  // R5 · shifting a witness from the tail to the whole list changes the CONTEXT. A known
  // `exists j :: Counted(xs[1..], c[1..], j, v)` is about positions in the tail. Name j (`:|`),
  // then assert Counted at j + 1 in the whole list: the term that proves the new `exists`.
  lemma R5_shift(xs: seq<int>, c: seq<bool>, v: int)
    requires |c| == |xs| && 0 < |xs|
    requires exists j :: Counted(xs[1..], c[1..], j, v)
    ensures exists i :: Counted(xs, c, i, v)
  {
    var j :| Counted(xs[1..], c[1..], j, v);
    // ? assert Counted(xs, c, j, v);
    assert Counted(xs, c, j + 1, v);             // ◀ R5
  }

  // R6 · a witness STATE for an `exists` over states changes the CONTEXT. Build it with the
  // constructor (`var g1 := Arcade(..);`), then assert the fact that puts the needed terms in. The
  // verifier works out GNextStep on concrete values by itself, but finds no witness for the
  // second variable c, and does not evaluate HiScore at a c it was never shown.
  lemma R6_shown_not_saved(g0: Arcade)
    requires g0 == Arcade(0, 0, [])
    ensures exists g1, c :: GNextStep(g0, g1, Play(5)) && g1.screen == 5
                            && |c| == |g1.unsaved| && HiScore(g1.saved, g1.unsaved, c) == 0
  {
    var g1 := Arcade(5, 0, [5]);
    // ? assert GNextStep(g0, g1, Play(5));
    assert HiScore(g1.saved, g1.unsaved, [false]) == 0;   // ◀ R6
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R5: the high score is the starting best, or the score of a counted game.
  //   induction with the call at the best the first game leaves (R1), then three cases for the
  //   final value v: it differs from the tail's start (the tail's witness, shifted: R5); it equals
  //   the tail's start but not b (the first game set it: position 0); it is b (nothing to show).
  //   The call is R1's step (without it the `:|` has no `exists` to pick from); the two witness
  //   asserts are this entry's steps.
  lemma {:induction false} W1_from_a_game(b: int, xs: seq<int>, c: seq<bool>)
    requires |c| == |xs|
    ensures HiScore(b, xs, c) == b || exists i :: Counted(xs, c, i, HiScore(b, xs, c))
    decreases |xs|
  {
    if |xs| > 0 {
      var b2 := Bump(b, xs[0], c[0]);
      W1_from_a_game(b2, xs[1..], c[1..]);
      var v := HiScore(b, xs, c);
      if v != b2 {
        var j :| Counted(xs[1..], c[1..], j, v);
        assert Counted(xs, c, j + 1, v);         // ◀ W1
      } else if v != b {
        assert Counted(xs, c, 0, v);             // ◀ W1
      }
    }
  }
}
