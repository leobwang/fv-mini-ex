/* Guide for H098 (Basic timestamp ordering).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/14_transactions_and_recovery/H098_timestamp_ordering_serializable/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H098` runs every experiment and
    prints what it says. To try a SKELETON checkpoint, copy problem.dfy, edit the copy and run
    `tools/check-file <copy>` on it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a score board, not a scheduler).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, `if`, sequences and slices, maps, tuples
`e.0`/`e.1`, set comprehensions).
*/
module H098Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A game posts scores: s: seq<(nat, nat)> is a list of events e = (player, score), in order.
  // The board b: map<nat, nat> keeps best[p], the highest score player p has posted. Post(b, e)
  // is the board after event e (best takes the larger value). Play(s) replays s from an empty
  // board, peeling off the LAST event. Low(b, e): e is below its player's best on b. AllHigh(s):
  // no event is Low on the board replayed from the events before it. Highs(s) keeps the events
  // that are not Low on the board before them (it also peels off the last event). Ups(s) is the
  // set of score pairs (earlier, later) of one player. Walk(E, c): each step c[m] -> c[m + 1] is
  // a pair of E. UpWalk is proved here, with no step to toggle: a walk along pairs that never go
  // down ends at least where it starts.
  function Post(b: map<nat, nat>, e: (nat, nat)): map<nat, nat> {
    b[e.0 := if e.0 in b && b[e.0] >= e.1 then b[e.0] else e.1]
  }

  function Play(s: seq<(nat, nat)>): map<nat, nat> {
    if |s| == 0 then map[] else Post(Play(s[..|s| - 1]), s[|s| - 1])
  }

  predicate Low(b: map<nat, nat>, e: (nat, nat)) {
    e.0 in b && e.1 < b[e.0]
  }

  predicate AllHigh(s: seq<(nat, nat)>) {
    forall n :: 0 <= n < |s| ==> !Low(Play(s[..n]), s[n])
  }

  function Highs(s: seq<(nat, nat)>): seq<(nat, nat)> {
    if |s| == 0 then []
    else Highs(s[..|s| - 1]) + (if Low(Play(s[..|s| - 1]), s[|s| - 1]) then [] else [s[|s| - 1]])
  }

  ghost function Ups(s: seq<(nat, nat)>): set<(nat, nat)> {
    set i, j | 0 <= i < j < |s| && s[i].0 == s[j].0 :: (s[i].1, s[j].1)
  }

  ghost predicate Walk(E: set<(nat, nat)>, c: seq<nat>) {
    |c| >= 1 && forall m :: 0 <= m < |c| - 1 ==> (c[m], c[m + 1]) in E
  }

  lemma UpWalk(E: set<(nat, nat)>, c: seq<nat>)
    requires forall e :: e in E ==> e.0 <= e.1
    requires Walk(E, c)
    ensures c[0] <= c[|c| - 1]
    decreases |c|
  {
    if |c| > 1 {
      UpWalk(E, c[..|c| - 1]);
    }
  }

  // ==== Part R ===============================================================================

  // R1 · `assert s[..n][..n - 1] == s[..n - 1];` changes the CONTEXT. Play peels off the last
  // event, so Play(s[..n]) is defined from Play(s[..n][..n - 1]): the prefix of the prefix. The
  // verifier does not see by itself that this is s[..n - 1] (the last element s[..n][n - 1] it
  // does see). The assert compares the two sequences element by element (extensionality), and
  // afterwards Play(s[..n]) unfolds to Post(Play(s[..n - 1]), s[n - 1]).
  lemma R1_unfold(s: seq<(nat, nat)>, n: nat)
    requires 0 < n <= |s|
    ensures Play(s[..n]) == Post(Play(s[..n - 1]), s[n - 1])
  {
    // ? assert s[..n][n - 1] == s[n - 1];
    assert s[..n][..n - 1] == s[..n - 1];   // ◀ R1
  }

  // R2 · the lemma's own call at n - 1, in a `{:induction false}` lemma, changes the CONTEXT: it
  // is the induction hypothesis, the ensures at the shorter prefix s[..n - 1]. A fact about
  // "every event among the first n" on the board after s[..n] is proved from the same fact after
  // s[..n - 1] plus one Post (R1). best takes the larger value, so no event can lower it.
  lemma {:induction false} R2_best(s: seq<(nat, nat)>, n: nat)
    requires n <= |s|
    ensures forall i :: 0 <= i < n ==> s[i].0 in Play(s[..n]) && Play(s[..n])[s[i].0] >= s[i].1
  {
    if n > 0 {
      // ? assert forall i :: 0 <= i < n - 1 ==> s[i].0 in Play(s[..n - 1]);
      R2_best(s, n - 1);                      // ◀ R2
      assert s[..n][..n - 1] == s[..n - 1];
    }
  }

  // R3 · a lemma call at the prefix before j, `R2_best(s, j);`, changes the CONTEXT: it describes
  // the board Play(s[..j]) that event j met, with every earlier score of the player at most its
  // best. Together with "s[j] is not Low there" that orders the two scores.
  lemma R3_order(s: seq<(nat, nat)>, i: nat, j: nat)
    requires i < j < |s| && s[i].0 == s[j].0 && !Low(Play(s[..j]), s[j])
    ensures s[i].1 <= s[j].1
  {
    // ? assert s[i].0 in Play(s[..j]);
    R2_best(s, j);                            // ◀ R3
  }

  // R4 · `assert x in s[..j];` changes the CONTEXT. The requires says every member of r is in
  // s[..j], a forall over members; the assert names the member r[p], so that forall is used at
  // it, and membership in the slice s[..j] gives a position: exists i :: 0 <= i < j && s[i] ==
  // r[p] (the probe, before the step, is unknown). That exists is what `var i :| …` needs:
  // R4_pick takes the position and calls the per-position lemma there.
  lemma R4_pos(s: seq<(nat, nat)>, r: seq<(nat, nat)>, j: nat, p: nat)
    requires j <= |s| && p < |r|
    requires forall x :: x in r ==> x in s[..j]
    ensures exists i :: 0 <= i < j && s[i] == r[p]
  {
    // ? assert exists i :: 0 <= i < j && s[i] == r[p];
    assert r[p] in s[..j];                    // ◀ R4
  }

  lemma R4_pick(s: seq<(nat, nat)>, r: seq<(nat, nat)>, j: nat, p: nat)
    requires j < |s| && !Low(Play(s[..j]), s[j])
    requires forall x :: x in r ==> x in s[..j]
    requires p < |r| && r[p].0 == s[j].0
    ensures r[p].1 <= s[j].1
  {
    R4_pos(s, r, j, p);
    var i :| 0 <= i < j && s[i] == r[p];
    R3_order(s, i, j);                        // ◀ R4
  }

  // R5 · `forall i, j | R(i, j) ensures Q(i, j) { L(i, j); }` changes the CONTEXT: it proves
  // Q for arbitrary i, j with R (the body calls a per-pair lemma there), then
  // `forall i, j :: R(i, j) ==> Q(i, j)` is known. A per-pair lemma alone gives one pair.
  lemma R5_all(s: seq<(nat, nat)>)
    requires AllHigh(s)
    ensures forall i, j :: 0 <= i < j < |s| && s[i].0 == s[j].0 ==> s[i].1 <= s[j].1
  {
    forall i, j | 0 <= i < j < |s| && s[i].0 == s[j].0 ensures s[i].1 <= s[j].1 {
      R3_order(s, i, j);                      // ◀ R5
    }
  }

  // R6 · a goal about every member of a set comprehension changes the GOAL: for
  // `forall e :: e in Ups(s) ==> P(e)`, membership e in Ups(s) gives the positions i, j behind e
  // by itself (the probe), so the goal is P((s[i].1, s[j].1)) at those positions. The one step is
  // to put the fact about all pairs in the context (here the R5 lemma); after it nothing more is
  // needed: no `var i, j :| …`, no per-member step.
  lemma R6_members(s: seq<(nat, nat)>)
    requires AllHigh(s)
    ensures forall e :: e in Ups(s) ==> e.0 <= e.1
  {
    // ? assert forall e :: e in Ups(s) ==> exists i, j :: 0 <= i < j < |s| && e == (s[i].1, s[j].1);
    R5_all(s);                                // ◀ R6
  }

  // Two helpers for R7 and W1, with no step to toggle: when no event is Low, Highs keeps every
  // event of each prefix, and so its pairs of one player never go down.
  lemma {:induction false} HighsAll(s: seq<(nat, nat)>, n: nat)
    requires AllHigh(s) && n <= |s|
    ensures Highs(s[..n]) == s[..n]
  {
    if n > 0 {
      HighsAll(s, n - 1);
      assert s[..n][..n - 1] == s[..n - 1];
    }
  }

  lemma HighsUp(s: seq<(nat, nat)>, n: nat)
    requires AllHigh(s) && n <= |s|
    ensures forall p, q :: 0 <= p < q < |Highs(s[..n])| && Highs(s[..n])[p].0 == Highs(s[..n])[q].0 ==>
              Highs(s[..n])[p].1 <= Highs(s[..n])[q].1
  {
    HighsAll(s, n);
    R5_all(s);
  }

  // R7 · `assert s[..|s|] == s;` changes the CONTEXT. A lemma stated for prefixes s[..n], called
  // at n = |s|, speaks of Highs(s[..|s|]); a goal about Highs(s) matches it only once the
  // verifier sees that the slice is s (extensionality again), so that Highs(s[..|s|]) and
  // Highs(s) are the same term. (A fact about single elements, such as s[i].0 in Play(s[..|s|]),
  // it often relates by itself; facts quantified over the positions of Highs(s[..|s|]) it does
  // not.)
  lemma R7_whole(s: seq<(nat, nat)>)
    requires AllHigh(s)
    ensures forall e :: e in Ups(Highs(s)) ==> e.0 <= e.1
  {
    HighsUp(s, |s|);
    // ? assert forall e :: e in Ups(Highs(s)) ==> e.0 <= e.1;
    assert s[..|s|] == s;                     // ◀ R7
  }

  // R8 · for an `exists` goal, `assert A(w) && B(w);`, the goal's body at a witness w, changes
  // the CONTEXT: the verifier evaluates the body's terms at w (here Play(s) on the literal) and
  // so has an instance of the exists. Before it the verifier has no candidate (the probe). An
  // assert at w that never mentions those terms, such as |s| == 2 alone, is not enough; the
  // whole body is the sure form.
  lemma R8_witness()
    ensures exists s :: |s| == 2 && 1 in Play(s) && Play(s)[1] == 9
  {
    // ? assert exists s :: |s| == 2 && 1 in Play(s) && Play(s)[1] == 9;
    var s := [(1, 9), (1, 2)];
    assert |s| == 2 && 1 in Play(s) && Play(s)[1] == 9;   // ◀ R8
  }

  // ==== Part W ===============================================================================

  // W1 · R7 + R6: a walk along Ups(Highs(s)) never goes down. The prefix lemma HighsUp, called
  // at |s|, is about Highs(s[..|s|]); the R7 step turns it into Highs(s); then every member of
  // Ups(Highs(s)) goes up with no step of its own (R6), which is the requires of the set-level
  // lemma UpWalk.
  lemma W1_walk(s: seq<(nat, nat)>, c: seq<nat>)
    requires AllHigh(s) && Walk(Ups(Highs(s)), c)
    ensures c[0] <= c[|c| - 1]
  {
    HighsUp(s, |s|);                          // ◀ W1
    assert s[..|s|] == s;                     // ◀ W1
    // ? assert forall e | e in Ups(Highs(s)) :: e.0 <= e.1;
    UpWalk(Ups(Highs(s)), c);                 // ◀ W1
  }
}
