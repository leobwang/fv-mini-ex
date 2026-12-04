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
Assumed: Dafny basics (lemmas, `requires`/`ensures`, `if`, sequences and slices, maps, datatypes
with destructors, tuples `e.0`/`e.1`).
*/
module H098Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A game posts scores: s: seq<(nat, nat)> is a list of events e = (player, score), in order.
  // The Board keeps two maps from players to scores: best[p], the highest score p has posted,
  // and last[p], the score p posted last. Post(b, e) is the board after event e: best takes the
  // larger value, last is overwritten. Play(s) replays s from an empty board, peeling off the
  // LAST event (Play(s) is Post of Play(s without its last event)). Fair(b, e): e is not below
  // its player's last score; AllFair(s): every event is Fair on the board replayed from the
  // events before it. Ups(s) is the set of score pairs (earlier, later) of one player. Walk(E, c)
  // says each step c[m] -> c[m + 1] is a pair of E; Loop(E, c) is a walk of at least two values
  // that ends where it starts.
  datatype Board = Board(best: map<nat, nat>, last: map<nat, nat>)

  function Post(b: Board, e: (nat, nat)): Board {
    Board(b.best[e.0 := if e.0 in b.best && b.best[e.0] >= e.1 then b.best[e.0] else e.1],
          b.last[e.0 := e.1])
  }

  function Play(s: seq<(nat, nat)>): Board {
    if |s| == 0 then Board(map[], map[]) else Post(Play(s[..|s| - 1]), s[|s| - 1])
  }

  predicate Fair(b: Board, e: (nat, nat)) {
    e.0 !in b.last || b.last[e.0] <= e.1
  }

  predicate AllFair(s: seq<(nat, nat)>) {
    forall n :: 0 <= n < |s| ==> Fair(Play(s[..n]), s[n])
  }

  ghost function Ups(s: seq<(nat, nat)>): set<(nat, nat)> {
    set i, j | 0 <= i < j < |s| && s[i].0 == s[j].0 :: (s[i].1, s[j].1)
  }

  ghost predicate Walk(E: set<(nat, nat)>, c: seq<nat>) {
    |c| >= 1 && forall m :: 0 <= m < |c| - 1 ==> (c[m], c[m + 1]) in E
  }

  ghost predicate Loop(E: set<(nat, nat)>, c: seq<nat>) {
    Walk(E, c) && |c| >= 2 && c[0] == c[|c| - 1]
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
  // "every event among the first n" in the board after s[..n] is proved from the same fact after
  // s[..n - 1] plus one Post (R1). best takes the larger value, so no event can lower it: the
  // fact holds for every s.
  lemma {:induction false} R2_best(s: seq<(nat, nat)>, n: nat)
    requires n <= |s|
    ensures forall i :: 0 <= i < n ==> s[i].0 in Play(s[..n]).best && Play(s[..n]).best[s[i].0] >= s[i].1
  {
    if n > 0 {
      // ? assert forall i :: 0 <= i < n - 1 ==> s[i].0 in Play(s[..n - 1]).best;
      R2_best(s, n - 1);                      // ◀ R2
      assert s[..n][..n - 1] == s[..n - 1];
    }
  }

  // R3 · `requires AllFair(s)`, a test at every replayed prefix, changes the CONTEXT. last is
  // overwritten, not maxed, so "last is at least every earlier score" is false for some s: it
  // holds only because each event passed Fair. With the requires, the verifier takes the test at
  // n - 1, Fair(Play(s[..n - 1]), s[n - 1]), out of AllFair(s) by itself.
  lemma {:induction false} R3_last(s: seq<(nat, nat)>, n: nat)
    requires AllFair(s)                       // ◀ R3
    requires n <= |s|
    ensures forall i :: 0 <= i < n ==> s[i].0 in Play(s[..n]).last && Play(s[..n]).last[s[i].0] >= s[i].1
  {
    if n > 0 {
      R3_last(s, n - 1);
      assert s[..n][..n - 1] == s[..n - 1];
      // ? assert Fair(Play(s[..n - 1]), s[n - 1]);
    }
  }

  // R4 · a lemma call at the prefix before j, `R3_last(s, j);`, changes the CONTEXT: it gives the
  // state Play(s[..j]) that event j was tested in, with every earlier event's score below last.
  // Fair at j is known from AllFair(s) with no step, and the two together order the scores.
  lemma R4_order(s: seq<(nat, nat)>, i: nat, j: nat)
    requires AllFair(s) && i < j < |s| && s[i].0 == s[j].0
    ensures s[i].1 <= s[j].1
  {
    // ? assert Fair(Play(s[..j]), s[j]);
    R3_last(s, j);                            // ◀ R4
  }

  // R5 · `forall i, j | R(i, j) ensures Q(i, j) { L(i, j); }` changes the CONTEXT: it proves
  // Q for arbitrary i, j with R (the body calls a per-pair lemma there), then
  // `forall i, j :: R(i, j) ==> Q(i, j)` is known. A per-pair lemma alone gives one pair.
  lemma R5_all(s: seq<(nat, nat)>)
    requires AllFair(s)
    ensures forall i, j :: 0 <= i < j < |s| && s[i].0 == s[j].0 ==> s[i].1 <= s[j].1
  {
    forall i, j | 0 <= i < j < |s| && s[i].0 == s[j].0 ensures s[i].1 <= s[j].1 {
      R4_order(s, i, j);                      // ◀ R5
    }
  }

  // R6 · a goal about every member of a set comprehension changes the GOAL: for
  // `forall e :: e in Ups(s) ==> P(e)`, membership e in Ups(s) gives the positions i, j behind e
  // by itself (the probe), so the goal is P((s[i].1, s[j].1)) at those positions. The one step is
  // to put the fact about all pairs in the context (here the R5 lemma); after it nothing more is
  // needed: no `var i, j :| …`, no per-member step.
  lemma R6_members(s: seq<(nat, nat)>)
    requires AllFair(s)
    ensures forall e :: e in Ups(s) ==> e.0 <= e.1
  {
    // ? assert forall e :: e in Ups(s) ==> exists i, j :: 0 <= i < j < |s| && e == (s[i].1, s[j].1);
    R5_all(s);                                // ◀ R6
  }

  // R7 · the lemma's own call on a shorter WALK changes the CONTEXT, and it works because the
  // statement is about walks, not loops. A prefix c[..|c| - 1] of a walk is again a walk, so the
  // call there is the induction hypothesis. A prefix of a loop is not a loop (it need not end
  // where it starts: the probe), so a lemma stated for loops only could not call itself: state
  // the induction for the weaker shape, then apply it to the loop.
  lemma {:induction false} R7_upwalk(E: set<(nat, nat)>, c: seq<nat>)
    requires forall e :: e in E ==> e.0 <= e.1
    requires Walk(E, c)
    ensures c[0] <= c[|c| - 1]
    decreases |c|
  {
    // ? assert Loop(E, c) ==> Loop(E, c[..|c| - 1]);
    if |c| > 1 {
      R7_upwalk(E, c[..|c| - 1]);             // ◀ R7
    }
  }

  // R8 · `forall c | P(c) ensures false { L(c); }` changes the CONTEXT: for a goal
  // `forall c :: !P(c)` ("there is no such c"), it names an arbitrary c with P(c) and proves a
  // contradiction there; the body calls the lemma that, for that c, contradicts P. Without the
  // statement there is no c to call the lemma with.
  lemma R8_noDrop(E: set<(nat, nat)>)
    requires forall e :: e in E ==> e.0 <= e.1
    ensures forall c :: !(Walk(E, c) && c[|c| - 1] < c[0])
  {
    // ? assert forall c :: Walk(E, c) ==> c[0] <= c[|c| - 1];
    forall c | Walk(E, c) && c[|c| - 1] < c[0] ensures false {
      R7_upwalk(E, c);                        // ◀ R8
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R4 + R5 + R6 + R7: a walk along Ups(s) never goes down. The forall statement (R5) gives
  // the fact about all pairs; every member of Ups(s) then goes up with no step (R6), and that is
  // the requires of the set-level lemma R7_upwalk.
  lemma W1_walk(s: seq<(nat, nat)>, c: seq<nat>)
    requires AllFair(s) && Walk(Ups(s), c)
    ensures c[0] <= c[|c| - 1]
  {
    // ? assert forall i, j :: 0 <= i < j < |s| && s[i].0 == s[j].0 ==> s[i].1 <= s[j].1;
    forall i, j | 0 <= i < j < |s| && s[i].0 == s[j].0 ensures s[i].1 <= s[j].1 {
      R4_order(s, i, j);                      // ◀ W1
    }
    // ? assert forall e :: e in Ups(s) ==> e.0 <= e.1;
    R7_upwalk(Ups(s), c);                     // ◀ W1
  }
}
