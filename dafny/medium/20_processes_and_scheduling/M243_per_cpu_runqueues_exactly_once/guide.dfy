/* Guide for M243 (Per-CPU run queues: each task in exactly one queue).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/20_processes_and_scheduling/M243_per_cpu_runqueues_exactly_once/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M243` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a card game, not run queues).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, sequences and slices, datatypes with update
syntax `d.(f := v)`, ghost predicates, multisets `multiset{x}` with `+` and `-`).
*/
module M243Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A card game: a deck (deck[0] is the top card) and one player's hand (newest card last), plus
  // `cards`, the multiset of every card still in the game. Cards are ints and two cards may show
  // the same face, so the piles are compared as multisets: multiset(s) counts each value of s.
  // Kept(g): the deck and the hand together hold exactly the cards in the game.
  // Draw: the top card of the deck goes to the end of the hand.
  // Cut(k): the first k cards of the deck go under the rest.
  // Play: the newest card in the hand is played and leaves the game.
  // Move: one Draw, Cut or Play. Draws(tr): tr starts Kept and each next game is one Draw later.
  datatype Game = Game(deck: seq<int>, hand: seq<int>, cards: multiset<int>)

  ghost predicate Kept(g: Game)
  {
    multiset(g.deck) + multiset(g.hand) == g.cards
  }

  ghost predicate Draw(g: Game, g': Game)
  {
    |g.deck| > 0 && g' == g.(deck := g.deck[1..], hand := g.hand + [g.deck[0]])
  }

  ghost predicate Cut(g: Game, g': Game, k: int)
  {
    0 <= k <= |g.deck| && g' == g.(deck := g.deck[k..] + g.deck[..k])
  }

  ghost predicate Play(g: Game, g': Game)
  {
    |g.hand| > 0
    && g' == g.(hand := g.hand[..|g.hand| - 1], cards := g.cards - multiset{g.hand[|g.hand| - 1]})
  }

  ghost predicate Move(g: Game, g': Game)
  {
    Draw(g, g') || (exists k :: Cut(g, g', k)) || Play(g, g')
  }

  ghost predicate Draws(tr: seq<Game>)
  {
    |tr| > 0 && Kept(tr[0]) && forall i :: 0 <= i < |tr| - 1 ==> Draw(tr[i], tr[i + 1])
  }

  // ==== Part R ===============================================================================

  // R1 · `assert s == [s[0]] + s[1..];` changes the CONTEXT. The verifier knows
  // multiset(u + v) == multiset(u) + multiset(v) only for a `+` term it has seen: one written in
  // the proof, or in a definition it unfolds. The new hand g.hand + [g.deck[0]] is written that
  // way in Draw, so its multiset is known; the old deck is
  // not, so the verifier cannot say which cards the slice g.deck[1..] lost. The split writes the
  // old deck as a `+` of the two parts the step separates, and then the multiset arithmetic is
  // automatic. Cut a sequence where the step cuts it: here after the head.
  lemma R1_draw(g: Game, g': Game)
    requires Kept(g) && Draw(g, g')
    ensures Kept(g')
  {
    // ? assert multiset(g'.hand) == multiset(g.hand) + multiset{g.deck[0]};
    // ? assert multiset(g.deck) == multiset{g.deck[0]} + multiset(g'.deck);
    assert g.deck == [g.deck[0]] + g.deck[1..];       // ◀ R1
  }

  // R2 · `if k :| P(k) { A } else { B }` (a binding guard) changes the CONTEXT. A fact
  // `exists k :: P(k)` gives the verifier no name for k, and a proof step that mentions k (a
  // split at k, a lemma call with k) cannot be written. The guard tests whether some k has P(k)
  // and, in A, names one; in B the verifier knows no k has P(k), so the other disjuncts hold.
  // Several names at once: `if i, j :| Q(i, j)`. The plain form `var k :| P(k);` names a k when
  // the exists is already known. Here A splits the deck at the named k.
  lemma R2_cut_or_draw(g: Game, g': Game)
    requires Kept(g) && (Draw(g, g') || exists k :: Cut(g, g', k))
    ensures Kept(g')
  {
    if k :| Cut(g, g', k) {
      assert g.deck == g.deck[..k] + g.deck[k..];     // ◀ R2
    } else {
      // ? assert Draw(g, g');
      R1_draw(g, g');                                 // ◀ R2
    }
  }

  // R3 · an induction over the index of a trace changes the CONTEXT. To know a fact at every
  // state of tr, prove it at one index i by induction on i: the recursive call at i - 1 is the
  // induction hypothesis (the fact at tr[i - 1]), and the step lemma moves it along the step
  // from tr[i - 1] to tr[i], which the trace predicate gives at that pair. At i == 0 the trace
  // predicate states it directly. `{:induction false}` keeps Dafny from trying its own
  // induction, so the recursive call is the only source of the hypothesis.
  lemma {:induction false} R3_at(tr: seq<Game>, i: int)
    requires Draws(tr) && 0 <= i < |tr|
    ensures Kept(tr[i])
  {
    if i > 0 {
      // ? assert Draw(tr[i - 1], tr[i]);
      R3_at(tr, i - 1);                               // ◀ R3
      R1_draw(tr[i - 1], tr[i]);                      // ◀ R3
    }
  }

  // R4 · `forall i | R(i) { L(i); }` (a forall statement) changes the CONTEXT. It proves L's
  // ensures for an arbitrary i with R(i), then knows `forall i :: R(i) ==> (L's ensures at i)`.
  // That turns R3's one-index lemma into the every-index fact a trace theorem states.
  lemma R4_every(tr: seq<Game>)
    requires Draws(tr)
    ensures forall i :: 0 <= i < |tr| ==> Kept(tr[i])
  {
    forall i | 0 <= i < |tr| { R3_at(tr, i); }        // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: every Move keeps Kept. One branch per kind of move, each step's parameter named
  // by a binding guard. Play cuts the hand before its LAST card, so its split is the other way
  // round, all but the last card plus the last card. Each case is a lemma of its own (R1_draw,
  // W1_play): every split and multiset fact stays inside its lemma, and the case analysis only
  // calls them. Proving every case inline in one lemma can exhaust the verifier's resources.
  lemma W1_play(g: Game, g': Game)
    requires Kept(g) && Play(g, g')
    ensures Kept(g')
  {
    var h := g.hand;
    assert h == h[..|h| - 1] + [h[|h| - 1]];          // ◀ W1
  }

  lemma W1_move(g: Game, g': Game)
    requires Kept(g) && Move(g, g')
    ensures Kept(g')
  {
    if Draw(g, g') {
      R1_draw(g, g');                                 // ◀ W1
    } else if k :| Cut(g, g', k) {
      assert g.deck == g.deck[..k] + g.deck[k..];     // ◀ W1
    } else {
      W1_play(g, g');                                 // ◀ W1
    }
  }
}
