/* Guide for H161 (Sweep-line broad phase over endpoint events is sound and complete).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/23_discrete_event_and_physics_simulation/H161_sweep_line_broad_phase/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H161` runs every experiment and
    prints what it says (it needs all four files of the folder: if you moved solution.dfy away to
    avoid spoilers, put it back first).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a deck of cards, no boxes).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes, sequences, sets,
`forall` statements, `if` in a lemma body).
*/
module H161Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A card has a number n, a colour (red or not, that is black) and an id. Lower(c, d): c must lie
  // before d in a sorted deck. The smaller number goes first; between equal numbers, a red card
  // goes before a black one.
  datatype Card = Card(n: int, red: bool, id: int)

  predicate Lower(c: Card, d: Card) { c.n < d.n || (c.n == d.n && c.red && !d.red) }

  ghost predicate InOrder(q: seq<Card>)
  {
    forall a, b :: 0 <= a < b < |q| ==> !Lower(q[b], q[a])
  }

  // A walk on the integer line, starting at 0. moves lists the steps; Walk(moves, k) is the
  // position after the first k of them, and the set of all positions visited so far.
  datatype Trip = Trip(at: int, seen: set<int>)

  function Go(t: Trip, d: int): Trip { Trip(t.at + d, t.seen + {t.at + d}) }

  function Walk(moves: seq<int>, k: nat): Trip
    requires k <= |moves|
  {
    if k == 0 then Trip(0, {0}) else Go(Walk(moves, k - 1), moves[k - 1])
  }

  // A game for one player. Red card i shows the number r[i], black card j shows b[j]. The deck q
  // holds each of these cards once: red card i lies at place pr[i] of q, black card j at place
  // pb[j].
  ghost predicate Deck(r: seq<int>, b: seq<int>, q: seq<Card>, pr: seq<int>, pb: seq<int>)
  {
    && |pr| == |r| && |pb| == |b|
    && (forall c :: 0 <= c < |q| ==> 0 <= q[c].id < if q[c].red then |r| else |b|)
    && (forall i :: 0 <= i < |r| ==> 0 <= pr[i] < |q| && q[pr[i]] == Card(r[i], true, i))
    && (forall j :: 0 <= j < |b| ==> 0 <= pb[j] < |q| && q[pb[j]] == Card(b[j], false, j))
    && (forall c :: 0 <= c < |q| ==> c == if q[c].red then pr[q[c].id] else pb[q[c].id])
  }

  // The player turns the cards of the deck over, one by one. A red card is put on the table and
  // stays there. A black card j scores the pair (i, j) for every red card i on the table.
  datatype Table = Table(reds: set<int>, score: multiset<(int, int)>)

  function Turn(t: Table, c: Card): Table
  {
    if c.red then Table(t.reds + {c.id}, t.score)
    else Table(t.reds, t.score + multiset(set i | i in t.reds :: (i, c.id)))
  }

  function Play(q: seq<Card>, k: nat): Table
    requires k <= |q|
  {
    if k == 0 then Table({}, multiset{}) else Turn(Play(q, k - 1), q[k - 1])
  }

  // ==== Part R ===============================================================================

  // R1 · one line about a set, for every possible member: `forall i :: i in inside <==> …`. It
  // changes the CONTEXT before a step and the GOAL LIST after it. came[i] is the minute in which
  // guest i arrives, and inside is the set of guests who came before minute k. In minute k guest g
  // arrives. The new line, for k + 1, says two things about every guest other than g: one who was
  // inside still is, and one who was not still is not. The second needs its own hypothesis, that g
  // is the only one who came at k. Nobody leaves this party, so one comparison per guest is enough.
  lemma R1_guests(came: seq<int>, inside: set<int>, g: int, k: int)
    requires forall i :: i in inside <==> 0 <= i < |came| && came[i] < k   // ◀ R1
    requires 0 <= g < |came| && came[g] == k
    requires forall i :: 0 <= i < |came| && came[i] == k ==> i == g        // ◀ R1
    ensures forall i :: i in inside + {g} <==> 0 <= i < |came| && came[i] < k + 1
  {
    // ? assert g !in inside;
  }

  // R2 · counts. A multiset m counts how often it holds each element: m[x] is that number, and
  // x in m means m[x] > 0. multiset(s) of a set s holds every member once, and + adds the counts.
  // Knowing the old counts changes the CONTEXT: only from m[x] == 0 does the new count 1 follow.
  // "x is in the sum" is known without it (second probe), and says much less.
  lemma R2_count(m: multiset<int>, s: set<int>)
    requires forall x :: x in s ==> m[x] == 0        // ◀ R2
    ensures forall x :: x in s ==> (m + multiset(s))[x] == 1
  {
    // ? assert forall x :: x in s ==> multiset(s)[x] == 1;
    // ? assert forall x :: x in s ==> x in m + multiset(s);
    // ? assert forall x :: x !in s ==> (m + multiset(s))[x] == m[x];
  }

  // R3 · from a comparison to places. InOrder says: a pair in the wrong order does not occur. Read
  // it backwards, and it changes the CONTEXT at two places a and b: if q[a] must lie before q[b],
  // then a < b, because b < a would be a wrong pair and a == b would be one card.
  lemma R3_place(q: seq<Card>, a: int, b: int)
    requires 0 <= a < |q| && 0 <= b < |q|
    requires InOrder(q)                             // ◀ R3
    requires q[a].n < q[b].n                        // ◀ R3
    ensures a < b
  {
    // ? assert Lower(q[a], q[b]);
  }

  // R4 · a tie rule makes R3 an equivalence. Between a red and a black card there are no ties: one
  // of the two must lie before the other, also when the numbers are equal. So their places decide
  // the comparison of their numbers, both ways, and the tie rule decides that it is <= and not <.
  // The colours change the CONTEXT: for two cards of the same colour and number, either order is
  // allowed.
  lemma R4_tie(q: seq<Card>, a: int, b: int)
    requires 0 <= a < |q| && 0 <= b < |q| && InOrder(q)
    requires q[a].red && !q[b].red                  // ◀ R4
    ensures a < b <==> q[a].n <= q[b].n
  {
    // ? assert Lower(q[a], q[b]) || Lower(q[b], q[a]);
    // ? assert a < b ==> q[a].n < q[b].n;
  }

  // R5 · induction over a fold. A fold is a function that handles a list one element at a time and
  // carries a state along; Walk is one, with a Trip as its state. Walk(moves, k) is defined from
  // Walk(moves, k - 1), and the verifier unfolds that one step by itself (first probe). What it
  // does not have is the claim about k - 1. The recursive call changes the CONTEXT: the ensures at
  // k - 1, the induction hypothesis, becomes known. ({:induction false} turns off Dafny's automatic
  // induction, which would make the call.)
  lemma {:induction false} R5_walk(moves: seq<int>, k: nat)
    requires k <= |moves|
    ensures 0 in Walk(moves, k).seen
  {
    if k > 0 {
      // ? assert Walk(moves, k) == Go(Walk(moves, k - 1), moves[k - 1]);
      // ? assert 0 in Walk(moves, k - 1).seen;
      R5_walk(moves, k - 1);                        // ◀ R5
    }
  }

  // R6 · two multisets are equal when all counts are equal. The forall statement changes the GOAL
  // to the counts of one arbitrary pair p. `var (x, y) := p;` changes the CONTEXT: it names the two
  // numbers of p. "p is in set x, y | R(x, y) :: (x, y)" means: some x and y satisfy R, and
  // p == (x, y). The verifier does not invent those two, although it knows m[p] (first probe).
  // Once they have names, it tries them.
  lemma R6_pairs(m: multiset<(int, int)>, n: int)
    requires forall x, y :: m[(x, y)] == if 0 <= x < y < n then 1 else 0
    ensures m == multiset(set x, y | 0 <= x < y < n :: (x, y))
  {
    forall p: (int, int) ensures m[p] == multiset(set x, y | 0 <= x < y < n :: (x, y))[p] {
      // ? assert m[p] == if 0 <= p.0 < p.1 < n then 1 else 0;
      var (x, y) := p;                              // ◀ R6
      // ? assert 0 <= x < y < n ==> m[p] == 1;
    }
  }

  // R7 · witnesses for an `exists` change the CONTEXT. The verifier never invents a list; it tries
  // only terms that the proof mentions. Assert a predicate at the lists you mean, and the verifier
  // has them. Here Deck is asserted at a deck of two equal cards and their places.
  lemma R7_deck()
    ensures exists q: seq<Card>, pr: seq<int>, pb: seq<int> :: Deck([5], [5], q, pr, pb)
  {
    assert Deck([5], [5], [Card(5, true, 0), Card(5, false, 0)], [0], [1]);   // ◀ R7
  }

  // The same for the end of a run. Naming the list is not enough: the goal speaks of the state
  // after its last step. Write that state out, and the verifier runs the fold to compare.
  lemma R7_walk()
    ensures exists moves: seq<int> :: Walk(moves, |moves|).at == 0 && 2 in Walk(moves, |moves|).seen
  {
    var moves := [1, 1, -1, -1];
    assert Walk(moves, 4) == Trip(0, {0, 1, 2});    // ◀ R7
  }

  // ==== Part W ===============================================================================

  // W1 · R1 to R6 on the card game: at the end, the score holds exactly the pairs (i, j) with
  // r[i] <= b[j], each once. The player never compares two numbers; the order of the deck does it.
  // The invariant Fair has one line per field. A red card is on the table when its place is among
  // the first k (R1). A pair counts once when r[i] <= b[j] and the black card has been turned, and
  // zero times otherwise (R2).
  ghost predicate Fair(r: seq<int>, b: seq<int>, pr: seq<int>, pb: seq<int>, k: nat, t: Table)
    requires |pr| == |r| && |pb| == |b|
  {
    && (forall i :: i in t.reds <==> 0 <= i < |r| && pr[i] < k)      // ◀ W1
    && (forall i, j :: t.score[(i, j)] ==
          if 0 <= i < |r| && 0 <= j < |b| && r[i] <= b[j] && pb[j] < k then 1 else 0)
  }

  // One card keeps Fair. When black card j is turned at place k, red card i is on the table exactly
  // when pr[i] < k, and by the order and its tie rule (R3, R4) exactly when r[i] <= b[j].
  lemma {:induction false} W1_turn(r: seq<int>, b: seq<int>, q: seq<Card>,
                                   pr: seq<int>, pb: seq<int>, k: nat, t: Table)
    requires Deck(r, b, q, pr, pb)
    requires InOrder(q)                             // ◀ W1
    requires k < |q| && Fair(r, b, pr, pb, k, t)
    ensures Fair(r, b, pr, pb, k + 1, Turn(t, q[k]))
  {
    // ? assert !q[k].red ==> forall i :: i in t.reds <==> 0 <= i < |r| && r[i] <= q[k].n;
  }

  // Fair holds after any number of cards: induction on k (R5), one card at a time. t names the
  // table before the last card; that Play(q, k) is Turn(t, q[k - 1]) the verifier sees by itself.
  lemma {:induction false} W1_play(r: seq<int>, b: seq<int>, q: seq<Card>,
                                   pr: seq<int>, pb: seq<int>, k: nat)
    requires Deck(r, b, q, pr, pb) && InOrder(q) && k <= |q|
    ensures Fair(r, b, pr, pb, k, Play(q, k))
  {
    if k > 0 {
      W1_play(r, b, q, pr, pb, k - 1);              // ◀ W1
      var t := Play(q, k - 1);
      W1_turn(r, b, q, pr, pb, k - 1, t);
    }
  }

  // After the last card every place is < |q|, so Fair's count is the count in the brute-force set.
  // The equation between multisets is proved pair by pair (R6).
  lemma {:induction false} W1_score(r: seq<int>, b: seq<int>, q: seq<Card>,
                                    pr: seq<int>, pb: seq<int>)
    requires Deck(r, b, q, pr, pb) && InOrder(q)
    ensures Play(q, |q|).score ==
      multiset(set i, j | 0 <= i < |r| && 0 <= j < |b| && r[i] <= b[j] :: (i, j))
  {
    W1_play(r, b, q, pr, pb, |q|);                  // ◀ W1
    forall p: (int, int)
      ensures Play(q, |q|).score[p] ==
        multiset(set i, j | 0 <= i < |r| && 0 <= j < |b| && r[i] <= b[j] :: (i, j))[p]
    {
      var (i, j) := p;                              // ◀ W1
    }
  }
}
