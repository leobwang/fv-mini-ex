/* Guide for H155 (An event-driven single-server queue simulator agrees with Lindley's recursion).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see. A step can be one line of a predicate: commenting it out
    removes that clause from every lemma that uses the predicate.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/23_discrete_event_and_physics_simulation/H155_event_driven_queue_matches_lindley/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H155` runs every experiment and
    prints what it says (it needs all four files of the folder: if you moved solution.dfy away to
    avoid spoilers, put it back first).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (two piles of cards).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes with update syntax
`d.(f := v)`, sequences, ghost predicates, `if` in a lemma body) and M276 (induction by a recursive
lemma call, a recursion through the larger of two numbers).
*/
module H155Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  function Larger(u: int, v: int): int { if u >= v then u else v }

  // High(x, k): the largest of x[0], …, x[k].
  ghost function High(x: seq<int>, k: nat): int
    requires k < |x|
  {
    if k == 0 then x[0] else Larger(x[k], High(x, k - 1))
  }

  // The first m of these running maxima.
  ghost function Highs(x: seq<int>, m: nat): seq<int>
    requires m <= |x|
  {
    seq(m, i requires 0 <= i < m => High(x, i))
  }

  // A copier writes the running maxima of a list x, in two moves. Pick reads the next number and
  // keeps the larger of it and the last number written in its hand. Put writes the hand down.
  datatype Copier = Copier(seen: nat, held: bool, hand: int, out: seq<int>)

  function Pick(x: seq<int>, c: Copier): Copier
    requires !c.held && c.seen < |x|
  {
    var h := if c.out == [] then x[c.seen] else Larger(x[c.seen], c.out[|c.out| - 1]);
    c.(seen := c.seen + 1, held := true, hand := h)
  }

  function Put(c: Copier): Copier
    requires c.held
  {
    c.(held := false, out := c.out + [c.hand])
  }

  // Two piles of numbered cards, x and y, each in ascending order. A move takes the smaller of the
  // two top cards (on a tie, the one from y). i and j count the cards taken from x and from y, and
  // last is the card taken last (0 before the first move).
  datatype Piles = Piles(i: nat, j: nat, last: int)

  ghost predicate Asc(x: seq<int>)
  {
    forall p, q :: 0 <= p < q < |x| ==> x[p] <= x[q]
  }

  predicate CanX(x: seq<int>, y: seq<int>, m: Piles)
  {
    m.i < |x| && (m.j >= |y| || x[m.i] < y[m.j])
  }

  predicate CanY(x: seq<int>, y: seq<int>, m: Piles)
  {
    m.j < |y| && (m.i >= |x| || y[m.j] <= x[m.i])
  }

  function TakeX(x: seq<int>, m: Piles): Piles
    requires m.i < |x|
  {
    Piles(m.i + 1, m.j, x[m.i])
  }

  function TakeY(y: seq<int>, m: Piles): Piles
    requires m.j < |y|
  {
    Piles(m.i, m.j + 1, y[m.j])
  }

  ghost predicate Move(x: seq<int>, y: seq<int>, m: Piles, m': Piles)
  {
    (CanX(x, y, m) && m' == TakeX(x, m)) || (CanY(x, y, m) && m' == TakeY(y, m))
  }

  ghost predicate Game(x: seq<int>, y: seq<int>, g: seq<Piles>)
  {
    |g| > 0 && g[0] == Piles(0, 0, 0) && forall i :: 0 <= i < |g| - 1 ==> Move(x, y, g[i], g[i + 1])
  }

  // A frog on the number line starts at 6. It hops 3 further, only from a place below 20, or to
  // the double, only from a place below 10.
  ghost predicate Hop(u: int, v: int) { (u < 20 && v == u + 3) || (u < 10 && v == 2 * u) }

  ghost predicate Path(p: seq<int>)
  {
    |p| > 0 && p[0] == 6 && forall i :: 0 <= i < |p| - 1 ==> Hop(p[i], p[i + 1])
  }

  // ==== Part R ===============================================================================

  // R1 · a conjunct of an invariant changes the CONTEXT (every lemma may use it before a move) and
  // the GOAL LIST (every lemma has to prove it after the move). The claim is `out == Highs(…)`:
  // what is written is right. Put cannot keep that claim by itself, because it writes down the
  // hand, and the claim says nothing about the hand. Remove the hand's line, and Put's error names
  // the line that breaks (its "Related location"), not the line that is missing. To find the
  // missing one, ask what the move reads: here c.hand. Then say what that field means. The new
  // line must be kept too: R1_pick proves it, from the claim.
  ghost predicate Copied(x: seq<int>, c: Copier)
  {
    && c.seen <= |x|                                                   // ◀ R2
    && c.seen == |c.out| + (if c.held then 1 else 0)                   // ◀ R2
    && c.out == Highs(x, |c.out|)
    && (c.held ==> c.hand == High(x, |c.out|))                         // ◀ R1
  }

  lemma R1_put(x: seq<int>, c: Copier)
    requires Copied(x, c) && c.held
    ensures Copied(x, Put(c))
  {
    // ? assert Put(c).out[|c.out|] == c.hand;
    // ? assert Put(c).out[|c.out|] == High(x, |c.out|);
  }

  lemma R1_pick(x: seq<int>, c: Copier)
    requires Copied(x, c) && !c.held && c.seen < |x|
    ensures Copied(x, Pick(x, c))
  {
  }

  // R2 · the order of the conjuncts changes the CONTEXT inside the predicate: a line may use the
  // lines above it, and nothing else. High(x, |c.out|) requires |c.out| < |x|. That comes from the
  // two counter lines above, and from the guard `c.held ==>` in front of it. So bounds go first,
  // then the lines that index with them. The probes ask the same questions in a lemma.
  lemma R2_bounds(x: seq<int>, c: Copier)
    requires Copied(x, c)
  {
    // ? assert c.held ==> |c.out| < |x|;
    // ? assert |c.out| < |x|;
  }

  // R3 · a guard of a move that takes the smaller one changes the CONTEXT: in TakeX's lemma,
  // CanX says that x's top card is below y's. That is what keeps "no top card is below the last
  // card taken": y's top card by the guard, x's next one because the pile ascends. And that
  // invariant is what makes `last` never go down. Each line starts with a guard, because an empty
  // pile has no top card. (The last probe is true in every game, and still unknown here: no line
  // of Ahead says it. A lemma about one move knows only what its requires say.)
  ghost predicate Ahead(x: seq<int>, y: seq<int>, m: Piles)
  {
    && (m.i < |x| ==> m.last <= x[m.i])                                // ◀ R3
    && (m.j < |y| ==> m.last <= y[m.j])                                // ◀ R3
  }

  lemma R3_takeX(x: seq<int>, y: seq<int>, m: Piles)
    requires Asc(x) && Ahead(x, y, m)
    requires CanX(x, y, m)                                             // ◀ R3
    ensures Ahead(x, y, TakeX(x, m))
    ensures m.last <= TakeX(x, m).last
  {
    // ? assert m.j < |y| ==> x[m.i] < y[m.j];
    // ? assert m.j < |y| ==> m.last < y[m.j];
    // ? assert m.i > 0 ==> x[m.i - 1] <= m.last;
  }

  lemma R3_takeY(x: seq<int>, y: seq<int>, m: Piles)
    requires Asc(y) && Ahead(x, y, m)
    requires CanY(x, y, m)
    ensures Ahead(x, y, TakeY(y, m))
    ensures m.last <= TakeY(y, m).last
  {
  }

  // R4 · Larger(u, v) is one of its two arguments. To know which one, the CONTEXT must hold
  // u <= v. Here u = x[p] is some card of an ascending pile, and what is known is a chain through
  // the latest card: x[p] <= x[q] (Asc), x[q] <= b, b <= v. One bound on the latest card covers
  // every earlier card, but both links after Asc are needed.
  lemma R4_wins(x: seq<int>, p: nat, q: nat, b: int, v: int)
    requires Asc(x) && p <= q < |x|
    requires x[q] <= b                                                 // ◀ R4
    requires b <= v                                                    // ◀ R4
    ensures Larger(x[p], v) == v
  {
    // ? assert x[p] <= b;
    // ? assert x[p] < v;
  }

  // R5 · `assert Hop(p[k - 1], p[k]);` changes the CONTEXT. Path holds a forall over neighbours,
  // Hop(p[i], p[i + 1]). The verifier uses it only for an i such that both p[i] and p[i + 1] are
  // mentioned. The goal mentions p[k - 1] alone, so the hop that left it is not looked at. The
  // assert mentions both ends, and then the hop's guard is known.
  lemma R5_left(p: seq<int>, k: nat)
    requires Path(p) && 1 <= k < |p|
    ensures p[k - 1] < 20
  {
    // ? assert p[k - 1] < 20;
    assert Hop(p[k - 1], p[k]);                                        // ◀ R5
  }

  // R6 · an induction along a sequence of states, by index, changes the CONTEXT: the recursive
  // call gives both ensures at k - 1. The hop from p[k - 1] to p[k] then gives them at k. So one
  // step is enough to compare p[k] with every earlier entry: the comparison goes through p[k - 1].
  // Dafny's automatic induction does not make this call for us here.
  lemma R6_path(p: seq<int>, k: nat)
    requires Path(p) && k < |p|
    ensures p[k] >= 6
    ensures forall i :: 0 <= i <= k ==> p[i] <= p[k]
  {
    if k > 0 {
      R6_path(p, k - 1);                                               // ◀ R6
      // ? assert p[k - 1] >= 6;
      // ? assert forall i :: 0 <= i < k ==> p[i] <= p[k - 1];
    }
  }

  // R7 · a forall statement with a lemma call changes the CONTEXT: the body proves the fact for one
  // arbitrary k, and afterwards it is known for every k. One call at the last index would give the
  // comparison with the last entry only.
  lemma R7_all(p: seq<int>)
    requires Path(p)
    ensures forall i, k :: 0 <= i <= k < |p| ==> p[i] <= p[k]
  {
    // ? assert forall i, k :: 0 <= i <= k < |p| ==> p[i] <= p[k];
    forall k | 0 <= k < |p|
      ensures forall i :: 0 <= i <= k ==> p[i] <= p[k]
    {
      R6_path(p, k);                                                   // ◀ R7
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R5 + R6: the invariant Ahead holds in every state of a game, and last never goes
  // down. Induction by index (R6). The assert brings in the move from g[k - 1] to g[k] (R5). A move
  // is one of two, so split on the guard of the first: where it fails, the other one holds. Each
  // side calls its move's lemma (R3). (The cards are not negative, so Ahead holds at the start,
  // where last is 0.)
  lemma W1_game(x: seq<int>, y: seq<int>, g: seq<Piles>, k: nat)
    requires Asc(x) && Asc(y) && Game(x, y, g) && k < |g|
    requires Ahead(x, y, Piles(0, 0, 0))
    ensures Ahead(x, y, g[k])
    ensures forall i :: 0 <= i <= k ==> g[i].last <= g[k].last
  {
    if k > 0 {
      W1_game(x, y, g, k - 1);                                         // ◀ W1
      // ? assert CanX(x, y, g[k - 1]) || CanY(x, y, g[k - 1]);
      assert Move(x, y, g[k - 1], g[k]);                               // ◀ W1
      if CanX(x, y, g[k - 1]) {
        R3_takeX(x, y, g[k - 1]);
      } else {
        // ? assert CanY(x, y, g[k - 1]);
        R3_takeY(x, y, g[k - 1]);
      }
    }
  }
}
