/* Guide for H127 (1F1B timing: dependencies, one op per cycle, makespan).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/18_rdma_and_collectives/H127_pipeline_1f1b_timing/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H127` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a deck of cards and a relay
of workers passing the cards along; no stages, no microbatches).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes and `match`, sequences, slices and
`seq` comprehensions, recursive functions).
*/
module H127Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A deck of 2 * n cards: the red cards Red(0) .. Red(n - 1), then the blue cards
  // Blue(0) .. Blue(n - 1). It is two comprehensions joined with +.
  datatype Card = Red(v: nat) | Blue(v: nat)

  function Deck(n: nat): seq<Card>
  {
    seq(n, i requires 0 <= i < n => Red(i)) + seq(n, i requires 0 <= i < n => Blue(i))
  }

  // Slot(n, c): where card c lies in Deck(n), as a closed form (a `match` with one case per
  // constructor).
  function Slot(n: nat, c: Card): nat
  {
    match c
    case Red(v) => v
    case Blue(v) => n + v
  }

  // A relay of w workers passes the n red cards along, in order, one card per worker per cycle
  // at most. p[i] = how many cards worker i has handled. In a cycle, worker i handles its next
  // card Red(p[i]) if it has one left and, for i > 0, worker i - 1 handled that card in an
  // earlier cycle. GStep is one cycle (all workers at once), GRun(w, n, t) the state after t
  // cycles: a ghost simulation by recursion on t.
  ghost predicate GOk(w: nat, n: nat, p: seq<nat>)
  {
    |p| == w && forall i :: 0 <= i < w ==> p[i] <= n
  }

  ghost function GStep(w: nat, n: nat, p: seq<nat>): seq<nat>
    requires GOk(w, n, p)
  {
    seq(w, i requires 0 <= i < w =>
      if p[i] < n && (i == 0 || Red(p[i]) in Deck(n)[..p[i - 1]]) then p[i] + 1 else p[i])
  }

  ghost function GRun(w: nat, n: nat, t: nat): seq<nat>
    ensures GOk(w, n, GRun(w, n, t))
  {
    if t == 0 then seq(w, i => 0) else GStep(w, n, GRun(w, n, t - 1))
  }

  // the closed form: after t cycles worker i has handled t - i cards, between 0 and n
  function Handled(n: nat, t: nat, i: nat): nat
  {
    if t < i then 0 else if t - i < n then t - i else n
  }

  // ==== Part R ===============================================================================

  // R1 · an empty lemma as a check of a closed form changes nothing in the CONTEXT: it shows
  // what the verifier does alone. Indexing a concatenation of comprehensions splits into one
  // case per part, and linear arithmetic (with / and % by a literal) is decided outright. So a
  // right closed form verifies with an empty body, and a wrong one fails with a clause that
  // names the case it gets wrong.
  lemma R1_check(n: nat, k: nat)
    requires k < 2 * n
    ensures Slot(n, Deck(n)[k]) == k
  {
    // ? assert k < n ==> Deck(n)[k] == Red(k);
    // ? assert Deck(n)[k] == Red(k);
    // ? assert Slot(n, Deck(n)[k]) == k + 1;
  }

  // R2 · a predicate body that indexes p changes the GOAL LIST: the body must be well-formed on
  // its own, for every p. `|p| == n &&` first puts the length in the CONTEXT of everything
  // after the &&, so the p[i] behind it is in range.
  ghost predicate R2_Small(n: nat, p: seq<nat>)
  {
    |p| == n &&                                  // ◀ R2
    forall i :: 0 <= i < n ==> p[i] <= 5
  }

  // R3 · `assert s[j] == x;` (a position witness) changes the CONTEXT: it puts the term s[j]
  // into the proof. `x in s[..c]` is "some index below c holds x", and the verifier never
  // invents that index; with s[j] known, it proves x in s[..c] for j < c. The other direction
  // (x in s[..c], so its index is below c) needs no witness: the index comes with the fact.
  lemma R3_in(n: nat, c: Card, x: nat)
    requires x <= 2 * n && c.v < n
    ensures c in Deck(n)[..x] <==> Slot(n, c) < x
  {
    // ? assert c in Deck(n)[..x] ==> Slot(n, c) < x;
    // ? assert Slot(n, c) < x ==> c in Deck(n)[..x];
    assert Deck(n)[Slot(n, c)] == c;             // ◀ R3
  }

  // the relay's invariant: worker i has handled exactly Handled(n, t, i) cards
  ghost predicate GInv(w: nat, n: nat, t: nat, p: seq<nat>)
  {
    |p| == w && forall i :: 0 <= i < w ==> p[i] == Handled(n, t, i)
  }

  // R4 · `forall i | R(i) ensures Q(i) { … }` changes the CONTEXT: the body proves Q(i) for an
  // arbitrary i, with lemma calls at i, and afterwards forall i :: R(i) ==> Q(i) is known.
  // Here Q(i) is the invariant's clause for worker i one cycle later. Worker i's readiness
  // tests Red(p[i]) in a prefix, so each i needs the R3 witness lemma, at i's own card.
  lemma R4_step(w: nat, n: nat, t: nat, p: seq<nat>)
    requires GInv(w, n, t, p)
    ensures GInv(w, n, t + 1, GStep(w, n, p))
  {
    forall i | 0 <= i < w
      ensures GStep(w, n, p)[i] == Handled(n, t + 1, i)
    {
      if 0 < i && p[i] < n {
        R3_in(n, Red(p[i]), p[i - 1]);           // ◀ R4
      }
    }
  }

  // R5 · induction on time, `{:induction false}` plus a recursive call, changes the CONTEXT.
  // The recursive call at t - 1 puts the invariant at GRun(w, n, t - 1) into the context (the
  // induction hypothesis); the step lemma R4 at that state then gives it at GStep of it, which
  // is GRun(w, n, t) by GRun's definition. {:induction false} turns off Dafny's own induction,
  // so the hypothesis is there only through your call.
  lemma {:induction false} R5_run(w: nat, n: nat, t: nat)
    ensures GInv(w, n, t, GRun(w, n, t))
  {
    if t > 0 {
      R5_run(w, n, t - 1);                       // ◀ R5
      R4_step(w, n, t - 1, GRun(w, n, t - 1));   // ◀ R5
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R5 + a call at a chosen time: reading a fact off the simulation. The invariant at
  // GRun(w, n, t) holds for every t (R5); call it at the t you need, here the cycle by which
  // worker i has handled all n cards. The closed form does the rest.
  lemma W1_finish(w: nat, n: nat, i: nat)
    requires i < w
    ensures GRun(w, n, i + n)[i] == n
  {
    // ? assert GRun(w, n, i + n)[i] == n;
    R5_run(w, n, i + n);                         // ◀ W1
  }

  // W2 · `match` on a sequence element + R3: a different witness per case. Seen is defined by a
  // match on Deck(n)[k], so the proof matches on the same expression: in each case
  // Deck(n)[k] == Red(v) (or Blue(v)) is known, and Seen unfolds to that case's test. A red
  // card tests itself, whose index k is already in the proof; a blue card tests its red twin,
  // whose index v is not, so only the Blue case needs the R3 lemma.
  ghost predicate Seen(n: nat, k: nat, x: nat)
    requires k < 2 * n && x <= 2 * n
  {
    match Deck(n)[k]
    case Red(v) => Red(v) in Deck(n)[..x]
    case Blue(v) => Red(v) in Deck(n)[..x]
  }

  lemma W2_seen(n: nat, k: nat, x: nat)
    requires k < 2 * n && x <= 2 * n
    ensures Seen(n, k, x) <==> (if k < n then k else k - n) < x
  {
    match Deck(n)[k]
    case Red(v) =>
    case Blue(v) =>
      R3_in(n, Red(v), x);                       // ◀ W2
  }
}
