/* Guide for H141 (Futex mutex: mutual exclusion and no lost wakeup).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` (or `// ◀ Wk`) is the step that entry teaches. Comment it out
    (Cmd+/): the error that the step fixes appears. Uncomment it: the error goes away.
    cheatsheet.md lists, for every step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal:
    `tools/check-file dafny/hard/20_processes_and_scheduling/H141_futex_mutex_no_lost_wakeup/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H141` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a pool and its lifeguards, not a
lock word and threads).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes, datatype update `d.(f := v)`,
sequences and sequence update `s[i := v]`, `exists` and `forall`, `forall` statements, a protocol
as ghost predicates `Init`/`Next` with an inductive invariant).
*/
module H141Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A person at a pool is on the deck, swimming, or in the lifeguard chair.
  datatype Spot = Deck | Swim | Guard

  // Has(xs, v): some person in xs is at v. An `exists`, like the exercise's Any.
  ghost predicate Has(xs: seq<Spot>, v: Spot)
  {
    exists i :: 0 <= i < |xs| && xs[i] == v
  }

  // The pool's steps; xs[i] is person i, and each step moves person i (Shift also moves j).
  // Dive: from the deck into the water, only while someone guards.
  ghost predicate Dive(xs: seq<Spot>, ys: seq<Spot>, i: int)
  {
    0 <= i < |xs| && xs[i] == Deck && Has(xs, Guard) && ys == xs[i := Swim]
  }

  // Out: from the water back to the deck.
  ghost predicate Out(xs: seq<Spot>, ys: seq<Spot>, i: int)
  {
    0 <= i < |xs| && xs[i] == Swim && ys == xs[i := Deck]
  }

  // Sit: from the deck into the lifeguard chair.
  ghost predicate Sit(xs: seq<Spot>, ys: seq<Spot>, i: int)
  {
    0 <= i < |xs| && xs[i] == Deck && ys == xs[i := Guard]
  }

  // Stand: a lifeguard leaves the chair, only when nobody swims.
  ghost predicate Stand(xs: seq<Spot>, ys: seq<Spot>, i: int)
  {
    0 <= i < |xs| && xs[i] == Guard && !Has(xs, Swim) && ys == xs[i := Deck]
  }

  // Shift: lifeguard i hands the chair to j, who is on the deck. Two people move at once.
  ghost predicate Shift(xs: seq<Spot>, ys: seq<Spot>, i: int, j: int)
  {
    0 <= i < |xs| && 0 <= j < |xs| && xs[i] == Guard && xs[j] == Deck && ys == xs[i := Deck][j := Guard]
  }

  ghost predicate PStep(xs: seq<Spot>, ys: seq<Spot>, i: int)
  {
    Dive(xs, ys, i) || Out(xs, ys, i) || Sit(xs, ys, i) || Stand(xs, ys, i) || (exists j :: Shift(xs, ys, i, j))
  }

  ghost predicate PNext(xs: seq<Spot>, ys: seq<Spot>)
  {
    exists i :: PStep(xs, ys, i)
  }

  ghost predicate PInit(xs: seq<Spot>)
  {
    forall i :: 0 <= i < |xs| ==> xs[i] == Deck
  }

  ghost predicate PTrace(t: seq<seq<Spot>>)
  {
    0 < |t| && PInit(t[0]) && forall k :: 0 <= k < |t| - 1 ==> PNext(t[k], t[k + 1])
  }

  // nobody swims unguarded (this one is inductive by itself; the exercise's Safety is not)
  ghost predicate PSafe(xs: seq<Spot>)
  {
    Has(xs, Swim) ==> Has(xs, Guard)
  }

  // ==== Part R ===============================================================================

  // R1 · `assert P(t);` before an `exists` goal changes the CONTEXT. The verifier never invents a
  // witness: it tries only terms already in the proof. Asserting the fact at the witness k puts
  // the term xs[k := v][k] in, and Has(xs[k := v], v) follows.
  lemma R1_enter(xs: seq<Spot>, k: int, v: Spot)
    requires 0 <= k < |xs|
    ensures Has(xs[k := v], v)
  {
    assert xs[k := v][k] == v;              // ◀ R1
  }

  // R2 · `k :| P(k);` changes the CONTEXT: a known `exists` becomes a name k with P(k). Here the
  // person at v stays there when someone else (j) moves: name them (k :|), then assert their
  // spot in the new sequence (R1). (k is declared first, as 0, only so that the file still
  // resolves with the step commented out; usually you write `var k :| …;`.)
  lemma R2_stay(xs: seq<Spot>, j: int, u: Spot, v: Spot)
    requires 0 <= j < |xs| && xs[j] != v && Has(xs, v)
    ensures Has(xs[j := u], v)
  {
    var k := 0;
    // ? assert xs[k] == v;
    k :| 0 <= k < |xs| && xs[k] == v;       // ◀ R2
    assert xs[j := u][k] == v;              // ◀ R2
  }

  // R3 · `forall v | R(v) ensures Q(v) { … }` changes the CONTEXT: it proves Q(v) for an
  // arbitrary v with R(v) (the body may call a lemma at v); afterwards the `forall` is known.
  // This is how one lemma states "every spot other than the mover's old one stays occupied".
  lemma R3_stayAll(xs: seq<Spot>, j: int, u: Spot)
    requires 0 <= j < |xs|
    ensures forall v :: v != xs[j] && Has(xs, v) ==> Has(xs[j := u], v)
  {
    forall v | v != xs[j] && Has(xs, v)
      ensures Has(xs[j := u], v)
    {
      R2_stay(xs, j, u, v);                 // ◀ R3
    }
  }

  // R4 · `i :| PStep(xs, ys, i);` names the actor. PNext(xs, ys) says only that SOME person
  // steps; to call a lemma at that person you need a name. (Declared first as 0, as in R2.)
  lemma R4_actor(xs: seq<Spot>, ys: seq<Spot>)
    requires exists i :: Sit(xs, ys, i)
    ensures Has(ys, Guard)
  {
    var i := 0;
    i :| Sit(xs, ys, i);                    // ◀ R4
    R1_enter(xs, i, Guard);
  }

  // R5 · `if j :| P(j) { A } else { B }` changes the CONTEXT of each branch: in A some j with
  // P(j) exists and j names it; in B no such j exists (`forall j :: !P(j)`). It splits a step
  // that hides a second actor from the steps that do not.
  lemma R5_split(xs: seq<Spot>, ys: seq<Spot>, i: int)
    requires PStep(xs, ys, i)
  {
    if j :| Shift(xs, ys, i, j) {
      // ? assert ys == xs[i := Deck][j := Guard];
    } else {
      // ? assert forall j :: !Shift(xs, ys, i, j);
      // ? assert ys == xs[i := ys[i]];
    }
  }

  // R6 · an intermediate value. Two updates at once, xs[i := a][j := b], are one update after
  // another: name the middle m := xs[i := a], and a one-update lemma applies twice, once from xs
  // to m (at i) and once from m to the result (at j).
  lemma R6_middle(xs: seq<Spot>, i: int, j: int)
    requires 0 <= i < |xs| && 0 <= j < |xs| && i != j && xs[i] == Guard && xs[j] == Deck
    ensures Has(xs, Swim) ==> Has(xs[i := Deck][j := Guard], Swim)
  {
    var m := xs[i := Deck];
    // ? assert xs[i := Deck][j := Guard] == m[j := Guard];
    R3_stayAll(xs, i, Deck);                // ◀ R6
    R3_stayAll(m, j, Guard);                // ◀ R6
  }

  // ==== Part W ===============================================================================

  // W1 · the backward direction needs no step. A spot occupied after j moves (other than j's
  // new spot u) was occupied before. The hypothesis Has(xs[j := u], v) hands the verifier a
  // person k with xs[j := u][k] == v; k != j because v != u, so it reads xs[k] == v by itself,
  // and that term is the witness for Has(xs, v). The forward direction (R3) is different: there
  // the term in the NEW sequence is missing until you assert it (the probe).
  lemma W1_back(xs: seq<Spot>, j: int, u: Spot)
    requires 0 <= j < |xs|
    ensures forall v :: v != u && Has(xs[j := u], v) ==> Has(xs, v)
  {
    // ? assert forall v :: v != xs[j] && Has(xs, v) ==> Has(xs[j := u], v);
  }

  // W2 · R4 + R5 + R3 + R1: every step keeps PSafe. Name the actor (R4). Split off Shift, the
  // one step that moves two people (R5). Other steps move i alone: the forward lemma at i
  // carries Guard across Dive and Out, and mentions ys[i] (the mover's new spot) for Sit; the
  // backward direction (W1) is automatic. Shift: the new lifeguard j is the witness (R1),
  // asserted in the middle sequence m.
  lemma W2_step(xs: seq<Spot>, ys: seq<Spot>)
    requires PSafe(xs) && PNext(xs, ys)
    ensures PSafe(ys)
  {
    var i :| PStep(xs, ys, i);
    if j :| Shift(xs, ys, i, j) {
      var m := xs[i := Deck];
      R1_enter(m, j, Guard);                      // ◀ W2
    } else {
      R3_stayAll(xs, i, ys[i]);                   // ◀ W2
    }
  }

  // W3 · induction over the index of a trace, then a forall statement: PSafe at every index.
  // Index 0: PInit gives PSafe with no step. Index k > 0: the call at k - 1, then W2 on the
  // pair. The forall statement's body is one lemma call, so it needs no `ensures`.
  lemma W3_at(t: seq<seq<Spot>>, k: int)
    requires PTrace(t) && 0 <= k < |t|
    ensures PSafe(t[k])
  {
    if k > 0 {
      W3_at(t, k - 1);                            // ◀ W3
      W2_step(t[k - 1], t[k]);                    // ◀ W3
    }
  }

  lemma W3_trace(t: seq<seq<Spot>>)
    requires PTrace(t)
    ensures forall k :: 0 <= k < |t| ==> PSafe(t[k])
  {
    forall k | 0 <= k < |t| {
      W3_at(t, k);                                // ◀ W3
    }
  }
}
