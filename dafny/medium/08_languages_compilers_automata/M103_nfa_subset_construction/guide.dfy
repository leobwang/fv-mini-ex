/* Guide for M103 (Subset construction).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/08_languages_compilers_automata/M103_nfa_subset_construction/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M103` runs every experiment and prints what it says.
    To try a SKELETON checkpoint, copy your problem.dfy (or solution.dfy), edit the copy and run
    `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a frog on the integer line, not
  an automaton; W1 reads one letter and calls no lemma, W2 proves another law, Spread of a union).
The proofs here are ghost methods, not lemmas: the problem bans the word lemma outside its spec
regions, and the ban covers this file. A ghost method states and proves its contract exactly as a
lemma under {:induction false} does: Dafny never applies automatic induction to it. (A lemma may
call only lemmas, so a ghost method cannot stand in for a helper lemma in the exercise.)
Assumed: Dafny basics (functions, predicates, lemmas, `requires`/`ensures`, sets, sequences and
  slices), and E100 (an induction on a word whose hypothesis starts from a new state).
*/
module M103Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A frog sits on the integer line and reads a word. Moves(p, c) is the SET of positions it may
  // jump to from p on the letter c: on 'R' one or two steps right, on any other letter one step
  // left. It is nondeterministic: on 'R' it has two choices.
  function Moves(p: int, c: char): set<int> { if c == 'R' then {p + 1, p + 2} else {p - 1} }

  // Reach(p, w, r): some choice of jumps, reading w first letter first, takes the frog from p
  // to r. For a non-empty w it is an `exists` over the first landing s.
  predicate Reach(p: int, w: seq<char>, r: int)
    decreases |w|
  {
    if |w| == 0 then p == r else exists s :: s in Moves(p, w[0]) && Reach(s, w[1..], r)
  }

  // Image(P, c): every position the frog may land on, on the letter c, from SOME position in P.
  // A set comprehension over two bound variables (R1).
  function Image(P: set<int>, c: char): set<int>
  {
    set p, r | p in P && r in Moves(p, c) :: r
  }

  // Spread(P, w): the set of positions after reading w from anywhere in P, one Image per letter.
  // The set P changes as the word is read, so a recursive proof about Spread needs `decreases |w|`.
  function Spread(P: set<int>, w: seq<char>): set<int>
    decreases |w|
  {
    if |w| == 0 then P else Spread(Image(P, w[0]), w[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · `set p, r | p in P && r in Moves(p, c) :: r` changes the CONTEXT: a value y is a member
  // exactly when y == r for some p, r that satisfy the range. Every bound variable needs a
  // membership in the range (p in P, r in Moves(p, c)), or Dafny cannot see that the set is
  // finite and rejects it. Membership the other way round, from a member back to its p, is
  // known by itself (the probe in R1_from). To show a value IS a member, the inner fact must be
  // a term in the proof: here `p + 2 in Moves(p, 'R')`.
  ghost method R1_member(P: set<int>, p: int)
    requires p in P
    ensures p + 2 in Image(P, 'R')
  {
    // ? assert p + 2 in Image(P, 'R');
    assert p + 2 in Moves(p, 'R');   // ◀ R1
  }

  ghost method R1_from(P: set<int>, c: char, r: int)
    requires r in Image(P, c)
  {
    // ? assert exists p :: p in P && r in Moves(p, c);
  }

  // R2 · a recursive call FROM A NEW SET changes the CONTEXT. Spread(P, w) unfolds to a
  // Spread on w[1..] from Image(P, w[0]), not from P, so the induction hypothesis must be about
  // those new sets: the call puts its own ensures at Image(P, w[0]), Image(P2, w[0]) and
  // w[1..] into the context. E100 did this with one start state; here the start is a set.
  // A ghost method gets no automatic induction, so the hypothesis exists only where you call it.
  ghost method R2_mono(P: set<int>, P2: set<int>, w: seq<char>)
    requires P <= P2
    ensures Spread(P, w) <= Spread(P2, w)
    decreases |w|
  {
    if |w| > 0 {
      // ? assert Spread(P, w) == Spread(Image(P, w[0]), w[1..]);
      // ? assert Image(P, w[0]) <= Image(P2, w[0]);
      R2_mono(Image(P, w[0]), Image(P2, w[0]), w[1..]);   // ◀ R2
    }
  }

  // R3 · `s :| P(s);` (assign such that) changes the GOAL, then the CONTEXT: first the goal
  // `exists s :: P(s)`, then P(s) is known for the chosen s and nothing else. It turns a known
  // `exists` into a name you can pass to a lemma. Here the `exists` comes from unfolding Reach
  // in the requires; under `if exists x :: P(x) { … }` it comes from the guard. Usually you
  // declare and choose at once, `var s :| …;`. Here s is declared first (as p) only so that the
  // file still resolves when the step is commented out.
  ghost method R3_far(p: int, w: seq<char>, r: int)
    requires Reach(p, w, r)
    ensures r <= p + 2 * |w|
    decreases |w|
  {
    if |w| > 0 {
      var s := p;
      // ? assert exists t :: t in Moves(p, w[0]) && Reach(t, w[1..], r);
      // ? assert Reach(s, w[1..], r);
      s :| s in Moves(p, w[0]) && Reach(s, w[1..], r);   // ◀ R3
      R3_far(s, w[1..], r);                               // ◀ R3
    }
  }

  // R4 · `assert s in Image(P, c);` changes the GOAL of an `exists` over a set: the verifier
  // never invents a witness, and for `exists t :: t in Image(P, c) && t > 100` it looks for one
  // only among the terms `x in Image(P, c)` already in the proof. The assert puts s there (and
  // is proved by R1, since `s in Moves(p, c)` is known); then s is the witness.
  ghost method R4_witness(P: set<int>, c: char, p: int, s: int)
    requires p in P && s in Moves(p, c) && s > 100
    ensures exists t :: t in Image(P, c) && t > 100
  {
    assert s in Image(P, c);   // ◀ R4
  }

  // R5 · `assert x in A * B;` changes the CONTEXT: a set with a member is not empty. The
  // verifier knows x in A and x in B, but proving `A * B != {}` needs the term `x in A * B`.
  // The other way, `var y :| y in A * B;` names a member of a set known to be non-empty (R3).
  ghost method R5_nonempty(A: set<int>, B: set<int>, x: int)
    requires x in A && x in B
    ensures A * B != {}
  {
    assert x in A * B;   // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R5 (and R1): one letter from a set of positions, both directions. The frog's set
  // Image(P, c) meets F exactly when some p in P has a jump into F. Left to right needs no step.
  // Right to left: name p and s with one :| (R3), then assert the member of the intersection
  // (R5; R1 proves it is in Image, since s in Moves(p, c) is known).
  ghost method W1_one(P: set<int>, c: char, F: set<int>)
    ensures Image(P, c) * F != {} <==> exists p, s :: p in P && s in Moves(p, c) && s in F
  {
    if Image(P, c) * F != {} {
      // ? assert exists p, s :: p in P && s in Moves(p, c) && s in F;
    }
    if exists p, s :: p in P && s in Moves(p, c) && s in F {
      var p, s := 0, 0;
      p, s :| p in P && s in Moves(p, c) && s in F;   // ◀ W1
      assert s in Image(P, c) * F;                     // ◀ W1
    }
  }

  // W2 · R1 + R2: Spread of a union is the union of the Spreads. The image of a union is the
  // union of the images (a set equation, proved member by member from R1 once it is asserted),
  // then the hypothesis from the two new sets (R2).
  ghost method W2_union(P: set<int>, P2: set<int>, w: seq<char>)
    ensures Spread(P + P2, w) == Spread(P, w) + Spread(P2, w)
    decreases |w|
  {
    if |w| > 0 {
      assert Image(P + P2, w[0]) == Image(P, w[0]) + Image(P2, w[0]);   // ◀ W2
      W2_union(Image(P, w[0]), Image(P2, w[0]), w[1..]);                // ◀ W2
    }
  }
}
