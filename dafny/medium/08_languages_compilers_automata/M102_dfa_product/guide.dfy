/* Guide for M102 (Product construction: intersection and union).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/08_languages_compilers_automata/M102_dfa_product/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M102` runs every experiment and prints what it says.
    To try a SKELETON checkpoint, copy your problem.dfy (or solution.dfy), edit the copy and run
    `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (walkers on the integer line, no
  automaton: W1 pairs a position with a counter, W2 shifts one walking rule built from a lambda;
  the exercise pairs two generic automata and adds an acceptance test).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, recursive functions, sequences and slices),
  and E100 (induction on a word read front first, from a new start).
*/
module M102Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A walker on the integer line reads a word of moves: 'R' is one step right, any other
  // character one step left. Walk(p, w) is where it ends when it starts at p and reads w FRONT
  // first: Walk(p, w) is defined from Walk(Step(p, w[0]), w[1..]), so the start position changes
  // as the word is read. CountR(w) counts the 'R's in w, also front first.
  // `decreases |w|`: p (an int) comes first in the default measure and does not go down.
  function Step(p: int, c: char): int { if c == 'R' then p + 1 else p - 1 }

  function Walk(p: int, w: seq<char>): int
    decreases |w|
  {
    if |w| == 0 then p else Walk(Step(p, w[0]), w[1..])
  }

  function CountR(w: seq<char>): nat {
    if |w| == 0 then 0 else (if w[0] == 'R' then 1 else 0) + CountR(w[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · a tuple type (A, B) changes the CONTEXT: `(x, y)` builds a pair, `.0` and `.1` read its
  // components, and the verifier knows both rules by itself. Two pairs are equal exactly when
  // both components are, so a pair equation in an ensures is two equations to prove.
  lemma R1_pairs(x: int, y: int, pr: (int, int))
  {
    // ? assert (x, y).0 == x && (x, y).1 == y;
    // ? assert pr == (pr.0, pr.1);
    // ? assert pr == (x, y) <==> pr.0 == x && pr.1 == y;
    // ? assert (x, y) == (y, x);
  }

  // R2 · a lambda in a datatype field changes the CONTEXT. A Rule is a walking rule: move(p, c)
  // is the next position, home the start. Mirror(r) builds a new Rule whose move field is a
  // lambda, `(p: int, c: char) => …` (each parameter with its type). Mirror is not recursive,
  // so every use unfolds it, and applying the field to arguments substitutes them into the
  // lambda's body: the first two probes. What the verifier does not do is compare two functions
  // as wholes: Mirror(Mirror(r)) and r agree at every argument (third probe), but the records
  // are not known to be equal (fourth probe). State facts about applications, not functions.
  datatype Rule = Rule(move: (int, char) -> int, home: int)

  function Mirror(r: Rule): Rule
  {
    Rule((p: int, c: char) => -r.move(-p, c), -r.home)
  }

  lemma R2_lambda(r: Rule, p: int, c: char)
  {
    // ? assert Mirror(r).home == -r.home;
    // ? assert Mirror(r).move(p, c) == -r.move(-p, c);
    // ? assert Mirror(Mirror(r)).move(p, c) == r.move(p, c);
    // ? assert Mirror(Mirror(r)) == r;
  }

  // R3 · generalize, then instantiate. A fact about a walk from ONE start (0) cannot be its own
  // induction hypothesis: Walk(0, w) unfolds to a walk from Step(0, w[0]), not from 0, so the
  // hypothesis at w[1..] (from 0) is about the wrong term (the probe in R3_WalkFromZero). State it
  // from ANY start p, prove that by induction (the call from the new start, as in E100), and the
  // fixed-start lemma is one call of the general one. The general lemma carries
  // {:induction false}: Dafny's automatic induction would prove it alone, and the step would teach
  // nothing.
  lemma {:induction false} R3_WalkFrom(p: int, w: seq<char>)
    ensures Walk(p, w) == p + 2 * CountR(w) - |w|
    decreases |w|
  {
    if |w| > 0 {
      // ? assert Walk(p, w) == Walk(Step(p, w[0]), w[1..]);
      R3_WalkFrom(Step(p, w[0]), w[1..]);   // ◀ R3
    }
  }

  lemma {:induction false} R3_WalkFromZero(w: seq<char>)
    ensures Walk(0, w) == 2 * CountR(w) - |w|
  {
    // ? if |w| > 0 { R3_WalkFromZero(w[1..]); assert Walk(0, w) == 2 * CountR(w) - |w|; }
    R3_WalkFrom(0, w);   // ◀ R3
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3: a pair state. Track reads w front first and keeps a pair (position, count of
  // 'R's so far): both components change on every character. The general lemma speaks of any
  // start pair (p, n); its call starts from the pair after w[0], each component moved its own way.
  // Its ensures is one pair equation, so the call supplies both components at once. The
  // fixed-start lemma (from (0, 0)) is one call of it.
  function Track(pn: (int, nat), w: seq<char>): (int, nat)
    decreases |w|
  {
    if |w| == 0 then pn
    else Track((Step(pn.0, w[0]), pn.1 + (if w[0] == 'R' then 1 else 0)), w[1..])
  }

  lemma {:induction false} W1_TrackFrom(p: int, n: nat, w: seq<char>)
    ensures Track((p, n), w) == (Walk(p, w), n + CountR(w))
    decreases |w|
  {
    if |w| > 0 {
      // ? assert Track((p, n), w).0 == Walk(p, w);
      W1_TrackFrom(Step(p, w[0]), n + (if w[0] == 'R' then 1 else 0), w[1..]);   // ◀ W1
    }
  }

  lemma {:induction false} W1_Track(w: seq<char>)
    ensures Track((0, 0), w) == (Walk(0, w), CountR(w))
  {
    W1_TrackFrom(0, 0, w);   // ◀ W1
    // ? assert Track((0, 0), w).1 == CountR(w);
  }

  // W2 · R2 + R3: a rule built from a lambda, generalized. Go(r, p, w) walks w front first by the
  // rule r from p. Shift(r, k) is r moved k to the right: its move is a lambda that undoes the
  // shift, moves by r and redoes it. The fact to prove is about the run from Shift(r, k).home;
  // the general one is from any p + k. In the general lemma the field application
  // Shift(r, k).move(p + k, w[0]) reduces by itself (the probe, R2), so the call from the new
  // start r.move(p, w[0]) is the hypothesis needed.
  function Go(r: Rule, p: int, w: seq<char>): int
    decreases |w|
  {
    if |w| == 0 then p else Go(r, r.move(p, w[0]), w[1..])
  }

  function Shift(r: Rule, k: int): Rule
  {
    Rule((p: int, c: char) => r.move(p - k, c) + k, r.home + k)
  }

  lemma {:induction false} W2_ShiftFrom(r: Rule, k: int, p: int, w: seq<char>)
    ensures Go(Shift(r, k), p + k, w) == Go(r, p, w) + k
    decreases |w|
  {
    if |w| > 0 {
      // ? assert Shift(r, k).move(p + k, w[0]) == r.move(p, w[0]) + k;
      W2_ShiftFrom(r, k, r.move(p, w[0]), w[1..]);   // ◀ W2
    }
  }

  lemma {:induction false} W2_Shift(r: Rule, k: int, w: seq<char>)
    ensures Go(Shift(r, k), Shift(r, k).home, w) == Go(r, r.home, w) + k
  {
    // ? assert Shift(r, k).home == r.home + k;
    W2_ShiftFrom(r, k, r.home, w);   // ◀ W2
  }
}
