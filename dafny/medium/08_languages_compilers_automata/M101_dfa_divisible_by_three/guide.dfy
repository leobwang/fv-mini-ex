/* Guide for M101 (Design a DFA for multiples of three).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/08_languages_compilers_automata/M101_dfa_divisible_by_three/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M101` runs every experiment and prints what it says.
    To try a SKELETON checkpoint, copy your problem.dfy (or solution.dfy), edit the copy and run
    `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (casting out nines: no automaton).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, `if`, sequences and slices).
*/
module M101Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A walker on the integer line reads a word of moves: 'R' is one step right, any other
  // character one step left. Walk(p, w) is where it ends when it starts at p and reads w FRONT
  // first: Walk(p, w) is defined from Walk(Step(p, w[0]), w[1..]), so the start position changes
  // as the word is read. CountR(w) counts the 'R's in w, also front first, with no start position.
  // `decreases |w|` on Walk: the default measure is the parameters in order, and p comes first
  // and does not go down.
  function Step(p: int, c: char): int { if c == 'R' then p + 1 else p - 1 }

  function Walk(p: int, w: seq<char>): int
    decreases |w|
  {
    if |w| == 0 then p else Walk(Step(p, w[0]), w[1..])
  }

  function CountR(w: seq<char>): nat {
    if |w| == 0 then 0 else (if w[0] == 'R' then 1 else 0) + CountR(w[1..])
  }

  // Score(w) reads w as a decimal number, most significant digit first, with digit 1 for 'R' and
  // 0 for anything else: Score("RxR") = 101. It peels off the LAST character: Score(w) is defined
  // from Score(w[..|w| - 1]), times 10, plus the last digit.
  function Score(w: seq<char>): nat {
    if |w| == 0 then 0 else 10 * Score(w[..|w| - 1]) + (if w[|w| - 1] == 'R' then 1 else 0)
  }

  // ==== Part R ===============================================================================

  // R1 · `x % m` for a literal m > 0 changes the CONTEXT: x % m < m and x == m * (x / m) + x % m
  // are known with no step, so a function ending in `% 9` is below 9 by itself (probes 1-3). A
  // fact that takes a remainder early, like the ensures below, is proved with an empty body when
  // it stands alone. With more in the context the same goal can make the verifier give up: probe
  // 4 adds one TRUE fact and the lemma runs out of resource (at every limit tried). "Out of
  // resource" means the search failed, not the claim. So keep such a fact in a small lemma of its
  // own, like this one, and call it where a longer proof needs it.
  lemma R1_Mod(s: int, d: int)
    ensures (10 * (s % 9) + d) % 9 == (10 * s + d) % 9
  {
    // ? assert s % 9 < 9;
    // ? assert s == 9 * (s / 9) + s % 9;
    // ? assert (10 * s + d) % 9 < 9;
    // ? assert 0 <= s % 9 < 9;
  }

  // R2 · `assert (w + [c])[1..] == w[1..] + [c];` changes the CONTEXT. A front-first function on
  // w + [c] (|w| > 0) unfolds by itself to its first character and the term (w + [c])[1..]. The
  // induction hypothesis is about w[1..] + [c], a different term to the verifier until the assert
  // compares the two element by element. Then the recursive call on w[1..] (the hypothesis; this
  // lemma has {:induction false}) finishes. An empty w needs no step.
  lemma {:induction false} R2_CountSnoc(w: seq<char>, c: char)
    ensures CountR(w + [c]) == CountR(w) + (if c == 'R' then 1 else 0)
  {
    if |w| > 0 {
      // ? assert (w + [c])[0] == w[0];
      // ? assert CountR(w + [c]) == (if w[0] == 'R' then 1 else 0) + CountR((w + [c])[1..]);
      assert (w + [c])[1..] == w[1..] + [c];   // ◀ R2
      R2_CountSnoc(w[1..], c);                 // ◀ R2
    }
  }

  // R3 · a recursive call FROM A NEW START, with `decreases |w|`, changes the CONTEXT and the GOAL
  // LIST. Walk(p, w) unfolds to a walk on w[1..] from Step(p, w[0]), so the hypothesis must be
  // about that start: the call passes it. The call also adds a termination goal: the default
  // measure is the parameters in order, and p (an int) is not smaller at the call, so the lemma
  // says what does go down, `decreases |w|`.
  lemma {:induction false} R3_Pos(p: int, w: seq<char>)
    ensures Walk(p, w) == p + 2 * CountR(w) - |w|
    decreases |w|                              // ◀ R3
  {
    if |w| > 0 {
      // ? assert Walk(p, w) == Walk(Step(p, w[0]), w[1..]);
      R3_Pos(Step(p, w[0]), w[1..]);           // ◀ R3
    }
  }

  // R4 · `assert w == u + [x];` (u the word without its last character x) changes the CONTEXT. A
  // lemma about u + [x], such as R2's, says nothing about w until the verifier knows the two are
  // the same sequence; the assert proves that element by element. Then w and u + [x] are one term.
  lemma R4_CountLast(w: seq<char>)
    requires |w| > 0
    ensures CountR(w) == CountR(w[..|w| - 1]) + (if w[|w| - 1] == 'R' then 1 else 0)
  {
    var u, x := w[..|w| - 1], w[|w| - 1];
    // ? assert |u + [x]| == |w|;
    assert w == u + [x];                       // ◀ R4
    R2_CountSnoc(u, x);
  }

  // R5 · calling a STRONGER lemma changes the CONTEXT. R5_Home only says when the walker ends at
  // 0. Its own hypothesis on a shorter word is useless: Walk(0, w) continues from 1 or -1, not
  // from 0, and "ends at 0 or not" does not say where it ends. The probe calls it anyway and the
  // claim stays unknown. R3_Pos says exactly where the walker ends, and that is inductive; one
  // call of it at p = 0 gives the claim.
  lemma {:induction false} R5_Home(w: seq<char>)
    ensures Walk(0, w) == 0 <==> 2 * CountR(w) == |w|
  {
    if |w| > 0 {
      // ? R5_Home(w[1..]); assert Walk(0, w) == 0 <==> 2 * CountR(w) == |w|;
    }
    R3_Pos(0, w);                              // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R4 + a call on the prefix: casting out nines. A decimal number and the sum of its
  // digits have the same remainder mod 9; here the digits are 0 and 1, so the digit sum is
  // CountR(w). Score peels off the last character and CountR the first, so the induction goes
  // over the prefix u: split w as u + [x] (R4), call the lemma on u (the hypothesis; u is a slice
  // of w, so it counts as smaller), and R2's snoc lemma rewrites CountR(u + [x]). Score(w)
  // unfolds to 10 * Score(u) plus the last digit by itself, and the arithmetic is automatic here.
  lemma {:induction false} W1_Nines(w: seq<char>)
    ensures Score(w) % 9 == CountR(w) % 9
  {
    if |w| > 0 {
      var u, x := w[..|w| - 1], w[|w| - 1];
      assert w == u + [x];                     // ◀ W1
      W1_Nines(u);                             // ◀ W1
      // ? assert Score(u) % 9 == CountR(u) % 9;
      R2_CountSnoc(u, x);                      // ◀ W1
    }
  }
}
