/* Guide for E101 (Running a DFA on a concatenation).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E101_dfa_run_append/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E101` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (counting the 'R's of a word, no automaton).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, recursive functions, sequences and slices).
*/
module E101Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A walker on the integer line reads a word of moves: 'R' is one step right, any other
  // character one step left. Walk(p, w) is where it ends when it starts at p and reads w FRONT
  // first, like Run in the exercise: Walk(p, w) is defined from Walk(Step(p, w[0]), w[1..]), so
  // the start position changes as the word is read. CountR(w) counts the 'R's in w, also
  // front-first, but with no start position.
  // `decreases |w|`: the default measure is the parameters in order, and p (an int) comes first
  // and does not go down. In the exercise the state q has the type parameter S, which Dafny leaves
  // out of the default measure, so RunAppend needs no decreases clause.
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

  // R1 · a recursive lemma call FROM A NEW START changes the CONTEXT: the call
  // `R1_shift(Step(p, w[0]), k, w[1..]);` puts the lemma's own ensures at the shorter word w[1..]
  // AND the start Step(p, w[0]) into the context. That is the induction hypothesis Walk needs,
  // because Walk(p, w) unfolds to a walk on w[1..] from Step(p, w[0]), not from p. The call sits
  // under `if |w| > 0` (w[0] needs it); the empty word is the base case. `{:induction false}`
  // turns off Dafny's automatic induction, so the hypothesis exists only where you call it.
  lemma {:induction false} R1_shift(p: int, k: int, w: seq<char>)
    ensures Walk(p + k, w) == Walk(p, w) + k
    decreases |w|
  {
    if |w| > 0 {
      // ? assert Walk(p + k, w) == Walk(Step(p + k, w[0]), w[1..]);
      // ? assert Walk(Step(p + k, w[0]), w[1..]) == Walk(Step(p, w[0]), w[1..]) + k;
      R1_shift(Step(p, w[0]), k, w[1..]);   // ◀ R1
    }
  }

  // R2 · `assert (u + v)[1..] == u[1..] + v;` changes the CONTEXT. For |u| > 0, Walk(p, u + v)
  // unfolds by itself to a walk on (u + v)[1..], and (u + v)[0] == u[0] is known. But
  // (u + v)[1..] and u[1..] + v are different terms to the verifier. The assert makes it compare
  // the two sequences element by element (extensionality); afterwards they are the same term.
  lemma R2_tail(p: int, u: seq<char>, v: seq<char>)
    requires |u| > 0
    ensures Walk(p, u + v) == Walk(Step(p, u[0]), u[1..] + v)
  {
    // ? assert (u + v)[0] == u[0];
    // ? assert Walk(p, u + v) == Walk(Step(p, u[0]), (u + v)[1..]);
    assert (u + v)[1..] == u[1..] + v;   // ◀ R2
  }

  // R3 · `assert u + v == v;` changes the CONTEXT, for an empty u. The verifier knows u == [] and
  // |u + v| == |v|, but not that u + v and v are the same term, so Walk(p, u + v) does not become
  // Walk(p, v). The assert is extensionality again (equal lengths, equal elements).
  lemma R3_empty(p: int, u: seq<char>, v: seq<char>)
    requires |u| == 0
    ensures Walk(p, u + v) == Walk(p, v)
  {
    // ? assert u == [];
    // ? assert |u + v| == |v|;
    assert u + v == v;   // ◀ R3
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 + a recursive call: counting the 'R's of a concatenation adds the counts.
  // Induction on u, the word CountR reads first, split on |u| > 0:
  //   |u| > 0:  the tail of u + v is u[1..] + v (R2), then the hypothesis at u[1..] (CountR has
  //             no start position, so the call is the plain one);
  //   |u| == 0: u + v is v (R3).
  lemma {:induction false} W1_count(u: seq<char>, v: seq<char>)
    ensures CountR(u + v) == CountR(u) + CountR(v)
  {
    if |u| > 0 {
      assert (u + v)[1..] == u[1..] + v;   // ◀ W1
      W1_count(u[1..], v);                 // ◀ W1
    } else {
      // ? assert CountR(u + v) == CountR(v);
      assert u + v == v;                   // ◀ W1
    }
  }
}
