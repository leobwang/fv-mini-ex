/* Guide for H060 (Pumping lemma for DFAs).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/08_languages_compilers_automata/H060_dfa_pumping_lemma/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H060` runs every experiment and prints what it says.
    To try a SKELETON checkpoint, copy your problem.dfy (or solution.dfy), edit the copy and run
    `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a walker on the integer line,
  no automaton, no pigeonhole: W1 repeats a word that brings the walker back, W2 cuts a word at
  a prefix that comes back; the exercise must first FIND such a prefix, by pigeonhole).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, recursive functions, sequences and slices),
  and E100 (RunAppend: induction on a word read front first, from a new start).
*/
module H060Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A walker on the integer line reads a word of moves: 'R' is one step right, any other
  // character one step left. Walk(p, w) is where it ends when it starts at p and reads w FRONT
  // first. `decreases |w|`: p (an int) comes first in the default measure and does not go down.
  function Step(p: int, c: char): int { if c == 'R' then p + 1 else p - 1 }

  function Walk(p: int, w: seq<char>): int
    decreases |w|
  {
    if |w| == 0 then p else Walk(Step(p, w[0]), w[1..])
  }

  // Copies(u, m) = u written m times, the NEW copy added at the END (Copies(u, 0) is empty).
  function Copies(u: seq<char>, m: nat): seq<char>
  {
    if m == 0 then [] else Copies(u, m - 1) + u
  }

  // E100's lemma for the walker, already proved: reading u + v is reading u, then v.
  lemma {:induction false} WalkAppend(p: int, u: seq<char>, v: seq<char>)
    ensures Walk(p, u + v) == Walk(Walk(p, u), v)
    decreases |u|
  {
    if |u| > 0 {
      assert (u + v)[1..] == u[1..] + v;
      WalkAppend(Step(p, u[0]), u[1..], v);
    } else {
      assert u + v == v;
    }
  }

  // ==== Part R ===============================================================================

  // R1 · `seq(n, i requires 0 <= i < n => F(i))` changes the CONTEXT: it builds a sequence of
  // length n whose element i is F(i), and the verifier knows both facts at every i. The
  // `requires` limits i to the valid indices, so F may index or slice with it (without it: the
  // last probe, an index error). Here ps lists the positions after each prefix of w, from the
  // empty prefix w[..0] to the whole word w[..|w|]: |w| + 1 positions. The third probe fails:
  // ps[|w|] is Walk(p, w[..|w|]), and w[..|w|] is not known to be w without an extensionality
  // assert. Facts about ps[i] are facts about the prefix w[..i], as written.
  lemma R1_seq(p: int, w: seq<char>)
  {
    var ps := seq(|w| + 1, i requires 0 <= i <= |w| => Walk(p, w[..i]));
    // ? assert |ps| == |w| + 1;
    // ? assert ps[0] == p;
    // ? assert ps[|w|] == Walk(p, w);
    // ? var bad := seq(|w|, i => Step(p, w[i]));
  }

  // R2 · `decreases |u|` changes the GOAL LIST: the termination check of each recursive call
  // uses this measure instead of the default, which is the parameters in order. The default
  // starts with p, which does not go down (the call is from Step(p, u[0])). Name what does. The
  // same holds when a sequence parameter is REBUILT for the call (with R1) instead of cut: the
  // default does not see it as smaller, so name the number that goes down (`decreases n`).
  lemma {:induction false} R2_near(p: int, u: seq<char>)
    ensures p - |u| <= Walk(p, u) <= p + |u|
    decreases |u|               // ◀ R2
  {
    if |u| > 0 {
      R2_near(Step(p, u[0]), u[1..]);
    }
  }

  // R3 · `forall i | R(i) ensures P(i) { L(i); }` changes the CONTEXT: afterwards
  // `forall i :: R(i) ==> P(i)` is known. Inside, i is one fixed index, and a lemma call proves
  // P(i) for it: a lemma call is a statement, so it cannot sit inside a quantifier, and the
  // forall statement is how one call covers every i. The same works with no range at all:
  // `forall k: nat ensures P(k) { … }` (W2).
  lemma R3_forall(p: int, w: seq<char>)
  {
    var ps := seq(|w| + 1, i requires 0 <= i <= |w| => Walk(p, w[..i]));
    forall i | 0 <= i <= |w| ensures p - i <= ps[i] <= p + i {
      R2_near(p, w[..i]);       // ◀ R3
    }
    // ? assert forall i :: 0 <= i <= |w| ==> ps[i] <= p + |w|;
  }

  // R4 · exists, both ways. `var i :| P(i);` changes the CONTEXT: when `exists i :: P(i)` is
  // known, it names one such i, with P(i) known (when it is not known: the last probe fails). To
  // PROVE an exists, the verifier needs the witness as a term it has seen: here u = w[..i] is in
  // the context, but v = w[i..] appears only in the step, which also proves w == u + v.
  lemma R4_split(p: int, w: seq<char>)
    requires exists i :: 0 <= i <= |w| && Walk(p, w[..i]) == 0
    ensures exists u, v :: w == u + v && Walk(p, u) == 0
  {
    var i :| 0 <= i <= |w| && Walk(p, w[..i]) == 0;
    // ? assert Walk(p, w[..i]) == 0;
    assert w == w[..i] + w[i..];   // ◀ R4
    // ? var j :| 0 <= j <= |w| && Walk(p, w[..j]) == 1;
  }

  // R5 · induction on a counter, `if k > 0 { L(.., k - 1); }`, changes the CONTEXT: the lemma's
  // ensures for k - 1. Copies(y, k) unfolds one level by itself (first probe), but even on the
  // literal 2 the verifier does not compute Copies(y, 2) down to y + y (second probe). A fact
  // about every k goes through the hypothesis at k - 1, never through unfolding.
  lemma {:induction false} R5_len(y: seq<char>, k: nat)
    ensures |Copies(y, k)| == k * |y|
  {
    if k > 0 {
      // ? assert Copies(y, k) == Copies(y, k - 1) + y;
      R5_len(y, k - 1);         // ◀ R5
    }
    // ? assert Copies(y, 2) == y + y;
  }

  // R6 · `if exists i :: P(i) { … } else { … }` changes the CONTEXT of each branch. In the first,
  // `exists i :: P(i)` is known, so `:|` can name a witness (R4). In the second, its negation
  // is known: `forall i :: !P(i)`, a fact about EVERY index. After the if, neither is.
  lemma R6_cases(p: int, w: seq<char>)
  {
    if exists i :: 1 <= i <= |w| && Walk(p, w[..i]) == p {
      // ? var i :| 1 <= i <= |w| && Walk(p, w[..i]) == p;
    } else {
      // ? assert forall i :: 1 <= i <= |w| ==> Walk(p, w[..i]) != p;
      // ? assert |w| >= 2 ==> Walk(p, w[..2]) != p;
    }
    // ? assert forall j :: 1 <= j <= |w| ==> Walk(p, w[..j]) != p;
  }

  // R7 · `assert G(args);` for a ghost predicate G changes the CONTEXT: G(args) is known, and
  // that term is what the verifier matches against an `exists v :: G(v)` goal. Here the
  // requires is Balanced(u)'s body word for word (the probe uses it), yet without the step the
  // goal is not proved: nothing in the context has the form Balanced(…), so no witness is tried.
  // Balanced is a `ghost predicate` because its body quantifies over every int.
  ghost predicate Balanced(u: seq<char>) { forall p: int :: Walk(p, u) == p }

  lemma R7_witness(u: seq<char>)
    requires forall p: int :: Walk(p, u) == p
    ensures exists v :: Balanced(v)
  {
    // ? assert Walk(5, u) == 5;
    assert Balanced(u);         // ◀ R7
  }

  // ==== Part W ===============================================================================

  // W1 · R5 + WalkAppend: a word y that brings the walker back to p brings it back however many
  // times it is repeated. Induction on k (R5). Copies adds the new copy at the END, so the
  // append lemma splits Copies(y, k) as Copies(y, k - 1), then y: the first part comes back by
  // the hypothesis, the last y by the requires.
  lemma {:induction false} W1_back(p: int, y: seq<char>, k: nat)
    requires Walk(p, y) == p
    ensures Walk(p, Copies(y, k)) == p
  {
    if k > 0 {
      W1_back(p, y, k - 1);                    // ◀ W1
      WalkAppend(p, Copies(y, k - 1), y);      // ◀ W1
    }
  }

  // W2 · R4 + R3 + W1 + R7: a word with a nonempty prefix u that brings the walker back to p
  // splits as u + v, and repeating u any number of times k (even 0) ends where w ends.
  //   name the prefix's length (R4), cut w there and prove the cut (R4's step);
  //   one forall statement over every k: nat (R3), with W1 and two append calls inside;
  //   then the witness through the ghost predicate (R7).
  ghost predicate Loops(p: int, w: seq<char>, u: seq<char>, v: seq<char>)
  {
    w == u + v && |u| > 0 && forall k: nat :: Walk(p, Copies(u, k) + v) == Walk(p, w)
  }

  lemma W2_loop(p: int, w: seq<char>)
    requires exists i :: 1 <= i <= |w| && Walk(p, w[..i]) == p
    ensures exists u, v :: Loops(p, w, u, v)
  {
    var i :| 1 <= i <= |w| && Walk(p, w[..i]) == p;
    var u, v := w[..i], w[i..];
    assert w == u + v;                         // ◀ W2
    forall k: nat ensures Walk(p, Copies(u, k) + v) == Walk(p, w) {
      W1_back(p, u, k);                        // ◀ W2
      WalkAppend(p, Copies(u, k), v);          // ◀ W2
      WalkAppend(p, u, v);                     // ◀ W2
    }
    // ? assert Walk(p, Copies(u, 0) + v) == Walk(p, w);
    assert Loops(p, w, u, v);                  // ◀ W2
  }
}
