/* Guide for M084 (Binary round trip).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/07_strings_parsing_encodings/M084_binary_round_trip/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M084` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no binary numbers).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, recursive functions, sequences and slices).
*/
module M084Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Halves(n) = the chain n, n / 2, n / 4, ..., 1 (empty for n = 0), built by consing n in front
  // of the chain for n / 2. Its ensures says the chain ends in 1.
  function Halves(n: nat): seq<nat>
    ensures |Halves(n)| == 0 || Halves(n)[|Halves(n)| - 1] == 1   // ◀ R1
  {
    if n == 0 then [] else [n] + Halves(n / 2)
  }

  // Halvings(n) = how many times n can be halved before it reaches 0.
  function Halvings(n: nat): nat {
    if n == 0 then 0 else 1 + Halvings(n / 2)
  }

  // CountTrue(s) = how many entries of s are true. It peels off the FIRST element.
  function CountTrue(s: seq<bool>): nat {
    if |s| == 0 then 0 else (if s[0] then 1 else 0) + CountTrue(s[1..])
  }

  // Unary(n) = n copies of true, the unary encoding of n.
  function Unary(n: nat): seq<bool> {
    if n == 0 then [] else [true] + Unary(n - 1)
  }

  // SumSeq(s) = the sum of the entries of s, peeling off the first element.
  function SumSeq(s: seq<nat>): nat {
    if |s| == 0 then 0 else s[0] + SumSeq(s[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · `ensures` on a recursive function changes the CONTEXT at every call: Dafny proves it once,
  // for the body, and then every use of the function knows it. Inside the body the recursive call
  // already satisfies the ensures, so proving it is an induction Dafny does by itself: here the
  // chain [n] + Halves(n / 2) ends where Halves(n / 2) ends, or in n itself when n / 2 == 0, that
  // is n == 1. The step is the ensures line of Halves above: without it, this lemma, which knows
  // nothing about Halves but its ensures and one unfolding, fails.
  lemma {:induction false} R1_ensures(n: nat)
    requires n > 0
    ensures Halves(n)[|Halves(n)| - 1] == 1
  {
    // ? assert Halves(n) == [n] + Halves(n / 2);
    // ? assert Halves(1) == [1];
  }

  // R2 · a lemma that calls itself at n / 2 changes the CONTEXT: the call puts the lemma's own
  // ensures at n / 2 into the context (the induction hypothesis), and n / 2 < n for n > 0, so the
  // recursion terminates. `{:induction false}` turns off Dafny's automatic induction, so this call
  // is the only source of the hypothesis. Division and remainder by the literal 2 need no lemma:
  // n % 2 + 2 * (n / 2) == n and (bit + 2 * k) / 2 == k are known.
  lemma {:induction false} R2_halving(n: nat)
    ensures Halvings(n) <= n
  {
    if n > 0 {
      // ? assert Halvings(n / 2) <= n / 2;
      R2_halving(n / 2);   // ◀ R2
      // ? assert n / 2 < n;
      // ? assert n % 2 + 2 * (n / 2) == n;
      // ? assert (1 + 2 * n) / 2 == n && (1 + 2 * n) % 2 == 1;
    }
  }

  // R3 · a lemma with a `requires` that calls itself at s[1..] changes the CONTEXT as R2 does, and
  // adds a GOAL: the requires at s[1..] must hold at the call. So the property the lemma assumes
  // must survive dropping the first element. "Every entry is true" does; the verifier checks it at
  // the call. The argument must be smaller: calling at s itself is rejected (termination). The
  // call at [false] + s[1..] fails twice: it is no smaller than s (termination), and its false
  // entry breaks the requires (precondition).
  lemma {:induction false} R3_seq(s: seq<bool>)
    requires forall i :: 0 <= i < |s| ==> s[i]
    ensures CountTrue(s) == |s|
  {
    if |s| > 0 {
      // ? assert forall i :: 0 <= i < |s[1..]| ==> s[1..][i];
      // ? R3_seq(s);
      // ? R3_seq([false] + s[1..]);
      R3_seq(s[1..]);   // ◀ R3
      // ? assert s == [s[0]] + s[1..];
      // ? assert ([true] + s)[1..] == s;
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1's Halves + R2: a function built by consing over n / 2, read back by a function that
  // peels the first element. Halves(n) unfolds to [n] + Halves(n / 2), whose tail Dafny sees is
  // Halves(n / 2); the hypothesis at n / 2 bounds the rest.
  lemma {:induction false} W1_sum_halves(n: nat)
    ensures SumSeq(Halves(n)) <= 2 * n
  {
    if n > 0 {
      // ? assert Halves(n)[1..] == Halves(n / 2);
      // ? assert SumSeq(Halves(n / 2)) <= 2 * (n / 2);
      W1_sum_halves(n / 2);   // ◀ W1
    }
  }

  // W2 · R3: a round trip through the unary encoding. Only all-true sequences are encodings, so
  // the requires says so, and it survives dropping the first element (R3). The hypothesis says
  // Unary(CountTrue(s[1..])) == s[1..]; CountTrue(s) is one more, which is positive, so Unary takes
  // its second branch and puts the true back in front.
  lemma {:induction false} W2_unary_round_trip(s: seq<bool>)
    requires forall i :: 0 <= i < |s| ==> s[i]
    ensures Unary(CountTrue(s)) == s
  {
    if |s| > 0 {
      // ? assert CountTrue(s) > 0;
      // ? assert Unary(CountTrue(s)) == [true] + Unary(CountTrue(s) - 1);
      W2_unary_round_trip(s[1..]);   // ◀ W2
      // ? assert s == [true] + s[1..];
    }
  }
}
