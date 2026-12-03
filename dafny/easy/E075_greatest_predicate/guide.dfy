/* Guide for E075 (Every element at least m).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E075_greatest_predicate/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E075` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no lower bound m, no From).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, a lemma that calls itself), a `codatatype`
and a corecursive function (an infinite stream built one element at a time).
*/
module E075Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Str: an infinite stream of ints. A codatatype value never ends: every Str has a first element
  // and a rest, which is again a Str.
  codatatype Str = Next(first: int, rest: Str)

  // Evens(n) = 2n, 2n + 2, 2n + 4, … (corecursive: each call produces one element, then the rest).
  function Evens(n: int): Str { Next(2 * n, Evens(n + 1)) }

  // AllEven(s): every element of s is even. A `greatest predicate` may call itself on s.rest
  // forever: it is true unless some finite number of unfoldings reaches a false conjunct. So
  // AllEven(s) means "s.first is even, s.rest.first is even, …", for the whole infinite stream.
  greatest predicate AllEven(s: Str) { s.first % 2 == 0 && AllEven(s.rest) }

  // ==== Part R ===============================================================================

  // R1 · `greatest lemma L(x) ensures P(…)` changes the GOAL LIST: it is a proof by coinduction.
  // Dafny proves the lemma for every depth at once. It gives the lemma a hidden depth _k (an
  // ORDINAL; read it as a natural number) and turns the goal into the PREFIX predicate
  // AllEven#[_k](Evens(n)): "the first _k unfoldings of AllEven hold". That unfolds once to
  // Evens(n).first % 2 == 0 && AllEven#[_k - 1](Evens(n).rest). A recursive call L(y) is a call at
  // depth _k - 1: it gives AllEven#[_k - 1] of its argument, exactly the second conjunct when y is
  // the tail's start. The depth goes down by itself, so no `decreases` clause is needed.
  // `{:induction false}`: otherwise Dafny tries this coinduction by itself and the call is not needed.
  greatest lemma {:induction false} R1_evens(n: int)
    ensures AllEven(Evens(n))
  {
    // ? assert Evens(n).rest == Evens(n + 1);
    // ? assert AllEven(Evens(n + 1));
    R1_evens(n + 1);                            // ◀ R1
    // ? assert AllEven#[_k - 1](Evens(n + 1));
    // ? assert AllEven#[_k](Evens(n + 1));
  }

  // ==== Part W ===============================================================================

  // W1 · R1 from an ordinary lemma. Outside a greatest lemma, AllEven(…) is the whole infinite
  // predicate, and a call R1_evens(n) gives just that. The same recursion in an ordinary lemma is
  // rejected: its default measure is its parameter n, and n + 1 is not smaller. Only the greatest
  // lemma's hidden depth makes the call R1_evens(n + 1) legal.
  lemma W1_plain(n: int)
    ensures AllEven(Evens(n))
  {
    R1_evens(n);                                // ◀ W1
    // ? W1_plain(n + 1);
  }

  // W2 · R1 by hand: what the greatest lemma does with _k. An ordinary lemma proves one prefix
  // AllEven#[k](Evens(n)) by induction on k (written k as ORDINAL: prefix depths are ORDINALs).
  // Here the measure must be written, and the call goes from depth k to k - 1 on the tail.
  lemma {:induction false} W2_depth(n: int, k: nat)
    ensures AllEven#[k as ORDINAL](Evens(n))
    decreases k                                 // ◀ W2
  {
    if k > 0 {
      W2_depth(n + 1, k - 1);                   // ◀ W2
      // ? W2_depth(n + 1, k);
    }
  }
}
