/* Guide for E073 (Stream of evens).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    piece of code rather than an `assert` shows a broken alternative on purpose.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E073_codatatype_stream/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E073` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no stream of even numbers).
Assumed: Dafny basics (recursive functions, `datatype`, lemmas, `decreases`).
*/
module E073Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // IntStream: an infinite sequence of ints. A `codatatype` is declared like a `datatype`, but its
  // values may be infinite: SCons(hd, tl) with no end. Get(s, i) is the element at index i, found
  // by walking down i tails. Get recurses on the nat i, so it terminates as usual.
  codatatype IntStream = SCons(hd: int, tl: IntStream)

  function Get(s: IntStream, i: nat): int
  {
    if i == 0 then s.hd else Get(s.tl, i - 1)
  }

  // Down(n) = n, n - 1, n - 2, … : the simplest corecursive function. It calls itself forever,
  // and that is allowed because the call sits directly inside the constructor SCons (R1).
  function Down(n: int): IntStream
  {
    SCons(n, Down(n - 1))
  }

  // ==== Part R ===============================================================================

  // R1 · a corecursive function into a codatatype changes the GOAL LIST. A call that sits directly
  // inside a constructor of the result (here SCons(n, R1_Odds(n + 2))) is GUARDED: it produces one
  // element before recursing, so it may go on forever, and no termination goal is made for it. Any
  // other call is an ordinary recursive call and must terminate: it gets the usual goal that a
  // `decreases` measure goes down. R1_Odds(n) = the odd numbers from n upward; an even n first
  // steps to n + 1 with an unguarded call, which the measure 1 - n % 2 (1 for even n, 0 for odd n)
  // handles.
  function R1_Odds(n: int): IntStream
    decreases 1 - n % 2                    // ◀ R1
  {
    // ? if n > 100 then R1_Odds(n + 2) else
    if n % 2 == 0 then R1_Odds(n + 1)
    else SCons(n, R1_Odds(n + 2))
  }

  // R2 · induction on an index into a stream. A stream has no last element, so a lemma about every
  // element is proved by induction on the INDEX i, not on the stream: the lemma calls itself at
  // i - 1 on the tail. `decreases i` changes the GOAL LIST: the termination goal for that call is
  // "i went down". Without it, Dafny measures the parameters in order, and the first one here is
  // the int n, which may go below 0. `{:induction false}` stops Dafny from trying an induction of
  // its own, so the recursive call is needed.
  lemma {:induction false} R2_get_down(n: int, i: nat)
    ensures Get(Down(n), i) == n - i
    decreases i                                  // ◀ R2
  {
    if i > 0 {
      // ? assert Get(Down(n), i) == Get(Down(n - 1), i - 1);
      // ? assert Get(Down(n - 1), i - 1) == n - i;
      R2_get_down(n - 1, i - 1);                 // ◀ R2
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: the pointwise sum of two streams, and its element at index i. Add is corecursive
  // with one guarded call (R1). The lemma is the R2 induction on i, moving both streams to their
  // tails. It needs no `decreases` line: Dafny leaves stream parameters out of the default measure
  // (a stream has no "smaller" order), so the default here is i. Writing a stream into the
  // measure is an error.
  function Add(s: IntStream, t: IntStream): IntStream
  {
    SCons(s.hd + t.hd, Add(s.tl, t.tl))
  }

  lemma {:induction false} W1_get_add(s: IntStream, t: IntStream, i: nat)
    ensures Get(Add(s, t), i) == Get(s, i) + Get(t, i)
    // ? decreases s, i
  {
    if i > 0 {
      W1_get_add(s.tl, t.tl, i - 1);            // ◀ W1
    }
  }
}
