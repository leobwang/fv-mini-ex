/* Guide for M112 (Watermarks are monotone).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    whole declaration shows an alternative on purpose, broken or not.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/09_refinement_modules_coinduction/M112_stream_watermark_greatest/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M112` runs every experiment and prints what it says.
    To try an idea on a scratch copy outside the repo:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a running total, no watermark).
Assumed: E104 (a codatatype stream, a corecursive function driven by a state, a greatest lemma
that proves two streams equal, `{:induction false}`) and Dafny basics (functions, lemmas,
`requires`/`ensures`).
*/
module M112Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // IStream<T>: an infinite sequence of T values, SCons(hd, tl). Up(n) is n, n + 1, n + 2, …;
  // Shift(k, s) adds k to every element of s; Run(t, s) is a running-total register that starts
  // at t and adds the input s at every step: t + s0, t + s0 + s1, … (its state is the total so far).
  codatatype IStream<T> = SCons(hd: T, tl: IStream<T>)

  function Up(n: int): IStream<int> { SCons(n, Up(n + 1)) }

  function Shift(k: int, s: IStream<int>): IStream<int> { SCons(s.hd + k, Shift(k, s.tl)) }

  function Run(t: int, s: IStream<int>): IStream<int> { SCons(t + s.hd, Run(t + s.hd, s.tl)) }

  // Two greatest predicates. Rising(s): every element is smaller than the next one.
  // Floor(x, s): every element is >= x.
  greatest predicate Rising(s: IStream<int>) { s.hd < s.tl.hd && Rising(s.tl) }

  greatest predicate Floor(x: int, s: IStream<int>) { x <= s.hd && Floor(x, s.tl) }

  // ==== Part R ===============================================================================

  // R1 · `greatest predicate P(s) { Here(s) && P(s.tl) }` changes the CONTEXT where P(s) is known,
  // and the GOAL where P(s) must be proved. P(s) means "Here holds at every position, forever": the
  // greatest (largest) solution of the equation, so a stream is in P unless some finite number of
  // unfoldings reaches a position where Here fails. Known P(s) unfolds about two levels by itself:
  // Here(s), P(s.tl), Here(s.tl). As a goal, the verifier unfolds P once and can prove the Here
  // part, but the P(s.tl) part is an infinite claim again: no finite unfolding closes it, and a
  // plain lemma cannot prove it (second lemma's last probe). That takes a greatest lemma (R2).
  lemma R1_known(x: int, s: IStream<int>)
    requires Floor(x, s)                          // ◀ R1
    ensures x <= s.tl.hd
  {
    // ? assert x <= s.hd;
    // ? assert Floor(x, s.tl);
    // ? assert x <= s.tl.tl.hd;
  }

  lemma R1_goal(n: int)
  {
    // ? assert Up(n).hd < Up(n).tl.hd;
    // ? assert Rising(Up(n));
  }

  // R2 · `greatest lemma {:induction false} L(x) ensures P(F(x))` changes the GOAL LIST. Like the
  // equality greatest lemma of E104, it proves P up to a hidden depth _k, for every _k at once:
  // the goal unfolds to Here(F(x)), which the verifier proves from F's body, and P(F(x).tl) up to
  // depth _k - 1. A recursive call L(y) gives exactly that when F(y) is the tail: so call L at the
  // NEXT state, the arguments the tail starts at. Here the tail of Up(n) is Up(n + 1). No
  // `decreases` is needed. A call at the same arguments gives P(F(x)) again, not P of the tail
  // (first probe). Without `{:induction false}`, Dafny tries the coinduction by itself, and on
  // this lemma it succeeds with an empty body (second probe).
  greatest lemma {:induction false} R2_rising(n: int)
    ensures Rising(Up(n))
  {
    R2_rising(n + 1);                             // ◀ R2
  }
  // ? greatest lemma {:induction false} R2_same(n: int) ensures Rising(Up(n)) { R2_same(n); }
  // ? greatest lemma R2_auto(n: int) ensures Rising(Up(n)) { }

  // R3 · generalizing the coinduction hypothesis changes the CONTEXT that the recursive call
  // gives. Floor(n, Up(n)): unfold once, and the tail goal is Floor(n, Up(n + 1)). The lemma's own
  // statement at the next state n + 1 is Floor(n + 1, Up(n + 1)): the bound moved with the state,
  // so it is not the tail goal (the probe). Prove a more general helper in which the bound x is a
  // separate parameter that stays fixed, and the state n moves; a `requires x <= n` relates them,
  // and it still holds at the next state, so the helper can call itself there. The original lemma
  // is the helper at x = n.
  greatest lemma {:induction false} R3_floor_from(x: int, n: int)
    requires x <= n                               // ◀ R3
    ensures Floor(x, Up(n))
  {
    R3_floor_from(x, n + 1);                      // ◀ R3
  }

  greatest lemma {:induction false} R3_floor(n: int)
    ensures Floor(n, Up(n))
  {
    R3_floor_from(n, n);                          // ◀ R3
  }
  // ? greatest lemma {:induction false} R3_naive(n: int) ensures Floor(n, Up(n)) { R3_naive(n + 1); }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: a running total of a signal whose values are all >= 1 is rising. The state of
  // Run is the total t; after one step it is t + s.hd, so the call is there (R2). The head part
  // t + s.hd < (t + s.hd) + s.tl.hd needs 1 <= s.tl.hd, two levels into the known Floor(1, s), and
  // the call needs Floor(1, s.tl), one level in: both come from unfolding it (R1).
  greatest lemma {:induction false} W1_run_rising(t: int, s: IStream<int>)
    requires Floor(1, s)                          // ◀ W1
    ensures Rising(Run(t, s))
  {
    W1_run_rising(t + s.hd, s.tl);                // ◀ W1
  }

  // W2 · E104's stream equality, with a state that depends on the input: adding k to every output
  // of a running total is the running total started k higher. Both tails are the statement at the
  // next state: the total t + s.hd and the input s.tl. The heads are (t + s.hd) + k and
  // (t + k) + s.hd, and the verifier sees the arithmetic by itself, also inside the arguments of
  // the tails' Run calls.
  greatest lemma {:induction false} W2_shift_run(k: int, t: int, s: IStream<int>)
    ensures Shift(k, Run(t, s)) == Run(t + k, s)
  {
    W2_shift_run(k, t + s.hd, s.tl);              // ◀ W2
  }
  // ? greatest lemma {:induction false} W2_same(k: int, t: int, s: IStream<int>) ensures Shift(k, Run(t, s)) == Run(t + k, s) { W2_same(k, t, s); }
}
