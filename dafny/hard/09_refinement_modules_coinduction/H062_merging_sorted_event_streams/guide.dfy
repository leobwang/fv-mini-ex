/* Guide for H062 (Merging timestamped event streams).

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
  - From a terminal: `tools/check-file dafny/hard/09_refinement_modules_coinduction/H062_merging_sorted_event_streams/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H062` runs every experiment and prints what it says.
    To try an idea on a scratch copy outside the repo:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a clock and a rising signal, no
merge).
Assumed: E104 (a codatatype stream, a corecursive function driven by a state, `{:induction false}`),
M112 (greatest predicates, a greatest lemma that calls itself at the next state), M113 (induction
on a cycle index), E052 (`decreases e1, e2`) and Dafny basics (functions, lemmas,
`requires`/`ensures`).
*/
module H062Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // IStream<T>: an infinite sequence of T values, SCons(hd, tl). At(s, n) is the element at
  // position n (hd at 0). Up(n) is n, n + 1, n + 2, …
  // Tally(x, c) is an event counter: c says at each cycle whether an event happened, and the
  // output is the number of events seen before that cycle, starting from x. Its next state
  // depends on a test: x + 1 after an event, x otherwise.
  codatatype IStream<T> = SCons(hd: T, tl: IStream<T>)

  function At<T>(s: IStream<T>, k: nat): T { if k == 0 then s.hd else At(s.tl, k - 1) }

  function Up(n: int): IStream<int> { SCons(n, Up(n + 1)) }

  function Tally(x: int, c: IStream<bool>): IStream<int>
  {
    if c.hd then SCons(x, Tally(x + 1, c.tl)) else SCons(x, Tally(x, c.tl))
  }

  // Three greatest predicates. NonDec(s): every element is <= the next one. Rising(s): every
  // element is < the next one. NoGap(c): no two cycles in a row without an event.
  greatest predicate NonDec(s: IStream<int>) { s.hd <= s.tl.hd && NonDec(s.tl) }

  greatest predicate Rising(s: IStream<int>) { s.hd < s.tl.hd && Rising(s.tl) }

  greatest predicate NoGap(c: IStream<bool>) { (c.hd || c.tl.hd) && NoGap(c.tl) }

  // ==== Part R ===============================================================================

  // R1 · a case split in a greatest lemma changes the GOAL LIST: one goal per branch. When the
  // stream's body is an `if`, its tail, and so its next state, depends on the test: Tally(x, c)'s
  // tail is Tally(x + 1, c.tl) after an event and Tally(x, c.tl) otherwise. Split on the same test
  // and, in each branch, call the lemma at that branch's next state. The head part
  // (Tally(x, c).hd <= Tally(x, c).tl.hd) the verifier proves by itself in both branches (first
  // probe). A single call at one of the two states covers one branch only (second probe).
  greatest lemma {:induction false} R1_tally(x: int, c: IStream<bool>)
    ensures NonDec(Tally(x, c))
  {
    // ? assert Tally(x, c).hd <= Tally(x, c).tl.hd;
    if c.hd {
      R1_tally(x + 1, c.tl);                      // ◀ R1
    } else {
      R1_tally(x, c.tl);                          // ◀ R1
    }
  }
  // ? greatest lemma {:induction false} R1_one(x: int, c: IStream<bool>) ensures NonDec(Tally(x, c)) { R1_one(x + 1, c.tl); }

  // R2 · induction on a position, with a greatest predicate as premise, changes the CONTEXT
  // that the recursive call gives. As in M113, At(s, n) for n > 0 unfolds to At(s.tl, n - 1), so
  // call the lemma at (s.tl, n - 1) inside `if n > 0`. The call's `requires Rising(s.tl)` is known
  // by unfolding the known Rising(s) (first probe, M112's R1). This is a plain lemma, not a
  // greatest one: the conclusion is one inequality, and n gets smaller. Without
  // `{:induction false}` Dafny finds this induction by itself (second probe).
  lemma {:induction false} R2_rising_at(s: IStream<int>, n: nat)
    requires Rising(s)
    ensures s.hd + n <= At(s, n)
  {
    if n > 0 {
      // ? assert Rising(s.tl);
      R2_rising_at(s.tl, n - 1);                  // ◀ R2
    }
  }
  // ? lemma R2_auto(s: IStream<int>, n: nat) requires Rising(s) ensures s.hd + n <= At(s, n) { }

  // R3 · witnesses for `exists`. An `exists n :: P(n)` GOAL is proved only at terms already in the
  // proof, so name the witness: `assert P(t);` (first lemma). The verifier unfolds Up about two
  // levels by itself: At(Up(k), 1) is known, At(Up(k), 2) is not (the probe).
  // A known `exists` (from a `requires`, a lemma's ensures, or an `if exists … {`) changes the
  // CONTEXT only after `var n :| P(n);` gives it a name (second lemma). Then a new witness built
  // from n, here n + 1 because SCons(y, s) has one element in front of s, proves the new
  // `exists`. Before that step the new `exists` is unknown (the probe). An implication between two
  // `exists` is proved the same way inside `if exists n :: P(n) { … }`.
  lemma R3_witness(k: int)
    ensures exists n: nat :: At(Up(k), n) == k + 1
  {
    // ? assert At(Up(k), 2) == k + 2;
    assert At(Up(k), 1) == k + 1;                 // ◀ R3
  }

  lemma R3_push(y: int, s: IStream<int>, x: int)
    ensures (exists n: nat :: At(s, n) == x) ==> (exists n: nat :: At(SCons(y, s), n) == x)
  {
    if exists n: nat :: At(s, n) == x {
      var n: nat :| At(s, n) == x;
      // ? assert exists m: nat :: At(SCons(y, s), m) == x;
      assert At(SCons(y, s), n + 1) == x;         // ◀ R3
    }
  }

  // R4 · `decreases e1, e2` with a component that depends on the stream changes the GOAL LIST:
  // every recursive call must lower the pair. "The counter reaches every value v >= x" recurses
  // in two directions: after an event x moves up (v - x goes down); without one x stays, and the
  // first component does not move. There the second component, which reads the stream
  // (`if c.hd then 0 else 1`), goes down from 1 to 0, because NoGap says the next cycle has an
  // event. Without the decreases line Dafny's default measure fails, and without NoGap the second
  // component need not go down. The lemma's recursive calls feed the `var n :|` lines (R3).
  lemma {:induction false} R4_reach(x: int, c: IStream<bool>, v: int)
    requires x <= v
    requires NoGap(c)                             // ◀ R4
    ensures exists n: nat :: At(Tally(x, c), n) == v
    decreases v - x, if c.hd then 0 else 1        // ◀ R4
  {
    if x == v {
      assert At(Tally(x, c), 0) == v;
    } else if c.hd {
      R4_reach(x + 1, c.tl, v);
      var n: nat :| At(Tally(x + 1, c.tl), n) == v;
      assert At(Tally(x, c), n + 1) == v;
    } else {
      R4_reach(x, c.tl, v);
      var n: nat :| At(Tally(x, c.tl), n) == v;
      assert At(Tally(x, c), n + 1) == v;
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 + R4: a strictly rising clock t passes every value of a rising signal s: for
  // each position i, some value of t is >= At(s, i). The lemma walks along both streams. If
  // s.hd <= t.hd, the first value of s is passed (i == 0), or the claim for s.tl at i - 1 is the
  // same claim. Otherwise t moves on and i stays: the second component, the gap
  // At(s, i) - t.hd, goes down because t is rising. When the first component stays, the second
  // must be >= 0 at the call: t.hd < s.hd here, and s.hd <= At(s, i) needs induction (R2's
  // lemma). The witness from the call moves by one (R3).
  lemma {:induction false} W1_pass(s: IStream<int>, t: IStream<int>, i: nat)
    requires Rising(s) && Rising(t)
    ensures exists n: nat :: At(s, i) <= At(t, n)
    decreases i, At(s, i) - t.hd                  // ◀ W1
  {
    if s.hd <= t.hd {
      if i == 0 {
        assert At(s, 0) <= At(t, 0);              // ◀ W1
      } else {
        W1_pass(s.tl, t, i - 1);                  // ◀ W1
      }
    } else {
      R2_rising_at(s, i);                         // ◀ W1
      W1_pass(s, t.tl, i);
      var n: nat :| At(s, i) <= At(t.tl, n);
      assert At(s, i) <= At(t, n + 1);            // ◀ W1
    }
  }
}
