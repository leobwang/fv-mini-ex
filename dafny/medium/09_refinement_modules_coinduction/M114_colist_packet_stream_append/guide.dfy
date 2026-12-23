/* Guide for M114 (Byte streams that may or may not close).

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
  - From a terminal: `tools/check-file dafny/medium/09_refinement_modules_coinduction/M114_colist_packet_stream_append/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M114` runs every experiment and prints what it says.
    To try a SKELETON checkpoint, copy your problem.dfy (or solution.dfy), edit the copy and run
    `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a tape of ints, no connection).
Assumed: E103 (a `codatatype`, corecursive functions, a `greatest lemma` proving two streams
equal), E074 and M112 (a `greatest predicate`, what a known one unfolds to, a `greatest lemma`
proving one) and Dafny basics (recursive functions and lemmas, `{:induction false}`, sequences).
*/
module M114Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Tape<T>: a codatatype with TWO constructors. Done is a tape that has ended; More(hd, tl) is
  // the value hd, then the tape tl. So a tape may end after finitely many values, or go on
  // forever. Up(n) = n, n + 1, n + 2, … never ends. Down(n) = n, n - 1, …, 1, then Done.
  // Add(k, t) adds k to every value of t and ends when t ends. Pad(t) is t with one extra 0 at the
  // end, if t ends. Total(xs) is the sum of a sequence, peeling off the FIRST element.
  // Pos(t), a greatest predicate: t never ends and every value in it is positive.
  codatatype Tape<T> = Done | More(hd: T, tl: Tape<T>)

  function Up(n: int): Tape<int> { More(n, Up(n + 1)) }

  function Down(n: nat): Tape<int> { if n == 0 then Done else More(n, Down(n - 1)) }

  function Add(k: int, t: Tape<int>): Tape<int> { if t.Done? then Done else More(t.hd + k, Add(k, t.tl)) }

  function Pad(t: Tape<int>): Tape<int> { if t.Done? then More(0, Done) else More(t.hd, Pad(t.tl)) }

  function Total(xs: seq<int>): int { if |xs| == 0 then 0 else xs[0] + Total(xs[1..]) }

  greatest predicate Pos(t: Tape<int>) { t.More? && t.hd > 0 && Pos(t.tl) }

  // ==== Part R ===============================================================================

  // R1 · `greatest predicate P(t) { body }` changes the CONTEXT. P is the LARGEST predicate that
  // satisfies P(t) == body, so it may hold of a tape that never ends (P is checked "forever").
  // Where P(t) is known, the verifier unfolds it: t.More?, t.hd > 0 and Pos(t.tl), and once more
  // inside Pos(t.tl), about two levels, not three. On a tape that ends after a few known steps
  // (Down(1)) it unfolds to false by itself. On a tape that never ends (Up(1)) it cannot prove P
  // by unfolding, which never stops: that takes a greatest lemma (R4).
  lemma R1_known(t: Tape<int>)
    requires Pos(t)
  {
    // ? assert t.More? && t.hd > 0;
    // ? assert Pos(t.tl);
    // ? assert Pos(t.tl.tl);
    // ? assert t.tl.tl.More?;
  }

  lemma R1_closed()
  {
    // ? assert !Pos(Done);
    // ? assert !Pos(Down(1));
    // ? assert Pos(Up(1));
  }

  // R2 · a plain `lemma` with a recursive call changes the CONTEXT: the call is the induction
  // hypothesis at a smaller argument. A tape built from finite data (Down(n), from a nat) ends,
  // and facts about it are proved by an ordinary induction on that data, not by coinduction.
  // Here: Down(n) never satisfies Pos. For n > 0, Pos(Down(n)) unfolds to Pos(Down(n - 1)), which
  // the call rules out; for n == 0 it unfolds to false (R1). The case test keeps n - 1 a nat.
  // The second probe has no {:induction false}: Dafny then finds this induction by itself, which
  // is why the exercise's lemmas carry the attribute.
  lemma {:induction false} R2_down_ends(n: nat)
    ensures !Pos(Down(n))
  {
    if n > 0 {
      R2_down_ends(n - 1);                       // ◀ R2
    }
  }
  // ? lemma R2_auto(n: nat) ensures !Pos(Down(n)) { }

  // R3 · `assert (xs + ys)[1..] == xs[1..] + ys;` changes the CONTEXT. A function that peels off
  // the FIRST element (Total here) unfolds Total(xs + ys) to (xs + ys)[0] + Total((xs + ys)[1..]).
  // The verifier does not see by itself that (xs + ys)[1..] is xs[1..] + ys; the assert makes it
  // compare the two sequences element by element (extensionality), and afterwards one can be
  // used for the other. The same holds for xs + ys == ys when xs is empty.
  lemma R3_peel(xs: seq<int>, ys: seq<int>)
    requires |xs| > 0
    ensures Total(xs + ys) == xs[0] + Total(xs[1..] + ys)
  {
    assert (xs + ys)[1..] == xs[1..] + ys;      // ◀ R3
  }

  lemma R3_empty(xs: seq<int>, ys: seq<int>)
    requires |xs| == 0
    ensures Total(xs + ys) == Total(ys)
  {
    assert xs + ys == ys;                        // ◀ R3
  }

  // R4 · `greatest lemma {:induction false} L(x) ensures P(F(x))` changes the GOAL LIST. It
  // proves P(F(x)) up to a hidden depth _k, for every _k at once: the verifier unfolds F(x) and P
  // one level (the head part), and what is left is P of the tail, at depth _k - 1. A recursive
  // call L(y) gives exactly that for F(y), so call it at the argument the tail starts at: the tail
  // of Up(n) is Up(n + 1). No `decreases` is needed. A call at the same argument n gives P(Up(n))
  // again, not P of the tail (first probe). Without {:induction false}, Dafny tries the
  // coinduction by itself and succeeds here (second probe).
  greatest lemma {:induction false} R4_up_pos(n: int)
    requires n > 0
    ensures Pos(Up(n))
  {
    R4_up_pos(n + 1);                            // ◀ R4
  }
  // ? greatest lemma {:induction false} R4_same(n: int) requires n > 0 ensures Pos(Up(n)) { R4_same(n); }
  // ? greatest lemma R4_auto(n: int) requires n > 0 ensures Pos(Up(n)) { }

  // R5 · a greatest predicate in a greatest lemma's `requires` changes the CONTEXT. Pos(t) is
  // known in full (not only to depth _k), so it unfolds as in R1: t.More?, t.hd > 0 and
  // Pos(t.tl). The last one is the requires of the recursive call at t.tl, and t.More? makes
  // t.tl defined. Here: adding k >= 0 keeps a positive tape positive.
  greatest lemma {:induction false} R5_add_pos(k: nat, t: Tape<int>)
    requires Pos(t)
    ensures Pos(Add(k, t))
  {
    // ? assert t.More? && Pos(t.tl);
    R5_add_pos(k, t.tl);                         // ◀ R5
  }

  // R6 · `if t.More? { L(…, t.tl); }` in a greatest lemma about a tape that may end changes the
  // GOAL LIST: one goal per case. If t has ended, both sides are known by unfolding (here both
  // are Done), so that case needs nothing. If t goes on, the heads match and the tails are the
  // statement at t.tl: the recursive call. Outside the test, t.tl is not defined.
  greatest lemma {:induction false} R6_add_add(j: int, k: int, t: Tape<int>)
    ensures Add(j, Add(k, t)) == Add(j + k, t)
  {
    if t.More? {
      R6_add_add(j, k, t.tl);                    // ◀ R6
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 on an equality: two FINITE tapes are equal by an ordinary induction. Add(0, Down(n))
  // and Down(n) both unfold to More(n, …) with tails Add(0, Down(n - 1)) and Down(n - 1); the
  // call makes the tails equal, and equal heads plus equal tails are equal tapes. The probe
  // states it for every tape, finite or not: an ordinary lemma cannot recurse on t.tl, because a
  // tape has no size that shrinks ("cannot prove termination"). That needs a greatest lemma (R6).
  lemma {:induction false} W1_add_zero_down(n: nat)
    ensures Add(0, Down(n)) == Down(n)
  {
    if n > 0 {
      W1_add_zero_down(n - 1);                   // ◀ W1
    }
  }
  // ? lemma {:induction false} W1_all(t: Tape<int>) ensures Add(0, t) == t { if t.More? { W1_all(t.tl); } }

  // W2 · R2 + R3: Total of a concatenation, by induction on xs. Empty xs: R3's xs + ys == ys.
  // Otherwise: the call at xs[1..] speaks of Total(xs[1..] + ys), and R3's other step equates it
  // with the unfolded Total((xs + ys)[1..]).
  lemma {:induction false} W2_total_concat(xs: seq<int>, ys: seq<int>)
    ensures Total(xs + ys) == Total(xs) + Total(ys)
  {
    if |xs| == 0 {
      assert xs + ys == ys;                      // ◀ W2
    } else {
      W2_total_concat(xs[1..], ys);              // ◀ W2
      assert (xs + ys)[1..] == xs[1..] + ys;     // ◀ W2
    }
  }

  // W3 · R4 + R6: an equality of two tapes that never end. Pad would add a 0 at the end of
  // Up(n), but Up(n) has no end: Pad(Up(n)) == Up(n). Both sides unfold to More(n, …), with tails
  // Pad(Up(n + 1)) and Up(n + 1): the statement at n + 1, R4's argument. Equal heads and equal
  // tails make equal tapes, as in R6; no case test, since Up(n) never ends. A call at the same n
  // fails (the probe): it gives Pad(Up(n)) == Up(n) again, not the tails' equality.
  greatest lemma {:induction false} W3_pad_up(n: int)
    ensures Pad(Up(n)) == Up(n)
  {
    W3_pad_up(n + 1);                            // ◀ W3
  }
  // ? greatest lemma {:induction false} W3_same(n: int) ensures Pad(Up(n)) == Up(n) { W3_same(n); }
}
