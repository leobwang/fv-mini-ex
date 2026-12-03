/* Guide for E074 (Increment equals shift, up to depth k).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E074_prefix_equality/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E074` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no From, no Inc).
Assumed: Dafny basics (lemmas that call themselves, `decreases`, `forall` statements), and
codatatypes with corecursive functions (E073).
*/
module E074Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Str: infinite lists of ints, with head hd and tail tl. Step(n, d) is the arithmetic
  // progression n, n + d, n + 2d, …; Dbl(s) doubles every element of s. So Dbl(Step(n, 1)) and
  // Step(2 * n, 2) are the same stream 2n, 2n + 2, 2n + 4, …
  codatatype Str = SCons(hd: int, tl: Str)

  function Step(n: int, d: int): Str { SCons(n, Step(n + d, d)) }

  function Dbl(s: Str): Str { SCons(2 * s.hd, Dbl(s.tl)) }

  // ==== Part R ===============================================================================

  // R1 · `s ==#[k] t` (prefix equality, k: nat) changes the GOAL. It says: the first k elements of
  // s and t agree. The verifier knows it one level at a time: s ==#[0] t always holds, and for
  // k > 0, s ==#[k] t means s.hd == t.hd && s.tl ==#[k - 1] t.tl. Plain s == t on a codatatype
  // means s ==#[k] t for EVERY k, which no finite unfolding reaches.
  lemma R1_unfold(s: Str, t: Str, k: nat)
    requires k > 0
    requires s.hd == t.hd                  // ◀ R1
    requires s.tl ==#[k - 1] t.tl          // ◀ R1
    ensures s ==#[k] t
  {
    // ? assert s ==#[0] t;
    // ? assert s ==#[k - 1] t;
    // ? assert s == t;
  }

  // The same unfolding on a concrete depth: the verifier unfolds a couple of levels by itself, but
  // not three, and never "every depth". A depth k you do not know needs induction on k (W1).
  lemma R1_depth(n: int)
  {
    // ? assert Dbl(Step(n, 1)) ==#[2] Step(2 * n, 2);
    // ? assert Dbl(Step(n, 1)) ==#[3] Step(2 * n, 2);
    // ? assert Dbl(Step(n, 1)) == Step(2 * n, 2);
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + induction on k. At depth k > 0, R1 turns the goal into "heads equal" (automatic) and
  // "tails equal up to depth k - 1": that is the lemma itself one level down, on the tails. The
  // tail of Step(n, 1) is Step(n + 1, 1), so the call moves n UP. With no clause, the measure is
  // the parameters in order (n first), which fails: measure k. `{:induction false}` stops Dafny
  // from trying an induction of its own (the probe lemma at the end shows that it succeeds here),
  // so the recursive call is needed.
  lemma {:induction false} W1_dbl(n: int, k: nat)
    ensures Dbl(Step(n, 1)) ==#[k] Step(2 * n, 2)
    decreases k                            // ◀ W1
  {
    if k > 0 {
      // ? assert Dbl(Step(n, 1)).tl == Dbl(Step(n + 1, 1));
      // ? assert Step(2 * n, 2).tl == Step(2 * (n + 1), 2);
      // ? assert Dbl(Step(n, 1)).tl ==#[k - 1] Step(2 * n, 2).tl;
      W1_dbl(n + 1, k - 1);                // ◀ W1
      // ? W1_dbl(n + 1, k);
    }
  }
  // ? lemma W1_auto(n: int, k: nat) ensures Dbl(Step(n, 1)) ==#[k] Step(2 * n, 2) decreases k { }

  // W2 · R1 + W1: from every depth to plain equality. A `forall` statement collects W1 at every
  // k: nat; prefix equality at every depth IS equality, so the ensures follows. A `greatest lemma`
  // (E075) proves the same equality with the same call shape and no visible k: its hidden depth
  // plays k's role, and its recursive calls need no decreases (the probe lemmas below).
  lemma W2_equal(n: int)
    ensures Dbl(Step(n, 1)) == Step(2 * n, 2)
  {
    forall k: nat ensures Dbl(Step(n, 1)) ==#[k] Step(2 * n, 2) { W1_dbl(n, k); }   // ◀ W2
  }
  // ? greatest lemma {:induction false} W2_co(n: int) ensures Dbl(Step(n, 1)) == Step(2 * n, 2) { W2_co(n + 1); }
  // ? greatest lemma {:induction false} W2_co(n: int) ensures Dbl(Step(n, 1)) == Step(2 * n, 2) { }
}
