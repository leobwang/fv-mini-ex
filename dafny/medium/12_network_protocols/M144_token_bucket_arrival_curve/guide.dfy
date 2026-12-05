/* Guide for M144 (Token bucket output obeys its arrival curve).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/12_network_protocols/M144_token_bucket_arrival_curve/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M144` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no tokens, no refills).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, recursive functions, `if`, datatypes,
sequences).
*/
module M144Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A cookie jar that starts with C = 6 cookies and is never refilled. On day t a child asks for
  // xs[t] cookies and gets Ate(xs, t): what it asked for, or what is left if that is less.
  // Jar(xs, t) is what the jar holds before day t, defined by recursion on t. Over a window of
  // days [lo, hi), Eaten(xs, lo, hi) is the total eaten and Asked(xs, lo, hi) the total asked
  // for. Both peel off the FIRST day of the window, lo, and recurse on [lo + 1, hi).
  const C := 6

  ghost function Take(c: nat, x: nat): nat { if x <= c then x else c }

  ghost function Jar(xs: seq<nat>, t: nat): nat
    requires t <= |xs|
  {
    if t == 0 then C else Jar(xs, t - 1) - Take(Jar(xs, t - 1), xs[t - 1])
  }

  ghost function Ate(xs: seq<nat>, t: nat): nat
    requires t < |xs|
  {
    Take(Jar(xs, t), xs[t])
  }

  ghost function Eaten(xs: seq<nat>, lo: nat, hi: nat): nat
    requires lo <= hi <= |xs|
    decreases hi - lo
  {
    if lo == hi then 0 else Ate(xs, lo) + Eaten(xs, lo + 1, hi)
  }

  ghost function Asked(xs: seq<nat>, lo: nat, hi: nat): nat
    requires lo <= hi <= |xs|
    decreases hi - lo
  {
    if lo == hi then 0 else xs[lo] + Asked(xs, lo + 1, hi)
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive call on the rest of the window, `R1_asked(xs, lo + 1, hi);`, changes the
  // CONTEXT: the lemma's own `ensures` for [lo + 1, hi) becomes known (the induction
  // hypothesis). Eaten and Asked unfold one day at the left end by themselves, so with the
  // hypothesis and the day's own fact Ate(xs, lo) <= xs[lo], Dafny gets the window [lo, hi).
  // `{:induction false}` keeps Dafny from finding the hypothesis on its own, so the call is
  // visibly the step.
  lemma {:induction false} R1_asked(xs: seq<nat>, lo: nat, hi: nat)
    requires lo <= hi <= |xs|
    ensures Eaten(xs, lo, hi) <= Asked(xs, lo, hi)
    decreases hi - lo
  {
    if lo < hi {
      // ? assert Eaten(xs, lo + 1, hi) <= Asked(xs, lo + 1, hi);
      R1_asked(xs, lo + 1, hi);   // ◀ R1
    }
  }

  // R2 · `decreases hi - lo` changes the GOAL LIST: every recursive call must make hi - lo
  // smaller, and this replaces the default measure, the parameters in order (xs, lo, hi). The
  // call moves lo UP to lo + 1, so the default does not shrink. The window's length hi - lo
  // does, and the `requires lo <= hi` keeps it at or above 0.
  lemma {:induction false} R2_cap(xs: seq<nat>, lo: nat, hi: nat)
    requires lo <= hi <= |xs|
    requires forall t :: 0 <= t < |xs| ==> xs[t] <= 3
    ensures Asked(xs, lo, hi) <= 3 * (hi - lo)
    decreases hi - lo   // ◀ R2
  {
    if lo < hi {
      R2_cap(xs, lo + 1, hi);
    }
  }

  // R3 · a STRONGER statement changes the GOAL: Eaten(xs, lo, hi) <= C is true, but an
  // induction on it fails, since the hypothesis for [lo + 1, hi) allows C more and day lo alone
  // may eat up to C. Replace the constant C by what the jar really holds when the window
  // starts, Jar(xs, lo). That statement passes from [lo + 1, hi) to [lo, hi): what day lo eats
  // plus what it leaves is what was there. The probes show both halves.
  lemma {:induction false} R3_left(xs: seq<nat>, lo: nat, hi: nat)
    requires lo <= hi <= |xs|
    ensures Eaten(xs, lo, hi) <= Jar(xs, lo)
    decreases hi - lo
  {
    if lo < hi {
      // ? assert Eaten(xs, lo + 1, hi) <= Jar(xs, lo + 1);
      R3_left(xs, lo + 1, hi);   // ◀ R3
      // ? assert Ate(xs, lo) + Jar(xs, lo + 1) == Jar(xs, lo);
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: no window eats more than C. W1_window calls the stronger lemma R3_left
  // and then needs Jar(xs, lo) <= C. The jar is never refilled, but "never grows" is a fact
  // about every day before lo, so it takes its own induction on t (W1_full), down to day 0.
  lemma {:induction false} W1_full(xs: seq<nat>, t: nat)
    requires t <= |xs|
    ensures Jar(xs, t) <= C
  {
    if t > 0 {
      W1_full(xs, t - 1);                  // ◀ W1
    }
  }

  lemma W1_window(xs: seq<nat>, lo: nat, hi: nat)
    requires lo <= hi <= |xs|
    ensures Eaten(xs, lo, hi) <= C
  {
    R3_left(xs, lo, hi);                   // ◀ W1
    // ? assert Jar(xs, lo) <= C;
    W1_full(xs, lo);                       // ◀ W1
  }
}
