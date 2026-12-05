/* Guide for M229 (Grid-stride loop processes every element exactly once).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/19_gpu_kernels/M229_grid_stride_exactly_once/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M229` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined on a stack of exam papers split into piles, one pile per grader
(each grader takes a contiguous pile, not every G-th paper; no Iters, no AllWrites, no G).
Assumed: Dafny basics (lemmas with `requires`/`ensures`, recursive functions, `decreases`,
calling one lemma from another).
*/
module M229Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Exam papers are numbered 0, 1, 2, ... Pile(lo, hi) is the multiset of papers lo .. hi - 1,
  // built one paper at a time from the bottom, so its recursion counts UP from lo. There are
  // GRADERS = 3 graders, and grader w takes the pile w * PILE .. w * PILE + PILE - 1 of
  // PILE = 10 papers. Graded(w) adds up (multiset sum) the piles of graders 0 .. w - 1, so a
  // paper given to two graders would count 2. WEEK = 7 is used for remainders: day d falls on
  // weekday d % WEEK.
  const PILE: int := 10
  const GRADERS: int := 3
  const WEEK: int := 7

  function Pile(lo: int, hi: int): multiset<int>
    decreases hi - lo
  {
    if lo >= hi then multiset{} else multiset{lo} + Pile(lo + 1, hi)
  }

  function Graded(w: int): multiset<int>
    requires 0 <= w
  {
    if w == 0 then multiset{} else Graded(w - 1) + Pile((w - 1) * PILE, w * PILE)
  }

  // ==== Part R ===============================================================================

  // R1 · `m[x]`, the count of x in a multiset m, changes the CONTEXT with no step: an empty
  // multiset counts 0, multiset{a} counts 1 at a and 0 elsewhere, and a multiset sum adds the
  // counts (m1 + m2)[x] == m1[x] + m2[x]. A recursive multiset function unfolds by itself: on
  // literal arguments far enough for a pile of 10 papers but not one of 30, on symbolic ones
  // one level. So even "paper lo is in Pile(lo, hi) once" is unknown: after one unfolding it
  // still needs "Pile(lo + 1, hi) has no paper lo", an induction (R3). Counts over a symbolic
  // range come from a lemma (R2). No step: every probe is either known or unknown.
  lemma R1_counts(lo: int, hi: int, x: int)
    requires lo < hi
  {
    // ? assert (multiset{3} + multiset{3, 5})[3] == 2;
    // ? assert Pile(lo, hi)[x] == (if x == lo then 1 else 0) + Pile(lo + 1, hi)[x];
    // ? assert Pile(0, 10)[7] == 1;
    // ? assert Pile(0, 30)[20] == 1;
    // ? assert Pile(lo, hi)[lo] == 1;
  }

  // R2 · an induction that goes UP: `decreases hi - lo` on the lemma, and a call of the lemma
  // on lo + 1. Both change the GOAL LIST: the call `R2_count(lo + 1, hi, x)` puts its ensures at
  // lo + 1 into the context (the induction hypothesis) and adds the goal that the measure
  // shrinks. The default measure is the parameters in order, and lo + 1 is bigger than lo, so
  // the lemma needs `decreases hi - lo`, the same measure as Pile. The statement is for EVERY
  // lo, which is what lets the call at lo + 1 be used. `{:induction false}` keeps Dafny from
  // doing the call by itself (R3), so the call is visible here.
  lemma {:induction false} R2_count(lo: int, hi: int, x: int)
    ensures Pile(lo, hi)[x] == (if lo <= x < hi then 1 else 0)
    decreases hi - lo                                 // ◀ R2
  {
    if lo < hi { R2_count(lo + 1, hi, x); }           // ◀ R2
  }

  // R3 · automatic induction follows the lemma's `decreases`. A lemma without an attribute gets
  // its own ensures at smaller arguments as known facts, where "smaller" is its `decreases`
  // measure. So with `decreases hi - lo` the lemma below verifies with an EMPTY body (the call
  // of R2 is done for you), and without it it fails. This changes the CONTEXT. It works the
  // same with a downward measure (the default one, as in W1).
  lemma R3_below(lo: int, hi: int, x: int)
    requires x < lo
    ensures Pile(lo, hi)[x] == 0
    decreases hi - lo                                 // ◀ R3
  {
  }

  // R4 · `x % m` by a LITERAL m (a const written as a number) changes the CONTEXT with no
  // step: the remainder lies in 0 .. m - 1, adding m keeps it, a number in 0 .. m - 1 is its own
  // remainder, and a number >= 0 with remainder r is at least r. With a SYMBOLIC modulus k the
  // same "adding k keeps it" runs out of resource. No step: every probe is either known or not.
  lemma R4_week(d: int, r: int, k: int)
    requires 0 <= r < WEEK && k >= 1
  {
    // ? assert 0 <= d % WEEK < WEEK;
    // ? assert (d + WEEK) % WEEK == d % WEEK;
    // ? assert r % WEEK == r;
    // ? assert d >= 0 && d % WEEK == r ==> d >= r;
    // ? assert (d + k) % k == d % k;
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 + R1: every paper 0 .. GRADERS * PILE - 1 is graded exactly once. The fixed
  // claim (all GRADERS graders) has no smaller instance to call, so first prove it for EVERY
  // number w of graders: Graded(w) counts x once exactly when 0 <= x < w * PILE. Its
  // induction goes down from w to w - 1 (the default measure, so automatic induction, R3,
  // supplies the call on w - 1); what it cannot supply is the count of the LAST grader's
  // pile, which is R2's lemma at that pile. Then the fixed claim is one call at w = GRADERS.
  lemma W1_graded(w: int, x: int)
    requires 0 <= w
    ensures Graded(w)[x] == (if 0 <= x < w * PILE then 1 else 0)
  {
    if w > 0 { R2_count((w - 1) * PILE, w * PILE, x); }   // ◀ W1
  }

  lemma W1_all(x: int)
    ensures Graded(GRADERS)[x] == (if 0 <= x < 30 then 1 else 0)
  {
    W1_graded(GRADERS, x);                                // ◀ W1
  }
}
