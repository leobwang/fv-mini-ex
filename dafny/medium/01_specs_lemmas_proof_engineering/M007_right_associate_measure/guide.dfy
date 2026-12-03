/* Guide for M007 (Right-associating sums: a termination measure).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/01_specs_lemmas_proof_engineering/M007_right_associate_measure/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M007` runs every experiment and prints what it says.
    To try a variant without touching the exercise (a SKELETON checkpoint, say), copy problem.dfy
    or guide.dfy anywhere and run `tools/guide_sync.py --verify <copy>.dfy`: it verifies that one
    file as it stands. (tools/check-file accepts only the four files of a problem folder.)
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (lists, no Expr, no rotation).
Assumed: Dafny basics (datatypes, `match`, functions, lemmas, `ensures`, lemma calls, induction by
a recursive lemma call, `{:induction false}`), a `decreases` clause on one parameter (M006), a
lexicographic `decreases A, B` (M005), and how far Dafny unfolds a recursive function (E076).
*/
module M007Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Lists of naturals, with their length, sum and head (0 for the empty list).
  datatype Lst = Nil | Cons(h: nat, t: Lst)

  function Len(xs: Lst): nat {
    match xs
    case Nil => 0
    case Cons(_, t) => 1 + Len(t)
  }

  function Sum(xs: Lst): nat {
    match xs
    case Nil => 0
    case Cons(x, t) => x + Sum(t)
  }

  function Hd(xs: Lst): nat {
    match xs
    case Nil => 0
    case Cons(k, _) => k
  }

  // ==== Part R ===============================================================================

  // R1 · `decreases A, B` (a lexicographic measure, recap from M005) changes the GOAL LIST: at every
  // recursive call, either A drops, or A stays the same and B drops; when A drops, B may even go up.
  // Without a clause Dafny uses the parameters in their order, here m, h, and R1_Clock(59, h - 1)
  // raises m. R1_Clock(m, h) counts the minutes left on a clock showing h hours and m minutes.
  // The probe: the first component alone fails at the call that keeps it the same. In the
  // exercise A and B are function calls (R2), not parameters.
  function R1_Clock(m: nat, h: nat): nat
    decreases h, m          // ◀ R1
  {
    if m > 0 then 1 + R1_Clock(m - 1, h)
    else if h > 0 then 1 + R1_Clock(59, h - 1)
    else 0
  }

  // ? function R1_Bad(m: nat, h: nat): nat decreases h { if m > 0 then 1 + R1_Bad(m - 1, h) else if h > 0 then 1 + R1_Bad(59, h - 1) else 0 }

  // R2 · `decreases F(x)`, a measure computed by a function, changes the GOAL LIST: at every call,
  // F at the call's argument must be smaller than F here. Without a clause a datatype parameter is
  // measured structurally: the argument of a call must be a part of xs. R2_Down rebuilds its
  // argument, Cons(k - 1, t), which is not a part of xs; its head is smaller. R2_Down(xs) counts
  // down the head of xs.
  function R2_Down(xs: Lst): nat
    decreases Hd(xs)        // ◀ R2
  {
    match xs
    case Nil => 0
    case Cons(0, _) => 0
    case Cons(k, t) =>
      // ? assert Hd(Cons(k - 1, t)) < Hd(xs);
      1 + R2_Down(Cons(k - 1, t))
  }

  // R3 · a lemma call before the result, `L(x); e`, changes the CONTEXT of the termination check
  // of the calls in e: L's ensures at x is known there. The check unfolds the measure function only
  // ONE level at each argument. R3_Merge(xs) adds the first two elements and goes on, so
  // Len(Cons(x, Cons(y, t))) must unfold twice to compare with Len(Cons(x + y, t)), and the
  // second unfolding, at the inner Cons(y, t), is missing. The lemma R3_LenCons states that
  // unfolding as its ensures, and the call supplies it at (y, t). Both lines are steps: the call
  // with no ensures says nothing. The probe shows the verifier proves the fact when ASKED: it is
  // the check that does not unfold that far on its own. Where there is no room for an assert (a
  // frozen body), the fact can only travel in a lemma's ensures.
  lemma R3_LenCons(y: nat, t: Lst)
    ensures Len(Cons(y, t)) == 1 + Len(t)   // ◀ R3
  {
  }

  function R3_Merge(xs: Lst): nat
    decreases Len(xs)
  {
    match xs
    case Nil => 0
    case Cons(x, Nil) => x
    case Cons(x, Cons(y, t)) =>
      // ? assert Len(Cons(y, t)) == 1 + Len(t);
      R3_LenCons(y, t);       // ◀ R3
      R3_Merge(Cons(x + y, t))
  }

  // R4 · the function's `decreases` clause on a lemma whose recursion follows the function changes
  // the GOAL LIST as on the function: the induction hypothesis R4_MergeIsSum(Cons(x + y, t)) is a call at an argument
  // that is not a part of xs, so the lemma needs the function's measure, between the signature and
  // the {, and the same helper call before that call. The probe: one unfolding of R3_Merge is known.
  lemma {:induction false} R4_MergeIsSum(xs: Lst)
    ensures R3_Merge(xs) == Sum(xs)
    decreases Len(xs)                       // ◀ R4
  {
    match xs
    case Nil =>
    case Cons(x, Nil) =>
    case Cons(x, Cons(y, t)) =>
      // ? assert R3_Merge(xs) == R3_Merge(Cons(x + y, t));
      R3_LenCons(y, t);                     // ◀ R4
      R4_MergeIsSum(Cons(x + y, t));        // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: W1_Total(xs) moves the head one unit at a time into the next element, and
  // drops a head that reached 0. Its value is Sum(xs).
  //   measure: Len first, Hd second (R1, R2). The drop W1_Total(t) lowers Len, while Hd may go
  //   up. The move keeps Len and lowers Hd;
  //   the move rebuilds TWO nodes, so the check needs Len unfolded at the inner Cons on both
  //   sides: R3_LenCons at (m, t) for xs, and at (m + 1, t) for the new argument (R3).
  function W1_Total(xs: Lst): nat
    decreases Len(xs), Hd(xs)                // ◀ W1
  {
    match xs
    case Nil => 0
    case Cons(k, Nil) => k
    case Cons(0, t) => W1_Total(t)
    case Cons(k, Cons(m, t)) =>
      R3_LenCons(m, t);                      // ◀ W1
      R3_LenCons(m + 1, t);                  // ◀ W1
      W1_Total(Cons(k - 1, Cons(m + 1, t)))
  }

  // W2 · R4 on W1_Total: W1_Total(xs) == Sum(xs). The lemma follows the function: its measure,
  // one induction hypothesis per recursive call, and the helper calls before the one whose
  // argument is rebuilt.
  lemma {:induction false} W2_TotalIsSum(xs: Lst)
    ensures W1_Total(xs) == Sum(xs)
    decreases Len(xs), Hd(xs)                 // ◀ W2
  {
    match xs
    case Nil =>
    case Cons(k, Nil) =>
    case Cons(0, t) =>
      W2_TotalIsSum(t);                       // ◀ W2
    case Cons(k, Cons(m, t)) =>
      R3_LenCons(m, t);                       // ◀ W2
      R3_LenCons(m + 1, t);                   // ◀ W2
      W2_TotalIsSum(Cons(k - 1, Cons(m + 1, t)));   // ◀ W2
  }
}
