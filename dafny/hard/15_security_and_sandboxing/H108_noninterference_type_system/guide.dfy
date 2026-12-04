/* Guide for H108 (Noninterference for a security type system).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/15_security_and_sandboxing/H108_noninterference_type_system/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H108` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no stores, no levels).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes and `match`, ghost functions), a
hand-written induction with {:induction false} (M173's R1), and a two-run lemma proved by
induction from two related states (M179's R1 and R2).
*/
module H108Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Maybe<T>: Nothing, or Just(x) with the value in field get.
  datatype Maybe<T> = Nothing | Just(get: T)

  // A Tm is a number term: Lit(k), Neg(a) (minus a) or Add(a, b). Val(t) is its value, and
  // Flip(t) is t with every literal negated.
  datatype Tm = Lit(k: int) | Neg(a: Tm) | Add(a: Tm, b: Tm)

  ghost function Val(t: Tm): int
  {
    match t
    case Lit(k) => k
    case Neg(a) => -Val(a)
    case Add(a, b) => Val(a) + Val(b)
  }

  ghost function Flip(t: Tm): Tm
  {
    match t
    case Lit(k) => Lit(-k)
    case Neg(a) => Neg(Flip(a))
    case Add(a, b) => Add(Flip(a), Flip(b))
  }

  // A Task works on one int counter x: Idle does nothing, Bump(k) adds k, Both(a, b) runs a then
  // b, and Loop(a) runs a again and again while x < 10. Go(t, x, fuel) runs t from x; every pass
  // of a Loop costs one unit of fuel (its body and its rest run with fuel - 1), both parts of a
  // Both get the whole fuel, and a run whose loops need more passes gives Nothing. So
  // Go(t, x, fuel) == Just(y) means the run finished with the counter at y.
  datatype Task = Idle | Bump(k: int) | Both(a: Task, b: Task) | Loop(a: Task)

  ghost function Go(t: Task, x: int, fuel: nat): Maybe<int>
    decreases fuel, t
  {
    match t
    case Idle => Just(x)
    case Bump(k) => Just(x + k)
    case Both(a, b) => if Go(a, x, fuel).Nothing? then Nothing else Go(b, Go(a, x, fuel).get, fuel)
    case Loop(a) =>
      if x >= 10 then Just(x)
      else if fuel == 0 || Go(a, x, fuel - 1).Nothing? then Nothing
      else Go(t, Go(a, x, fuel - 1).get, fuel - 1)
  }

  // Up(t): every Bump in t adds at least 0.
  ghost predicate Up(t: Task)
  {
    match t
    case Idle => true
    case Bump(k) => k >= 0
    case Both(a, b) => Up(a) && Up(b)
    case Loop(a) => Up(a)
  }

  // Climb(x, n) adds 1 to x, n times.
  ghost function Climb(x: int, n: nat): int
    decreases n
  {
    if n == 0 then x else Climb(x + 1, n - 1)
  }

  // ==== Part R ===============================================================================

  // R1 · `match t` with a call on each sub-term changes the CONTEXT: in each case t is known to be
  // that constructor, so Val and Flip unfold one level (the probe), and a call of the lemma on a
  // sub-term (u, a, b are structurally smaller) adds its ensures there: the induction
  // hypothesis. {:induction false} turns off Dafny's own induction, so the calls are the only
  // hypotheses.
  lemma {:induction false} R1_Flip(t: Tm)
    ensures Val(Flip(t)) == -Val(t)
  {
    match t
    case Lit(k) =>
    case Neg(u) =>
      R1_Flip(u);   // ◀ R1
    case Add(a, b) =>
      // ? assert Val(Flip(t)) == Val(Flip(a)) + Val(Flip(b));
      R1_Flip(a);   // ◀ R1
      R1_Flip(b);   // ◀ R1
  }

  // R2 · the middle state `Go(a, x, fuel).get` changes the CONTEXT. From
  // Go(Both(a, b), x, fuel) == Just(y), the verifier knows that the first part finished
  // (Go(a, x, fuel).Just?, the probe), and so that the second part ran from its result. A call on
  // each part, with that result as the second part's start, chains the two facts. A Loop pass is
  // the same with the body and the rest of the loop, both with fuel - 1. (The decreases is R3.)
  lemma {:induction false} R2_Grow(t: Task, x: int, fuel: nat, y: int)
    requires Up(t) && Go(t, x, fuel) == Just(y)
    ensures x <= y
    decreases fuel, t
  {
    match t
    case Idle =>
    case Bump(k) =>
    case Both(a, b) =>
      // ? assert Go(a, x, fuel).Just?;
      R2_Grow(a, x, fuel, Go(a, x, fuel).get);   // ◀ R2
      R2_Grow(b, Go(a, x, fuel).get, fuel, y);   // ◀ R2
    case Loop(a) =>
      if x < 10 {
        R2_Grow(a, x, fuel - 1, Go(a, x, fuel - 1).get);   // ◀ R2
        R2_Grow(t, Go(a, x, fuel - 1).get, fuel - 1, y);   // ◀ R2
      }
  }

  // R3 · `decreases n` changes the GOAL LIST: every recursive call must lower n instead of the
  // default measure. The default is the parameters in order, compared lexicographically, so here
  // it starts with x, which the call raises. Function-typed parameters are left out of the
  // default (the probe lemma verifies with no decreases although it changes f).
  lemma {:induction false} R3_Climb(x: int, n: nat)
    ensures Climb(x, n) == x + n
    decreases n   // ◀ R3
  {
    if n > 0 {
      R3_Climb(x + 1, n - 1);
    }
  }

  // ? lemma R3_Fn(f: int -> int, n: nat) ensures true { if n > 0 { R3_Fn(z => f(z) + 1, n - 1); } }

  // R4 · a one-run lemma called once per run changes the CONTEXT: each call adds its ensures for
  // that run, and the verifier chains them with the requires by itself (x0 <= x1 <= y1). Before
  // the second call nothing is known about run 2 (the probe).
  lemma R4_Both(t: Task, x0: int, x1: int, x2: int, fuel: nat, y1: int, y2: int)
    requires Up(t) && x0 <= x1 && x0 <= x2
    requires Go(t, x1, fuel) == Just(y1) && Go(t, x2, fuel) == Just(y2)
    ensures x0 <= y1 && x0 <= y2
  {
    R2_Grow(t, x1, fuel, y1);   // ◀ R4
    // ? assert x0 <= y2;
    R2_Grow(t, x2, fuel, y2);   // ◀ R4
  }

  // ==== Part W ===============================================================================

  // Even(t): every Bump in t adds an even number. Ok(t): every Loop in t has an Even body (the
  // other Bumps may add anything). A Loop's pass count depends on x, so two runs from
  // different starts may pass it a different number of times; an Even body keeps the parity
  // however often it runs.
  ghost predicate Even(t: Task)
  {
    match t
    case Idle => true
    case Bump(k) => k % 2 == 0
    case Both(a, b) => Even(a) && Even(b)
    case Loop(a) => Even(a)
  }

  ghost predicate Ok(t: Task)
  {
    match t
    case Idle => true
    case Bump(_) => true
    case Both(a, b) => Ok(a) && Ok(b)
    case Loop(a) => Even(a)
  }

  // W1 · R1 + R2 + R3 + R4: two runs of an Ok task from starts of equal parity end with equal
  // parity, even though their Loops may pass a different number of times.
  //   Keep (one run): an Even task keeps the parity of x. The induction of R2 (R3's decreases:
  //   x changes), with "same parity" for "not smaller".
  //   Same (two runs): match t (R1). Both: the two middle states, one per run (R2), and a call
  //   on each part. Loop: the two runs may pass it a different number of times, so no call of
  //   Same relates them; the whole Loop is Even (the probe), so Keep on each run (R4).
  lemma {:induction false} W1_Keep(t: Task, x: int, fuel: nat, y: int)
    requires Even(t) && Go(t, x, fuel) == Just(y)
    ensures x % 2 == y % 2
    decreases fuel, t
  {
    match t
    case Idle =>
    case Bump(k) =>
    case Both(a, b) =>
      W1_Keep(a, x, fuel, Go(a, x, fuel).get);   // ◀ W1
      W1_Keep(b, Go(a, x, fuel).get, fuel, y);   // ◀ W1
    case Loop(a) =>
      if x < 10 {
        W1_Keep(a, x, fuel - 1, Go(a, x, fuel - 1).get);   // ◀ W1
        W1_Keep(t, Go(a, x, fuel - 1).get, fuel - 1, y);   // ◀ W1
      }
  }

  lemma {:induction false} W1_Same(t: Task, x1: int, x2: int, fuel: nat, y1: int, y2: int)
    requires Ok(t) && x1 % 2 == x2 % 2
    requires Go(t, x1, fuel) == Just(y1) && Go(t, x2, fuel) == Just(y2)
    ensures y1 % 2 == y2 % 2
  {
    match t
    case Idle =>
    case Bump(k) =>
    case Both(a, b) =>
      var m1, m2 := Go(a, x1, fuel).get, Go(a, x2, fuel).get;
      W1_Same(a, x1, x2, fuel, m1, m2);   // ◀ W1
      W1_Same(b, m1, m2, fuel, y1, y2);   // ◀ W1
    case Loop(a) =>
      // ? assert Even(t);
      W1_Keep(t, x1, fuel, y1);   // ◀ W1
      W1_Keep(t, x2, fuel, y2);   // ◀ W1
  }
}
