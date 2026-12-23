/* Guide for M092 (Small steps reach the big-step value).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/08_languages_compilers_automata/M092_small_step_normalizes/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M092` runs every experiment and prints what it says.
    To try a SKELETON checkpoint, copy your problem.dfy (or solution.dfy), edit the copy and run
    `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (one operator, the right operand
only, and an exists given by a `requires`).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes and `match`), and
structural induction under {:induction false} (M091).
*/
module M092Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A subtraction language: Lit(k) is the integer k, Name(s) a variable, Sub(l, r) is l - r.
  // Maybe is the guide's own optional value: No, or Yes(v).
  datatype T = Lit(k: int) | Name(s: string) | Sub(l: T, r: T)
  datatype Maybe<X> = No | Yes(v: X)

  // Red(t) is one small step: reduce the left operand until it is a Lit, then the right one, then
  // replace Sub(Lit(m), Lit(k)) by Lit(m - k). A Lit has no step, and neither has a Name (there is
  // no environment here), so a Sub with a Name in the way is stuck as well.
  function Red(t: T): Maybe<T>
  {
    match t
    case Lit(_) => No
    case Name(_) => No
    case Sub(l, r) =>
      if !l.Lit? then (match Red(l) case Yes(l2) => Yes(Sub(l2, r)) case No => No)
      else if !r.Lit? then (match Red(r) case Yes(r2) => Yes(Sub(l, r2)) case No => No)
      else Yes(Lit(l.k - r.k))
  }

  // Reds(t, u, n): exactly n steps of Red take t to u. Its `decreases n` is needed: the
  // recursive call is on Red(t).v, which is not a part of t.
  predicate Reds(t: T, u: T, n: nat)
    decreases n
  {
    if n == 0 then t == u
    else Red(t).Yes? && Reds(Red(t).v, u, n - 1)
  }

  // ==== Part R ===============================================================================

  // R1 · induction on a step count changes the CONTEXT: `if n > 0 { L(Red(r).v, …, n - 1); }`
  // is the induction hypothesis for the rest of the run, one step shorter. Two lines are needed.
  // The call, because {:induction false} switches off the hypothesis Dafny would add by itself.
  // And `decreases n`: by default a lemma's measure is its parameters in order, and Red(r).v is
  // not smaller than r, so only the count can go down. In the branch n > 0 the requires has
  // unfolded one level: r has a step. Sub(Lit(m), r) then steps inside r (a CONGRUENCE: steps of
  // a part are steps of the whole). With a Name on the left it does not: Red works left first.
  lemma {:induction false} R1_Right(m: int, r: T, r2: T, n: nat)
    requires Reds(r, r2, n)
    ensures Reds(Sub(Lit(m), r), Sub(Lit(m), r2), n)
    decreases n                                    // ◀ R1
  {
    if n > 0 {
      // ? assert Red(r).Yes?;
      // ? assert Red(Sub(Lit(m), r)) == Yes(Sub(Lit(m), Red(r).v));
      // ? assert Red(Sub(Name("x"), r)).Yes?;
      R1_Right(m, Red(r).v, r2, n - 1);            // ◀ R1
    }
  }

  // R2 · the same induction on the FIRST of two runs changes the CONTEXT: n steps from t to u,
  // then j steps from u to w, are n + j steps from t to w. Peel one step off the first run and
  // call the lemma on the rest; the second run stays as it is.
  lemma {:induction false} R2_Trans(t: T, u: T, w: T, n: nat, j: nat)
    requires Reds(t, u, n) && Reds(u, w, j)
    ensures Reds(t, w, n + j)
    decreases n
  {
    if n > 0 {
      // ? assert Reds(Red(t).v, u, n - 1);
      R2_Trans(Red(t).v, u, w, n - 1, j);          // ◀ R2
    }
  }

  // R3 · `assert P(c);` before an `exists n :: P(n)` goal changes the CONTEXT: the verifier never
  // invents a witness, it tries only terms already in the proof. The assert puts the term in
  // (and proves it: Reds with a literal count unfolds by itself), and the exists follows.
  lemma R3_Witness()
    ensures exists n: nat :: Reds(Sub(Lit(5), Lit(3)), Lit(2), n)
  {
    // ? assert Red(Sub(Lit(5), Lit(3))) == Yes(Lit(2));
    assert Reds(Sub(Lit(5), Lit(3)), Lit(2), 1);   // ◀ R3
  }

  // R4 · `var n: nat :| P(n);` changes the CONTEXT: from a known `exists n :: P(n)` it makes a
  // name n with P(n), and nothing else about n. A lemma that needs the count as an argument can
  // only get it this way. The run below is given by a `requires`; in the exercise it comes from
  // a recursive call.
  lemma R4_Name(t: T, u: T, w: T)
    requires exists n: nat :: Reds(t, u, n)
    requires Reds(u, w, 2)
    ensures exists n: nat :: Reds(t, w, n)
  {
    var n: nat :| Reds(t, u, n);
    // ? assert Reds(t, w, n + 2);
    // ? R2_Trans(t, u, w, 0, 2);
    R2_Trans(t, u, w, n, 2);                       // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: a Sub whose RIGHT operand reaches Lit(k), behind a Lit(m), reaches Lit(m - k).
  // Two stretches: n steps inside r (R1), then one step for the node; R2 glues them. The one
  // step needs no lemma: Reds with the count 1 unfolds by itself (the probe).
  lemma W1_RightDone(m: int, r: T, k: int, n: nat)
    requires Reds(r, Lit(k), n)
    ensures Reds(Sub(Lit(m), r), Lit(m - k), n + 1)
  {
    // ? assert Reds(Sub(Lit(m), Lit(k)), Lit(m - k), 1);
    R1_Right(m, r, Lit(k), n);                                          // ◀ W1
    R2_Trans(Sub(Lit(m), r), Sub(Lit(m), Lit(k)), Lit(m - k), n, 1);    // ◀ W1
  }

  // W2 · R4 + W1: the same with only "some number of steps" known, and claimed. Name the count
  // (R4), call W1 with it. W1's ensures mentions the term Reds(…, n + 1), so the exists goal has
  // its witness and needs no R3 assert. (The value is a parameter d: Lit(m - k) inside the exists
  // would put arithmetic where Dafny looks for a trigger, and it finds none.)
  lemma W2_RightSome(m: int, r: T, k: int, d: int)
    requires exists n: nat :: Reds(r, Lit(k), n)
    requires d == m - k
    ensures exists n: nat :: Reds(Sub(Lit(m), r), Lit(d), n)
  {
    var n: nat :| Reds(r, Lit(k), n);
    W1_RightDone(m, r, k, n);                      // ◀ W2
    // ? assert Reds(Sub(Lit(m), r), Lit(d), n + 1);
  }
}
