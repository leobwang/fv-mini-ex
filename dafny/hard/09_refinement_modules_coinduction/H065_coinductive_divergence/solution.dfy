// H065 | Diverging loops by coinduction | 90-120 min | greatest predicate, divergence as a greatest fixpoint, greatest lemma with an existential witness, fuel evaluator, lexicographic induction, forall statement, existential case split, milestones
// GOAL
//   A tiny language with one integer register x. A command c is Inc (x := x + 1), Dec
//   (x := x - 1), Seq(c1, c2) (run c1, then c2) or While(nonneg, body) (run body while the guard
//   holds). The guard Guard(nonneg, x) is x >= 0 when nonneg is true and x < 0 when it is false.
//   Eval(c, x, f) runs c from x with fuel f (a nat): Some(y) when c stops with the register at
//   y, None when the fuel runs out first. The fuel is not a total budget: it bounds how many
//   iterations any single loop may run, and a Seq gives both of its parts the same fuel (with
//   L = While(false, Inc), Seq(L, Seq(Dec, Seq(Dec, L))) from -2 runs four iterations and
//   stops at 0 with fuel 2, not 4). Halts(c, x, y): with some fuel, c stops at y.
//   Diverges(c, x) is a greatest predicate: c started at x never stops. Inc and Dec never
//   diverge; Seq(c1, c2) diverges if c1 does, or if c1 halts at some z and c2 diverges from z;
//   a loop diverges if its guard holds and either its body diverges or its body halts at some
//   z and the loop diverges from z. Halting is defined through fuel so that Eval is
//   an ordinary function, which a lemma can follow by induction on (f, c).
//   Prove CountUp (While(true, Inc) diverges from every x >= 0), Nested (While(true, Seq(Dec,
//   While(false, Inc))) diverges from every x >= 0: it counts down to 0, where the inner loop
//   puts it back), Exclusive (a command that stops with some fuel does not diverge) and Adequate
//   (a command that runs out of every fuel diverges). Exclusive and Adequate together say that
//   Diverges(c, x) holds exactly when no fuel is enough. Every lemma carries {:induction false},
//   which stops Dafny from trying the induction or coinduction by itself, so the recursive calls
//   are yours; keep it on the milestones too.
//
// GUIDE
//   Entries R1–R8, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below with a hole has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
datatype Option<T> = None | Some(val: T)

datatype Cmd = Inc | Dec | Seq(c1: Cmd, c2: Cmd) | While(nonneg: bool, body: Cmd)

predicate Guard(nonneg: bool, x: int)
{
  if nonneg then x >= 0 else x < 0
}

function Eval(c: Cmd, x: int, f: nat): Option<int>
  decreases f, c
{
  match c
  case Inc => Some(x + 1)
  case Dec => Some(x - 1)
  case Seq(c1, c2) =>
    (match Eval(c1, x, f)
     case None => None
     case Some(z) => Eval(c2, z, f))
  case While(b, body) =>
    if !Guard(b, x) then Some(x)
    else if f == 0 then None
    else
      (match Eval(body, x, f - 1)
       case None => None
       case Some(z) => Eval(c, z, f - 1))
}

ghost predicate Halts(c: Cmd, x: int, y: int)
{
  exists f: nat :: Eval(c, x, f) == Some(y)
}

greatest predicate Diverges(c: Cmd, x: int)
{
  match c
  case Inc => false
  case Dec => false
  case Seq(c1, c2) =>
    Diverges(c1, x) || exists z :: Halts(c1, x, z) && Diverges(c2, z)
  case While(b, body) =>
    Guard(b, x) && (Diverges(body, x) || exists z :: Halts(body, x, z) && Diverges(c, z))
}
// END SPEC

/* SKELETON · CountUp
  1. Diverges(While(true, Inc), x) unfolds once: the guard x >= 0 (the requires gives it) and a
     disjunction. The body Inc never diverges, so the claim is the second side: a value z where
     the body halts and from which the loop diverges. The body takes x to x + 1.               R2
  2. The halting half, Halts(Inc, x, x + 1), is an exists over the fuel, and the verifier never
     invents a fuel. Assert Eval at one concrete fuel.                                          R1
  3. The diverging half: one recursive call at the register value the body halts at. Its term
     is also the z the verifier needs for the exists. No decreases clause.                     R3
  Checkpoints. Empty body (the stub), or either step alone: one error, "a postcondition could
  not be proved on this return path", related locations the ensures and "this proposition could
  not be proved" at the || of the While case in Diverges's body. A call at the same x: the same
  error.
*/

// BEGIN SPEC
greatest lemma {:induction false} CountUp(x: int)
  requires x >= 0
  ensures Diverges(While(true, Inc), x)
// END SPEC
{
  assert Eval(Inc, x, 0) == Some(x + 1);
  CountUp(x + 1);
}

/* SKELETON · Nested
  1. BodyHalts (milestone below): the body Seq(Dec, While(false, Inc)) halts from x >= 0 at
     x - 1, or at 0 when x = 0 (Dec gives -1, and the inner loop runs Inc once). More fuel
     than enough gives the same result: find ONE fuel that is enough in both cases, and
     assert Eval at it.                                                                     R1, W1
  2. Nested: the same shape as CountUp, with the halting half from a call of BodyHalts and the
     recursive call at the value BodyHalts names (if x == 0 then 0 else x - 1).            R3, W1
  Checkpoints. BodyHalts with fuel 0: one error, "assertion might not hold", at the assert (the
  case x = 0 needs one loop iteration). Nested without the BodyHalts call, or without the
  recursive call: one error, "a postcondition could not be proved on this return path",
  related location "this proposition could not be proved" at the || of the While case in
  Diverges's body. The recursive call at x - 1: one error, "a precondition for this call could
  not be proved", related location requires x >= 0 (x - 1 is -1 when x = 0).
*/

// BEGIN SPEC
greatest lemma {:induction false} Nested(x: int)
  requires x >= 0
  ensures Diverges(While(true, Seq(Dec, While(false, Inc))), x)
// END SPEC
{
  BodyHalts(x);
  Nested(if x == 0 then 0 else x - 1);
}

// MILESTONE (optional: change or delete)
// The loop body of Nested halts, at x - 1, or at 0 when x = 0.
lemma {:induction false} BodyHalts(x: int)
  requires x >= 0
  ensures Halts(Seq(Dec, While(false, Inc)), x, if x == 0 then 0 else x - 1)
{
  // WHY: fuel 0 is not enough at x = 0, where the inner loop runs once; fuel 1 covers both cases.
  assert Eval(Seq(Dec, While(false, Inc)), x, 1) == Some(if x == 0 then 0 else x - 1);
}

/* SKELETON · Exclusive
  1. Mono (milestone below): more fuel does not change a result. An induction that follows
     Eval's recursion: the same decreases f, c, the same case split (match c, and in the While
     case the guard), and one call of Mono at each recursive Eval call, at the arguments Eval
     uses there (in the While case at f - 1 and f' - 1).                                       R4
  2. Agree (milestone below): two fuels at which c stops give the same result. Mono from the
     smaller fuel to the larger.
  3. Exclusive: write decreases f, c between the signature and the {: the call for the loop
     keeps c and changes x, so the default measure (c, x, f) does not go down.                  R4
  4. Match on c. Inc and Dec: nothing to write (Diverges is false there). !Diverges(Seq(c1,
     c2), x) is two goals: !Diverges(c1, x), the induction hypothesis at (c1, x, f); and, for
     EVERY z with Halts(c1, x, z), !Diverges(c2, z). Not only the z that Eval(c1, x, f) gives:
     a forall statement over z, with the fuel of Halts named by :| and Agree to show z is that
     value, then the induction hypothesis at (c2, z, f).                                 R5, R6, W2
  5. While: if the guard fails there is nothing to write. Otherwise the same two goals for the
     body at fuel f - 1 and for the loop itself from z, also at f - 1.                      R5, R6
  Checkpoints. Without the decreases clause: two errors at the call for the loop from z,
  "cannot prove termination; try supplying a decreases clause" and "decreases expression at
  index 1 must be bounded below by 0". In the Seq case without the forall statement (only the
  call at Eval's own value, Exclusive(c2, Eval(c1, x, f).val, f)), or without the call at
  (c1, x, f): one error, "a postcondition could not be proved on this return path", at the
  case Seq line, related location the ensures !Diverges(c, x). Without the Agree call inside
  the forall: one error, "a precondition for this call could not be proved", at the inner call
  Exclusive(c2, z, f), related location its requires (Eval(c2, z, f).Some? is not known for an
  arbitrary z).
*/

// BEGIN SPEC
lemma {:induction false} Exclusive(c: Cmd, x: int, f: nat)
  requires Eval(c, x, f).Some?
  ensures !Diverges(c, x)
// END SPEC
  decreases f, c
{
  match c
  case Inc =>
  case Dec =>
  case Seq(c1, c2) =>
    Exclusive(c1, x, f);
    // WHY: Diverges asks about EVERY halting value of c1, not only the one Eval(c1, x, f) gives.
    forall z | Halts(c1, x, z) ensures !Diverges(c2, z) {
      var g: nat :| Eval(c1, x, g) == Some(z);
      Agree(c1, x, f, g);
      Exclusive(c2, z, f);
    }
  case While(b, body) =>
    if Guard(b, x) {
      Exclusive(body, x, f - 1);
      forall z | Halts(body, x, z) ensures !Diverges(c, z) {
        var g: nat :| Eval(body, x, g) == Some(z);
        Agree(body, x, f - 1, g);
        Exclusive(c, z, f - 1);
      }
    }
}

// MILESTONE (optional: change or delete)
// More fuel never changes a result.
lemma {:induction false} Mono(c: Cmd, x: int, f: nat, f': nat)
  requires f <= f' && Eval(c, x, f).Some?
  ensures Eval(c, x, f') == Eval(c, x, f)
  decreases f, c
{
  match c
  case Inc =>
  case Dec =>
  case Seq(c1, c2) =>
    Mono(c1, x, f, f');
    Mono(c2, Eval(c1, x, f).val, f, f');
  case While(b, body) =>
    if Guard(b, x) {
      Mono(body, x, f - 1, f' - 1);
      Mono(c, Eval(body, x, f - 1).val, f - 1, f' - 1);
    }
}

// MILESTONE (optional: change or delete)
// A command stops at one value only, whatever the fuel.
lemma {:induction false} Agree(c: Cmd, x: int, f: nat, g: nat)
  requires Eval(c, x, f).Some? && Eval(c, x, g).Some?
  ensures Eval(c, x, f) == Eval(c, x, g)
{
  if f <= g { Mono(c, x, f, g); } else { Mono(c, x, g, f); }
}

/* SKELETON · Adequate
  1. SeqHalts (milestone below): name the two fuels with :|, lift both to the larger one with
     Mono, and assert Eval of the Seq at that fuel. The larger one is enough, since a Seq
     gives both parts the same fuel (the sum g + h works too; it is more than needed).          R7
  2. LoopHalts (milestone below): the same for a loop whose guard holds, at one more unit of
     fuel (the iteration itself).                                                               R7
  3. Adequate: match on c. Inc and Dec (and a While whose guard fails): Eval stops at fuel 0,
     which the requires rules out; assert Eval(c, x, 0).Some? to bring that term in.            R1
  4. Seq: split on whether c1 halts: if z :| Halts(c1, x, z) { … } else { … }. If it does,
     c2 runs out of every fuel from z (else SeqHalts makes the Seq halt), proved by a forall
     statement over f; then the recursive call at (c2, z). If it does not, c1 runs out of every
     fuel from x (a forall statement over f whose body names the halting value); then the
     recursive call at (c1, x).                                                       R3, R7, R8
  5. While: the same split on the body, with LoopHalts, the recursive call at (c, z) or at
     (body, x).                                                                     R3, R7, R8
  Checkpoints. Empty body: five errors, each "a postcondition could not be proved on this
  return path" on the ensures, with related locations inside Diverges's body (the Dec case's
  false, the || of the Seq case, each side of Guard's if, the || of the While case). Without
  the assert in the Inc case: one of those, at case Inc, related location Inc's false. In the
  Seq case without the forall statement before the call at (c2, z): one error, "a
  precondition for this call could not be proved", at that call, related location the
  requires. Without the SeqHalts call, or without the assert that names the halting value in
  the else branch: one error, "possible violation of postcondition of forall statement", at
  that forall's ensures.
*/

// BEGIN SPEC
greatest lemma {:induction false} Adequate(c: Cmd, x: int)
  requires forall f: nat :: Eval(c, x, f).None?
  ensures Diverges(c, x)
// END SPEC
{
  match c
  case Inc => assert Eval(c, x, 0).Some?;
  case Dec => assert Eval(c, x, 0).Some?;
  case Seq(c1, c2) =>
    if z :| Halts(c1, x, z) {
      forall f: nat ensures Eval(c2, z, f).None? {
        if Eval(c2, z, f).Some? { SeqHalts(c1, c2, x, z, Eval(c2, z, f).val); }
      }
      Adequate(c2, z);
    } else {
      forall f: nat ensures Eval(c1, x, f).None? {
        if Eval(c1, x, f).Some? { assert Halts(c1, x, Eval(c1, x, f).val); }
      }
      Adequate(c1, x);
    }
  case While(b, body) =>
    if !Guard(b, x) { assert Eval(c, x, 0).Some?; }
    if z :| Halts(body, x, z) {
      forall f: nat ensures Eval(c, z, f).None? {
        if Eval(c, z, f).Some? { LoopHalts(b, body, x, z, Eval(c, z, f).val); }
      }
      Adequate(c, z);
    } else {
      forall f: nat ensures Eval(body, x, f).None? {
        if Eval(body, x, f).Some? { assert Halts(body, x, Eval(body, x, f).val); }
      }
      Adequate(body, x);
    }
}

// MILESTONE (optional: change or delete)
// If c1 halts at z and c2 halts from z at y, the sequence halts at y.
lemma {:induction false} SeqHalts(c1: Cmd, c2: Cmd, x: int, z: int, y: int)
  requires Halts(c1, x, z) && Halts(c2, z, y)
  ensures Halts(Seq(c1, c2), x, y)
{
  var g: nat :| Eval(c1, x, g) == Some(z);
  var h: nat :| Eval(c2, z, h) == Some(y);
  var m := if g <= h then h else g;
  Mono(c1, x, g, m);
  Mono(c2, z, h, m);
  assert Eval(Seq(c1, c2), x, m) == Some(y);
}

// MILESTONE (optional: change or delete)
// If the guard holds, the body halts at z, and the loop halts from z at y, the loop halts at y.
lemma {:induction false} LoopHalts(b: bool, body: Cmd, x: int, z: int, y: int)
  requires Guard(b, x) && Halts(body, x, z) && Halts(While(b, body), z, y)
  ensures Halts(While(b, body), x, y)
{
  var g: nat :| Eval(body, x, g) == Some(z);
  var h: nat :| Eval(While(b, body), z, h) == Some(y);
  var m := if g <= h then h else g;
  Mono(body, x, g, m);
  Mono(While(b, body), z, h, m);
  assert Eval(While(b, body), x, m + 1) == Some(y);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. CountUp and Nested: the halting half needs a fuel witness (R1), the diverging half a call at
    the next register value (R3), as in R3_up and W1. Exclusive is an induction on (f, c) that
    refutes both sides of Diverges's body for every witness z (R4, R5, R6, W2). Adequate is a
    coinduction with a case split on whether the first part halts (R8), using SeqHalts and
    LoopHalts to stay inside "runs out of every fuel" (R7).
H2. BodyHalts: fuel 1 works for both cases. Mono: in Seq, one call at (c1, x, f, f') and one
    at the value c1 stops at, Eval(c1, x, f).val; in a While whose guard holds, the same two at
    f - 1, f' - 1. Agree: Mono from the smaller of f, g to the larger. Exclusive, Seq: the call
    at (c1, x, f), then forall z | Halts(c1, x, z) ensures !Diverges(c2, z) { … }. Adequate,
    Seq: if z :| Halts(c1, x, z) { forall f: nat ensures Eval(c2, z, f).None? { … }
    Adequate(c2, z); } else { forall f: nat ensures Eval(c1, x, f).None? { … } Adequate(c1, x); }.
H3. CountUp: assert Eval(Inc, x, 0) == Some(x + 1); then the call at x + 1.
    Exclusive, inside the forall over z: var g: nat :| Eval(c1, x, g) == Some(z);
      Agree(c1, x, f, g); Exclusive(c2, z, f);   (the While case: the same with body, f - 1, c)
    SeqHalts: after the two :| fuels g and h, var m := if g <= h then h else g; Mono at both,
      then assert Eval(Seq(c1, c2), x, m) == Some(y);   (LoopHalts asserts at m + 1)
    Adequate, the bodies of the two forall statements in Seq:
      then branch: if Eval(c2, z, f).Some? { SeqHalts(c1, c2, x, z, Eval(c2, z, f).val); }
      else branch: if Eval(c1, x, f).Some? { assert Halts(c1, x, Eval(c1, x, f).val); }
*/
