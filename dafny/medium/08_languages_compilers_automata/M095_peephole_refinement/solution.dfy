// M095 | Peephole optimization is a refinement, not an equivalence | 15-20 min | Option semantics, refinement, smart constructors, decreases, sequence extensionality, existential witness
// GOAL
//   A stack machine: a program is a seq<Instr>, the stack a seq<int> with its top at the end.
//   Push(n) pushes n, IAdd (IMul) replaces the top two values by their sum (product), Pop drops
//   the top. Step(i, st) runs one instruction and Exec(code, st) a whole program; both return
//   None on stack underflow (too few values: the machine's run-time error), else Some(stack).
//   Option is declared below (no standard library); values are unbounded ints. Peep(code) is a
//   frozen peephole optimizer built from the smart constructor Cons(i, p), which puts i in front
//   of the optimized p and rewrites Push a; Push b; IAdd to Push(a + b) (then tries again), and
//   drops Push a; Pop and Push 0; IAdd. Prove that Peep refines code: a run that reaches Some(r)
//   still does (ConsRefines, then PeepRefines); and that it is not an equivalence
//   (PeepNotEquivalent). The first two carry {:induction false}, so your proofs make the
//   recursive calls. Write no lemma of your own (a review rule ./check cannot see): a helper
//   lemma gets automatic induction back.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The three lemmas below have a SKELETON each: the order in which those entries are used.

// BEGIN SPEC
datatype Option<T> = None | Some(value: T)

datatype Instr = Push(n: int) | IAdd | IMul | Pop

function Step(i: Instr, st: seq<int>): Option<seq<int>>
{
  match i
  case Push(n) => Some(st + [n])
  case IAdd => if |st| < 2 then None else Some(st[..|st| - 2] + [st[|st| - 2] + st[|st| - 1]])
  case IMul => if |st| < 2 then None else Some(st[..|st| - 2] + [st[|st| - 2] * st[|st| - 1]])
  case Pop => if |st| < 1 then None else Some(st[..|st| - 1])
}

function Exec(code: seq<Instr>, st: seq<int>): Option<seq<int>>
  decreases |code|
{
  if code == [] then Some(st)
  else
    match Step(code[0], st)
    case None => None
    case Some(st1) => Exec(code[1..], st1)
}

function Cons(i: Instr, p: seq<Instr>): seq<Instr>
  decreases |p|
{
  match i
  case Push(a) =>
    if |p| >= 2 && p[0].Push? && p[1] == IAdd then Cons(Push(a + p[0].n), p[2..])
    else if |p| >= 1 && p[0] == Pop then p[1..]
    else if a == 0 && |p| >= 1 && p[0] == IAdd then p[1..]
    else [i] + p
  case _ => [i] + p
}

function Peep(code: seq<Instr>): seq<Instr>
  decreases |code|
{
  if code == [] then [] else Cons(code[0], Peep(code[1..]))
}
// END SPEC

/* SKELETON · ConsRefines
  1. Read the frozen `decreases |p|`. The recursive call in step 3 passes Push(a + b), which is
     not smaller than i, so the default measure (the parameters in order) would fail; with
     |p| as the measure, a call on a shorter p is allowed; a call on p itself is not.          R2
  2. Follow Cons: match i, and in case Push(a) the same if / else if chain as Cons. In each
     branch Cons(i, p) unfolds by itself; Exec([i] + p, st) == Some(r) is the hypothesis.
  3. Push a; Push b; IAdd (bind b := p[0].n). Three instructions run before p[2..], and Exec
     unfolds only about two levels by itself:
       a. the stack after the IAdd, as a sequence equation on .value (not inside Some(..)):
          Step(IAdd, st + [a] + [b]) leaves st + [a + b];                                       R4
       b. the middle state: after Push a; Push b, the rest p[1..] (IAdd first) reaches Some(r) R3
       c. call ConsRefines on Push(a + b) and p[2..], from st to r.                              W1
  4. Push a; Pop: nothing to do. The final `else` of the chain ([i] + p, nothing rewritten):
     nothing to do, so you may leave it out. Every other instruction (case _): nothing to do.
  5. Push 0; IAdd. This is the rewrite that refines: the hypothesis says the original run did
     not fail, so st had at least one value, and Push 0; IAdd then leaves st unchanged. Say that
     as a sequence equation on .value about Step(IAdd, st + [0]).                               R4
  Checkpoints (one error each). An empty body: "a postcondition could not be proved on this
  return path" at the line `{`, related location the ensures. The recursive call on p instead of
  p[2..]: "decreases clause might not decrease" at that call. Without 3a, or without 3b: "a
  precondition for this call could not be proved" at the recursive call, related location the
  requires Exec([i] + p, st) == Some(r). Without 3c: the postcondition message at the first
  `if`. Without step 5: the same at the `else if a == 0 …` line. Writing 3a or 5 as
  `… == Some(…)`: "assertion might not hold" at that assert.
*/

// BEGIN SPEC
lemma {:induction false} ConsRefines(i: Instr, p: seq<Instr>, st: seq<int>, r: seq<int>)
  requires Exec([i] + p, st) == Some(r)
  ensures Exec(Cons(i, p), st) == Some(r)
  decreases |p|
{
// END SPEC
  // WHY: decreases |p| (frozen): the call below passes Push(a + b), not smaller than i; p shrinks
  match i
  case Push(a) =>
    if |p| >= 2 && p[0].Push? && p[1] == IAdd {
      var b := p[0].n;
      assert Step(IAdd, st + [a] + [b]).value == st + [a + b];
      assert Exec(p[1..], st + [a] + [b]) == Some(r);
      ConsRefines(Push(a + b), p[2..], st, r);
    } else if |p| >= 1 && p[0] == Pop {
    } else if a == 0 && |p| >= 1 && p[0] == IAdd {
      // WHY: Some(r) rules out underflow here, so st is non-empty; on [] only the rewrite succeeds.
      assert Step(IAdd, st + [0]).value == st;
    }
  case _ =>
}

/* SKELETON · PeepRefines
  1. Induction on code: if code != [], the first instruction ran without failing (the hypothesis
     is Some(r)), so name the stack after it with .value: st1 := Step(code[0], st).value.       R1
  2. Call PeepRefines on code[1..] from st1: the optimized rest also reaches r.                  R1
  3. Peep(code) unfolds to Cons(code[0], Peep(code[1..])) by itself. Call ConsRefines on
     code[0] and Peep(code[1..]); its requires is exactly what step 2 gave, one level up.        W1
  Checkpoints. An empty body: one error, "a postcondition could not be proved on this return
  path", at the line `{`. Without step 2: "a precondition for this call could not be proved" at
  the ConsRefines call, related location ConsRefines's requires. Without step 3: "a
  postcondition could not be proved on this return path" at `if code != [] {`.
*/

// BEGIN SPEC
lemma {:induction false} PeepRefines(code: seq<Instr>, st: seq<int>, r: seq<int>)
  requires Exec(code, st) == Some(r)
  ensures Exec(Peep(code), st) == Some(r)
{
// END SPEC
  if code != [] {
    var st1 := Step(code[0], st).value;
    PeepRefines(code[1..], st1, r);
    ConsRefines(code[0], Peep(code[1..]), st, r);
  }
}

/* SKELETON · PeepNotEquivalent
  1. Find a program and a start stack on which Peep changes the result. Only one of the three
     rewrites can do that: the one whose original may fail where the optimized code cannot.
     Keep both as small as possible.
  2. Supply the witness: one assert of the lemma's body, Exec(Peep(code), st) != Exec(code, st),
     with your concrete program and stack written in.                                           R5
  Checkpoints. An empty body: "a postcondition could not be proved on this return path" at the
  line `{`, related location the exists. A program and stack on which both runs agree (nothing
  underflows): "assertion might not hold" at your assert. Asserting only that the original
  fails (Exec(code, st) == None) is not a witness: the same postcondition error as an empty body.
*/

// BEGIN SPEC
lemma PeepNotEquivalent()
  ensures exists code, st :: Exec(Peep(code), st) != Exec(code, st)
{
// END SPEC
  assert Exec(Peep([Push(0), IAdd]), []) != Exec([Push(0), IAdd], []);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. ConsRefines is an induction on |p| that follows Cons case by case (R2, W1); the stack
    equations are sequence equations (R4), and the three-instruction case needs a middle state
    (R3). PeepRefines is an induction on code (R1). PeepNotEquivalent needs a witness (R5).
H2. ConsRefines: match i; in case Push(a), the if chain of Cons. Two asserts and the recursive
    call in the Push; Push; IAdd branch, one assert in the Push 0; IAdd branch. PeepRefines:
    name st1 with .value, call PeepRefines on code[1..], then ConsRefines. PeepNotEquivalent:
    only Push 0; IAdd can fail where its replacement (nothing) cannot.
H3. The key facts. Push; Push; IAdd, with b := p[0].n: the stack equation is
    Step(IAdd, st + [a] + [b]).value == st + [a + b], and the middle state is
    Exec(p[1..], st + [a] + [b]) == Some(r). Push 0; IAdd: Step(IAdd, st + [0]).value == st.
    PeepRefines starts with var st1 := Step(code[0], st).value; then the two calls.
    PeepNotEquivalent: code = [Push(0), IAdd] on the empty stack st = [].
*/
