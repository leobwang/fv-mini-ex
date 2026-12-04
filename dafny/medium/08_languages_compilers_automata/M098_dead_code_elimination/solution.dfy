// M098 | Dead-code elimination | 15-20 min | program transformation, simulation between two programs, generalizing a lemma, sequence extensionality
// GOAL
//   Builds on M097 (same language, Live and Agree; its forall statement comes back here).
//   A straight-line language: four variables Var = X | Y | Z | W, expressions AExp (constants
//   N(n), variables V(v), Plus, Times), and a State giving each variable an unbounded int (Get
//   reads it, Upd(s, v, n) is s with v set to n; no overflow, nothing fails). Eval(e, s) is the
//   value of e and FV(e) its set of variables. EvalAgree (E100) is given, proved. A program is a
//   seq<Instr>; Asgn(x, e) sets x to the value of e, and Run(code, s) runs code front first.
//   out is the set of variables read after the program. Live(code, out) is the backward liveness
//   analysis: a superset of the variables whose values before code can still matter for out
//   after it (x is live before x := x * 0 although its value cannot matter there).
//   Agree(s1, s2, L) says s1 and s2 give every variable in L the same value. An assignment is
//   dead when its target is not live just after it. Write DCE(code, out), which deletes dead
//   assignments, and prove DCEShape: the result has no dead assignment, judged on the result
//   itself (NoDead), and is a subsequence of code (IsSubseq: code with some instructions
//   deleted); and DCECorrect: from every s, the result and code end agreeing on out. Together
//   they accept any subsequence of code with no dead assignment that computes the same out (a
//   DCE that also drops a live X := X passes); deleting the dead assignments is the intended
//   one. DCEShape carries {:induction false}: Dafny would otherwise prove it with an empty body
//   by automatic induction, so you make the recursive call yourself. DCECorrect needs one helper
//   lemma of your own (its SKELETON says which). It needs {:induction false} as well: without it
//   Dafny's own induction attempt runs out of resource or time, even on a correct proof.
//
// GUIDE
//   Entries R1–R3 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function and the two lemmas below have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
datatype Var = X | Y | Z | W

datatype AExp = N(n: int) | V(v: Var) | Plus(a: AExp, b: AExp) | Times(a: AExp, b: AExp)

datatype State = State(x: int, y: int, z: int, w: int)

function Get(s: State, v: Var): int
{
  match v
  case X => s.x
  case Y => s.y
  case Z => s.z
  case W => s.w
}

function Eval(e: AExp, s: State): int
{
  match e
  case N(n) => n
  case V(v) => Get(s, v)
  case Plus(a, b) => Eval(a, s) + Eval(b, s)
  case Times(a, b) => Eval(a, s) * Eval(b, s)
}

function FV(e: AExp): set<Var>
{
  match e
  case N(_) => {}
  case V(v) => {v}
  case Plus(a, b) => FV(a) + FV(b)
  case Times(a, b) => FV(a) + FV(b)
}

lemma {:induction false} EvalAgree(e: AExp, s1: State, s2: State)
  requires forall v :: v in FV(e) ==> Get(s1, v) == Get(s2, v)
  ensures Eval(e, s1) == Eval(e, s2)
// END SPEC
// Given (E100's proof), not a hole.
{
  match e
  case N(_) =>
  case V(_) =>
  case Plus(a, b) =>
    EvalAgree(a, s1, s2);
    EvalAgree(b, s1, s2);
  case Times(a, b) =>
    EvalAgree(a, s1, s2);
    EvalAgree(b, s1, s2);
}

/* SKELETON · DCE
  1. Recurse on code[1..], as Strip does in W1. The empty program stays empty.               W1
  2. Optimize the rest FIRST: rest := DCE(code[1..], out). Then keep code[0] exactly when its
     target code[0].x is in Live(rest, out), the liveness of the code that will really run
     after it; otherwise drop it. Kept, the result is [code[0]] + rest.
  Checkpoints. Judging code[0] on the unoptimized rest, Live(code[1..], out), still
  type-checks, but the result can keep a dead assignment: one that only fed a deleted one
  (X := 1; Y := X; with out = {} deletes Y := X, which leaves X := 1 dead). With the solution's
  proofs this gives three errors: in DCEShape, "a postcondition could not be proved on this
  return path" at the `if |code| > 0 {` line, related location NoDead's forall; in DCESim
  (below), the same message at `if c.x in Live(rest, out) {`, related location Agree's
  forall, and "a precondition for this call could not be proved" at the EvalAgree call.
*/

// BEGIN SPEC
function Upd(s: State, v: Var, n: int): State
{
  match v
  case X => s.(x := n)
  case Y => s.(y := n)
  case Z => s.(z := n)
  case W => s.(w := n)
}

datatype Instr = Asgn(x: Var, e: AExp)

function Run(code: seq<Instr>, s: State): State
{
  if |code| == 0 then s else Run(code[1..], Upd(s, code[0].x, Eval(code[0].e, s)))
}

function Live(code: seq<Instr>, out: set<Var>): set<Var>
{
  if |code| == 0 then out else (Live(code[1..], out) - {code[0].x}) + FV(code[0].e)
}

predicate Agree(s1: State, s2: State, L: set<Var>)
{
  forall v :: v in L ==> Get(s1, v) == Get(s2, v)
}

predicate NoDead(code: seq<Instr>, out: set<Var>)
{
  forall i :: 0 <= i < |code| ==> code[i].x in Live(code[i + 1..], out)
}

predicate IsSubseq(a: seq<Instr>, b: seq<Instr>)
{
  |a| == 0 || (|b| > 0 && ((a[0] == b[0] && IsSubseq(a[1..], b[1..])) || IsSubseq(a, b[1..])))
}

function DCE(code: seq<Instr>, out: set<Var>): seq<Instr>
// END SPEC
{
  if |code| == 0 then []
  else
    // WHY: judge code[0] on the code that will really run after it, the optimized rest.
    var rest := DCE(code[1..], out);
    if code[0].x in Live(rest, out) then [code[0]] + rest else rest
}

/* SKELETON · DCEShape
  1. Induction on code: under `if |code| > 0`, call DCEShape on code[1..]. It gives both
     facts for rest := DCE(code[1..], out).
  2. If code[0] was kept, DCE(code, out) is [code[0]] + rest. IsSubseq recurses on the tail,
     and Dafny unfolds it on [code[0]] + rest by itself. NoDead quantifies over the suffixes
     ([code[0]] + rest)[i + 1..], and Dafny does not match them with the suffixes of rest
     that the call's NoDead is about. One extensionality assert, that the tail of
     [code[0]] + rest is rest, fixes that. Dropped, DCE(code, out) is rest; the assert does
     no harm there, so it can sit after the call, outside any case split.                   R1
  Checkpoints. An empty body: two errors, "a postcondition could not be proved on this return
  path", at the body's opening brace, related locations NoDead's forall and IsSubseq's body.
  Without the extensionality assert: one error of that kind at the `if |code| > 0 {` line,
  related location NoDead's forall. Without the call: the two errors again, at that line.
*/

// BEGIN SPEC
lemma {:induction false} DCEShape(code: seq<Instr>, out: set<Var>)
  ensures NoDead(DCE(code, out), out) && IsSubseq(DCE(code, out), code)
// END SPEC
{
  if |code| > 0 {
    DCEShape(code[1..], out);
    var rest := DCE(code[1..], out);
    assert ([code[0]] + rest)[1..] == rest;
  }
}

/* SKELETON · DCECorrect
  1. Induction on code with the same s on both sides fails: once one run executes an
     assignment the other one deleted, the two states differ. Generalize: a helper lemma
     DCESim(code, out, s1, s2), marked {:induction false}, for two states that agree on
     what the optimized program reads, Live(DCE(code, out), out); it concludes that
     Run(DCE(code, out), s1) and Run(code, s2) agree on out. DCECorrect is the instance
     s1 = s2 = s: one call (any state agrees with itself). The attribute is required:
     without it even the finished DCESim is rejected (Checkpoints).                        R2, W1
     Put DCESim after DCECorrect's body, before the HINTS; Dafny ignores declaration order.
  2. DCESim: under `if |code| > 0`, name c := code[0] and rest := DCE(code[1..], out). code
     always runs c, so s2 becomes t2 := Upd(s2, c.x, Eval(c.e, s2)). Split on whether c was
     kept: c.x in Live(rest, out).                                                          W1
  3. Dropped: call DCESim on code[1..] with s1 unchanged and t2. Nothing else: here
     Live(DCE(code, out), out) is Live(rest, out), which does not contain c.x.             W1
  4. Kept: s1 becomes t1 := Upd(s1, c.x, Eval(c.e, s1)). Show that t1 and t2 agree on
     Live(rest, out), then call DCESim on code[1..] with t1 and t2.                        W1
       on c.x: both hold the value of c.e. Call EvalAgree(c.e, s1, s2); its requires holds
         because FV(c.e) is part of Live(DCE(code, out), out).
       on every other v in Live(rest, out): Upd leaves v alone, and s1, s2 agree on v
         because v is in Live(DCE(code, out), out). Dafny does not see that membership by
         itself: write a forall statement over v in Live(rest, out) whose body, for
         v != c.x, asserts it.                                                             R3
  Checkpoints. An empty DCECorrect body: one error, "a postcondition could not be proved on
  this return path", at the body's opening brace, related location Agree's forall. A
  DCECorrect that calls itself on code[1..] with the same s: the same error at the
  `if |code| > 0 {` line. In DCESim's kept case without the forall statement: one error, "a
  precondition for this call could not be proved", at the recursive call, related locations
  DCESim's requires and Agree's forall. With the forall statement but without the assert in
  it, or without the EvalAgree call: one error, "possible violation of postcondition of
  forall statement", at the `==` of the forall's ensures. Dropped case with s2 in place of t2:
  "a postcondition could not be proved on this return path" at `} else {`. The finished DCESim
  without {:induction false}: "Verification out of resource (DCESim)" at the lemma's name, and
  the summary "10 verified, 0 errors, 1 out of resource", after about 27 s; on a busy machine
  "Verification of 'DCESim' timed out after 30 seconds" and "1 time out" instead.
*/

// BEGIN SPEC
lemma DCECorrect(code: seq<Instr>, out: set<Var>, s: State)
  ensures Agree(Run(DCE(code, out), s), Run(code, s), out)
// END SPEC
{
  DCESim(code, out, s, s);
}

// WHY: the two runs execute different code, so after a deleted assignment their states differ;
// the induction is over two states that agree on what the optimized program still reads.
lemma {:induction false} DCESim(code: seq<Instr>, out: set<Var>, s1: State, s2: State)
  requires Agree(s1, s2, Live(DCE(code, out), out))
  ensures Agree(Run(DCE(code, out), s1), Run(code, s2), out)
{
  if |code| > 0 {
    var c, rest := code[0], DCE(code[1..], out);
    var t2 := Upd(s2, c.x, Eval(c.e, s2));
    if c.x in Live(rest, out) {
      var t1 := Upd(s1, c.x, Eval(c.e, s1));
      EvalAgree(c.e, s1, s2);
      forall v | v in Live(rest, out) ensures Get(t1, v) == Get(t2, v) {
        if v != c.x { assert v in Live(DCE(code, out), out); }
      }
      DCESim(code[1..], out, t1, t2);
    } else {
      DCESim(code[1..], out, s1, t2);
    }
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. DCE optimizes the rest first and judges code[0] on the optimized rest. DCEShape is an
    induction plus one extensionality step (R1). DCECorrect cannot be proved by induction as
    stated: prove a more general lemma about two states and use it with s, s (R2, W1).
H2. DCESim(code, out, s1, s2): requires Agree(s1, s2, Live(DCE(code, out), out)), ensures
    Agree(Run(DCE(code, out), s1), Run(code, s2), out). Its recursive call takes the two new
    states: (s1, t2) if code[0] was dropped, (t1, t2) if kept (W1). In the kept case, EvalAgree
    on code[0].e and a forall statement (R3) give agreement on Live(rest, out).
H3. DCE:       var rest := DCE(code[1..], out);
               if code[0].x in Live(rest, out) then [code[0]] + rest else rest
    DCEShape:  DCEShape(code[1..], out); assert ([code[0]] + rest)[1..] == rest;
    DCECorrect: DCESim(code, out, s, s);
    DCESim, kept case:
      EvalAgree(c.e, s1, s2);
      forall v | v in Live(rest, out) ensures Get(t1, v) == Get(t2, v) {
        if v != c.x { assert v in Live(DCE(code, out), out); }
      }
      DCESim(code[1..], out, t1, t2);
*/
