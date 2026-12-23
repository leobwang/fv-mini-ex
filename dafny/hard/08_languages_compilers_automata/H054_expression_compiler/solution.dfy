// H054 | Expression compiler | 45-90 min | datatypes, compiler correctness, generalized lemma [R29]
// GOAL
//   Write Compile from arithmetic expressions to a stack machine and prove that running the
//   code on an empty stack leaves exactly the expression's value.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each spec region below with a hole has a SKELETON: the order in which those entries are used.

/* SKELETON · Compile
  1. One case per constructor of Expr: `match e`, as the guide's Flatten does for Tree.       R1
  2. Const and Var: one instruction each (Push, Load).
  3. Add and Mul, in postfix order: the code of the left operand, then the code of the right
     operand, then the operator's instruction, joined with `+`. Running it leaves a's value,
     then b's value on top of it; the operator then combines the top two.                     R1
  4. Test it on an example, as in R1_example: a lemma with
       assert Compile(Add(Const(1), Const(2))) == [Push(1), Push(2), IAdd];
     or the same with Exec(…, [], env) == [3]. Both verify for a correct Compile.            R1
  Checkpoints. The operands swapped in the Add case (Compile(b) + Compile(a) + [IAdd]), with the
  solution's proof: one error, "a postcondition could not be proved on this return path", on
  CompileGen's ensures, in the Add case.
*/

// BEGIN SPEC
datatype Expr = Const(n: int) | Var(name: string) | Add(a: Expr, b: Expr) | Mul(a: Expr, b: Expr)

function Eval(e: Expr, env: string -> int): int
{
  match e
  case Const(n) => n
  case Var(x) => env(x)
  case Add(a, b) => Eval(a, env) + Eval(b, env)
  case Mul(a, b) => Eval(a, env) * Eval(b, env)
}

datatype Instr = Push(n: int) | Load(name: string) | IAdd | IMul

function Step(i: Instr, st: seq<int>, env: string -> int): seq<int>
{
  match i
  case Push(n) => st + [n]
  case Load(x) => st + [env(x)]
  case IAdd => if |st| < 2 then st else st[..|st| - 2] + [st[|st| - 2] + st[|st| - 1]]
  case IMul => if |st| < 2 then st else st[..|st| - 2] + [st[|st| - 2] * st[|st| - 1]]
}

function Exec(code: seq<Instr>, st: seq<int>, env: string -> int): seq<int>
  decreases |code|
{
  if |code| == 0 then st else Exec(code[1..], Step(code[0], st, env), env)
}

function Compile(e: Expr): seq<Instr>
// END SPEC
{
  match e
  case Const(n) => [Push(n)]
  case Var(x) => [Load(x)]
  case Add(a, b) => Compile(a) + Compile(b) + [IAdd]
  case Mul(a, b) => Compile(a) + Compile(b) + [IMul]
}

/* SKELETON · CompileCorrect
  The empty-stack statement is too weak to prove by induction (R4). Prove the milestones first.
  1. ExecAppend: running c1 + c2 is running c1, then c2 on the stack c1 leaves. Induction on
     |c1| (R2), with the stack carried along:                                                  R2, R3
       c1 empty:     the R3 step for c1 + c2 == c2;
       c1 nonempty:  the R3 step for the tail (c1 + c2)[1..], then the lemma on c1[1..] at the
                     stack after one Step (W1's shape).
  2. CompileGen: what Compile(e) does to ANY stack st (R4), by structural induction on e (R1).
     Const and Var need nothing. Add and Mul: the code is Compile(a) + Compile(b) + [op].
       split it with ExecAppend twice: at the last piece, then inside the first part (W2);    W2
       the hypothesis for a at st, the one for b at the stack a leaves (W3);                   R1, W3
       the operator's Step then combines the two values on top; Dafny sees this by itself.
  3. CompileCorrect: one call of CompileGen at the empty stack.                                R4
  Checkpoints. Each of these alone gives one error, "a postcondition could not be proved on this
  return path", on the ensures of the lemma it sits in: either R3 step in ExecAppend; either
  ExecAppend call in the Add (or Mul) case; the call in CompileCorrect. The recursive calls
  (ExecAppend on c1[1..], CompileGen on a and b) can be left out: the milestones are not marked
  {:induction false}, and Dafny's automatic induction supplies them.
*/

// BEGIN SPEC
lemma CompileCorrect(e: Expr, env: string -> int)
  ensures Exec(Compile(e), [], env) == [Eval(e, env)]
// END SPEC
{
  CompileGen(e, [], env);
}

// MILESTONE (optional: change or delete)
lemma ExecAppend(c1: seq<Instr>, c2: seq<Instr>, st: seq<int>, env: string -> int)
  ensures Exec(c1 + c2, st, env) == Exec(c2, Exec(c1, st, env), env)
  decreases |c1|
{
  if |c1| == 0 {
    assert c1 + c2 == c2;
  } else {
    assert (c1 + c2)[1..] == c1[1..] + c2;
    ExecAppend(c1[1..], c2, Step(c1[0], st, env), env);
  }
}

// MILESTONE (optional: change or delete)
lemma CompileGen(e: Expr, st: seq<int>, env: string -> int)
  ensures Exec(Compile(e), st, env) == st + [Eval(e, env)]
{
  match e
  case Const(n) =>
  case Var(x) =>
  case Add(a, b) =>
    ExecAppend(Compile(a) + Compile(b), [IAdd], st, env);
    ExecAppend(Compile(a), Compile(b), st, env);
    CompileGen(a, st, env);
    CompileGen(b, st + [Eval(a, env)], env);
  case Mul(a, b) =>
    ExecAppend(Compile(a) + Compile(b), [IMul], st, env);
    ExecAppend(Compile(a), Compile(b), st, env);
    CompileGen(a, st, env);
    CompileGen(b, st + [Eval(a, env)], env);
}
/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Compile by match (R1), in postfix order: operands first, then the operator. The empty-stack
    lemma follows from a stronger one (R4): what Compile(e) does to any stack.
H2. Milestones: ExecAppend by induction on |c1| with the two R3 steps (W1's shape, carrying the
    stack); CompileGen for every stack st by structural induction on e (R1, W3). For Add/Mul,
    split the code with ExecAppend twice (W2) and use the two induction hypotheses; the
    operator's final Step needs nothing more.
H3. lemma CompileGen(e: Expr, st: seq<int>, env: string -> int)
      ensures Exec(Compile(e), st, env) == st + [Eval(e, env)]
    Add case: ExecAppend(Compile(a) + Compile(b), [IAdd], st, env);
              ExecAppend(Compile(a), Compile(b), st, env); CompileGen(a, st, env);
              CompileGen(b, st + [Eval(a, env)], env);
    ExecAppend, c1 nonempty: assert (c1 + c2)[1..] == c1[1..] + c2;
*/
