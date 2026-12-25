// H055 | Compiling conditionals with jumps | 45-90 min | datatypes, program counter, jumps, code in context, compiler correctness
// GOAL
//   Write Compile from expressions with a conditional (IfZero(c, t, f) is t when c evaluates to
//   0, else f) to code for a stack machine with forward jumps, and prove that running the code
//   from position 0 on an empty stack leaves exactly the expression's value. Exec(code, pc, st,
//   env) runs code from position pc (the program counter) with stack st (top = last element) and
//   stops once pc >= |code|. JmpIfNZ(off) pops the top and jumps when it is non-zero; Jmp(off)
//   always jumps; a jump at pc goes to pc + 1 + off. An instruction that finds too few values on
//   the stack halts Exec, which returns the stack as it is. env: string -> int gives each
//   variable its value; values are unbounded ints. No instruction picks between two values, so
//   IfZero needs jumps.
//   To split this into two sittings: first finish Compile and test it with step 3 of its SKELETON,
//   on conditionals of three constants. Then prove CompileCorrect, for every program.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each spec region below with a hole has a SKELETON: the order in which those entries are used.

/* SKELETON · Compile
  1. One case per constructor of Expr (`match e`). Const, Var, Add and Sub as in a plain stack
     compiler: postfix order, the code of a, then the code of b, then IAdd or ISub.
  2. IfZero(c, t, f). The code of c leaves c's value on top. JmpIfNZ pops it: on 0 the machine
     falls through into the code of t; on any other value it must jump over the code of t, to
     the code of f. After the code of t, a Jmp must skip the code of f, so both paths end at the
     end of the segment. Lay it out as
       code of c · JmpIfNZ(?) · code of t · Jmp(?) · code of f
     and count each offset from "a jump at q lands at q + 1 + off" (R3).                       R3
  3. Test it on examples, in a lemma of your own with a parameter env: string -> int:
       assert Compile(IfZero(Const(0), Const(5), Const(7))) == [Push(0), JmpIfNZ(2), Push(5), Jmp(1), Push(7)];
       assert Exec(Compile(IfZero(Const(1), Const(5), Const(7))), 0, [], env) == [7];
     Both verify for a correct Compile. The first checks the layout; the second runs it on a
     non-zero condition, so the JmpIfNZ really jumps. For all constants at once, a lemma with an
     empty body is enough ({:fuel F, n} lets the verifier unfold F up to n levels):
       lemma {:fuel Compile, 4} {:fuel Exec, 8} Three(c: int, l: int, r: int, env: string -> int)
         ensures Exec(Compile(IfZero(Const(c), Const(l), Const(r))), 0, [], env)
           == [if c == 0 then l else r]
       {}
  Checkpoints. JmpIfNZ one short (|Compile(t)| instead of the right offset), or t and f swapped:
  each assert of step 3 fails, "assertion might not hold" (two errors). With the solution's
  proof left as it is, the first AtSplit call of the IfZero case fails too, "a precondition for
  this call could not be proved".
*/

// BEGIN SPEC
datatype Expr = Const(n: int) | Var(name: string) | Add(a: Expr, b: Expr) | Sub(a: Expr, b: Expr)
              | IfZero(c: Expr, t: Expr, f: Expr)

function Eval(e: Expr, env: string -> int): int
{
  match e
  case Const(n) => n
  case Var(x) => env(x)
  case Add(a, b) => Eval(a, env) + Eval(b, env)
  case Sub(a, b) => Eval(a, env) - Eval(b, env)
  case IfZero(c, t, f) => if Eval(c, env) == 0 then Eval(t, env) else Eval(f, env)
}

datatype Instr = Push(n: int) | Load(name: string) | IAdd | ISub | JmpIfNZ(off: nat) | Jmp(off: nat)

function Exec(code: seq<Instr>, pc: nat, st: seq<int>, env: string -> int): seq<int>
  decreases |code| - pc
{
  if pc >= |code| then st
  else
    match code[pc]
    case Push(n) => Exec(code, pc + 1, st + [n], env)
    case Load(x) => Exec(code, pc + 1, st + [env(x)], env)
    case IAdd =>
      if |st| < 2 then st
      else Exec(code, pc + 1, st[..|st| - 2] + [st[|st| - 2] + st[|st| - 1]], env)
    case ISub =>
      if |st| < 2 then st
      else Exec(code, pc + 1, st[..|st| - 2] + [st[|st| - 2] - st[|st| - 1]], env)
    case JmpIfNZ(off) =>
      if |st| < 1 then st
      else Exec(code, if st[|st| - 1] != 0 then pc + 1 + off else pc + 1, st[..|st| - 1], env)
    case Jmp(off) => Exec(code, pc + 1 + off, st, env)
}

function Compile(e: Expr): seq<Instr>
// END SPEC
{
  match e
  case Const(n) => [Push(n)]
  case Var(x) => [Load(x)]
  case Add(a, b) => Compile(a) + Compile(b) + [IAdd]
  case Sub(a, b) => Compile(a) + Compile(b) + [ISub]
  case IfZero(c, t, f) =>
    // WHY: on a non-zero c, skip the code of t and the Jmp after it (|Compile(t)| + 1 instructions).
    Compile(c) + [JmpIfNZ(|Compile(t)| + 1)] + Compile(t) + [Jmp(|Compile(f)|)] + Compile(f)
}

/* SKELETON · CompileCorrect
  The statement is about the whole program from pc 0 on an empty stack: too weak for induction.
  The code of a subterm runs in the middle of a bigger program, at another pc, on a bigger stack.
  Prove the milestones below first (they sit after this lemma; Dafny ignores declaration order).
  At(code, pc, c) says the block c sits inside code, starting at position pc.
  1. AtOne: At(code, pc, [x]) gives code[pc] == x. The forall inside At fires only on its
     trigger, the block's element c[i] (never code[pc + i]): one assert that names [x][0].     R1
  2. AtSplit: At(code, pc, c1 + c2) gives At(code, pc, c1) and At(code, pc + |c1|, c2).
       front: one `assert forall …` that each index of c1 reads the same in c1 + c2;           R2
       back:  a forall statement over the indices of c2, with the index fact for |c1| + i,
              which names the element (c1 + c2)[|c1| + i].                                    R2
  3. CompileAt: Compile(e) sitting at pc in ANY code, run on ANY stack st, reaches
     pc + |Compile(e)| with Eval(e, env) pushed. `match e`, with a call per subterm (W1).        W1
       Const, Var: AtOne for the one instruction; Exec then unfolds one level by itself.        R1, R3
       Add, Sub: AtSplit twice, peeling from the right (the operator, then Compile(a) +
         Compile(b)); AtOne for the operator; the hypothesis for a at (pc, st), for b at the
         position after Compile(a) and the stack a leaves; then the stack fact for the
         operator's pop: the stack with a's and b's values on top, minus its top two, is st.   R2, W1, R4
       IfZero: AtSplit four times, peeling from the right (Compile(f), the Jmp, Compile(t), the
         JmpIfNZ); AtOne for each jump; the hypothesis for c; then split on Eval(c, env) == 0
         and use the hypothesis for t (just after the JmpIfNZ) or for f (just after the Jmp).
         JmpIfNZ's pop needs no stack fact.                                                    W2
  4. CompileCorrect: one call of CompileAt, with code Compile(e), pc 0 and the empty stack.
  Checkpoints, measured on the solution with one step deleted:
    AtOne's assert: one error, "a postcondition could not be proved on this return path", on
      AtOne's ensures.
    AtSplit's front assert: the same error on AtSplit's ensures, with a second related location,
      "this proposition could not be proved", at the `forall` in At's body.
    the assert inside AtSplit's forall statement: one error, "possible violation of
      postcondition of forall statement", on that statement's ensures line.
    one AtSplit call in CompileAt: two errors, "a precondition for this call could not be
      proved", at the next two calls that need a piece it gave.
    in Add or Sub, an AtOne call, a CompileAt call or the stack fact: one error, "a
      postcondition could not be proved on this return path", at that `case` line.
    in IfZero, an AtOne call or the CompileAt call on c or on t: the same error, at the `{` that
      opens the Eval(c, env) == 0 branch; the call on f: at the `else`.
    the call in CompileCorrect: the same error on CompileCorrect's ensures.
*/

// BEGIN SPEC
lemma CompileCorrect(e: Expr, env: string -> int)
  ensures Exec(Compile(e), 0, [], env) == [Eval(e, env)]
// END SPEC
{
  CompileAt(e, Compile(e), 0, [], env);
}

// At(code, pc, c): the block c sits inside code from position pc on (given; change it if you like).
ghost predicate At(code: seq<Instr>, pc: nat, c: seq<Instr>)
{
  pc + |c| <= |code| && forall i :: 0 <= i < |c| ==> code[pc + i] == c[i]
}

// MILESTONE (optional: change or delete)
lemma AtOne(code: seq<Instr>, pc: nat, x: Instr)
  requires At(code, pc, [x])
  ensures pc < |code| && code[pc] == x
{
  assert code[pc] == [x][0];
}

// MILESTONE (optional: change or delete)
lemma AtSplit(code: seq<Instr>, pc: nat, c1: seq<Instr>, c2: seq<Instr>)
  requires At(code, pc, c1 + c2)
  ensures At(code, pc, c1) && At(code, pc + |c1|, c2)
{
  assert forall i :: 0 <= i < |c1| ==> (c1 + c2)[i] == c1[i];
  forall i | 0 <= i < |c2|
    ensures code[pc + |c1| + i] == c2[i]
  {
    assert (c1 + c2)[|c1| + i] == c2[i];
  }
}

// MILESTONE (optional: change or delete)
lemma CompileAt(e: Expr, code: seq<Instr>, pc: nat, st: seq<int>, env: string -> int)
  requires At(code, pc, Compile(e))
  ensures Exec(code, pc, st, env) == Exec(code, pc + |Compile(e)|, st + [Eval(e, env)], env)
{
  match e
  case Const(n) =>
    AtOne(code, pc, Push(n));
  case Var(x) =>
    AtOne(code, pc, Load(x));
  case Add(a, b) =>
    var ca, cb := Compile(a), Compile(b);
    AtSplit(code, pc, ca + cb, [IAdd]);
    AtSplit(code, pc, ca, cb);
    AtOne(code, pc + |ca| + |cb|, IAdd);
    CompileAt(a, code, pc, st, env);
    CompileAt(b, code, pc + |ca|, st + [Eval(a, env)], env);
    var s2 := st + [Eval(a, env)] + [Eval(b, env)];
    assert s2[..|s2| - 2] == st;  // WHY: Exec's argument after the pop; Dafny compares it only when asked
  case Sub(a, b) =>
    var ca, cb := Compile(a), Compile(b);
    AtSplit(code, pc, ca + cb, [ISub]);
    AtSplit(code, pc, ca, cb);
    AtOne(code, pc + |ca| + |cb|, ISub);
    CompileAt(a, code, pc, st, env);
    CompileAt(b, code, pc + |ca|, st + [Eval(a, env)], env);
    var s2 := st + [Eval(a, env)] + [Eval(b, env)];
    assert s2[..|s2| - 2] == st;
  case IfZero(c, t, f) =>
    var cc, ct, cf := Compile(c), Compile(t), Compile(f);
    AtSplit(code, pc, cc + [JmpIfNZ(|ct| + 1)] + ct + [Jmp(|cf|)], cf);
    AtSplit(code, pc, cc + [JmpIfNZ(|ct| + 1)] + ct, [Jmp(|cf|)]);
    AtSplit(code, pc, cc + [JmpIfNZ(|ct| + 1)], ct);
    AtSplit(code, pc, cc, [JmpIfNZ(|ct| + 1)]);
    AtOne(code, pc + |cc|, JmpIfNZ(|ct| + 1));
    AtOne(code, pc + |cc| + 1 + |ct|, Jmp(|cf|));
    CompileAt(c, code, pc, st, env);
    if Eval(c, env) == 0 {
      CompileAt(t, code, pc + |cc| + 1, st, env);
    } else {
      CompileAt(f, code, pc + |cc| + 1 + |ct| + 1, st, env);
    }
}
/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Compile IfZero as  code of c · JmpIfNZ · code of t · Jmp · code of f, with offsets counted
    from "a jump at q lands at q + 1 + off" (R3). The empty-stack theorem follows from a stronger
    one (W1): Compile(e) placed anywhere in a program, run on any stack.
H2. Milestones: AtOne by one assert (R1); AtSplit by an `assert forall` and a forall statement
    (R2); CompileAt by `match e`, splitting the code from the right with AtSplit, reading the
    operator or jump with AtOne, and using each hypothesis at its own pc and stack (W1, W2). The
    pop after IAdd/ISub needs the stack fact (R4).
H3. case IfZero(c, t, f) => Compile(c) + [JmpIfNZ(|Compile(t)| + 1)] + Compile(t) + [Jmp(|Compile(f)|)] + Compile(f)
    AtOne: assert code[pc] == [x][0];
    AtSplit: assert forall i :: 0 <= i < |c1| ==> (c1 + c2)[i] == c1[i];
             forall i | 0 <= i < |c2| ensures code[pc + |c1| + i] == c2[i] {
               assert (c1 + c2)[|c1| + i] == c2[i]; }
    CompileAt, Add: AtSplit(code, pc, ca + cb, [IAdd]); AtSplit(code, pc, ca, cb);
      AtOne(code, pc + |ca| + |cb|, IAdd); CompileAt(a, code, pc, st, env);
      CompileAt(b, code, pc + |ca|, st + [Eval(a, env)], env);
      var s2 := st + [Eval(a, env)] + [Eval(b, env)]; assert s2[..|s2| - 2] == st;
    CompileAt, IfZero: CompileAt(c, code, pc, st, env); then
      if Eval(c, env) == 0 { CompileAt(t, code, pc + |cc| + 1, st, env); }
      else { CompileAt(f, code, pc + |cc| + 1 + |ct| + 1, st, env); }
*/
