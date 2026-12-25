// H162 | Expression compiler to a stack machine | 45-75 min | Box enum AST, exec recursion over &Expr, &mut Vec output, spec_fn environment, front-peeling run, snoc lemma, generalized claim, ghost snapshot, milestones [R29]
// GOAL
//   Compile arithmetic expressions to code for a stack machine, and prove the code right.
//   An Expr is a constant, a variable (named by a number), a sum or a product. eval(e, env) is its
//   value, where the environment env gives each variable's value; values are unbounded int.
//   The machine's stack st is a Seq<int> with its TOP AT THE END. step(i, st, env) executes one
//   instruction: Push(k) pushes k, Load(x) pushes env(x), Add and Mul replace the top two values by
//   their sum or product (and do nothing on fewer than two values). run(code, st, env) executes
//   code from the front, starting with the stack st, and returns the final stack.
//   Implement compile(e): in every environment, running its code on the empty stack leaves exactly
//   one value, eval(*e, env). Emit postfix order: a's code, b's code, then the operator. (The
//   contract fixes what the code computes, not which code it is. Other correct code meets it too,
//   but its proof may need an extra step: see "The order of the operands" in cheatsheet.md, Traps.)
//   Three milestones split the work: lemma_run_snoc, the predicate emitted (its formula is yours
//   to find) and emit, the recursive code generator.
//
// GUIDE
//   Entries R1–R6, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used, milestones
//   included.

use vstd::prelude::*;

verus! {

/* SKELETON · compile
  Given (frozen, nothing to write): Expr, Instr, eval, step, run. The empty-stack contract of
  compile does not help a recursive call: b's code runs on the stack that a's code left. So the
  recursion lives in emit, which has a stronger contract. Work through the milestones in order.
  1. lemma_run_snoc: running c.push(i) is running c, then one step of i. run peels the first
     instruction, the push is at the back: induction on c.len().
       c empty: run must unfold twice, once for i and once for the empty rest.               R2
       c nonempty: the shape of c.push(i) without its first instruction (an `=~=` assert,
       yours to write), then the lemma on c.drop_first() at the right start stack.            R3
  2. emitted(before, after, e): `after` is `before` with e's code appended. Say what that means
     for running code, for every environment and every start stack.
     This formula is the heart of the exercise. Test it by hand on Add(a, b): the
     claim for a, then the claim for b, then one step of Add must give the claim for Add(a, b).
     Mark the run of `after` with #[trigger].                                                 R4, R5
  3. emit: match on e. Const and Var need one instruction; Add and Mul call emit on both
     operands first (R1). One way: let the match return the instruction i, so that a single
     push after it serves all four cases.
     Name out@ twice with `let ghost`: at the start, and just before that push.               R1, R6
     Then, in `proof { }`, one `assert forall` over the start stack and the environment, whose
     block is one call of lemma_run_snoc.                                                     R4, W1
     The verifier does the rest by itself: it chains the two recursive claims, and it sees that
     the operator's step replaces the top two values.
  4. compile: a new Vec, one call of emit, return it. No proof is needed: emitted fires at the
     empty stack.                                                                             R5
  Checkpoints (measured on the solution). Try them on a copy of your finished file, with
  `tools/check-file <copy>`. In lemma_run_snoc, without the `=~=` assert, without
  reveal_with_fuel, or with the recursive call at st instead of the stack after one step:
  "postcondition not satisfied". In emit, without the whole `assert forall`: "postcondition not
  satisfied" on `emitted(…)`; with it but without the lemma call: "assertion failed" on the
  `assert forall`. With emitted still `true` and the rest finished: "assertion failed" on the
  `assert forall` in emit, and "postcondition not satisfied" on compile. With the too weak
  formula "running `after` on the empty stack leaves only e's value", and the `assert forall` in
  emit changed to match (its lemma call at the empty stack): "assertion failed" on the
  `assert forall`. If you change only emitted, emit gives two errors: that one, and "postcondition
  not satisfied" on `emitted(…)`.
*/
// BEGIN SPEC
enum Expr {
    Const(i64),
    Var(usize),
    Add(Box<Expr>, Box<Expr>),
    Mul(Box<Expr>, Box<Expr>),
}

enum Instr {
    Push(i64),
    Load(usize),
    Add,
    Mul,
}

spec fn eval(e: Expr, env: spec_fn(usize) -> int) -> int
    decreases e,
{
    match e {
        Expr::Const(n) => n as int,
        Expr::Var(x) => env(x),
        Expr::Add(a, b) => eval(*a, env) + eval(*b, env),
        Expr::Mul(a, b) => eval(*a, env) * eval(*b, env),
    }
}

spec fn step(i: Instr, st: Seq<int>, env: spec_fn(usize) -> int) -> Seq<int> {
    let n = st.len() as int;
    match i {
        Instr::Push(k) => st.push(k as int),
        Instr::Load(x) => st.push(env(x)),
        Instr::Add => if n < 2 { st } else { st.take(n - 2).push(st[n - 2] + st[n - 1]) },
        Instr::Mul => if n < 2 { st } else { st.take(n - 2).push(st[n - 2] * st[n - 1]) },
    }
}

spec fn run(code: Seq<Instr>, st: Seq<int>, env: spec_fn(usize) -> int) -> Seq<int>
    decreases code.len(),
{
    if code.len() == 0 { st } else { run(code.drop_first(), step(code[0], st, env), env) }
}

fn compile(e: &Expr) -> (code: Vec<Instr>)
    ensures
        forall|env: spec_fn(usize) -> int|
            #[trigger] run(code@, seq![], env) == seq![eval(*e, env)],
// END SPEC
{
    let mut out = Vec::new();
    emit(e, &mut out);
    out
}

// MILESTONE (optional: change or delete)
// One more instruction at the end of the code is one more step at the end of the run.
proof fn lemma_run_snoc(c: Seq<Instr>, i: Instr, st: Seq<int>, env: spec_fn(usize) -> int)
    ensures
        run(c.push(i), st, env) == step(i, run(c, st, env), env),
    decreases c.len(),
{
    if c.len() == 0 {
        reveal_with_fuel(run, 2);
    } else {
        assert(c.push(i).drop_first() =~= c.drop_first().push(i));
        lemma_run_snoc(c.drop_first(), i, step(c[0], st, env), env);
    }
}

// MILESTONE (optional: change or delete; emit uses emitted)
// `after` is `before` with e's code appended: what does that do to a run? Write the formula.
spec fn emitted(before: Seq<Instr>, after: Seq<Instr>, e: Expr) -> bool {
    forall|st: Seq<int>, env: spec_fn(usize) -> int|
        #[trigger] run(after, st, env) == run(before, st, env).push(eval(e, env))
}

// MILESTONE (optional: change or delete)
// Appends e's code to out.
fn emit(e: &Expr, out: &mut Vec<Instr>)
    ensures
        emitted(old(out)@, final(out)@, *e),
    decreases e,
{
    let ghost before = out@;
    let i = match e {
        Expr::Const(n) => Instr::Push(*n),
        Expr::Var(x) => Instr::Load(*x),
        Expr::Add(a, b) => { emit(a, out); emit(b, out); Instr::Add },
        Expr::Mul(a, b) => { emit(a, out); emit(b, out); Instr::Mul },
    };
    let ghost operands = out@;
    out.push(i);
    proof {
        // WHY: emitted is a forall; the lemma must run for an arbitrary st and env.
        assert forall|st: Seq<int>, env: spec_fn(usize) -> int|
            #[trigger] run(out@, st, env) == run(before, st, env).push(eval(*e, env)) by {
            lemma_run_snoc(operands, i, st, env);
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. compile's own contract is about the empty stack, but the code of b in Add(a, b) runs on a stack
    that already holds a's value. Give the recursive fn a contract that relates old(out) and
    final(out) (R1), as a claim about runs that holds for every start stack (R4).
H2. e's code does one thing to any stack: it pushes e's value. So the run of `after` is the run of
    `before` with one more value on top. In emit, push the instruction once, after the match; name
    the Vec before that push (R6) and call lemma_run_snoc on that name inside an `assert forall`
    (R4, W1). lemma_run_snoc is R3's induction with a push in place of a second list, and R2 in
    its base case.
H3. emitted:  forall|st: Seq<int>, env: spec_fn(usize) -> int|
                  #[trigger] run(after, st, env) == run(before, st, env).push(eval(e, env))
    lemma_run_snoc, c nonempty:  assert(c.push(i).drop_first() =~= c.drop_first().push(i));
              lemma_run_snoc(c.drop_first(), i, step(c[0], st, env), env);
    emit, inside the `assert forall`, with operands = out@ just before the push of i:
              lemma_run_snoc(operands, i, st, env);
*/
