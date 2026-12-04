// H106 | Noninterference for a while-free language | 30-60 min | Box enum AST, spec_fn memories with pointwise update, structural induction with decreases, induction hypothesis at another memory, two-run relational lemma, confinement lemma, forall trigger, exec recursion over &Box with decreases, short-circuit index guard, checker with an extra parameter, milestones [R53]
// GOAL
//   Prove that the Volpano-Smith security type system stops a program from leaking secret
//   variables into public ones, directly (l := h) or through a branch (if h { l := 1 }), and
//   write the type checker. The language is while-free: no loops, so every run ends and run needs
//   no fuel. An Exp is a literal Lit(n), a variable Var(x), Add(a, b) or Lt(a, b) (1 if a < b,
//   else 0). A Cmd is Skip (does nothing), Assign(x, e) (x := e), Seq(c1, c2) (c1, then c2) or
//   If(e, c1, c2) (c1 when e is nonzero, else c2). A memory m is a spec_fn(nat) -> int: variable
//   x holds m(x).
//   eval(e, m) is the value of e in m, upd(m, x, v) is m with x set to v, and run(c, m) is the
//   memory after running c from m. hi: Seq<bool> is the label table: hi[x] true means x is High
//   (secret), false means Low (public), and a variable outside the table is High
//   (high_var(hi, x)). high(hi, e): e reads some High variable. wt(hi, pc, c), "c is well typed
//   at pc": pc is true when c runs under a guard that reads a High variable. Assign(x, e) is well
//   typed when x is High, or when pc is false and e reads no High variable; both branches of an
//   If are typed at pc || high(hi, e). low_eq(hi, m1, m2): the two memories agree on every Low
//   variable. Prove noninterference: a command well typed at pc = false, run from two
//   low-equivalent memories, ends in two low-equivalent memories (the attacker picks the High
//   inputs and reads the Low outputs). Write typecheck, which computes wt at pc = false. The
//   milestones are optional.
//
// GUIDE
//   Entries R1–R9 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub enum Exp {
    Lit(u64),
    Var(usize),
    Add(Box<Exp>, Box<Exp>),
    Lt(Box<Exp>, Box<Exp>),
}

pub enum Cmd {
    Skip,
    Assign(usize, Exp),
    Seq(Box<Cmd>, Box<Cmd>),
    If(Exp, Box<Cmd>, Box<Cmd>),
}

spec fn eval(e: Exp, m: spec_fn(nat) -> int) -> int
    decreases e,
{
    match e {
        Exp::Lit(n) => n as int,
        Exp::Var(x) => m(x as nat),
        Exp::Add(a, b) => eval(*a, m) + eval(*b, m),
        Exp::Lt(a, b) => if eval(*a, m) < eval(*b, m) { 1 } else { 0 },
    }
}

spec fn upd(m: spec_fn(nat) -> int, x: nat, v: int) -> spec_fn(nat) -> int {
    |y: nat| if y == x { v } else { m(y) }
}

spec fn run(c: Cmd, m: spec_fn(nat) -> int) -> spec_fn(nat) -> int
    decreases c,
{
    match c {
        Cmd::Skip => m,
        Cmd::Assign(x, e) => upd(m, x as nat, eval(e, m)),
        Cmd::Seq(c1, c2) => run(*c2, run(*c1, m)),
        Cmd::If(e, c1, c2) => if eval(e, m) != 0 { run(*c1, m) } else { run(*c2, m) },
    }
}

spec fn high_var(hi: Seq<bool>, x: nat) -> bool {
    x >= hi.len() || hi[x as int]
}

spec fn high(hi: Seq<bool>, e: Exp) -> bool
    decreases e,
{
    match e {
        Exp::Lit(_) => false,
        Exp::Var(x) => high_var(hi, x as nat),
        Exp::Add(a, b) => high(hi, *a) || high(hi, *b),
        Exp::Lt(a, b) => high(hi, *a) || high(hi, *b),
    }
}

spec fn wt(hi: Seq<bool>, pc: bool, c: Cmd) -> bool
    decreases c,
{
    match c {
        Cmd::Skip => true,
        Cmd::Assign(x, e) => high_var(hi, x as nat) || (!pc && !high(hi, e)),
        Cmd::Seq(c1, c2) => wt(hi, pc, *c1) && wt(hi, pc, *c2),
        Cmd::If(e, c1, c2) => wt(hi, pc || high(hi, e), *c1) && wt(hi, pc || high(hi, e), *c2),
    }
}

spec fn low_eq(hi: Seq<bool>, m1: spec_fn(nat) -> int, m2: spec_fn(nat) -> int) -> bool {
    forall|x: nat| !high_var(hi, x) ==> m1(x) == m2(x)
}
// END SPEC

// MILESTONE (optional: change or delete)
// An expression that reads no High variable has the same value in two low-equivalent memories.
proof fn expr_ni(hi: Seq<bool>, e: Exp, m1: spec_fn(nat) -> int, m2: spec_fn(nat) -> int)
    requires
        !high(hi, e),
        low_eq(hi, m1, m2),
    ensures
        eval(e, m1) == eval(e, m2),
    decreases e,
{
    match e {
        Exp::Add(a, b) => {
            expr_ni(hi, *a, m1, m2);
            expr_ni(hi, *b, m1, m2);
        },
        Exp::Lt(a, b) => {
            expr_ni(hi, *a, m1, m2);
            expr_ni(hi, *b, m1, m2);
        },
        _ => {},
    }
}

// MILESTONE (optional: change or delete)
// Confinement: a command typed at pc = true (it runs under a High guard) writes no Low variable,
// so every Low variable ends as it started.
proof fn confinement(hi: Seq<bool>, c: Cmd, m: spec_fn(nat) -> int)
    requires
        wt(hi, true, c),
    ensures
        low_eq(hi, m, run(c, m)),
    decreases c,
{
    match c {
        Cmd::Seq(c1, c2) => {
            confinement(hi, *c1, m);
            confinement(hi, *c2, run(*c1, m));
        },
        Cmd::If(_, c1, c2) => {
            confinement(hi, *c1, m);
            confinement(hi, *c2, m);
        },
        _ => {},
    }
}

// MILESTONE (optional: change or delete)
// Two runs of a command typed at pc = true end low-equivalent, whichever branches they take.
proof fn ni_high(hi: Seq<bool>, c: Cmd, m1: spec_fn(nat) -> int, m2: spec_fn(nat) -> int)
    requires
        wt(hi, true, c),
        low_eq(hi, m1, m2),
    ensures
        low_eq(hi, run(c, m1), run(c, m2)),
{
    confinement(hi, c, m1);
    confinement(hi, c, m2);
}

/* SKELETON · noninterference
  Every proof here is an induction on the AST: add `decreases e` or `decreases c` after the
  ensures (for noninterference, after `// END SPEC`: the spec region must stay unchanged), match
  on the value, and the recursive calls on the children are the induction hypotheses. A memory
  is a parameter, so each call picks its own memories.
  1. expr_ni: an induction on e. Lit and Var need no call (R2 says why Var closes).          R1, R2
  2. confinement: an induction on c with one memory. Seq: the second part runs from the
     memory the first part leaves. If: either branch may run. Assign and Skip need nothing.  R3, R4
  3. ni_high: no induction; a two-run fact from the one-run confinement.                      R6
  4. noninterference, by induction on c with BOTH memories as arguments:
       Assign(x, e): a High x needs nothing; for a Low x, wt gives what expr_ni needs.       R5
       Seq: the second call is made at the two middle memories and needs what the first
         call gave.                                                                           W1
       If(e, c1, c2): split on high(hi, e).
         Low guard: both runs evaluate e alike (a milestone says so), so they take the same
         branch, and the induction hypotheses on the branches relate them.                    W1
         High guard: the runs may take different branches, and the hypotheses on c1 and c2
         need wt at pc = false, which the branches do not have. This is the case the
         milestones exist for: find the command here that is typed at pc = true.              R6
  Checkpoints, each a step deleted from the solution. Run them with `./check -v verus H106` or
  `tools/check-file` on problem.rs: plain `./check` prints only the last 25 lines of Verus's
  output, which can cut off the error line and the ✘ lines quoted here. The empty body:
  "postcondition not satisfied" on the ensures. Assign calling expr_ni without the high_var
  test: "precondition not satisfied" at that call (✘ `!(high(hi, e))`). Seq without the call
  on c1: "precondition not satisfied" at the call on c2, on low_eq
  (✘ `low_eq(hi, tmp%, tmp%)`). A High guard handled like a Low one (calls on c1 and c2):
  "precondition not satisfied" at both calls, on wt (✘ `wt(hi, false, c1)`). A Low guard without expr_ni:
  "postcondition not satisfied". In confinement, the call on c2 made from m instead of
  run(*c1, m): "postcondition not satisfied". In ni_high, one confinement call only:
  "postcondition not satisfied". Without `decreases c`: "recursive function must have a
  decreases clause" (Verus stops before verifying).
*/
// BEGIN SPEC
proof fn noninterference(hi: Seq<bool>, c: Cmd, m1: spec_fn(nat) -> int, m2: spec_fn(nat) -> int)
    requires
        wt(hi, false, c),
        low_eq(hi, m1, m2),
    ensures
        low_eq(hi, run(c, m1), run(c, m2)),
// END SPEC
    decreases c,
{
    match c {
        Cmd::Skip => {},
        Cmd::Assign(x, e) => {
            // WHY: a High x needs nothing, and expr_ni's requires holds only for a Low x.
            if !high_var(hi, x as nat) {
                expr_ni(hi, e, m1, m2);
            }
        },
        Cmd::Seq(c1, c2) => {
            noninterference(hi, *c1, m1, m2);
            noninterference(hi, *c2, run(*c1, m1), run(*c1, m2));
        },
        Cmd::If(e, c1, c2) => {
            if high(hi, e) {
                // WHY: the runs may take different branches; c itself is typed at pc = true.
                ni_high(hi, c, m1, m2);
            } else {
                expr_ni(hi, e, m1, m2);
                noninterference(hi, *c1, m1, m2);
                noninterference(hi, *c2, m1, m2);
            }
        },
    }
}

// MILESTONE (optional: change or delete)
fn high_e(hi: &Vec<bool>, e: &Exp) -> (r: bool)
    ensures
        r == high(hi@, *e),
    decreases e,
{
    match e {
        Exp::Lit(_) => false,
        Exp::Var(x) => *x >= hi.len() || hi[*x],
        Exp::Add(a, b) => high_e(hi, a) || high_e(hi, b),
        Exp::Lt(a, b) => high_e(hi, a) || high_e(hi, b),
    }
}

// MILESTONE (optional: change or delete)
// wt with its pc parameter: typecheck has none, so the recursion needs this one.
fn wt_e(hi: &Vec<bool>, pc: bool, c: &Cmd) -> (r: bool)
    ensures
        r == wt(hi@, pc, *c),
    decreases c,
{
    match c {
        Cmd::Skip => true,
        Cmd::Assign(x, e) => (*x >= hi.len() || hi[*x]) || (!pc && !high_e(hi, e)),
        Cmd::Seq(c1, c2) => wt_e(hi, pc, c1) && wt_e(hi, pc, c2),
        Cmd::If(e, c1, c2) => {
            let p = pc || high_e(hi, e);
            wt_e(hi, p, c1) && wt_e(hi, p, c2)
        },
    }
}

/* SKELETON · typecheck
  1. high_e: add `decreases e` and match on e (a &Exp, so the children are &Box<Exp>, passed
     to the recursive calls as they are). Var(x): x is High when it is outside the table or
     marked; test the range BEFORE reading hi[*x]. Add and Lt: `||` of the two calls.       R7, R8
  2. wt_e: the same shape over Cmd, carrying pc. Assign reads the label of x and calls high_e;
     If computes the branches' pc from pc and high_e on the guard, and passes it to both
     calls. Seq passes pc unchanged.                                                       R7, R9
  3. typecheck: one call to wt_e at the starting pc.                                           R9
  Checkpoints (full output: `./check -v verus H106`). hi[*x] read before the range test:
  "precondition not satisfied" at the read. An Assign arm that ignores pc (x High or e Low):
  "postcondition not satisfied" on wt_e's ensures (it would accept the implicit flow
  if h { l := 1 }). Its tree marks both parts of wt's `!pc && !high(hi, e)`, `!old(pc)` ✘ and
  `!(high(old(hi).view(), e))` ✘, and unfolds high below the second down to "reached fuel
  limit"; the arm lacks the first. typecheck calling wt_e at pc = true: "postcondition not
  satisfied" on typecheck's ensures. Without `decreases e`: "recursive function must have a
  decreases clause".
*/
// BEGIN SPEC
fn typecheck(hi: &Vec<bool>, c: &Cmd) -> (r: bool)
    ensures
        r == wt(hi@, false, *c),
// END SPEC
{
    wt_e(hi, false, c)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two runs move in lockstep except under a High guard, where they may take different
    branches and no induction hypothesis relates them. There, show instead that code typed at
    pc = true writes no Low variable at all (confinement, R4), and use it on both runs (R6). The
    rest is a two-run induction on c (W1), with expr_ni (R1) for the guards and for the
    assigned values. typecheck is wt_e (R9) at pc = false, built on high_e (R7, R8).
H2. confinement's Seq arm: confinement(hi, *c1, m); confinement(hi, *c2, run(*c1, m)).
    noninterference's Seq arm: the same with two memories, the second call at
    run(*c1, m1), run(*c1, m2). Its If arm splits on high(hi, e): High gives ni_high on c
    itself; Low gives expr_ni on e, then the calls on *c1 and *c2. Its Assign arm:
    `if !high_var(hi, x as nat) { expr_ni(...) }`.
H3. noninterference: decreases c; match c { Cmd::Skip => {},
      Cmd::Assign(x, e) => { if !high_var(hi, x as nat) { expr_ni(hi, e, m1, m2); } },
      Cmd::Seq(c1, c2) => { noninterference(hi, *c1, m1, m2);
                            noninterference(hi, *c2, run(*c1, m1), run(*c1, m2)); },
      Cmd::If(e, c1, c2) => { if high(hi, e) { ni_high(hi, c, m1, m2); } else {
          expr_ni(hi, e, m1, m2); noninterference(hi, *c1, m1, m2);
          noninterference(hi, *c2, m1, m2); } } }
    ni_high: confinement(hi, c, m1); confinement(hi, c, m2);
    wt_e's Assign arm: (*x >= hi.len() || hi[*x]) || (!pc && !high_e(hi, e)); its If arm:
      let p = pc || high_e(hi, e); wt_e(hi, p, c1) && wt_e(hi, p, c2)
*/
