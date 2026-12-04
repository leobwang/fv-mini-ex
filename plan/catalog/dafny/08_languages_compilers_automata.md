# Dafny 08 · Languages, compilers, automata

Catalog section for `dafny/medium|hard/08_languages_compilers_automata/` (warm-ups in `dafny/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../dafny.md`](../dafny.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E099, E100, E101 and M091)

- **Model.** None of the §13 channel, crash or leakage models applies. The topic's failure model is the object language's own: an `Option` you declare yourself, or an error constructor, for run-time errors, and `fuel: nat` for divergence (catalog Modeling rules). The pilot language has no errors. M091's Traps bullet ("`x * 0` becomes `0` only because nothing can fail") points ahead to M095. Keep that wording when errors first appear.
- **Expression language (string variables). Copy these names verbatim:**
  - `datatype Expr = Const(n: int) | Var(name: string) | Add(a: Expr, b: Expr) | Mul(a: Expr, b: Expr)`, with `Mul` only when it is needed.
  - `function Eval(e: Expr, env: string -> int): int` defined by `match e`.
  - The smart constructors are `MkAdd` and `MkMul`, the normal form is `predicate Folded`, and the pass is `Fold`, proved by `FoldCorrect(e, env)`.
  - The semantic contract is always written `forall env :: Eval(F(..), env) == …`. The shape contract is `Folded(x) && Folded(y) ==> Folded(MkAdd(x, y))`.
- **Straight-line prelude.** Copy E100's spec region character for character:
  - `Var = X | Y | Z | W`
  - `AExp = N(n: int) | V(v: Var) | Plus(a: AExp, b: AExp) | Times(a: AExp, b: AExp)`
  - `State = State(x: int, y: int, z: int, w: int)`
  - `Get(s, v)` by `match v`, `Eval(e: AExp, s: State)`, `FV(e): set<Var>`
  - `lemma {:induction false} EvalAgree(e, s1, s2)`, with `requires forall v :: v in FV(e) ==> Get(s1, v) == Get(s2, v)`
  
  `Upd`, `Instr = Asgn(x: Var, e: AExp)` and the program runner are not frozen yet. The first problem that uses them (M097) fixes their text, and later problems copy it. Dafny has no imports here: each problem repeats the prelude inside its own spec region.
- **Automata.** Copy these verbatim:
  - `datatype DFA<!S> = DFA(delta: (S, char) -> S, start: S, acc: S -> bool)`
  - `function Run<S>(d: DFA<S>, q: S, w: seq<char>): S decreases |w|`, which reads `w[0]` first
  - `lemma {:induction false} RunAppend<S>(d, q, u, v)` as the lemma shape
  
  The GOAL explains `<!S>`. Measured: plain `<S>` is a variance error, and `-S` is rejected because S also appears as a plain field.
- **Layout.** Problem and solution files have no module and sit at top level.
  - Order: the header `// ID | Title | time | tags`, then GOAL, then GUIDE ("Entries R1–Rk …").
  - Each hole gets its own `/* SKELETON · <name> */` just before its `// BEGIN SPEC`. M091 has two regions: Fold's region ends at its signature, and FoldCorrect has its own.
  - Stubs: a function returns a placeholder value marked `// TODO` (`Add(a, b)`, `e`). A lemma has an empty `{ }`.
  - `/* HINTS */` H1–H3 comes last, and H3 is nearly the solution.
- **{:induction false}.** Every spec lemma here that auto-induction would close carries it: EvalAgree, FoldCorrect and RunAppend, measured. RunAppend fails with an empty body even without it. The GOAL gives the reason in one clause, and the cheatsheet has a matching Traps bullet. When a learner helper lemma could get auto-induction back, the GOAL says "Write no lemma of your own".
- **SKELETON phrasing.**
  - Numbered steps with the entry tags (`R2`, `W1`) in the right margin.
  - Then "Checkpoints." Quote the message verbatim, give the measured error count, where it lands, and the related location. For `Folded`, give the clause and its column, e.g. `b != Const(0)` (several clauses share one line).
  - The learner reproduced all three checkpoints it tested exactly. Measure every new count; never estimate one.
- **Helper placement (the learner asked).** When the learner adds functions outside the spec regions, the SKELETON says where: "after Fold's body, before the FoldCorrect SKELETON; Dafny ignores declaration order".
- **Guide.** The module is `module <ID>Guide`. Part R covers one construct per entry; Part W combines them on objects that are not the exercise's. Placeholders:
  - Expression languages: `T = Lit(k: int) | Name(s: string) | Sub(l: T, r: T)` (M091) with `Val(t, env)`. The normal form is `Tidy`, the pass is `Simp`, the smart constructor is `R2_MkSub`, and the lemma is `W1_SimpOk`. Use these from now on. E099's `Term = Lit | Ref | Neg` is a one-off.
  - Structural induction over two children: `Tree = Leaf | Node(left, key, right)` with `Keys`, `Total` and `MapSum(t, f)`, in place of AExp, FV and State.
  - Word recursion: the walker `Step(p, c)`, `Walk(p, w)` and `CountR(w)`, in place of DFA and Run.
  - The guide never uses Expr, Const, Var, Add, Mul, Eval, Folded, Fold, DFA, Run or State.
  - Carried over from topic 04: the guide header should also give `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>` for scratch copies. The learner tested on scratch copies, and M091 does not have this line yet.
- **Cheatsheet sections, in order:** Assumed / New here, then Words (mediums only, ending with the modeling rules in one sentence), How to read an entry, Reading the verifier output, the parts in hole order, Worked combinations, Traps, Cheatsheet table.
- **Measured automation facts.**
  - Inside a `case Add(a, b)` of a lemma, a function defined by `match` unfolds one level with no step.
  - A non-recursive smart constructor unfolds at every use. Its `ensures` are optional, but with them a missing case is reported at the constructor and not in the lemma.
  - The `forall env` ensures needs no step.
  - EvalAgree's recursive calls need no FV assert: the goals mention `Get(s1, v)`. The fallback is `assert FV(e) == FV(a) + FV(b);`.
  - In sequence induction, both extensionality asserts are required: `(u + v)[1..] == u[1..] + v` in the step and `u + v == v` in the base case.
  - A lemma whose state is a type parameter needs no `decreases`. One with an `int` state needs `decreases |w|`.
  - Calling the lemma on `e` itself gives "cannot prove termination".
- **Recurring traps.**
  - A semantic ensures alone does not fix the result's shape. Pair it with a syntactic normal form.
  - Read fields through patterns (`Const(m)`) or behind `.Const?`.
  - Commutative operators need their identity cases on both sides.
  - Fold the children before calling the smart constructor.
  - A redundant `match` branch is a warning, and the checker treats warnings as errors. Put the most specific pattern first, and give the full non-redundant order. For MkMul: `(Const(m), Const(k))`, `(Const(0), _)`, `(_, Const(0))`, `(Const(1), _)`, `(_, Const(1))`, `_`. Say that `(Const(1), Const(0))` is caught by the both-Const case. The learner wondered about this.
- **Timing.** M091's header says 12–20 min, the catalog row says 8–12, and the learner measured about 10–15. The coordinator should make the catalog match the header. M091's W1 has the same shape as its solution, so solving it is "close to a translation". That is acceptable for mediums, but later mediums should change at least the operator arity or the number of cases between W and the exercise.
- **Learner-simulation note.** HINTS are the last lines of problem.dfy, so `tail` on the file shows them; this is how the M091 learner saw H1. Learner prompts should say to find the block with `grep -n 'HINTS'`, not `tail`.


**Scope:** Dafny topic 08 covers object languages and machines written as Dafny datatypes: expression and imperative semantics (big-step, small-step, fuel interpreters), type checking and type safety, compilers and optimizations (constant folding, peephole, dead-code elimination, register-allocation validation, stack and jump compilers), static analyses (sign analysis with best transformers, liveness, VC generation), lexing and CYK parsing, and finite automata and regular languages (DFA runs, product and subset constructions, a designed DFA, pumping, regex emptiness). Boundaries: regex matching by Brzozowski derivatives, string encodings and parser/printer round trips are topic 07 (07 H040 already owns derivatives); a bytecode VM with a stack-map verifier, taint and noninterference are topic 15; graph algorithms (greedy colouring, least-predicate reachability) are topic 06; termination and trigger tooling are topic 01; refinement modules and coinduction are topic 09.

**Libraries and features:** Dafny 4.11.0 core only, with no standard libraries: the checker runs without --standard-libraries, so each spec declares its own Option. Features used: datatype/match/destructors/discriminators, recursive function/predicate/ghost predicate/ghost function, lemma with {:induction false}, seq slicing, concatenation and seq comprehensions, set and map (display, comprehension over one or two bound variables, update g[x := T]), records with .(f := v), function types ((S, char) -> S, Var -> Reg, State -> bool) and lambdas, a generic datatype with the non-variant parameter <!S>, tuples, array2 with set-valued cells, :| and forall statements, explicit {:trigger}. Solutions must pass at the checker's strict limit of 5M (learner limit 10M).

**Modeling rules** (every problem in this topic states these):

- Object-language values are unbounded Dafny int and bool. There is no machine overflow (that belongs to Verus and Dafny topic 05) and there are no real or float values.
- Expression languages (no assignment) name variables by string and evaluate in a total environment env: string -> int. Imperative languages use a fixed enumerated `datatype Var` and a record `datatype State` updated through Get/Upd helpers. Two frozen preludes are shared so the guides can reuse entries: (a) STRAIGHT-LINE: `Var = X | Y | Z | W`, `AExp = N(n: int) | V(v: Var) | Plus(a, b) | Times(a, b)`, `State(x, y, z, w)`, Get/Upd, Eval, FV, `Instr = Asgn(x: Var, e: AExp)`, Run, Live, used by eval_agree, liveness, DCE and register allocation (which adds `Reg = R0 | R1` and `RState(r0, r1)`). (b) IMP: `Var = X | Y | R | I`, AExp/BExp, `Com = Skip | Assign | Seq | If | While(b, inv: State -> bool, body)` and the fuel interpreter Exec, used by fuel monotonicity and the VC generator. Reason: with lambda-built states plus string variables, a 4-line concrete VC lemma ran out of resource at 10M.
- Run-time errors are explicit in the frozen semantics: a user-declared `datatype Option<T> = None | Some(value: T)`, or an error constructor such as VErr. Stack underflow behaviour is frozen per problem and stated on the card (H07: the instruction is a no-op; jump compiler: Exec halts and returns the current stack; peephole: None).
- Object programs may diverge. Interpreters for loops take `fuel: nat` and return Option (None = out of fuel), with `decreases fuel, c`. Theorems about object programs are partial correctness or safety only ("if Exec returns Some(s2) then ..."), never termination or liveness. The only existence claims are metatheorems about total functions (an arithmetic term reaches its value in some n steps; a non-empty regex has a witness word).
- The language of a regex, grammar or automaton is given declaratively in the spec: bounded existential splits of the word (exists i :: 0 <= i <= |w| && ...), path predicates, Derives. It is never defined through the algorithm under study.
- A stack is seq<int> with the top as the last element. Code is seq<Instr>. Jumps are forward-only relative offsets (pc' = pc + 1 + off, off: nat), so Exec terminates by `decreases |code| - pc` and needs no fuel.
- Automata: a generic DFA is `datatype DFA<!S>` with a total transition function (the `!` is required because S appears left of an arrow). When finiteness matters (pumping, the designed div-by-3 DFA) states are nat with an explicit bound (WF: start < n and delta maps [0, n) into [0, n); or `ensures Delta(q, b) < 3`). NFAs use nat states and `acc: set<nat>` for uniformity with the pumping problem, not out of necessity: a generic NFA<!S> also resolves.
- Fixed small instances come before general versions: the 3-state div-by-3 DFA before the generic product and subset constructions and the general pumping lemma; the fixed 4-variable state and 2 physical registers before any general program.
- The learner writes every algorithm in a frozen signature with a hole for the body (MkAdd, Fold, Check, AbsAdd/AbsMul, Delta, IsEmpty/Witness, Product, StepSet, Lex, DCE, register-allocation Check, Compile, Cyk, MulInv), and the spec theorems pin its behaviour (both directions where a Boolean decision is involved). The one exception is peephole, where Peep is frozen because the lesson is refinement, not writing the rewriter. A spec lemma that Dafny's automatic induction would close is marked {:induction false}, and the card says why: probes showed auto-induction closes big-step type soundness, constant folding once Fold is written, sign-analysis soundness, EvalAgree, regex EmptySound, and progress/preservation for the let-free language.
- Spec predicates that quantify over unbounded types (State, nonterminals B and C, k: nat in pumping) are `ghost predicate` / `ghost function`. Every quantifier and set comprehension in a frozen spec must have a trigger Dafny accepts without warnings: `set i | 0 <= i < k` raises a no-trigger warning (an error under the checker); an inline exists/forall pumping ensures raises a matching-loop warning, so it goes through a named ghost predicate.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E099 | Smart constructor for addition | easy | 1-2 min |  |
| E100 | Evaluation depends only on free variables | easy | 2-3 min |  |
| E101 | Running a DFA on a concatenation | easy | 2-3 min |  |
| M091 | Constant folding | medium | 8-12 min |  |
| M092 | Small steps reach the big-step value | medium | 15-20 min |  |
| M093 | Type checker: sound and complete, well-typed never errs | medium | 10-15 min |  |
| M094 | Sign analysis: sound and best | medium | 15-20 min |  |
| M095 | Peephole optimization refines undefined behaviour | medium | 15-20 min |  |
| M096 | More fuel never changes a result | medium | 10-15 min |  |
| M097 | Liveness analysis is sound | medium | 12-18 min |  |
| M098 | Dead-code elimination | medium | 15-20 min |  |
| M099 | Maximal-munch lexer | medium | 15-20 min |  |
| M100 | Is a regular expression empty? | medium | 8-12 min |  |
| M101 | Design a DFA for multiples of three | medium | 10-15 min |  |
| M102 | Product construction: intersection and union | medium | 8-12 min |  |
| M103 | Subset construction | medium | 15-20 min |  |
| H054 | Expression compiler | hard | 45-90 min | H07 |
| H055 | Compiling conditionals with jumps | hard | 45-90 min |  |
| H056 | Type safety with let-bindings | hard | 45-90 min |  |
| H057 | Verification-condition generator | hard | 45-90 min |  |
| H058 | Validating a register allocation | hard | 45-75 min |  |
| H059 | CYK parser | hard | 60-120 min |  |
| H060 | Pumping lemma for DFAs | hard | 60-120 min |  |

#### E099 · Smart constructor for addition

`smart_add_constructor` · easy · 1-2 min

- **Spec:** Given frozen `datatype Expr = Const(n: int) | Var(name: string) | Add(a: Expr, b: Expr)` and `Eval(e, env: string -> int)`, write the body of `function MkAdd(a: Expr, b: Expr): Expr` with frozen ensures `forall env :: Eval(MkAdd(a, b), env) == Eval(a, env) + Eval(b, env)`, `a.Const? && b.Const? ==> MkAdd(a, b) == Const(a.n + b.n)`, `b == Const(0) ==> MkAdd(a, b) == a` and `a == Const(0) ==> MkAdd(a, b) == b`.
- **Constructs:** function postconditions over a datatype; .Ctor? discriminators and destructors; a forall over environments in an ensures
- **Notes:** Probe easy2/sa.dfy: the body `Add(a, b)` fails 3 ensures; the if-chain verifies. The four ensures are consistent (Const(0) + Const(0) satisfies all of them). Warm-up for constant folding (one node).

#### E100 · Evaluation depends only on free variables

`eval_agree_free_vars` · easy · 2-3 min

- **Spec:** Over the frozen straight-line prelude (`Var = X | Y | Z | W`, `AExp = N(n: int) | V(v: Var) | Plus(a, b) | Times(a, b)`, record `State(x, y, z, w)` with Get, `Eval(e, s)`, `FV(e): set<Var>`), prove `lemma {:induction false} EvalAgree(e: AExp, s1: State, s2: State) requires forall v :: v in FV(e) ==> Get(s1, v) == Get(s2, v) ensures Eval(e, s1) == Eval(e, s2)`.
- **Constructs:** structural induction with match and recursive calls whose precondition follows from FV(a) <= FV(e)
- **Notes:** Probe easy2/ea.dfy: with default induction an empty body verifies, so {:induction false} is required (say so on the card). The {:induction false} empty body fails, and two recursive calls per binary case fix it. This is the helper lemma for liveness, DCE and register-allocation validation, which import the same prelude.

#### E101 · Running a DFA on a concatenation

`dfa_run_append` · easy · 2-3 min

- **Spec:** Given frozen `datatype DFA<!S> = DFA(delta: (S, char) -> S, start: S, acc: S -> bool)` and `function Run<S>(d, q, w) decreases |w|` (consumes w[0] first), prove `lemma {:induction false} RunAppend<S>(d: DFA<S>, q: S, u: seq<char>, v: seq<char>) ensures Run(d, q, u + v) == Run(d, Run(d, q, u), v)`.
- **Constructs:** lemma by induction on a sequence (recursive call on u[1..]); seq extensionality assert (u + v)[1..] == u[1..] + v
- **Notes:** Re-probed (r05_dfa2.dfy): an empty body fails with and without auto-induction, so this is a real easy. The card must explain `<!S>` (S is used left of an arrow; plain <S> is a variance error). The product and pumping problems reuse the lemma shape.

#### M091 · Constant folding

`constant_folding` · medium · 8-12 min

- **Spec:** For frozen `Expr = Const(n: int) | Var(name: string) | Add(a, b) | Mul(a, b)` with `Eval(e, env: string -> int)` and the frozen syntactic predicate `Folded(e)`: recursively, no Add or Mul node has two Const children, no Add node has a Const(0) child on either side, and no Mul node has a Const(0) or Const(1) child on either side. Write `function Fold(e): Expr` and prove `lemma {:induction false} FoldCorrect(e, env) ensures Eval(Fold(e), env) == Eval(e, env) && Folded(Fold(e))`.
- **Constructs:** smart constructors (MkAdd/MkMul) with their own ensures; structural induction; a syntactic normal-form postcondition alongside a semantic one
- **Notes:** Folded rules out Fold(e) = e. Re-probed fold/fold.dfy: with default induction the lemma closes once Fold is right, so {:induction false} is required. Trap: x * 0 -> Const(0) is sound only because this language has no run-time errors. Say on the card that this changes once the language has errors (compare peephole). Builds on smart_add_constructor.

#### M092 · Small steps reach the big-step value

`small_step_normalizes` · medium · 15-20 min

- **Spec:** Frozen: `Expr = Const(int) | Add(a, b) | Mul(a, b)`, big-step `Eval`, a leftmost-innermost `Step(e): Option<Expr>` (None exactly on Const), and `predicate Steps(e, e2, n: nat)` (exactly n steps). Prove `lemma {:induction false} Normalizes(e) ensures exists n :: Steps(e, Const(Eval(e)), n)`.
- **Constructs:** multi-step relation; congruence lemmas (Steps(a, a2, n) ==> Steps(Add(a, b), Add(a2, b), n)); transitivity of Steps; building an existential witness by adding step counts
- **Notes:** Not a liveness claim about an object program: it is a metatheorem about a total function, with an explicit witness. Drafter's probe: both the auto and {:induction false} versions fail. Trap: congruence on the right operand needs the left one to be a Const already. This is the untyped stepping stone for let_type_safety.

#### M093 · Type checker: sound and complete, well-typed never errs

`type_checker_sound_complete` · medium · 10-15 min

- **Spec:** Frozen: `Ty = TInt | TBool`, `Expr = N(int) | B(bv: bool) | Add | Eq | If`, `Val = VInt | VBool | VErr`, a big-step `Eval` that returns VErr on a type mismatch (Eq compares two ints or two bools), a declarative syntax-directed `predicate HasTy(e, t)` (Eq case `exists s: Ty :: HasTy(a, s) && HasTy(b, s)`), and `ValHasTy(v, t)`. Write `function Check(e): Option<Ty>` and prove `{:induction false}` lemmas `Check(e) == Some(t) <==> HasTy(e, t)` and `HasTy(e, t) ==> ValHasTy(Eval(e), t)` (so Eval(e) != VErr).
- **Constructs:** decision procedure against a declarative relation (both directions); existential elimination with :| over a finite type; type soundness by structural induction
- **Notes:** Completeness (<==>) rules out Check = None, which would make soundness vacuous. Probe: soundness with default induction is auto-proved, hence {:induction false} (re-run p04_ty.dfy: the empty {:induction false} lemmas fail). The card must say why B's field is named bv: destructor names shared across constructors must have one type.

#### M094 · Sign analysis: sound and best

`sign_analysis_best_transformer` · medium · 15-20 min

- **Spec:** Frozen: `datatype Sign = Neg | Zero | Pos | Top`, concretization `Gamma(s, n)`, `Leq(a, b) := a == b || b == Top`, expressions Const/Var/Add/Mul/Negate/IfPos(c, t, e) with concrete Eval, Alpha on constants, AbsNeg, Join, and AbsEval (IfPos takes only the known branch when the condition's sign is Pos, or Neg/Zero). Write the bodies of `function AbsAdd(a: Sign, b: Sign): Sign` and `function AbsMul(a: Sign, b: Sign): Sign`, then prove (1) `{:induction false}` soundness `(forall x :: Gamma(aenv(x), env(x))) ==> Gamma(AbsEval(e, aenv), Eval(e, env))` and (2) optimality: for all a, b, s, `(forall x, y :: Gamma(a, x) && Gamma(b, y) ==> Gamma(s, x + y)) ==> Leq(AbsAdd(a, b), s)`, and the same for AbsMul with x * y.
- **Constructs:** abstract interpretation (concretization, best abstract transformer); instantiating a hypothesis quantifier with chosen concrete witnesses; case analysis over a finite datatype; structural induction
- **Notes:** Soundness plus optimality pin both tables uniquely (the best transformer is the least sound element). Trap: AbsMul(Zero, Top) must be Zero, because 0 * y = 0, so a 'Top absorbs everything' table fails optimality. Re-probed: soundness with frozen tables is auto-proved (sign.dfy), and the empty optimality bodies fail (opt.dfy, 6 errors). r11_best.dfy: AddBest/MulBest with per-sign witness values (for example 1 + -2 and 2 + -1 for Pos + Neg; -1, 0 and 1 times a Top operand) verify.

#### M095 · Peephole optimization refines undefined behaviour

`peephole_refinement` · medium · 15-20 min

- **Spec:** Frozen: `Instr = Push(int) | IAdd | IMul | Pop`, `Exec(code, st): Option<seq<int>>` (None on underflow), a smart `Cons(i, r)` that folds `Push a; Push b; IAdd -> Push(a + b)` (recursively at the front), `Push 0; IAdd -> []` and `Push a; Pop -> []`, and `Peep(code)`, the right-to-left fold of Cons. Prove refinement, `Exec(code, st) == Some(r) ==> Exec(Peep(code), st) == Some(r)`, and prove `exists code, st :: Exec(Peep(code), st) != Exec(code, st)`.
- **Constructs:** Option-valued semantics; refinement ("preserves defined results") as opposed to equivalence; a lemma by induction on |r| for the smart constructor; a concrete counterexample witness
- **Notes:** Peep is frozen so the spec is not trivial; the lesson is refinement. `Push 0; IAdd -> []` is unsound as an equivalence on an empty stack (None before, Some([]) after), and the second lemma makes the learner exhibit that (code = [Push(0), IAdd], st = []). Drafter's probe: the definitions verify, and both lemmas fail with empty bodies. Uses H07's stack layout (top at the end). Must not drift into a 'stack-height verifier never gets stuck' problem, which topic 15 owns (M135, H077).

#### M096 · More fuel never changes a result

`fuel_interpreter_monotone` · medium · 10-15 min

- **Spec:** Over the frozen IMP prelude (`Var = X | Y | R | I`, record State, AExp, BExp, `Com = Skip | Assign | Seq | If | While(b, inv, body)` and `function Exec(c, s, fuel: nat): Option<State> decreases fuel, c`, where each While iteration costs one fuel and None means out of fuel), prove `lemma {:induction false} Mono(c, s, f: nat, g: nat, s2) requires f <= g && Exec(c, s, f) == Some(s2) ensures Exec(c, s, g) == Some(s2)`.
- **Constructs:** lexicographic `decreases fuel, c` on a lemma; induction on a fuel-indexed interpreter; extracting the intermediate state of Seq with .value
- **Notes:** Re-probed vc3/fuel.dfy at 5M: the auto version fails, and a 20-line {:induction false} proof verifies. It warms up the fuel-induction shape the VC generator needs. The While field `inv` is ignored by Exec (explain on the card). The fuel-monotonicity milestone in 15 H074 is about symlink resolution, not a language interpreter.

#### M097 · Liveness analysis is sound

`liveness_analysis_sound` · medium · 12-18 min

- **Spec:** Over the frozen straight-line prelude (`Instr = Asgn(x: Var, e: AExp)` over `Var = X | Y | Z | W`, record State with Get/Upd, `Run(code, s)`, `FV(e)`), with the frozen backward analysis `Live(code, out) = (Live(code[1..], out) - {code[0].x}) + FV(code[0].e)` (and `out` for empty code) and `Agree(s1, s2, L) := forall v :: v in L ==> Get(s1, v) == Get(s2, v)`, prove `lemma {:induction false} LiveSound(code, out, s1, s2) requires Agree(s1, s2, Live(code, out)) ensures Agree(Run(code, s1), Run(code, s2), out)`.
- **Constructs:** two-run relational property; the EvalAgree helper (from the warm-up); a Get/Upd frame lemma; a forall statement that re-establishes Agree after an update
- **Notes:** Re-probed live/live.dfy at 5M: auto and empty versions fail, and LiveSound2 with EvalAgree, GetUpd and a forall statement verifies. Trap: after `x := e`, agreement on x comes from EvalAgree, and agreement on every other variable comes from v != x. The two-run shape is related to 15's noninterference (H079), but the property here is about a compiler analysis on straight-line code.

#### M098 · Dead-code elimination

`dead_code_elimination` · medium · 15-20 min

- **Spec:** Same frozen straight-line prelude and `Live` as liveness_analysis_sound, plus `IsSubseq(a, b)` and `NoDead(code, out) := forall i :: 0 <= i < |code| ==> code[i].x in Live(code[i+1..], out)`. Write `function DCE(code, out): seq<Instr>` and prove, for all s, `Agree(Run(DCE(code, out), s), Run(code, s), out)`, `NoDead(DCE(code, out), out)` and `IsSubseq(DCE(code, out), code)`.
- **Constructs:** a program transformation proved by a simulation relation between two different programs; generalizing to two states that agree on Live(DCE(code, out), out); a syntactic optimality postcondition
- **Notes:** NoDead + IsSubseq rule out DCE = identity. Liveness must be computed on the already-optimized suffix (DCE(rest) first, then keep code[0] iff its target is in Live(DCE(rest), out)), or NoDead fails on cascades of newly dead assignments. Key generalization: Agree(s1, s2, Live(DCE(code), out)) ==> Agree(Run(DCE(code), s1), Run(code, s2), out). This differs from liveness because the two runs execute different code.

#### M099 · Maximal-munch lexer

`maximal_munch_lexer` · medium · 15-20 min

- **Spec:** Frozen: `Kind = KNum | KIdent | KSpace | KLt | KLe | KAssign | KEq`, `Token = Tok(kind, text: string)`, `Lexable(c)` (digit, a-z, ' ', '<', '='), `ValidTok(t)` (a non-empty run of one class for Num/Ident/Space, or exactly "<", "<=", "=", "==" for KLt/KLe/KAssign/KEq), `Munch(t1, t2)` (two adjacent tokens never both have the same kind among KNum/KIdent/KSpace; after KLt or KAssign the next token does not start with '=', guarded by |t2.text| > 0), and `Flatten`. Write `function Lex(s): seq<Token> requires forall i :: 0 <= i < |s| ==> Lexable(s[i])` and prove Flatten(Lex(s)) == s, ValidTok for every token, and Munch for every adjacent pair.
- **Constructs:** recursive function consuming a maximal prefix; a lemma about the first token of the recursive result; Flatten over concatenation; the longest-match rule for two-character operators
- **Notes:** The three properties determine the tokenization uniquely ("<==" lexes as "<=","="; "===" as "==","="; "ab" as one Ident), so no trivial solution passes. Drafter's probe: the spec resolves once Munch is guarded (`t2.text[0]` without the guard gives index out of range). Distinct from 07's split/parse-integer/round-trip problems and M35 RLE because of the operator longest-match rule.

#### M100 · Is a regular expression empty?

`regex_emptiness` · medium · 8-12 min

- **Spec:** Frozen: `datatype Regex = Empty | Eps | Chr(c: char) | Alt(r1, r2) | Cat(r1, r2) | Star(r)` and the declarative `predicate Matches(r, w: seq<char>) decreases r, |w|` (Cat: exists a split i in [0, |w|]; Star: w == [] or a first chunk of length >= 1). Write `function IsEmpty(r): bool` and `function Witness(r): seq<char> requires !IsEmpty(r)`, and prove `lemma {:induction false} EmptySound(r, w) requires IsEmpty(r) ensures !Matches(r, w)` and `lemma {:induction false} WitnessOk(r) requires !IsEmpty(r) ensures Matches(r, Witness(r))`.
- **Constructs:** decision procedure for a language property; a universal claim over all splits proved with a forall statement; constructing a witness word (concatenation for Cat, [] for Star) with slice equalities
- **Notes:** The two lemmas pin IsEmpty exactly (IsEmpty = true fails EmptySound on Eps; IsEmpty = false leaves no Witness for Empty). Probe rempty/re.dfy at 5M: EmptySound with default induction is auto-proved, hence {:induction false}; WitnessOk is not automatic; the solutions (forall i over Cat splits; `assert (u + v)[..|u|] == u && (u + v)[|u|..] == v;`) verify. This is 08's regular-language decision problem. Derivative matching lives in 07 H040, which shares this Matches shape but not this lesson.

#### M101 · Design a DFA for multiples of three

`dfa_divisible_by_three` · medium · 10-15 min

- **Spec:** Frozen: `function Delta(q: nat, b: bool): nat ensures Delta(q, b) < 3` (the learner writes the body, so the automaton has 3 states), `Run(q, w: seq<bool>)` consuming w[0] first, `Accepts(w) := Run(0, w) == 0`, and `Value(w)`, most-significant bit first, defined by peeling the LAST bit (Value(w) = 2 * Value(w[..|w|-1]) + bit). Prove `lemma {:induction false} Div3(w) ensures Accepts(w) <==> Value(w) % 3 == 0`.
- **Constructs:** designing a finite automaton for a frozen language; strengthening the claim to a state invariant (Run(0, w) == Value(w) % 3); a snoc lemma Run(q, w + [b]) == Delta(Run(q, w), b) to reconcile the recursion directions; a small modular step lemma
- **Notes:** The learner must find both Delta ((2q + bit) % 3) and the invariant: the stated iff is too weak for induction. Probe easy2/d3.dfy: with RunSnoc alone the invariant lemma runs out of resource at 5M. With ModStep ((2 * (v % 3) + c) % 3 == (2 * v + c) % 3, via `assert v == 3 * k + v % 3;`) everything verifies at 5M (d3b.dfy), so the card should hint that the mod step is isolated in a helper. This is the fixed instance that comes before the generic constructions.

#### M102 · Product construction: intersection and union

`dfa_product` · medium · 8-12 min

- **Spec:** With the frozen generic `DFA<!S>`, Run and `Accepts(d, w) := d.acc(Run(d, d.start, w))`, write `function Product<S, T>(a: DFA<S>, b: DFA<T>, both: bool): DFA<(S, T)>` and prove `{:induction false}` lemmas `Accepts(Product(a, b, true), w) <==> Accepts(a, w) && Accepts(b, w)` and `Accepts(Product(a, b, false), w) <==> Accepts(a, w) || Accepts(b, w)`.
- **Constructs:** tuple state types; lambdas in datatype fields; generalizing a lemma from the start state to an arbitrary state pair; generic lemmas
- **Notes:** Drafter's probe p02b.dfy: the generalized helper ProdRun(p, q, w) is NOT auto-proved and needs a recursive call. The main lemmas follow from it with no further steps. The lesson is the generalization: the statement about (a.start, b.start) is too weak for induction.

#### M103 · Subset construction

`nfa_subset_construction` · medium · 15-20 min

- **Spec:** Frozen: `NFA(delta: (nat, char) -> set<nat>, start: set<nat>, acc: set<nat>)`, `predicate Path(n, q, w, q2)` (q == q2 for empty w, else exists p in delta(q, w[0]) with Path(n, p, w[1..], q2)), and `NAccepts(n, w) := exists q, q2 :: q in n.start && q2 in n.acc && Path(n, q, w, q2)`. Write `function StepSet(n, Q: set<nat>, c: char): set<nat>` (the determinized transition). With the frozen DRun iterating it and `DAccepts(n, w) := DRun(n, n.start, w) * n.acc != {}`, prove `DAccepts(n, w) <==> NAccepts(n, w)`.
- **Constructs:** set comprehension over two bound variables; the generalized lemma q2 in DRun(n, Q, w) <==> exists q :: q in Q && Path(n, q, w, q2); :| witness extraction in both directions
- **Notes:** States are nat for uniformity with the pumping problem. A generic NFA<!S> also resolves (r09_nfag.dfy), so the draft's 'allocated references' reason was wrong. Re-probed p03b.dfy at 5M: the generalized lemma with only a recursive call fails, and with two :| steps per direction it verifies. StepSet is learner-written but pinned by the theorem (any StepSet that makes DRun track exactly the reachable states).

#### H054 · Expression compiler

`expression_compiler` · hard · 45-90 min, was H07

- **Spec:** Frozen: `Expr = Const(n) | Var(name: string) | Add(a, b) | Mul(a, b)` with `Eval(e, env: string -> int)`, `Instr = Push(n) | Load(name) | IAdd | IMul`, `Step(i, st, env)` (IAdd/IMul on a stack with fewer than 2 elements is a no-op), and `Exec(code, st, env) decreases |code|`. Write `function Compile(e): seq<Instr>` and prove `lemma CompileCorrect(e, env) ensures Exec(Compile(e), [], env) == [Eval(e, env)]`.
- **Constructs:** datatypes, compiler correctness, a generalized induction hypothesis (any stack), Exec over concatenation
- **Milestones:**
  1. ExecAppend(c1, c2, st, env): Exec(c1 + c2, st, env) == Exec(c2, Exec(c1, st, env), env), by induction on |c1|
  2. CompileGen(e, st, env): Exec(Compile(e), st, env) == st + [Eval(e, env)], by structural induction on e
- **Notes:** Existing problem (dafny/hard/H07_expression_compiler.dfy and its solution), moved unchanged into 08_languages_compilers_automata, gets a new ID by the BUILD_SPEC renumbering, and is converted to the folder format of DESIGN §13 (its REFERENCE card becomes guide/cheatsheet content). Solution path, as in the existing solution: postfix Compile, ExecAppend, CompileGen (Add/Mul: two ExecAppend calls, two IH calls, `assert s2[..|s2| - 2] == st`), then CompileGen(e, [], env); about 40 lines. It is the prerequisite for jump_compiler_conditionals and peephole_refinement.

#### H055 · Compiling conditionals with jumps

`jump_compiler_conditionals` · hard · 45-90 min

- **Spec:** Frozen: `Expr = Const | Var(string) | Add | Sub | IfZero(c, t, e)` with Eval (IfZero picks t when Eval(c) == 0), `Instr = Push(int) | Load(string) | IAdd | ISub | JmpIfNZ(off: nat) | Jmp(off: nat)` (JmpIfNZ pops the top and jumps when it is non-zero; jumps are forward, pc' = pc + 1 + off), and `Exec(code, pc: nat, st, env) decreases |code| - pc`, which runs until pc >= |code| and halts, returning the current stack, on underflow. Write `function Compile(e): seq<Instr>` and prove `lemma {:induction false} CompileCorrect(e, env) ensures Exec(Compile(e), 0, [], env) == [Eval(e, env)]`.
- **Constructs:** program-counter semantics; code-in-context reasoning (pre + Compile(e) + post); jump-offset arithmetic; seq associativity rewrites
- **Milestones:**
  1. Indexing facts: (pre + c + post)[|pre| + k] == c[k] for k < |c|, and associativity asserts that regroup the code around a subterm, e.g. P == (pre + ca) + cb + ([IAdd] + post)
  2. CompileAt(e, pre, post, st, env): Exec(pre + Compile(e) + post, |pre|, st, env) == Exec(pre + Compile(e) + post, |pre| + |Compile(e)|, st + [Eval(e, env)], env), by structural induction on e
  3. IfZero case: after Compile(c), JmpIfNZ(|Compile(t)| + 1) lands on Compile(f) or falls into Compile(t), whose trailing Jmp(|Compile(f)|) lands at the end of the segment
  4. Main theorem: CompileAt with pre = [] and post = [], plus `assert [] + c + [] == c`
- **Notes:** There is no IMul in the ISA, so a branch cannot be selected arithmetically: jumps are required. Probe jmp2/j.dfy: the full solution path (Compile(c) + [JmpIfNZ(|ct| + 1)] + ct + [Jmp(|cf|)] + cf; CompileAt per case with the regrouping asserts above, the stack assert `sc[..|sc| - 1] == st` for the pop) verifies at 5M in about 55 lines. Retimed from 60-120 to 45-90 min. It builds on H07's generalization idea, but the new lesson is pc-based semantics with code in context.

#### H056 · Type safety with let-bindings

`let_type_safety` · hard · 45-90 min

- **Spec:** Frozen: `Tm = Num(int) | Bool(bool) | Var(string) | Add | Lt | If | Let(y, e1, e2)`, `Ty = TInt | TBool`, `type Ctx = map<string, Ty>`, `TypeOf(g, t): Option<Ty> decreases t` (Let types e2 in g[y := T1]), `IsValue(t)` (Num or Bool), capture-free `Subst(t, x, v)` (stops under a Let that rebinds x), and a call-by-value `Step(t): Option<Tm>` (Let(x, v, e2) -> Subst(e2, x, v) when v is a value), with `Reduce(t, n)` (n steps or until stuck). Prove `{:induction false}` lemmas Progress (TypeOf(map[], t).Some? && !IsValue(t) ==> Step(t).Some?), Preservation (TypeOf(map[], t) == Some(T) && Step(t) == Some(t2) ==> TypeOf(map[], t2) == Some(T)), and Safety (TypeOf(map[], t) == Some(T) ==> for every n, TypeOf(map[], Reduce(t, n)) == Some(T) && (IsValue(Reduce(t, n)) || Step(Reduce(t, n)).Some?)).
- **Constructs:** substitution lemma under map contexts; map update commutation and overwrite (g[y := A][x := B] == g[x := B][y := A] for x != y); canonical forms; induction on n for multi-step safety
- **Milestones:**
  1. SubstTyping(g, x, v, T, t): IsValue(v) && TypeOf(map[], v) == Some(T) ==> TypeOf(g, Subst(t, x, v)) == TypeOf(g[x := T], t)
  2. CanonicalForms: IsValue(v) && TypeOf(map[], v) == Some(TInt) ==> v.Num? (and the same for TBool)
  3. Progress and Preservation by structural induction
  4. Safety by induction on n, using Preservation and then Progress
- **Notes:** Let is what makes this hard: re-probed ss/ss.dfy shows progress and preservation for the let-free language are auto-proved with empty bodies. Re-probed ss/let.dfy: SubstAuto fails, and SubstM verifies at 5M with match, recursive calls and two map-extensionality asserts (the shadowing case y == x and the commuting case). TypeOf needs `decreases t`. Values are closed constants, so capture cannot happen; the card says this. Solution path: about 90 lines.

#### H057 · Verification-condition generator

`vcgen_soundness` · hard · 45-90 min

- **Spec:** Over the frozen IMP prelude (`Var = X | Y | R | I`, record `State`, `type Assn = State -> bool`, `Com` with `While(b, inv: Assn, body)`, the fuel interpreter Exec), with frozen `Wp(c, Q): Assn` (Assign is `(s: State) => Q(Upd(s, x, A(e, s)))`; While returns inv) and `ghost predicate VC(c, Q)` (recursively: for While, inv && b ==> Wp(body, inv) and inv && !b ==> Q, for all states). Prove (1) `Sound(c, Q, s, fuel, s2): VC(c, Q) && Wp(c, Q)(s) && Exec(c, s, fuel) == Some(s2) ==> Q(s2)`; (2) write `function MulInv(x0: int, y0: int): Assn` and prove, for the frozen `MulProg(inv) = r := 0; i := 0; while i < x invariant inv { r := r + y; i := i + 1 }`, that `s.x >= 0 && Exec(MulProg(MulInv(s.x, s.y)), s, fuel) == Some(s2) ==> s2.r == s.x * s.y`.
- **Constructs:** predicate transformers as lambdas; ghost predicates quantifying over states; induction on (fuel, c); choosing a loop invariant; unfolding Wp one assignment at a time
- **Milestones:**
  1. Sound by `decreases fuel, c`: Seq uses the middle state with postcondition Wp(c2, Q); While uses the body at fuel - 1 with postcondition inv, then the loop itself at fuel - 1
  2. BodyOk(t): MulInv(x0, y0)(t) && t.i < t.x ==> Wp(body, MulInv(x0, y0))(t)
  3. InitOk(s): s.x >= 0 ==> Wp(MulProg(MulInv(s.x, s.y)), Post(s.x, s.y))(s)
  4. VcOk: VC(MulProg(MulInv(x0, y0)), Post(x0, y0)), via a forall statement calling BodyOk
- **Notes:** Partial correctness only (no termination). Re-probed at the strict 5M: vcb.dfy (Sound2, 20 lines) and ex2.dfy (BodyOk, InitOk, VcOk, Example with record State and steps like `assert t1 == t.(r := t.r + t.y);`) verify. The same example with lambda states and string variables ran out of resource at 10M, hence the IMP prelude. Classic trap: MulInv must carry s.x == x0 && s.y == y0, because Post mentions the initial values. An invariant that is too weak fails BodyOk.

#### H058 · Validating a register allocation

`register_allocation_validation` · hard · 45-75 min

- **Spec:** Over the frozen straight-line prelude (Var = X | Y | Z | W, AExp, State, `Instr = Asgn(x, e)`, Run, FV, Live), add frozen physical registers `Reg = R0 | R1`, `RExp`, `RInstr = RAsgn(dst: Reg, e: RExp)`, `RState(r0, r1)` with RGet/RUpd, REval, RRun, the renaming `Rename(code, alloc: Var -> Reg)`, and `ghost predicate NoClash(code, out, alloc) := forall i, v :: 0 <= i < |code| && v in Live(code[i+1..], out) && v != code[i].x ==> alloc(v) != alloc(code[i].x)` (an assigned variable interferes with every other variable live after the assignment). Write a compilable `function Check(code, out, alloc): bool` and prove `{:induction false}` lemmas `CheckCorrect: Check(code, out, alloc) <==> NoClash(code, out, alloc)` and `AllocSound(code, out, alloc, s, p)`: requires NoClash and `forall v :: v in Live(code, out) ==> RGet(p, alloc(v)) == Get(s, v)`, ensures `forall v :: v in out ==> RGet(RRun(Rename(code, alloc), p), alloc(v)) == Get(Run(code, s), v)`. A frozen test lemma checks that a concrete 4-variable program allocated into R0/R1 passes Check.
- **Constructs:** translation validation of a compiler pass; simulation between virtual and physical states through a renaming; a compilable bounded quantifier in a checker; index-shifting lemmas over code[i+1..]; reuse of Live and EvalAgree
- **Milestones:**
  1. EvalRename(e, alloc, s, p): (forall v :: v in FV(e) ==> RGet(p, alloc(v)) == Get(s, v)) ==> REval(RenameE(e, alloc), p) == Eval(e, s)
  2. Frame lemmas: RGet(RUpd(p, q, n), r) == (if r == q then n else RGet(p, r)), and the same for Get/Upd
  3. NoClash of the tail: NoClash(code, out, alloc) ==> NoClash(code[1..], out, alloc), via code[1..][i] == code[i+1] and code[1..][i+1..] == code[i+2..]
  4. AllocSound by induction on |code|: re-establish the register agreement on Live(code[1..], out) with a forall statement (v == x from EvalRename; v != x from NoClash at i = 0)
  5. CheckCorrect in both directions by the same index shifting
- **Notes:** Replaces the draft's greedy colouring hard: that was a graph algorithm (topic 06) and shared the pigeonhole technique with pumping. This is the compiler-domain version of register allocation (Chaitin-style interference checked a posteriori). CheckCorrect (<==>) rules out Check = false, and AllocSound fails for Check = true (probe ra/ra_stub.dfy). Probe ra/ra_sol.dfy: the full solution (recursive Check with `forall v | v in Live(code[1..], out) && v != code[0].x :: ...`, the lemmas above, and the concrete Test with an empty body) verifies at 5M in about 50 lines. It comes after liveness and DCE, which introduce Live.

#### H059 · CYK parser

`cyk_parser` · hard · 60-120 min

- **Spec:** Frozen: a CNF grammar `Grammar(n: nat, start: nat, rules: seq<Rule>)` with `Rule = Bin(lhs, l, r) | Term(lhs, c: char)`, `WF(g)` (start < n and every nonterminal in a rule < n), and `ghost predicate Derives(g, A, w) decreases |w|` (|w| == 1: Term(A, w[0]) in rules; |w| >= 2: exists k, B, C with 1 <= k < |w|, Bin(A, B, C) in rules, Derives(g, B, w[..k]) and Derives(g, C, w[k..])). Write `method Cyk(g, w) returns (accepts: bool) requires WF(g) && |w| >= 1 ensures accepts <==> Derives(g, g.start, w)`, using an array2<set<nat>> dynamic-programming table.
- **Constructs:** array2<set<nat>> DP table filled by increasing span length; a table invariant against a ghost spec Cell(i, len); set comprehensions over rules and split points; an explicit {:trigger} on a set comprehension
- **Milestones:**
  1. ghost function Cell(g, w, i, len) := set A {:trigger Derives(g, A, w[i..i+len])} | 0 <= A < g.n && Derives(g, A, w[i..i+len])
  2. Cell1(g, w, i): Cell(g, w, i, 1) == set r | r in g.rules && r.Term? && r.c == w[i] :: r.lhs
  3. CellN(g, w, i, len, T): if every T[j, l] with l < len inside the span equals Cell(g, w, j, l), then Cell(g, w, i, len) == set r, k | r in g.rules && r.Bin? && 1 <= k < len && r.l in T[i, k] && r.r in T[i + k, len - k] :: r.lhs (slice-of-slice equalities w[i..i+len][..k] == w[i..i+k])
  4. Loop invariants: forall l, j :: 1 <= l < len && 0 <= j && j + l <= |w| ==> T[j, l] == Cell(g, w, j, l), plus the inner one for j < i at the current len
- **Notes:** Probe cyk4/c.dfy: the full solution path (one loop for length-1 cells, two nested for loops for len and i, each cell assigned by the comprehension above, the lemmas Cell1 and CellN taking the array2 as a parameter, and a final `assert w[0..n] == w`) verifies at 5M in about 80 lines. Derives must be ghost (the exists over B, C is not compilable), and the Cell comprehension needs the explicit trigger (cyk2 vs cyk3). Trap: invariants over int indices need `0 <= j` (otherwise index-out-of-range and nat-subset errors). A learner who writes explicit loops over splits and rules instead of comprehensions takes longer, hence the 120 min upper bound. BUILD_SPEC puts CYK in 08, not in 06's DP topic.

#### H060 · Pumping lemma for DFAs

`dfa_pumping_lemma` · hard · 60-120 min

- **Spec:** Frozen: `Dfa(n: nat, delta: (nat, char) -> nat, start: nat, acc: set<nat>)` with `WF(d)` (start < n and delta maps [0, n) into [0, n)), Run, `Accepts(d, w) := Run(d, d.start, w) in d.acc`, `Rep(y, k)` (y repeated k times) and `ghost predicate PumpSplit(d, w, x, y, z) := w == x + y + z && |y| > 0 && |x + y| <= d.n && forall k: nat :: Accepts(d, x + Rep(y, k) + z)`. Prove `lemma {:induction false} Pumping(d, w) requires WF(d) && Accepts(d, w) && |w| >= d.n ensures exists x, y, z :: PumpSplit(d, w, x, y, z)`.
- **Constructs:** pigeonhole on a finite state space; run decomposition (the RunAppend shape from the warm-up); a loop lemma by induction on k; constructing seq witnesses for a nested exists/forall
- **Milestones:**
  1. RunAppend(d, q, u, v): Run(d, q, u + v) == Run(d, Run(d, q, u), v)
  2. RunIn: WF(d) && q < d.n ==> Run(d, q, u) < d.n
  3. Pigeon(s: seq<nat>, n): |s| > n && every s[i] < n ==> exists i, j :: 0 <= i < j < |s| && s[i] == s[j], by induction on n
  4. RunRep: Run(d, q, y) == q ==> Run(d, q, Rep(y, k)) == q, by induction on k
- **Notes:** Re-probed: an inline exists/forall ensures gives a matching-loop warning (an error), so the statement goes through the named ghost predicate PumpSplit. Probe pump2/p3.dfy: the full solution path verifies at 5M in about 70 lines. Pigeon by induction on n: if the last element repeats earlier, done; otherwise rename the value n - 1 to the last element in the prefix, recurse with n - 1, and map back. Then s := seq(d.n + 1, i => Run(d, d.start, w[..i])), x = w[..i], y = w[i..j], z = w[j..], and a `forall k: nat` statement using RunRep and three RunAppend calls.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| Option is not built in (no --standard-libraries) | **no** | Re-run (r03_opt.dfy): `method M() { var x: Option<int> := None; }` -> Error: unresolved identifier: None (2 resolution/type errors). Every spec declares `datatype Option<T> = None \| Some(value: T)`. |
| Range set comprehension `set i \| 0 <= i < k` (trigger rule) | **no** | Re-run (r02_range2.dfy): `function S(k: nat): set<int> { set i \| 0 <= i < k }` -> Warning: Could not find a trigger for this quantifier ... Compilation failed because warnings were found and --allow-warnings is false. r01_range.dfy: `ensures \|set i \| 0 <= i < k\| == k {}` also fails to verify. Specs avoid this form. |
| Generic DFA datatype with function-typed fields needs <!S>; run-over-concatenation is not automatic | yes | Re-run (r04_dfa.dfy): `datatype DFA<S> = DFA(delta: (S, char) -> S, ...)` -> Error: formal type parameter 'S' is not used according to its variance specification (it is used left of an arrow) (perhaps try declaring 'S' as '-S' or '!S'). r05_dfa2.dfy with `<!S>`: RunAppend with an empty body fails both with {:induction false} and with default induction; RunAppendOk with `assert (u + v)[1..] == u[1..] + v; RunAppendOk(d, d.delta(q, u[0]), u[1..], v);` verifies. |
| Generic NFA<!S> with exists over states in non-ghost predicates (corrects the draft's ok:false) | yes | r09_nfag.dfy: `datatype NFA<!S> = NFA(delta: (S, char) -> set<S>, start: set<S>, acc: set<S>)`, `predicate Path<S>` with `exists p :: p in n.delta(q, w[0]) && ...`, `predicate NAccepts<S>` with `exists q, q2 :: q in n.start && q2 in n.acc && ...` and `function StepSet<S>` = `set q, p \| q in Q && p in n.delta(q, c) :: p` -> 1 verified, 0 errors (no allocated-references error). The catalog keeps nat states by choice. |
| Subset-construction generalized lemma needs :\| witness steps | yes | Drafter's p03b.dfy re-run at 5M: the recursive-call-only Gen fails (1 error) and Gen2 with `var p :\| ...; var q :\| ...;` verifies (1 verified). |
| Regex language semantics with bounded exists splits, `decreases r, \|w\|` | yes | rempty/re.dfy: `predicate Matches(r: Regex, w: seq<char>) decreases r, \|w\|` with Cat `exists i :: 0 <= i <= \|w\| && ...` and Star `w == [] \|\| exists i :: 1 <= i <= \|w\| && Matches(a, w[..i]) && Matches(Star(a), w[i..])` resolves with no trigger warning. |
| Regex emptiness: EmptySound auto-proved by default induction, WitnessOk not; both feasible | yes | rempty/re.dfy at 5M: EmptySoundA (default induction, empty body) verified; EmptySoundE/WitnessOkE ({:induction false}, empty) fail; WitnessOkA (auto) fails. EmptySound with a `forall i \| 0 <= i <= \|w\|` statement and WitnessOk with `assert (u + v)[..\|u\|] == u && (u + v)[\|u\|..] == v;` verify: 9 verified, only the 4 deliberately empty lemmas fail. |
| Pumping-lemma statement and full solution path | yes | Re-run (r07_pump.dfy): an inline `ensures exists x, y, z :: ... && forall k: nat :: Accepts(...)` -> Warning: Triggers ... may introduce matching loops. r08_pump2.dfy: through `ghost predicate PumpSplit` it resolves and the empty body fails. pump2/p3.dfy: Pigeon (induction on n, renaming value n-1 to the last element), RunAppend, RunIn, RunRep and Pumping (s := seq(d.n + 1, i requires 0 <= i <= d.n => Run(d, d.start, w[..i]))) -> 8 verified, 0 errors at 5M. |
| CYK: ghost Derives, triggered Cell comprehension, full solution path | yes | Re-run: cyk2.dfy `set A: nat \| A < g.n && Derives(...)` -> Warning: Could not find a trigger; cyk3.dfy with `{:trigger Derives(g, A, w[i..i + len])}` -> no warning. cyk4/c.dfy: `new set<nat>[n, n + 1]((i, j) => {})`, cells filled by `set r, k \| r in g.rules && r.Bin? && 1 <= k < len && r.l in T[i, k] && r.r in T[i + k, len - k] :: r.lhs`, lemmas Cell1 and CellN (taking the array2 as a parameter) and two nested for loops -> 8 verified, 0 errors at 5M. Invariants need `0 <= j` (index out of range and nat subset errors otherwise). |
| Jump compiler: forward-jump Exec and code-in-context solution path | yes | jmp2/j.dfy: Exec(code, pc: nat, st, env) `decreases \|code\| - pc`, Compile(IfZero) = Compile(c) + [JmpIfNZ(\|ct\| + 1)] + ct + [Jmp(\|cf\|)] + cf, and {:induction false} CompileAt(e, pre, post, st, env) (Exec(pre + Compile(e) + post, \|pre\|, st, env) == Exec(..., \|pre\| + \|Compile(e)\|, st + [Eval(e, env)], env)), with associativity asserts like `assert P == (pre + ca) + cb + ([IAdd] + post);` -> 7 verified, 0 errors at 5M (about 55 lines). |
| Register-allocation validation spec and solution path | yes | ra/ra_stub.dfy (Check = true, empty lemmas): CheckCorrect and AllocSound fail, so the stub is not trivial. ra/ra_sol.dfy: recursive Check with a compilable `forall v \| v in Live(code[1..], out) && v != code[0].x :: alloc(v) != alloc(code[0].x)`, CheckCorrect by index shifting, EvalRename, GetUpd/VarUpd, AllocSound by induction, and a concrete Test (4 variables in R0/R1) with an empty body -> 16 verified, 0 errors at 5M. |
| Sign analysis: soundness auto-proved; best-transformer optimality feasible | yes | Re-run sign/sign.dfy: SoundAuto with an empty body verified (4 verified). sign/opt.dfy (empty optimality bodies) -> 6 errors. r11_best.dfy: AddBest/MulBest with per-sign witness lists and asserts such as `Gamma(s, -1 * ys[0]) && Gamma(s, 0 * ys[0]) && Gamma(s, 1 * ys[0])` -> 4 verified, 0 errors. |
| Progress and preservation for a let-free typed language are auto-proved | yes | Re-run ss/ss.dfy: 5 verified with empty bodies and default induction, so the hard needs Let + substitution. ss/let.dfy re-run: SubstAuto (empty body) fails, SubstM verifies. |
| Type checker: exists over a finite datatype in a non-ghost predicate; shared destructor names | yes | Drafter's p04_ty.dfy re-run: resolves; the empty {:induction false} lemmas fail (3 errors). Drafter's evidence: `B(b: bool)` beside `Add(a, b: Expr)` -> Error: shared destructors must have the same type, so B's field is named bv. |
| EvalAgree (free-variable lemma) auto-proved only with default induction | yes | easy2/ea.dfy: EvalAgreeAuto (default induction, empty) verified; EvalAgreeEmpty ({:induction false}, empty) fails; the match + two recursive calls per binary case version verifies. |
| Smart constructor ensures rule out the trivial body | yes | easy2/sa.dfy: body `Add(a, b)` fails 3 ensures; `if a.Const? && b.Const? then Const(a.n + b.n) else if b == Const(0) then a else if a == Const(0) then b else Add(a, b)` verifies with ensures over `forall env :: Eval(MkAdd(a, b), env) == ...`. |
| Designed div-by-3 DFA at the strict limit | yes | easy2/d3.dfy: with `ensures Delta(q, b) < 3`, the invariant lemma Inv (Run(0, w) == Value(w) % 3) using RunSnoc alone -> Verification out of resource (Inv) at 5M (the drafter's pass was at 10M). d3b.dfy adds ModStep(v, c): (2 * (v % 3) + c) % 3 == (2 * v + c) % 3 via `assert v == 3 * k + v % 3;` -> 12 verified at 5M. |
| Constant folding auto-proved once Fold is written | yes | Re-run fold/fold.dfy: 6 verified with default induction, so FoldCorrect needs {:induction false}. |
| Quantifier over states inside a compiled predicate | **no** | Drafter's p05_vc.dfy: VC with `forall s: State :: ...` -> Error: quantifiers in non-ghost contexts must be compilable. `ghost predicate VC` fixes it. |
| Lambda-valued Wp needs an annotated parameter | yes | Drafter's evidence: `case Assign(x, e) => s => Q(...)` -> Error: value does not satisfy the subset constraints of 'string -> int' (it may be partial). `(s: State) => Q(Upd(s, x, A(e, s)))` verifies. |
| VC generator: soundness and the concrete multiplication example at the strict limit | yes | Re-run at 5M: vc3/vcb.dfy (Sound2) 1 verified; vc3/vc.dfy 5 verified; vc3/ex2.dfy (BodyOk, InitOk, VcOk, Example with record State and enumerated Var) 4 verified, 0 errors. Drafter's p05d.dfy (lambda State over Var) ran out of resource at 10M. |
| Fuel monotonicity is not automatic | yes | Re-run vc3/fuel.dfy at 5M: MonoAuto fails (1 error), the {:induction false} Mono with `decreases f, c` verifies (1 verified). |
| Liveness soundness over enumerated Var/record State | yes | Re-run live/live.dfy at 5M: the auto and empty versions fail (2 errors); LiveSound2 with EvalAgree, GetUpd and a forall statement verifies (7 verified). |
| Peephole optimizer with smart Cons (decreases \|r\|) and Option-valued Exec | yes | Drafter's peep/peep.dfy: Cons/Peep/Exec resolve and verify; Refines and the NotEqual existential with empty bodies fail. |
| Lexer spec with char ranges and set displays of a datatype | yes | Drafter's lex/lex.dfy resolves. `t2.text[0]` inside Munch -> Error: index out of range, so the frozen Munch guards it with `\|t2.text\| > 0 ==>`. |
| Small-step normalization claim (exists n :: Steps(e, Const(Eval(e)), n)) | yes | Drafter's sb/sb.dfy: Step with `Step(a).value` under `!a.Const?` verifies. Both the auto and {:induction false} versions of the main lemma fail (they need witnesses). |

**Open questions for the topic pilot:**

- Regex derivatives: BUILD_SPEC's Dafny topic table lists 'regex derivatives' under 08, but the 07 catalog already has H040 'Regex matching by derivatives' (probed, with Nullable as its milestone 1). This revision gives derivatives to 07 and drops the draft's regex_nullable easy and regex_derivatives hard from 08, adding regex_emptiness (medium) as 08's regular-language problem. If the 07 reviewer drops H040 instead, restore the draft's regex_derivatives hard here and drop one other hard to stay near 7. Exactly one of the two topics must build it.
- The topic now has 13 mediums against a target of about 12: regex_emptiness restores regex coverage after the dedup. If one must go, fuel_interpreter_monotone is the least domain-specific; the cost is a cold start for the VC generator's fuel induction.
- Constant folding, the DFA product and regex emptiness (8-12 min each) sit at the bottom of the medium band. They are honest only because {:induction false} forces the generalized or recursive proof. Re-measure them against the written solutions.
- The straight-line prelude is now shared by four problems (eval_agree, liveness, DCE, register allocation). Confirm the build agent should factor it as identical frozen text in each problem file (no includes), so each folder stays self-contained.

<details><summary>Reviewer's changes to the draft</summary>

- Dropped regex_derivatives (hard) and regex_nullable (easy): they duplicate 07 H040 'Regex matching by derivatives', whose milestone 1 is NullableCorrect. Added regex_emptiness (medium: IsEmpty plus Witness, both lemmas probed), so 08 keeps a regular-language problem with a lesson that is not in 07.
- Dropped greedy_register_allocation (hard): greedy colouring is a graph algorithm (topic 06 per the draft's own boundary), and its pigeonhole/cardinality core duplicated the pumping lemma's technique. Replaced it with register_allocation_validation (hard, compiler domain: a translation-validation checker plus a simulation proof over Live). Spec and solution were probed at 5M (16 verified), and the trivial-Check stub fails.
- Added the easy warm-up eval_agree_free_vars (probed: auto-proved without {:induction false}, fails empty with it). It replaces the dropped nullable warm-up and feeds liveness, DCE and register allocation. Hard count is now 7 (was 8), matching the target.
- Reshaped sign_analysis_best_transformer: the learner now writes AbsAdd/AbsMul, pinned uniquely by soundness plus optimality (this resolves the draft's open question). Added the AbsMul(Zero, Top) = Zero trap. Optimality proofs probed and verified (r11_best.dfy).
- Reshaped dfa_divisible_by_three: the learner designs Delta (frozen `ensures Delta(q, b) < 3`) and must find the invariant Run(0, w) == Value(w) % 3. Found that the drafter's 'Z3 does the mod step' held only at 10M: at the strict 5M the invariant lemma runs out of resource without a ModStep helper. Retimed to 10-15 min.
- Corrected features_checked: a generic NFA<!S> with exists over states in non-ghost predicates resolves and verifies (r09_nfag.dfy). The draft's ok:false 'allocated references' claim did not reproduce, so the nat-state choice is now stated as a design choice.
- Re-verified Option, the range-comprehension trigger warning, DFA variance and RunAppend, the pumping matching-loop warning, the CYK trigger, sign soundness auto-proof, let-free progress/preservation auto-proof, fold auto-proof, and the VC/fuel/liveness/subset probes at the strict 5M limit. The concrete VC example passes at 5M, not only at 10M.
- Jump compiler: probed the full solution path (CompileAt code-in-context, about 55 lines, 7 verified at 5M) and retimed it from 60-120 to 45-90 min. Made the main lemma {:induction false}.
- CYK: probed a full solution at 5M (about 80 lines) using set-comprehension cells, with Cell1/CellN lemmas taking the array2. Replaced the draft's four-nested-loop milestones with these and recorded the `0 <= j` invariant trap.
- Pumping lemma: probed the full solution at 5M, including a concrete Pigeon proof by induction on n (rename n - 1 to the last element). Milestone 3 is now a seq-based Pigeon statement.
- Constant folding: made Folded precise (Const(0)/Const(1) operands are forbidden on either side of the respective nodes). Let type safety: gave Safety's exact statement and the Ty/IsValue definitions. Smart constructor: added the symmetric `a == Const(0)` ensures.
- Modeling rules: added the two shared frozen preludes (straight-line and IMP), the strict-5M rule for solutions, and an updated list of learner-written algorithms. Removed resolved open questions (Dafny ID scheme: BUILD_SPEC §3 already gives 3-digit IDs renumbered by topic; shared IMP prelude: adopted; sign analysis: reshaped; peephole/15 overlap: moved into the entry's notes).

</details>
